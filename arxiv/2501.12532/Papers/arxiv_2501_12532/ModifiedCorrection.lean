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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Modified Elementwise and Face-Based Energy Corrections (Theorem 6)

Formalization of Section 3.3 of `arXiv:2501.12532`: modified elementwise correction
`r_k = α (ẑ_k - z̄)`, face-based correction `F† = F̃† + β ⟦z⟧`, modified numerical total-energy
flux `F†_{ρ e_t}`, Theorem 6 (PEP, VEP, and semi-discrete local total-energy conservation in both
non-uniform and uniform regimes, plus inter-element conservation), zero-species masking, and joint
non-vacuity witnesses on `gaussianWaveMixture` and `unitIntervalP1Element`. Uses standard Lean
axioms.

## Source correspondence

* Section 3.3 (`\label{subsec:correction-term-modified}`, `PEP_journal_paper.tex`, L967--1192):
  `\label{eq:correction-term-modified}` (L976), `\label{eq:correction-variables-new}` (L982),
  equilibrium remarks (L997--1023, `\label{rem:correction-term-modified-accuracy-p1}` L1166--1170),
  `\label{eq:numerical-flux-modified}` (L1038), `\label{eq:numerical-flux-energy-modified}`
  (L1054), `\label{eq:numerical-flux-compatibility-condition}` (L1061), Theorem 6
  (`\label{thm:PEP-VEP-modified-correction}`, L1080--1164), and
  `\label{rem:remove-zero-species-concentration}` (L1180--1191).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2501_12532

open MeasureTheory Matrix Set

/-! ### Internal linear-algebra and DG helpers -/

section InternalHelpers
variable {d nf nb nq ns m : ℕ}

private lemma l2ProjVec_const_mul (elem : PolyhedralDGElement d nf nb nq) (c : ℝ)
    (f_q : Fin nq → ℝ) (k : Fin nb) :
    elem.l2ProjVec (fun q ↦ c * f_q q) k = c * elem.l2ProjVec f_q k := by
  rw [PolyhedralDGElement.l2ProjVec_def, PolyhedralDGElement.l2ProjVec_def,
    show (fun q ↦ c * f_q q) = c • f_q from rfl, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

private lemma l2ProjVec_sum {ι : Type*} (elem : PolyhedralDGElement d nf nb nq) (s : Finset ι)
    (f_q : ι → Fin nq → ℝ) (k : Fin nb) :
    elem.l2ProjVec (fun q ↦ ∑ i ∈ s, f_q i q) k = ∑ i ∈ s, elem.l2ProjVec (f_q i) k := by
  rw [PolyhedralDGElement.l2ProjVec_def,
    show (fun q ↦ ∑ i ∈ s, f_q i q) = ∑ i ∈ s, f_q i from by ext q; simp,
    Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    congrFun (PolyhedralDGElement.l2ProjVec_def elem (f_q i)).symm k

private lemma dotProduct_sum_smul (w : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d))
    (F : Fin d → Fin m → ℝ) :
    w ⬝ᵥ (∑ r : Fin d, n r • F r) = ∑ r : Fin d, (w ⬝ᵥ F r) * n r := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eq_pressDGTimeDerivHatOfResidual_of_semidisc (elem : PolyhedralDGElement d nf nb nq)
    {dyHat R : Fin nb → Fin m → ℝ}
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k + R k a = 0)
    (i : Fin nb) (a : Fin m) : dyHat i a = pressDGTimeDerivHatOfResidual elem R i a := by
  have hinv := congrArg (fun v ↦ (elem.massMatrix⁻¹ *ᵥ v) i)
    (show elem.massMatrix *ᵥ (fun j ↦ dyHat j a) = -(fun j ↦ R j a) from
      funext fun k ↦ eq_neg_of_add_eq_zero_left (hsemidisc k a))
  rw [elem.inv_mulVec_massMatrix, Matrix.mulVec_neg] at hinv
  simpa only [pressDGTimeDerivHatOfResidual_apply, Pi.neg_apply] using hinv

private lemma pressDGTimeDerivAtOfResidual_vel_zero_of_mom_eq_vel_mul_specSum
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    {r : Fin nb → Fin (d + 1 + ns) → ℝ}
    (hr : ∀ k j, r k (momIdx j) = v₀ j * ∑ i : Fin ns, mix.molarMass i * r k (specIdx i))
    {y : Fin (d + 1 + ns) → ℝ} (hv : velocityOfState mix y = v₀)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    consDGTimeDerivVel mix y (pressDGTimeDerivAtOfResidual elem r x) j = 0 := by
  have hhat : ∀ k, pressDGTimeDerivHatOfResidual elem r k (momIdx j) =
      v₀ j * ∑ i, mix.molarMass i * pressDGTimeDerivHatOfResidual elem r k (specIdx i) := fun k ↦ by
    rw [pressDGTimeDerivHatOfResidual_apply,
      show (fun l ↦ r l (momIdx j)) = v₀ j • ∑ i : Fin ns, mix.molarMass i • fun l ↦
        r l (specIdx i) from by ext l; simp [hr l j, Finset.sum_apply, smul_eq_mul],
      Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp only [Pi.smul_apply, Finset.sum_apply, Matrix.mulVec_smul, smul_eq_mul,
      pressDGTimeDerivHatOfResidual_apply, mul_neg, Finset.sum_neg_distrib]
  rw [consDGTimeDerivVel_apply, congrFun hv j]
  have hmom : pressDGTimeDerivAtOfResidual elem r x (momIdx j) =
      v₀ j * ∑ i, mix.molarMass i * pressDGTimeDerivAtOfResidual elem r x (specIdx i) := by
    simp only [pressDGTimeDerivAtOfResidual_apply]; simp_rw [hhat, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmom, sub_self, mul_zero]

private lemma consDGTimeDerivVel_add (mix : ThermallyPerfectMixture ns)
    (y dy₁ dy₂ : Fin (d + 1 + ns) → ℝ) (j : Fin d) :
    consDGTimeDerivVel mix y (dy₁ + dy₂) j =
      consDGTimeDerivVel mix y dy₁ j + consDGTimeDerivVel mix y dy₂ j := by
  simp only [consDGTimeDerivVel_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

private lemma coeffFluct_mom_eq_vel_mul_specSum (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    {zHat : Fin nb → Fin (d + 1 + ns) → ℝ}
    (hz : ∀ l j, zHat l (momIdx j) = v₀ j * ∑ i, mix.molarMass i * zHat l (specIdx i))
    (k : Fin nb) (j : Fin d) :
    coeffFluct zHat k (momIdx j) =
      v₀ j * ∑ i : Fin ns, mix.molarMass i * coeffFluct zHat k (specIdx i) := by
  have hmean : coeffMean zHat (momIdx j) =
      v₀ j * ∑ i, mix.molarMass i * coeffMean zHat (specIdx i) := by
    simp only [coeffMean_apply, hz, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [coeffFluct_apply, hz k j, hmean, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma consDGVolumeTerm_sum_const (elem : PolyhedralDGElement d nf nb nq)
    (F₀ : Fin d → Fin m → ℝ) (a : Fin m) :
    ∑ k : Fin nb, consDGVolumeTerm elem (fun _ ↦ F₀) k a = 0 := by
  have hk : ∀ k : Fin nb, consDGVolumeTerm elem (fun _ ↦ F₀) k a =
      ∑ r : Fin d, F₀ r a * ∑ f : Fin nf, elem.normals f r * elem.facetIntegral f (elem.basis k) :=
    fun k ↦ by
      rw [consDGVolumeTerm_apply, integral_finsetSum _ fun r _ ↦
        (elem.integrableOn_cell_of_continuousOn
          (continuous_fderiv_basis elem k r).continuousOn).mul_const (F₀ r a)]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [integral_mul_const, elem.elem_divergence_const (elem.contDiffBasis k) r, mul_comm]
  simp_rw [hk]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [show ∀ f : Fin nf, ∑ k, elem.normals f r * elem.facetIntegral f (elem.basis k) =
      elem.normals f r * elem.facetIntegral f (fun _ ↦ 1) from fun f ↦ by
    rw [← Finset.mul_sum]; congr 1; simp_rw [PolyhedralDGElement.facetIntegral_def]
    rw [← integral_finsetSum _ fun k _ ↦
      elem.integrableOn_facet_of_continuousOn f (elem.contDiffBasis k).continuous.continuousOn]
    exact setIntegral_congr_fun (elem.measurableSet_facet f) fun x _ ↦ elem.partitionOfUnity x,
    elem.elem_const_surface_normal_zero r, mul_zero]

private lemma sum_w0_dot_consDGSurfaceTerm (elem : PolyhedralDGElement d nf nb nq)
    (w₀ : Fin m → ℝ) {F : Fin nf → EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hF : ∀ f a, ContinuousOn (fun x ↦ F f x a) (elem.facet f)) :
    (∑ k : Fin nb, w₀ ⬝ᵥ consDGSurfaceTerm elem F k) =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦ w₀ ⬝ᵥ F f x := by
  have hstep1 : ∀ k : Fin nb, w₀ ⬝ᵥ consDGSurfaceTerm elem F k =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis k x * (w₀ ⬝ᵥ F f x) := fun k ↦ by
    simp only [dotProduct, consDGSurfaceTerm_apply]
    rw [sum_const_mul_facetIntegral elem w₀ (g := fun a f x ↦ elem.basis k x * F f x a)
      fun a f ↦ (elem.contDiffBasis k).continuous.continuousOn.mul (hF f a)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; simp_rw [PolyhedralDGElement.facetIntegral_def]
    exact setIntegral_congr_fun (elem.measurableSet_facet f) fun x _ ↦ by
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hstep1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hwF : ContinuousOn (fun x ↦ w₀ ⬝ᵥ F f x) (elem.facet f) :=
    (continuousOn_finsetSum Finset.univ fun a _ ↦
      (continuousOn_const (c := w₀ a)).mul (hF f a)).congr fun _ _ ↦ by
        simp only [dotProduct, Pi.mul_apply]
  have hint : ∀ k : Fin nb, IntegrableOn (fun x ↦ elem.basis k x * (w₀ ⬝ᵥ F f x))
      (elem.facet f) μHE[d - 1] := fun k ↦ elem.integrableOn_facet_of_continuousOn f
        ((elem.contDiffBasis k).continuous.continuousOn.mul hwF)
  simp_rw [PolyhedralDGElement.facetIntegral_def]; rw [← integral_finsetSum _ fun k _ ↦ hint k]
  exact setIntegral_congr_fun (elem.measurableSet_facet f) fun x _ ↦ by
    rw [← Finset.sum_mul, elem.partitionOfUnity x, one_mul]

private lemma pressDGUncorrectedResidual_specIdx_eq_zero_of_zero
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
    (numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ) (l : Fin ns)
    (hcell : ∀ x ∈ elem.cell, y x (specIdx l) = 0)
    (hflux : ∀ f, ∀ x ∈ elem.facet f, numFlux f x (specIdx l) = 0) (k : Fin nb) :
    pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus k (specIdx l) = 0 := by
  simp only [pressDGUncorrectedResidual_apply, pressDGNonconsJumpTerm_specIdx,
    pressDGNonconsVolTerm_specIdx, add_zero]
  rw [show consDGSurfaceTerm elem numFlux k (specIdx l) = 0 by
    rw [consDGSurfaceTerm_apply]; refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [PolyhedralDGElement.facetIntegral_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hflux f x hx],
    show consDGVolumeTerm elem (fun x ↦ pressConvectiveFlux mix (y x)) k (specIdx l) = 0 by
      rw [consDGVolumeTerm_apply]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp only [pressConvectiveFlux_specIdx, hcell x hx, mul_zero, Finset.sum_const_zero],
    sub_self]

end InternalHelpers

/-! ### Modified elementwise correction and species masking -/

section ModifiedElementwiseCorrection
variable {d nf nb nq ns m : ℕ}

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
/-- Quadrature-based `L²` projection `ẑ = Π_h z_q` of the modified correction variable vector. -/
noncomputable def projectedModifiedCorrZ : Fin nb → Fin (d + 1 + ns) → ℝ :=
  elem.l2Proj fun q ↦ modifiedCorrZ mix (elem.evalField yHat (elem.quadPts q))
theorem projectedModifiedCorrZ_def : projectedModifiedCorrZ elem mix yHat =
    elem.l2Proj fun q ↦ modifiedCorrZ mix (elem.evalField yHat (elem.quadPts q)) := by rfl
@[simp, grind =] theorem projectedModifiedCorrZ_apply (k : Fin nb) (a : Fin (d + 1 + ns)) :
    projectedModifiedCorrZ elem mix yHat k a =
      elem.l2Proj (fun q ↦ modifiedCorrZ mix (elem.evalField yHat (elem.quadPts q))) k a := by rfl
end

/-- Species-masked modified correction vector: zeroes inactive species and drops them from
the momentum sum. -/
noncomputable def modifiedCorrZMask (mix : ThermallyPerfectMixture ns) (active : Fin ns → Bool)
    (y : Fin (d + 1 + ns) → ℝ) : Fin (d + 1 + ns) → ℝ :=
  let wC : Fin ns → ℝ := fun i ↦ if active i then totalEnergyW mix y (specIdx i) else 0
  mkState d ns (fun j ↦ velocityOfState mix y j * ∑ i : Fin ns, mix.molarMass i * wC i)
    (y thermoIdx) wC
theorem modifiedCorrZMask_def (mix : ThermallyPerfectMixture ns) (active : Fin ns → Bool) :
    modifiedCorrZMask (d := d) mix active = fun y ↦
      let wC : Fin ns → ℝ := fun i ↦ if active i then totalEnergyW mix y (specIdx i) else 0
      mkState d ns (fun j ↦ velocityOfState mix y j * ∑ i : Fin ns, mix.molarMass i * wC i)
        (y thermoIdx) wC := by rfl
@[simp, grind =] theorem modifiedCorrZMask_momIdx (mix : ThermallyPerfectMixture ns)
    (active : Fin ns → Bool) (y : Fin (d + 1 + ns) → ℝ) (j : Fin d) :
    modifiedCorrZMask mix active y (momIdx j) = velocityOfState mix y j * ∑ i : Fin ns,
      if active i then mix.molarMass i * totalEnergyW mix y (specIdx i) else 0 := by
  simp only [modifiedCorrZMask_def, mkState_momIdx]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
@[simp, grind =] theorem modifiedCorrZMask_thermoIdx (mix : ThermallyPerfectMixture ns)
    (active : Fin ns → Bool) (y : Fin (d + 1 + ns) → ℝ) :
    modifiedCorrZMask mix active y thermoIdx = y thermoIdx := by simp [modifiedCorrZMask_def]
@[simp, grind =] theorem modifiedCorrZMask_specIdx (mix : ThermallyPerfectMixture ns)
    (active : Fin ns → Bool) (y : Fin (d + 1 + ns) → ℝ) (i : Fin ns) :
    modifiedCorrZMask mix active y (specIdx i) =
      if active i then totalEnergyW mix y (specIdx i) else 0 := by simp [modifiedCorrZMask_def]

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (active : Fin ns → Bool) (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
/-- Quadrature-based `L²` projection of the species-masked modified correction vector. -/
noncomputable def projectedModifiedCorrZMask : Fin nb → Fin (d + 1 + ns) → ℝ :=
  elem.l2Proj fun q ↦ modifiedCorrZMask mix active (elem.evalField yHat (elem.quadPts q))
theorem projectedModifiedCorrZMask_def : projectedModifiedCorrZMask elem mix active yHat =
    elem.l2Proj fun q ↦ modifiedCorrZMask mix active (elem.evalField yHat (elem.quadPts q)) := by
  rfl
@[simp, grind =] theorem projectedModifiedCorrZMask_apply (k : Fin nb) (a : Fin (d + 1 + ns)) :
    projectedModifiedCorrZMask elem mix active yHat k a =
      elem.l2Proj (fun q ↦ modifiedCorrZMask mix active (elem.evalField yHat (elem.quadPts q))) k
        a := by rfl
end

private lemma projectedModifiedCorrZ_eq_mask_true (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) :
    projectedModifiedCorrZ elem mix yHat =
      projectedModifiedCorrZMask elem mix (fun _ ↦ true) yHat := by
  have hz : ∀ y : Fin (d + 1 + ns) → ℝ, modifiedCorrZ mix y =
      modifiedCorrZMask mix (fun _ ↦ true) y := fun y ↦
    (state_ext_iff _ _).mpr ⟨fun _ ↦ by simp, by simp, fun _ ↦ by simp⟩
  ext k a; simp only [projectedModifiedCorrZ_apply, projectedModifiedCorrZMask_apply, hz]

/-- Modified elementwise correction denominator `∑_k ŵ_k · (ẑ_k - z̄)`. -/
noncomputable def modCorrDenom (wHat zHat : Fin nb → Fin m → ℝ) : ℝ :=
  ∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct zHat k
theorem modCorrDenom_def (wHat zHat : Fin nb → Fin m → ℝ) :
    modCorrDenom wHat zHat = ∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct zHat k := by rfl
@[simp, grind =] theorem modCorrDenom_apply (wHat zHat : Fin nb → Fin m → ℝ) :
    modCorrDenom wHat zHat = ∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct zHat k := by rfl

/-- Fluctuation-form identity `∑_k ŵ_k · (ẑ_k - z̄) = ∑_k (ŵ_k - w̄) · (ẑ_k - z̄)`. -/
theorem modCorrDenom_eq_sum_fluct_dot_fluct (hnb : nb ≠ 0) (wHat zHat : Fin nb → Fin m → ℝ) :
    modCorrDenom wHat zHat = ∑ k : Fin nb, coeffFluct wHat k ⬝ᵥ coeffFluct zHat k :=
  sum_dot_coeffFluct_eq_sum_fluct_dot_fluct hnb wHat zHat

/-- Modified elementwise correction coefficient `α = E / (∑_k ŵ_k · (ẑ_k - z̄))`. -/
noncomputable def modCorrAlpha (energySurf : ℝ) (wHat zHat Rtilde : Fin nb → Fin m → ℝ) : ℝ :=
  energyConsistencyError energySurf wHat Rtilde / modCorrDenom wHat zHat
theorem modCorrAlpha_def (energySurf : ℝ) (wHat zHat Rtilde : Fin nb → Fin m → ℝ) :
    modCorrAlpha energySurf wHat zHat Rtilde =
      energyConsistencyError energySurf wHat Rtilde / modCorrDenom wHat zHat := by rfl
@[simp, grind =] theorem modCorrAlpha_apply (energySurf : ℝ)
    (wHat zHat Rtilde : Fin nb → Fin m → ℝ) :
    modCorrAlpha energySurf wHat zHat Rtilde =
      energyConsistencyError energySurf wHat Rtilde / modCorrDenom wHat zHat := by rfl

/-- Modified elementwise correction term `r_k = α (ẑ_k - z̄)`. -/
noncomputable def modCorrTerm (α : ℝ) (zHat : Fin nb → Fin m → ℝ) (k : Fin nb) (a : Fin m) : ℝ :=
  α * coeffFluct zHat k a
theorem modCorrTerm_def (α : ℝ) (zHat : Fin nb → Fin m → ℝ) :
    modCorrTerm α zHat = fun k a ↦ α * coeffFluct zHat k a := by rfl
@[simp, grind =] theorem modCorrTerm_apply (α : ℝ) (zHat : Fin nb → Fin m → ℝ) (k : Fin nb)
    (a : Fin m) : modCorrTerm α zHat k a = α * coeffFluct zHat k a := by rfl

/-- Zero-sum conservation property `∑_k r_{k,a} = 0` of the modified elementwise correction. -/
theorem modCorrTerm_sum_zero (hnb : nb ≠ 0) (α : ℝ) (zHat : Fin nb → Fin m → ℝ) (a : Fin m) :
    ∑ k : Fin nb, modCorrTerm α zHat k a = 0 := by
  simp only [modCorrTerm_apply, ← Finset.mul_sum, sum_coeffFluct_eq_zero hnb zHat a, mul_zero]

/-- Whenever `modCorrDenom wHat zHat ≠ 0`, the corrected residual satisfies `∑_k ŵ_k · R_k = E`. -/
theorem modCorr_residual_constraint (energySurf : ℝ) (wHat zHat Rtilde : Fin nb → Fin m → ℝ)
    (hdenom : modCorrDenom wHat zHat ≠ 0) :
    ∑ k : Fin nb, wHat k ⬝ᵥ pressDGCorrectedResidual Rtilde
      (modCorrTerm (modCorrAlpha energySurf wHat zHat Rtilde) zHat) k = energySurf := by
  have hsplit : ∀ k : Fin nb, wHat k ⬝ᵥ pressDGCorrectedResidual Rtilde
      (modCorrTerm (modCorrAlpha energySurf wHat zHat Rtilde) zHat) k =
      wHat k ⬝ᵥ Rtilde k + modCorrAlpha energySurf wHat zHat Rtilde *
        (wHat k ⬝ᵥ coeffFluct zHat k) := fun k ↦ by
    simp only [dotProduct, pressDGCorrectedResidual_apply, modCorrTerm_apply, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← modCorrDenom_apply,
    modCorrAlpha_apply, div_mul_cancel₀ _ hdenom, energyConsistencyError_apply]; ring

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
  (yHat zHat : Fin nb → Fin (d + 1 + ns) → ℝ)
  (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ) (energySurf : ℝ)
/-- Modified elementwise-corrected DG residual with Lax--Friedrichs numerical flux. -/
noncomputable def elemCorrectedResidual (k : Fin nb) (a : Fin (d + 1 + ns)) : ℝ :=
  let Rtilde := pressDGUncorrectedResidual elem mix (fun f x ↦ laxFriedrichsFlux
    (pressConvectiveFlux mix) (waveSpeed f x) (yPlus f x) (yMinus f x) (elem.normals f))
    cSq cSqAvg (elem.evalField yHat) yPlus yMinus
  pressDGCorrectedResidual Rtilde
    (modCorrTerm (modCorrAlpha energySurf (projectedTotalEnergyW elem mix yHat) zHat Rtilde) zHat)
    k a
theorem elemCorrectedResidual_def :
    elemCorrectedResidual elem mix cSq cSqAvg waveSpeed yHat zHat yPlus yMinus energySurf =
      let Rtilde := pressDGUncorrectedResidual elem mix (fun f x ↦ laxFriedrichsFlux
        (pressConvectiveFlux mix) (waveSpeed f x) (yPlus f x) (yMinus f x) (elem.normals f))
        cSq cSqAvg (elem.evalField yHat) yPlus yMinus
      pressDGCorrectedResidual Rtilde
        (modCorrTerm (modCorrAlpha energySurf (projectedTotalEnergyW elem mix yHat) zHat Rtilde)
          zHat) := by rfl
@[simp, grind =] theorem elemCorrectedResidual_apply (k : Fin nb) (a : Fin (d + 1 + ns)) :
    elemCorrectedResidual elem mix cSq cSqAvg waveSpeed yHat zHat yPlus yMinus energySurf k a =
      let Rtilde := pressDGUncorrectedResidual elem mix (fun f x ↦ laxFriedrichsFlux
        (pressConvectiveFlux mix) (waveSpeed f x) (yPlus f x) (yMinus f x) (elem.normals f))
        cSq cSqAvg (elem.evalField yHat) yPlus yMinus
      pressDGCorrectedResidual Rtilde
        (modCorrTerm (modCorrAlpha energySurf (projectedTotalEnergyW elem mix yHat) zHat Rtilde)
          zHat) k a := by rfl
end

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)

/-- Under constant quadrature velocity `v = v₀`, `ŵ_{k, ρ v_j} = v₀_j`. -/
theorem projectedTotalEnergyW_momIdx_of_const_vel (v₀ : Fin d → ℝ)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (hv : ∀ q, velocityOfState mix (elem.evalField yHat (elem.quadPts q)) = v₀)
    (k : Fin nb) (j : Fin d) : projectedTotalEnergyW elem mix yHat k (momIdx j) = v₀ j := by
  rw [projectedTotalEnergyW_apply, PolyhedralDGElement.l2Proj_apply,
    show (fun q ↦ totalEnergyW mix (elem.evalField yHat (elem.quadPts q)) (momIdx j)) =
      fun _ ↦ v₀ j from funext fun q ↦ by rw [totalEnergyW_momIdx, congrFun (hv q) j],
    elem.l2ProjVec_const]

private lemma projectedModifiedCorrZMask_thermoIdx (active : Fin ns → Bool)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (P₀ : ℝ)
    (hP : ∀ q, elem.evalField yHat (elem.quadPts q) thermoIdx = P₀) (k : Fin nb) :
    projectedModifiedCorrZMask elem mix active yHat k thermoIdx = P₀ := by
  rw [projectedModifiedCorrZMask_apply, PolyhedralDGElement.l2Proj_apply,
    show (fun q ↦ modifiedCorrZMask mix active (elem.evalField yHat (elem.quadPts q)) thermoIdx) =
      fun _ ↦ P₀ from funext fun q ↦ by rw [modifiedCorrZMask_thermoIdx, hP q],
    elem.l2ProjVec_const]

private lemma projectedModifiedCorrZMask_inactive (active : Fin ns → Bool)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) {l : Fin ns} (hl : active l = false) (k : Fin nb) :
    projectedModifiedCorrZMask elem mix active yHat k (specIdx l) = 0 := by
  rw [projectedModifiedCorrZMask_apply, PolyhedralDGElement.l2Proj_apply,
    show (fun q ↦ modifiedCorrZMask mix active (elem.evalField yHat (elem.quadPts q)) (specIdx l)) =
      fun _ ↦ 0 from funext fun q ↦ by simp [modifiedCorrZMask_specIdx, hl], elem.l2ProjVec_const]

private lemma projectedModifiedCorrZMask_momIdx (active : Fin ns → Bool)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (v₀ : Fin d → ℝ)
    (hv : ∀ q, velocityOfState mix (elem.evalField yHat (elem.quadPts q)) = v₀)
    (k : Fin nb) (j : Fin d) :
    projectedModifiedCorrZMask elem mix active yHat k (momIdx j) =
      v₀ j * ∑ i : Fin ns,
        mix.molarMass i * projectedModifiedCorrZMask elem mix active yHat k (specIdx i) := by
  rw [projectedModifiedCorrZMask_apply, PolyhedralDGElement.l2Proj_apply,
    show (fun q ↦ modifiedCorrZMask mix active (elem.evalField yHat (elem.quadPts q)) (momIdx j)) =
      fun q ↦ v₀ j * ∑ i : Fin ns, mix.molarMass i *
        modifiedCorrZMask mix active (elem.evalField yHat (elem.quadPts q)) (specIdx i) from
      funext fun q ↦ by
        rw [modifiedCorrZMask_momIdx, congrFun (hv q) j]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [modifiedCorrZMask_specIdx]; split_ifs <;> ring,
    l2ProjVec_const_mul, l2ProjVec_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [l2ProjVec_const_mul, projectedModifiedCorrZMask_apply, PolyhedralDGElement.l2Proj_apply]

/-- Under constant quadrature pressure `P = P₀`, `ẑ_{k, P} = P₀`. -/
theorem projectedModifiedCorrZ_thermoIdx_of_const_press (P₀ : ℝ)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (hP : ∀ q, elem.evalField yHat (elem.quadPts q) thermoIdx = P₀) (k : Fin nb) :
    projectedModifiedCorrZ elem mix yHat k thermoIdx = P₀ := by
  rw [projectedModifiedCorrZ_eq_mask_true]
  exact projectedModifiedCorrZMask_thermoIdx elem mix (fun _ ↦ true) yHat P₀ hP k

/-- The species components of `ẑ = Π_h z` coincide with those of `ŵ = Π_h w` unconditionally. -/
theorem projectedModifiedCorrZ_specIdx (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (k : Fin nb) (i : Fin ns) :
    projectedModifiedCorrZ elem mix yHat k (specIdx i) =
      projectedTotalEnergyW elem mix yHat k (specIdx i) := by
  simp only [projectedModifiedCorrZ_apply, projectedTotalEnergyW_apply,
    PolyhedralDGElement.l2Proj_apply, modifiedCorrZ_specIdx]

/-- Under constant quadrature velocity `v = v₀`, `ẑ_{k, ρ v_j} = v₀_j ∑_i W_i ŵ_{k, C_i}`. -/
theorem projectedModifiedCorrZ_momIdx_of_const_vel (v₀ : Fin d → ℝ)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (hv : ∀ q, velocityOfState mix (elem.evalField yHat (elem.quadPts q)) = v₀)
    (k : Fin nb) (j : Fin d) :
    projectedModifiedCorrZ elem mix yHat k (momIdx j) =
      v₀ j * ∑ i : Fin ns, mix.molarMass i * projectedTotalEnergyW elem mix yHat k (specIdx i) := by
  have h := projectedModifiedCorrZMask_momIdx elem mix (fun _ ↦ true) yHat v₀ hv k j
  rw [← projectedModifiedCorrZ_eq_mask_true] at h
  simpa only [projectedModifiedCorrZ_specIdx] using h

/-- Under constant pressure `P₀` and velocity `v₀`, the masked denominator equals
`∑_k ∑_{i : active i} (Δŵ_{k, C_i})²`. -/
theorem modCorrDenom_mask_eq_sum_active_specFluct_sq (active : Fin ns → Bool)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (hnb : nb ≠ 0) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    (hP : ∀ q, elem.evalField yHat (elem.quadPts q) thermoIdx = P₀)
    (hv : ∀ q, velocityOfState mix (elem.evalField yHat (elem.quadPts q)) = v₀) :
    modCorrDenom (projectedTotalEnergyW elem mix yHat)
        (projectedModifiedCorrZMask elem mix active yHat) =
      ∑ k : Fin nb, ∑ i : Fin ns,
        if active i then (coeffFluct (projectedTotalEnergyW elem mix yHat) k (specIdx i)) ^ 2
        else 0 := by
  let wHat := projectedTotalEnergyW elem mix yHat
  let zHat := projectedModifiedCorrZMask elem mix active yHat
  rw [modCorrDenom_eq_sum_fluct_dot_fluct hnb wHat zHat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [dotProduct_split]
  have hmom : ∀ j, coeffFluct wHat k (momIdx j) = 0 := fun j ↦
    coeffFluct_comp_eq_zero_of_const hnb wHat (momIdx j) (v₀ j)
      (fun l ↦ projectedTotalEnergyW_momIdx_of_const_vel elem mix v₀ yHat hv l j) k
  have hth : coeffFluct zHat k thermoIdx = 0 :=
    coeffFluct_comp_eq_zero_of_const hnb zHat thermoIdx P₀
      (projectedModifiedCorrZMask_thermoIdx elem mix active yHat P₀ hP) k
  have hsp : ∀ i, coeffFluct wHat k (specIdx i) * coeffFluct zHat k (specIdx i) =
      if active i then (coeffFluct wHat k (specIdx i)) ^ 2 else 0 := fun i ↦ by
    cases hact : active i
    · rw [coeffFluct_comp_eq_zero_of_const hnb zHat (specIdx i) 0
        (projectedModifiedCorrZMask_inactive elem mix active yHat hact) k]; simp
    · rw [show coeffFluct zHat k (specIdx i) = coeffFluct wHat k (specIdx i) by
        simp only [coeffFluct_apply, coeffMean_apply, zHat, wHat, projectedModifiedCorrZMask_apply,
          projectedTotalEnergyW_apply, PolyhedralDGElement.l2Proj_apply,
          modifiedCorrZMask_specIdx, hact]; simp]; simp [sq]
  simp only [hmom, zero_mul, Finset.sum_const_zero, zero_add, hth, mul_zero, add_zero, hsp]; rfl

section
variable (hnb : nb ≠ 0) (P₀ : ℝ) (v₀ : Fin d → ℝ) (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
  (hP : ∀ q : Fin nq, elem.evalField yHat (elem.quadPts q) thermoIdx = P₀)
  (hv : ∀ q : Fin nq, velocityOfState mix (elem.evalField yHat (elem.quadPts q)) = v₀)
include hnb P₀ v₀ hP hv

/-- Under constant pressure `P₀` and velocity `v₀`,
`modCorrDenom ŵ ẑ = ∑_k ∑_i (Δŵ_{k, C_i})²`. -/
theorem modCorrDenom_eq_sum_specFluct_sq :
    modCorrDenom (projectedTotalEnergyW elem mix yHat) (projectedModifiedCorrZ elem mix yHat) =
      ∑ k : Fin nb, ∑ i : Fin ns,
        (coeffFluct (projectedTotalEnergyW elem mix yHat) k (specIdx i)) ^ 2 := by
  rw [projectedModifiedCorrZ_eq_mask_true,
    modCorrDenom_mask_eq_sum_active_specFluct_sq elem mix (fun _ ↦ true) yHat hnb P₀ v₀ hP hv]
  simp

/-- Nonnegativity of `modCorrDenom ŵ ẑ` under pressure and velocity equilibrium. -/
theorem modCorrDenom_nonneg_of_const_press_vel :
    0 ≤ modCorrDenom (projectedTotalEnergyW elem mix yHat) (projectedModifiedCorrZ elem mix yHat) :=
  by rw [modCorrDenom_eq_sum_specFluct_sq elem mix hnb P₀ v₀ yHat hP hv]
     exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under constant pressure and velocity, `modCorrDenom ŵ ẑ = 0` iff all `Δŵ_{k, C_i} = 0`. -/
theorem modCorrDenom_eq_zero_iff_of_const_press_vel :
    modCorrDenom (projectedTotalEnergyW elem mix yHat) (projectedModifiedCorrZ elem mix yHat) = 0 ↔
      ∀ k : Fin nb, ∀ i : Fin ns,
        coeffFluct (projectedTotalEnergyW elem mix yHat) k (specIdx i) = 0 := by
  rw [modCorrDenom_eq_sum_specFluct_sq elem mix hnb P₀ v₀ yHat hP hv]
  refine ⟨fun h k i ↦ ?_, fun h ↦ by simp_rw [h]; simp⟩
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h k (Finset.mem_univ k)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    sq_nonneg _).mp hk i (Finset.mem_univ i))

/-- Under constant pressure and velocity,
`∑_k Δŵ_k · Δŵ_k - ∑_k ŵ_k · Δẑ_k = ∑_k (Δŵ_{k, P})²`. -/
theorem origDenom_sub_modDenom_eq_pressFluct_sq :
    (∑ k : Fin nb, coeffFluct (projectedTotalEnergyW elem mix yHat) k ⬝ᵥ
        coeffFluct (projectedTotalEnergyW elem mix yHat) k) -
      modCorrDenom (projectedTotalEnergyW elem mix yHat) (projectedModifiedCorrZ elem mix yHat) =
      ∑ k : Fin nb, (coeffFluct (projectedTotalEnergyW elem mix yHat) k thermoIdx) ^ 2 := by
  let wHat := projectedTotalEnergyW elem mix yHat
  rw [modCorrDenom_eq_sum_specFluct_sq elem mix hnb P₀ v₀ yHat hP hv]
  have horig : ∀ k : Fin nb, coeffFluct wHat k ⬝ᵥ coeffFluct wHat k =
      (coeffFluct wHat k thermoIdx) ^ 2 +
        ∑ i : Fin ns, (coeffFluct wHat k (specIdx i)) ^ 2 := fun k ↦ by
    rw [dotProduct_split]
    have hmom : ∀ j, coeffFluct wHat k (momIdx j) = 0 := fun j ↦
      coeffFluct_comp_eq_zero_of_const hnb wHat (momIdx j) (v₀ j)
        (fun l ↦ projectedTotalEnergyW_momIdx_of_const_vel elem mix v₀ yHat hv l j) k
    rw [show (∑ j : Fin d, coeffFluct wHat k (momIdx j) * coeffFluct wHat k (momIdx j)) = 0 by
      simp_rw [hmom]; simp, zero_add]; simp_rw [sq]
  rw [Finset.sum_congr rfl fun k _ ↦ horig k, Finset.sum_add_distrib]; ring

/-- Under constant pressure and velocity, the modified denominator is bounded above by the original
denominator `∑_k Δŵ_k · Δŵ_k`. -/
theorem modCorrDenom_le_origDenom_of_const_press_vel :
    modCorrDenom (projectedTotalEnergyW elem mix yHat) (projectedModifiedCorrZ elem mix yHat) ≤
      ∑ k : Fin nb, coeffFluct (projectedTotalEnergyW elem mix yHat) k ⬝ᵥ
        coeffFluct (projectedTotalEnergyW elem mix yHat) k := by
  linarith [origDenom_sub_modDenom_eq_pressFluct_sq elem mix hnb P₀ v₀ yHat hP hv,
    Finset.sum_nonneg (s := Finset.univ) fun (k : Fin nb) _ ↦
      sq_nonneg (coeffFluct (projectedTotalEnergyW elem mix yHat) k thermoIdx)]

end

/-- Under constant quadrature pressure `P₀`, `modCorrTerm α ẑ k thermoIdx = 0`. -/
theorem modCorrTerm_thermoIdx_eq_zero_of_const_press (hnb : nb ≠ 0) (P₀ α : ℝ)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (hP : ∀ q, elem.evalField yHat (elem.quadPts q) thermoIdx = P₀) (k : Fin nb) :
    modCorrTerm α (projectedModifiedCorrZ elem mix yHat) k thermoIdx = 0 := by
  rw [modCorrTerm_apply, coeffFluct_comp_eq_zero_of_const hnb _ thermoIdx P₀
    (fun l ↦ projectedModifiedCorrZ_thermoIdx_of_const_press elem mix P₀ yHat hP l) k, mul_zero]

/-- Under constant quadrature velocity `v₀`, `r_{k, ρ v_j} = v₀_j ∑_i W_i r_{k, C_i}`. -/
theorem modCorrTerm_momIdx_eq_vel_mul_specSum_of_const_vel (v₀ : Fin d → ℝ) (α : ℝ)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (hv : ∀ q, velocityOfState mix (elem.evalField yHat (elem.quadPts q)) = v₀)
    (k : Fin nb) (j : Fin d) :
    modCorrTerm α (projectedModifiedCorrZ elem mix yHat) k (momIdx j) =
      v₀ j * ∑ i : Fin ns,
        mix.molarMass i * modCorrTerm α (projectedModifiedCorrZ elem mix yHat) k (specIdx i) := by
  have hz : ∀ l r, projectedModifiedCorrZ elem mix yHat l (momIdx r) =
      v₀ r * ∑ i, mix.molarMass i * projectedModifiedCorrZ elem mix yHat l (specIdx i) :=
    fun l r ↦ by
      simpa only [projectedModifiedCorrZ_specIdx elem mix yHat] using
        projectedModifiedCorrZ_momIdx_of_const_vel elem mix v₀ yHat hv l r
  rw [modCorrTerm_apply, coeffFluct_mom_eq_vel_mul_specSum mix v₀ hz k j]
  simp only [modCorrTerm_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end
end ModifiedElementwiseCorrection

/-! ### Face-based correction and modified numerical total-energy flux -/

section FaceBasedCorrection
variable {d ns m : ℕ}

/-- Denominator `⟦w⟧ · ⟦z⟧ = (w⁺ - w⁻) · (z⁺ - z⁻)` of the face-based correction coefficient. -/
def faceCorrDenom (wPlus wMinus zPlus zMinus : Fin m → ℝ) : ℝ :=
  (wPlus - wMinus) ⬝ᵥ (zPlus - zMinus)
theorem faceCorrDenom_def (wPlus wMinus zPlus zMinus : Fin m → ℝ) :
    faceCorrDenom wPlus wMinus zPlus zMinus = (wPlus - wMinus) ⬝ᵥ (zPlus - zMinus) := by rfl
@[simp, grind =] theorem faceCorrDenom_apply (wPlus wMinus zPlus zMinus : Fin m → ℝ) :
    faceCorrDenom wPlus wMinus zPlus zMinus = (wPlus - wMinus) ⬝ᵥ (zPlus - zMinus) := by rfl

section
variable (mix : ThermallyPerfectMixture ns)

section
variable (P₀ : ℝ) (v₀ : Fin d → ℝ) {yPlus yMinus : Fin (d + 1 + ns) → ℝ}
  (hPPlus : yPlus thermoIdx = P₀) (hPMinus : yMinus thermoIdx = P₀)
  (hvPlus : velocityOfState mix yPlus = v₀) (hvMinus : velocityOfState mix yMinus = v₀)
include P₀ v₀ hPPlus hPMinus hvPlus hvMinus

/-- Under constant pressure `P₀` and velocity `v₀`,
`faceCorrDenom w⁺ w⁻ z⁺ z⁻ = ∑_i (w⁺_{C_i} - w⁻_{C_i})²`. -/
theorem faceCorrDenom_eq_sum_specJump_sq :
    faceCorrDenom (totalEnergyW mix yPlus) (totalEnergyW mix yMinus)
        (modifiedCorrZ mix yPlus) (modifiedCorrZ mix yMinus) =
      ∑ i : Fin ns,
        (totalEnergyW mix yPlus (specIdx i) - totalEnergyW mix yMinus (specIdx i)) ^ 2 := by
  rw [faceCorrDenom_apply, dotProduct_split]
  simp only [Pi.sub_apply, totalEnergyW_momIdx, modifiedCorrZ_thermoIdx, modifiedCorrZ_specIdx,
    congrFun hvPlus, congrFun hvMinus, hPPlus, hPMinus, sub_self, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, sq]

/-- Nonnegativity of `faceCorrDenom` under constant pressure and velocity. -/
theorem faceCorrDenom_nonneg_of_const_press_vel :
    0 ≤ faceCorrDenom (totalEnergyW mix yPlus) (totalEnergyW mix yMinus)
      (modifiedCorrZ mix yPlus) (modifiedCorrZ mix yMinus) := by
  rw [faceCorrDenom_eq_sum_specJump_sq mix P₀ v₀ hPPlus hPMinus hvPlus hvMinus]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under constant pressure and velocity, `faceCorrDenom` vanishes iff all species jumps vanish. -/
theorem faceCorrDenom_eq_zero_iff_of_const_press_vel :
    faceCorrDenom (totalEnergyW mix yPlus) (totalEnergyW mix yMinus)
        (modifiedCorrZ mix yPlus) (modifiedCorrZ mix yMinus) = 0 ↔
      ∀ i : Fin ns,
        totalEnergyW mix yPlus (specIdx i) - totalEnergyW mix yMinus (specIdx i) = 0 := by
  rw [faceCorrDenom_eq_sum_specJump_sq mix P₀ v₀ hPPlus hPMinus hvPlus hvMinus]
  refine ⟨fun h i ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    sq_nonneg _).mp h i (Finset.mem_univ i)), fun h ↦ by simp_rw [h]; simp⟩
end

section
variable (baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus : Fin (d + 1 + ns) → ℝ)
  (n : EuclideanSpace ℝ (Fin d))
/-- Face-based correction coefficient
`β = (-⟦F_{ρ e_t}(y)⟧ · n - ⟦w⟧ · F̃† + ⟦wᵀ F(y)⟧ · n) / (⟦w⟧ · ⟦z⟧)`. -/
noncomputable def faceCorrBeta : ℝ :=
  (-(∑ r : Fin d, (pressTotalEnergyFlux mix yPlus r - pressTotalEnergyFlux mix yMinus r) * n r) -
      (wPlus - wMinus) ⬝ᵥ baseNumFlux + ∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r -
        wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r) /
    faceCorrDenom wPlus wMinus zPlus zMinus
theorem faceCorrBeta_def : faceCorrBeta mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n =
    (-(∑ r : Fin d, (pressTotalEnergyFlux mix yPlus r - pressTotalEnergyFlux mix yMinus r) * n r) -
        (wPlus - wMinus) ⬝ᵥ baseNumFlux + ∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r -
          wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r) /
      faceCorrDenom wPlus wMinus zPlus zMinus := by rfl
@[simp, grind =] theorem faceCorrBeta_apply :
    faceCorrBeta mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n =
      (-(∑ r : Fin d, (pressTotalEnergyFlux mix yPlus r - pressTotalEnergyFlux mix yMinus r) *
          n r) - (wPlus - wMinus) ⬝ᵥ baseNumFlux + ∑ r : Fin d,
          (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r -
            wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r) /
        faceCorrDenom wPlus wMinus zPlus zMinus := by rfl

/-- Face-corrected numerical flux `F† = F̃† + β (z⁺ - z⁻)`. -/
noncomputable def faceCorrectedNumFlux (a : Fin (d + 1 + ns)) : ℝ :=
  baseNumFlux a +
    faceCorrBeta mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n * (zPlus a - zMinus a)
theorem faceCorrectedNumFlux_def :
    faceCorrectedNumFlux mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n =
      fun a ↦ baseNumFlux a + faceCorrBeta mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n
        * (zPlus a - zMinus a) := by rfl
@[simp, grind =] theorem faceCorrectedNumFlux_apply (a : Fin (d + 1 + ns)) :
    faceCorrectedNumFlux mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n a =
      baseNumFlux a + faceCorrBeta mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n *
        (zPlus a - zMinus a) := by rfl
end

section
variable (zFn : (Fin (d + 1 + ns) → ℝ) → Fin (d + 1 + ns) → ℝ) (waveSpeed : ℝ)
  (yPlus yMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d))
/-- Face-corrected Lax--Friedrichs numerical flux evaluated from `y⁺`, `y⁻`, `zFn`, `λ`, `n`. -/
noncomputable def faceCorrectedLaxFriedrichsFlux (a : Fin (d + 1 + ns)) : ℝ :=
  faceCorrectedNumFlux mix (laxFriedrichsFlux (pressConvectiveFlux mix) waveSpeed yPlus yMinus n)
    yPlus yMinus (totalEnergyW mix yPlus) (totalEnergyW mix yMinus) (zFn yPlus) (zFn yMinus) n a
theorem faceCorrectedLaxFriedrichsFlux_def :
    faceCorrectedLaxFriedrichsFlux mix zFn waveSpeed yPlus yMinus n =
      faceCorrectedNumFlux mix
        (laxFriedrichsFlux (pressConvectiveFlux mix) waveSpeed yPlus yMinus n) yPlus yMinus
        (totalEnergyW mix yPlus) (totalEnergyW mix yMinus) (zFn yPlus) (zFn yMinus) n := by rfl
@[simp, grind =] theorem faceCorrectedLaxFriedrichsFlux_apply (a : Fin (d + 1 + ns)) :
    faceCorrectedLaxFriedrichsFlux mix zFn waveSpeed yPlus yMinus n a =
      faceCorrectedNumFlux mix
        (laxFriedrichsFlux (pressConvectiveFlux mix) waveSpeed yPlus yMinus n) yPlus yMinus
        (totalEnergyW mix yPlus) (totalEnergyW mix yMinus) (zFn yPlus) (zFn yMinus) n a := by rfl
end

/-- Symmetry of `faceCorrBeta` under swapping interior/exterior states and negating the normal. -/
theorem faceCorrBeta_symm {baseNumFlux baseNumFluxRev : Fin (d + 1 + ns) → ℝ}
    (hbase : baseNumFluxRev = -baseNumFlux)
    (yPlus yMinus wPlus wMinus zPlus zMinus : Fin (d + 1 + ns) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    faceCorrBeta mix baseNumFluxRev yMinus yPlus wMinus wPlus zMinus zPlus (-n) =
      faceCorrBeta mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n := by
  simp only [faceCorrBeta_apply, faceCorrDenom_apply, hbase, PiLp.neg_apply]
  congr 1
  · congr 1
    · congr 1
      · exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)
      · simp only [dotProduct, Pi.sub_apply, Pi.neg_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [dotProduct, Pi.sub_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conservativity (skew-symmetry) of `faceCorrectedNumFlux` when the base flux is conservative. -/
theorem faceCorrectedNumFlux_conservative {baseNumFlux baseNumFluxRev : Fin (d + 1 + ns) → ℝ}
    (hbase : baseNumFluxRev = -baseNumFlux)
    (yPlus yMinus wPlus wMinus zPlus zMinus : Fin (d + 1 + ns) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    faceCorrectedNumFlux mix baseNumFluxRev yMinus yPlus wMinus wPlus zMinus zPlus (-n) =
      -faceCorrectedNumFlux mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n := by
  ext a; rw [faceCorrectedNumFlux_apply, Pi.neg_apply, faceCorrectedNumFlux_apply,
    faceCorrBeta_symm mix hbase, hbase, Pi.neg_apply]; ring

/-- Consistency of `faceCorrectedNumFlux` when interior and exterior states agree. -/
theorem faceCorrectedNumFlux_consistent {baseNumFlux : Fin (d + 1 + ns) → ℝ}
    (y w z : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d))
    (hcons : ∀ a, baseNumFlux a = ∑ r : Fin d, n r * pressConvectiveFlux mix y r a)
    (a : Fin (d + 1 + ns)) :
    faceCorrectedNumFlux mix baseNumFlux y y w w z z n a =
      ∑ r : Fin d, n r * pressConvectiveFlux mix y r a := by
  simp only [faceCorrectedNumFlux_apply, sub_self, mul_zero, add_zero, hcons a]

/-- Face-flux compatibility condition: whenever `faceCorrDenom w⁺ w⁻ z⁺ z⁻ ≠ 0`,
`w⁺ · (F† - F(y⁺)·n) - w⁻ · (F† - F(y⁻)·n) = -⟦F_{ρ e_t}(y)⟧ · n`. -/
theorem faceCorrectedNumFlux_compatibility
    (baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus : Fin (d + 1 + ns) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (hdenom : faceCorrDenom wPlus wMinus zPlus zMinus ≠ 0) :
    let F := faceCorrectedNumFlux mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n
    wPlus ⬝ᵥ (F - ∑ r : Fin d, n r • pressConvectiveFlux mix yPlus r) -
        wMinus ⬝ᵥ (F - ∑ r : Fin d, n r • pressConvectiveFlux mix yMinus r) =
      -(∑ r : Fin d, (pressTotalEnergyFlux mix yPlus r -
          pressTotalEnergyFlux mix yMinus r) * n r) := by
  extract_lets F
  let β := faceCorrBeta mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n
  have hF : wPlus ⬝ᵥ F - wMinus ⬝ᵥ F =
      (wPlus - wMinus) ⬝ᵥ baseNumFlux + β * faceCorrDenom wPlus wMinus zPlus zMinus := by
    simp only [F, dotProduct, faceCorrectedNumFlux_apply, faceCorrDenom_apply, Pi.sub_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : (∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r) * n r) -
      (∑ r : Fin d, (wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r) =
      ∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r -
          wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hβ := div_mul_cancel₀ (-(∑ r : Fin d, (pressTotalEnergyFlux mix yPlus r -
    pressTotalEnergyFlux mix yMinus r) * n r) - (wPlus - wMinus) ⬝ᵥ baseNumFlux +
    ∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r -
      wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r) hdenom
  rw [← faceCorrBeta_apply] at hβ
  rw [dotProduct_sub, dotProduct_sub, dotProduct_sum_smul, dotProduct_sum_smul]; linarith

/-- When interior and exterior states agree, face-flux compatibility holds unconditionally. -/
theorem faceCorrectedNumFlux_compatibility_of_eq (baseNumFlux y w z : Fin (d + 1 + ns) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    let F := faceCorrectedNumFlux mix baseNumFlux y y w w z z n
    w ⬝ᵥ (F - ∑ r : Fin d, n r • pressConvectiveFlux mix y r) -
        w ⬝ᵥ (F - ∑ r : Fin d, n r • pressConvectiveFlux mix y r) =
      -(∑ r : Fin d, (pressTotalEnergyFlux mix y r - pressTotalEnergyFlux mix y r) * n r) := by
  simp

section
variable (numFlux yPlus yMinus wPlus wMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d))
/-- Modified numerical total-energy flux `{{F_{ρ e_t}(y)}}·n - {{wᵀ F(y)}}·n + {{w}}·F†`. -/
noncomputable def modifiedTotalEnergyNumFlux : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin d,
      (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r -
    (1 / 2 : ℝ) * ∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r +
        wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r +
    ((1 / 2 : ℝ) • (wPlus + wMinus)) ⬝ᵥ numFlux
theorem modifiedTotalEnergyNumFlux_def :
    modifiedTotalEnergyNumFlux mix numFlux yPlus yMinus wPlus wMinus n =
      (1 / 2 : ℝ) * ∑ r : Fin d,
          (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r -
        (1 / 2 : ℝ) * ∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r +
            wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r +
        ((1 / 2 : ℝ) • (wPlus + wMinus)) ⬝ᵥ numFlux := by rfl
@[simp, grind =] theorem modifiedTotalEnergyNumFlux_apply :
    modifiedTotalEnergyNumFlux mix numFlux yPlus yMinus wPlus wMinus n =
      (1 / 2 : ℝ) * ∑ r : Fin d,
          (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r -
        (1 / 2 : ℝ) * ∑ r : Fin d, (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r +
            wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) * n r +
        ((1 / 2 : ℝ) • (wPlus + wMinus)) ⬝ᵥ numFlux := by rfl
end

/-- Conservativity of `modifiedTotalEnergyNumFlux` when `numFlux` is conservative. -/
theorem modifiedTotalEnergyNumFlux_conservative {numFlux numFluxRev : Fin (d + 1 + ns) → ℝ}
    (hcons : numFluxRev = -numFlux) (yPlus yMinus wPlus wMinus : Fin (d + 1 + ns) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    modifiedTotalEnergyNumFlux mix numFluxRev yMinus yPlus wMinus wPlus (-n) =
      -modifiedTotalEnergyNumFlux mix numFlux yPlus yMinus wPlus wMinus n := by
  simp only [modifiedTotalEnergyNumFlux_apply, hcons, PiLp.neg_apply]
  rw [show (∑ r, (pressTotalEnergyFlux mix yMinus r + pressTotalEnergyFlux mix yPlus r) * -n r) =
      -∑ r, (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ r, (wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r +
      wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r) * -n r) = -∑ r,
      (wPlus ⬝ᵥ pressConvectiveFlux mix yPlus r + wMinus ⬝ᵥ pressConvectiveFlux mix yMinus r) *
        n r by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ((1 / 2 : ℝ) • (wMinus + wPlus)) ⬝ᵥ (-numFlux) =
      -(((1 / 2 : ℝ) • (wPlus + wMinus)) ⬝ᵥ numFlux) by
      simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Consistency of `modifiedTotalEnergyNumFlux` when interior and exterior states agree. -/
theorem modifiedTotalEnergyNumFlux_consistent {numFlux : Fin (d + 1 + ns) → ℝ}
    (y w : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d))
    (hcons : ∀ a, numFlux a = ∑ r : Fin d, n r * pressConvectiveFlux mix y r a) :
    modifiedTotalEnergyNumFlux mix numFlux y y w w n =
      ∑ r : Fin d, pressTotalEnergyFlux mix y r * n r := by
  simp only [modifiedTotalEnergyNumFlux_apply]
  rw [show (1 / 2 : ℝ) * ∑ r, (pressTotalEnergyFlux mix y r + pressTotalEnergyFlux mix y r) * n r =
      ∑ r, pressTotalEnergyFlux mix y r * n r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (1 / 2 : ℝ) * ∑ r, (w ⬝ᵥ pressConvectiveFlux mix y r + w ⬝ᵥ pressConvectiveFlux mix y r)
      * n r = ∑ r, (w ⬝ᵥ pressConvectiveFlux mix y r) * n r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ((1 / 2 : ℝ) • (w + w)) ⬝ᵥ numFlux = ∑ r, (w ⬝ᵥ pressConvectiveFlux mix y r) * n r by
      simp only [dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hcons]
      simp_rw [show ∀ a, (1 / 2 : ℝ) * (w a + w a) * ∑ r, n r * pressConvectiveFlux mix y r a =
        ∑ r, w a * pressConvectiveFlux mix y r a * n r from fun _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]]; ring

/-- Inter-element total-energy conservation across a shared face with opposite normals. -/
theorem modifiedTotalEnergyNumFlux_interElement_conservation
    {baseNumFlux baseNumFluxRev : Fin (d + 1 + ns) → ℝ} (hbase : baseNumFluxRev = -baseNumFlux)
    (yPlus yMinus wPlus wMinus zPlus zMinus : Fin (d + 1 + ns) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    let F₁ := faceCorrectedNumFlux mix baseNumFlux yPlus yMinus wPlus wMinus zPlus zMinus n
    let F₂ := faceCorrectedNumFlux mix baseNumFluxRev yMinus yPlus wMinus wPlus zMinus zPlus (-n)
    modifiedTotalEnergyNumFlux mix F₁ yPlus yMinus wPlus wMinus n +
      modifiedTotalEnergyNumFlux mix F₂ yMinus yPlus wMinus wPlus (-n) = 0 := by
  dsimp only
  rw [modifiedTotalEnergyNumFlux_conservative mix
    (faceCorrectedNumFlux_conservative mix hbase yPlus yMinus wPlus wMinus zPlus zMinus n),
    add_neg_cancel]

end
end FaceBasedCorrection

/-! ### Elementwise non-uniform regime -/

section NonuniformRegime
variable {d nf nb nq ns : ℕ} (elem : PolyhedralDGElement d nf nb nq)
  (mix : ThermallyPerfectMixture ns) (hvalid : mix.IsValid) (hnb : nb ≠ 0)
  (P₀ : ℝ) (v₀ : Fin d → ℝ) (cSq : EuclideanSpace ℝ (Fin d) → ℝ)
  (cSqAvg waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
  (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  {yHat : ℝ → Fin nb → Fin (d + 1 + ns) → ℝ} {dyHat : Fin nb → Fin (d + 1 + ns) → ℝ}
  {t energySurf : ℝ}
  (hyHat : ∀ j a, HasDerivAt (fun s ↦ yHat s j a) (dyHat j a) t)
  (hphys_q : ∀ q, IsPhysicalPressState mix (elem.evalField (yHat t) (elem.quadPts q)))
  (hP_cl : ∀ x ∈ closure elem.cell, elem.evalField (yHat t) x thermoIdx = P₀)
  (hρ_cl : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (elem.evalField (yHat t) x))
  (hv_cl : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField (yHat t) x) = v₀)
  (hw_cont : ∀ f, ContinuousOn (waveSpeed f) (elem.facet f))
  (hyP_cont : ∀ f, ContinuousOn (yPlus f) (elem.facet f))
  (hyM_cont : ∀ f, ContinuousOn (yMinus f) (elem.facet f))
  (hPP : ∀ f, ∀ x ∈ elem.facet f, yPlus f x thermoIdx = P₀)
  (hρP : ∀ f, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
  (hvP : ∀ f, ∀ x ∈ elem.facet f, velocityOfState mix (yPlus f x) = v₀)
  (hPM : ∀ f, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀)
  (hρM : ∀ f, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
  (hvM : ∀ f, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀)
include hvalid hnb P₀ v₀ hyHat hphys_q hP_cl hρ_cl hv_cl hw_cont hyP_cont hyM_cont
  hPP hρP hvP hPM hρM hvM

private lemma elemCorrected_PEP_VEP_conservation {zHat : Fin nb → Fin (d + 1 + ns) → ℝ}
    (hz_P : ∀ k, zHat k thermoIdx = P₀)
    (hz_mom : ∀ k j, zHat k (momIdx j) = v₀ j * ∑ i, mix.molarMass i * zHat k (specIdx i))
    (hdenom : modCorrDenom (projectedTotalEnergyW elem mix (yHat t)) zHat ≠ 0)
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k + elemCorrectedResidual elem mix
      cSq cSqAvg waveSpeed (yHat t) zHat yPlus yMinus energySurf k a = 0) :
    (∀ i, dyHat i thermoIdx = 0) ∧ (∀ x, elem.evalField dyHat x thermoIdx = 0) ∧
    (∀ x ∈ elem.cell, ∀ j,
      consDGTimeDerivVel mix (elem.evalField (yHat t) x) (elem.evalField dyHat x) j = 0) ∧
    HasDerivAt (fun s ↦ ∑ q, elem.quadWeights q *
      totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q))) (-energySurf) t := by
  let numFlux := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
    (yPlus f x) (yMinus f x) (elem.normals f)
  let Rtilde := pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg
    (elem.evalField (yHat t)) yPlus yMinus
  let wHat := projectedTotalEnergyW elem mix (yHat t)
  let r := modCorrTerm (modCorrAlpha energySurf wHat zHat Rtilde) zHat
  have hdy := eq_pressDGTimeDerivHatOfResidual_of_semidisc elem hsemidisc
  have hR_P : ∀ j, elemCorrectedResidual elem mix cSq cSqAvg waveSpeed (yHat t) zHat yPlus yMinus
      energySurf j thermoIdx = 0 := fun j ↦ by
    have hRt := pressDGUncorrectedResidual_thermoIdx_eq_zero_of_const_press_vel elem mix P₀ v₀
      cSq cSqAvg (waveSpeed := waveSpeed) (fun x _ ↦ elem.differentiableAt_evalField (yHat t) x)
      (fun x hx ↦ hP_cl x (subset_closure hx)) (fun x hx ↦ (hρ_cl x (subset_closure hx)).ne')
      (fun x hx ↦ hv_cl x (subset_closure hx)) hPP hρP hvP hPM hρM hvM j
    rw [elemCorrectedResidual_apply, pressDGCorrectedResidual_apply, hRt, zero_add,
      modCorrTerm_apply, coeffFluct_comp_eq_zero_of_const hnb zHat thermoIdx P₀ hz_P j, mul_zero]
  have hpep_hat : ∀ i, dyHat i thermoIdx = 0 := fun i ↦ by
    rw [hdy i thermoIdx]; exact pressDGTimeDerivHatOfResidual_eq_zero_of_residual_zero elem hR_P i
  have hr_mom : ∀ k j, r k (momIdx j) = v₀ j * ∑ i, mix.molarMass i * r k (specIdx i) :=
    fun k j ↦ by
      rw [show r k (momIdx j) = modCorrAlpha energySurf wHat zHat Rtilde *
        coeffFluct zHat k (momIdx j) from rfl, coeffFluct_mom_eq_vel_mul_specSum mix v₀ hz_mom k j]
      simp only [r, modCorrTerm_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvep_u := pressDGUncorrected_laxFriedrichs_preserves_velocityEquilibrium elem mix P₀ v₀
    cSq cSqAvg (continuous_evalField elem (yHat t)).continuousOn hP_cl hρ_cl hv_cl
    hw_cont hyP_cont hyM_cont hPP hρP hvP hPM hρM hvM
  refine ⟨hpep_hat, fun x ↦ by simp [PolyhedralDGElement.evalField_apply, hpep_hat],
    fun x hx j ↦ ?_, quadTotalEnergy_conservation_of_residual_constraint elem mix hvalid hyHat
      hphys_q hsemidisc (by rw [elemCorrectedResidual_def]
                            exact modCorr_residual_constraint energySurf wHat zHat Rtilde hdenom)⟩
  have heval : elem.evalField dyHat x = pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg
      (elem.evalField (yHat t)) yPlus yMinus x + pressDGTimeDerivAtOfResidual elem r x := by
    ext a
    simp only [PolyhedralDGElement.evalField_apply, Pi.add_apply,
      pressDGUncorrectedTimeDerivAt_apply, pressDGTimeDerivAtOfResidual_apply, hdy,
      elemCorrectedResidual_def, pressDGTimeDerivHatOfResidual_corrected, mul_add,
      Finset.sum_add_distrib, pressDGUncorrectedTimeDerivHat_def]; rfl
  rw [heval, consDGTimeDerivVel_add, hvep_u x hx j, zero_add]
  exact pressDGTimeDerivAtOfResidual_vel_zero_of_mom_eq_vel_mul_specSum elem mix v₀ hr_mom
    (hv_cl x (subset_closure hx)) x j

/-- In the elementwise non-uniform regime at constant pressure `P₀` and velocity `v₀`, the
pressure-based DG semi-discretization with Lax--Friedrichs flux and the modified elementwise
correction preserves PEP, VEP, and semi-discrete local total-energy conservation. -/
theorem thm6_modifiedCorrection_nonuniform
    (hPq : ∀ q, elem.evalField (yHat t) (elem.quadPts q) thermoIdx = P₀)
    (hvq : ∀ q, velocityOfState mix (elem.evalField (yHat t) (elem.quadPts q)) = v₀)
    (hdenom : modCorrDenom (projectedTotalEnergyW elem mix (yHat t))
        (projectedModifiedCorrZ elem mix (yHat t)) ≠ 0)
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k + elemCorrectedResidual elem mix
      cSq cSqAvg waveSpeed (yHat t) (projectedModifiedCorrZ elem mix (yHat t)) yPlus yMinus
      energySurf k a = 0) :
    (∀ i : Fin nb, dyHat i thermoIdx = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField dyHat x thermoIdx = 0) ∧
    (∀ x ∈ elem.cell, ∀ j : Fin d,
      consDGTimeDerivVel mix (elem.evalField (yHat t) x) (elem.evalField dyHat x) j = 0) ∧
    HasDerivAt (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
      totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q))) (-energySurf) t :=
  elemCorrected_PEP_VEP_conservation elem mix hvalid hnb P₀ v₀ cSq cSqAvg waveSpeed yPlus yMinus
    hyHat hphys_q hP_cl hρ_cl hv_cl hw_cont hyP_cont hyM_cont hPP hρP hvP hPM hρM hvM
    (projectedModifiedCorrZ_thermoIdx_of_const_press elem mix P₀ (yHat t) hPq)
    (fun k j ↦ by
      simpa only [projectedModifiedCorrZ_specIdx elem mix (yHat t)] using
        projectedModifiedCorrZ_momIdx_of_const_vel elem mix v₀ (yHat t) hvq k j)
    hdenom hsemidisc

/-- Zeroing inactive species in the modified elementwise correction simultaneously preserves zero
concentration `C_l = 0` for inactive species, PEP, VEP, and local total-energy conservation. -/
theorem zeroSpeciesMask_preserves_PEP_VEP_conservation_and_zeroSpecies (active : Fin ns → Bool)
    (hPq : ∀ q, elem.evalField (yHat t) (elem.quadPts q) thermoIdx = P₀)
    (hvq : ∀ q, velocityOfState mix (elem.evalField (yHat t) (elem.quadPts q)) = v₀)
    (hzero_cell : ∀ l, active l = false →
      ∀ x ∈ elem.cell, elem.evalField (yHat t) x (specIdx l) = 0)
    (hzero_fac : ∀ l, active l = false → ∀ f, ∀ x ∈ elem.facet f,
      yPlus f x (specIdx l) = 0 ∧ yMinus f x (specIdx l) = 0)
    (hdenom_mask : (∑ k, ∑ i, if active i then
        (coeffFluct (projectedTotalEnergyW elem mix (yHat t)) k (specIdx i)) ^ 2 else 0) ≠ 0)
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k + elemCorrectedResidual elem mix
      cSq cSqAvg waveSpeed (yHat t) (projectedModifiedCorrZMask elem mix active (yHat t)) yPlus
      yMinus energySurf k a = 0) :
    (∀ l : Fin ns, active l = false →
      (∀ k : Fin nb, dyHat k (specIdx l) = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField dyHat x (specIdx l) = 0)) ∧
    (∀ i : Fin nb, dyHat i thermoIdx = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField dyHat x thermoIdx = 0) ∧
    (∀ x ∈ elem.cell, ∀ j : Fin d,
      consDGTimeDerivVel mix (elem.evalField (yHat t) x) (elem.evalField dyHat x) j = 0) ∧
    HasDerivAt (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
      totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q))) (-energySurf) t := by
  let zHat := projectedModifiedCorrZMask elem mix active (yHat t)
  have hcore := elemCorrected_PEP_VEP_conservation elem mix hvalid hnb P₀ v₀ cSq cSqAvg waveSpeed
    yPlus yMinus hyHat hphys_q hP_cl hρ_cl hv_cl hw_cont hyP_cont hyM_cont hPP hρP hvP hPM hρM hvM
    (projectedModifiedCorrZMask_thermoIdx elem mix active (yHat t) P₀ hPq)
    (projectedModifiedCorrZMask_momIdx elem mix active (yHat t) v₀ hvq) (by
      rw [modCorrDenom_mask_eq_sum_active_specFluct_sq elem mix active (yHat t) hnb P₀ v₀ hPq hvq]
      exact hdenom_mask) hsemidisc
  have hdy := eq_pressDGTimeDerivHatOfResidual_of_semidisc elem hsemidisc
  refine ⟨fun l hl ↦ ?_, hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩
  have hR_l : ∀ k, elemCorrectedResidual elem mix cSq cSqAvg waveSpeed (yHat t) zHat yPlus yMinus
      energySurf k (specIdx l) = 0 := fun k ↦ by
    rw [elemCorrectedResidual_apply, pressDGCorrectedResidual_apply,
      pressDGUncorrectedResidual_specIdx_eq_zero_of_zero elem mix _ cSq cSqAvg _ yPlus yMinus l
        (hzero_cell l hl) (fun f x hx ↦ by
          have ⟨hp0, hm0⟩ := hzero_fac l hl f x hx
          simp [laxFriedrichsFlux_apply, pressConvectiveFlux_specIdx, hp0, hm0]) k,
      zero_add, modCorrTerm_apply, coeffFluct_comp_eq_zero_of_const hnb zHat (specIdx l) 0
        (projectedModifiedCorrZMask_inactive elem mix active (yHat t) hl) k, mul_zero]
  have hhat : ∀ k, dyHat k (specIdx l) = 0 := fun k ↦ by
    rw [hdy k (specIdx l)]; exact pressDGTimeDerivHatOfResidual_eq_zero_of_residual_zero elem hR_l k
  exact ⟨hhat, fun x ↦ by simp [PolyhedralDGElement.evalField_apply, hhat]⟩

end NonuniformRegime

/-! ### Elementwise-constant regime with face-based correction -/

section UniformRegime
variable {d nf nb nq ns : ℕ} (elem : PolyhedralDGElement d nf nb nq)
  (mix : ThermallyPerfectMixture ns) (hvalid : mix.IsValid) (P₀ : ℝ) (v₀ : Fin d → ℝ)
  (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
  (y₀ : Fin (d + 1 + ns) → ℝ)
  (yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  {yHat : ℝ → Fin nb → Fin (d + 1 + ns) → ℝ} {dyHat : Fin nb → Fin (d + 1 + ns) → ℝ} {t : ℝ}
  (hyHat : ∀ j a, HasDerivAt (fun s ↦ yHat s j a) (dyHat j a) t)
  (hyConst : ∀ k, yHat t k = y₀) (hphys₀ : IsPhysicalPressState mix y₀)
  (hP₀ : y₀ thermoIdx = P₀) (hv₀ : velocityOfState mix y₀ = v₀)
  (hPM : ∀ f, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀)
  (hρM : ∀ f, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
  (hvM : ∀ f, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀)
include hvalid P₀ v₀ hyHat hyConst hphys₀ hP₀ hv₀ hPM hρM hvM

private lemma faceCorrected_uniform_PEP_VEP_conservation
    (zFn : (Fin (d + 1 + ns) → ℝ) → Fin (d + 1 + ns) → ℝ)
    (hz_P : ∀ y, zFn y thermoIdx = y thermoIdx)
    (hz_mom : ∀ y j,
      zFn y (momIdx j) = velocityOfState mix y j * ∑ s, mix.molarMass s * zFn y (specIdx s))
    (hcompat_or : ∀ f, ∀ x ∈ elem.facet f,
      faceCorrDenom (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x))
        (zFn y₀) (zFn (yMinus f x)) ≠ 0 ∨ yMinus f x = y₀)
    (hF_cont : ∀ f a, ContinuousOn (fun x ↦ faceCorrectedLaxFriedrichsFlux mix zFn
      (waveSpeed f x) y₀ (yMinus f x) (elem.normals f) a) (elem.facet f))
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k +
      pressDGUncorrectedResidual elem mix (fun f x ↦ faceCorrectedLaxFriedrichsFlux mix zFn
        (waveSpeed f x) y₀ (yMinus f x) (elem.normals f)) cSq cSqAvg
        (elem.evalField (yHat t)) (fun _ _ ↦ y₀) yMinus k a = 0) :
    let Fdag := fun f x ↦ faceCorrectedLaxFriedrichsFlux mix zFn (waveSpeed f x)
      y₀ (yMinus f x) (elem.normals f)
    (∀ i, dyHat i thermoIdx = 0) ∧ (∀ x, elem.evalField dyHat x thermoIdx = 0) ∧
    (∀ x ∈ elem.cell, ∀ j, consDGTimeDerivVel mix y₀ (elem.evalField dyHat x) j = 0) ∧
    HasDerivAt (fun s ↦ ∑ q, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
      (-(∑ f, elem.facetIntegral f fun x ↦
        modifiedTotalEnergyNumFlux mix (Fdag f x) y₀ (yMinus f x)
          (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x)) (elem.normals f))) t := by
  extract_lets Fdag
  let baseFlux := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
    y₀ (yMinus f x) (elem.normals f)
  let Rtilde := pressDGUncorrectedResidual elem mix Fdag cSq cSqAvg
    (elem.evalField (yHat t)) (fun _ _ ↦ y₀) yMinus
  have heval_c : ∀ x, elem.evalField (yHat t) x = y₀ := fun x ↦ by
    rw [show yHat t = fun _ ↦ y₀ from funext hyConst, elem.evalField_const]
  have hρ₀ : 0 < densityOfState mix y₀ := ((isPhysicalPressState_iff mix _).mp hphys₀).1
  have hdy := eq_pressDGTimeDerivHatOfResidual_of_semidisc elem hsemidisc
  have hR_P : ∀ i, Rtilde i thermoIdx = 0 := fun i ↦ by
    have hsurf : consDGSurfaceTerm elem Fdag i thermoIdx =
        consDGSurfaceTerm elem baseFlux i thermoIdx := by
      simp only [consDGSurfaceTerm_apply]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp_rw [PolyhedralDGElement.facetIntegral_def]
      exact setIntegral_congr_fun (elem.measurableSet_facet f) fun x hx ↦ by
        simp [Fdag, baseFlux, faceCorrectedLaxFriedrichsFlux_apply, faceCorrectedNumFlux_apply,
          hz_P, hP₀, hPM f x hx]
    rw [show Rtilde i thermoIdx = pressDGUncorrectedResidual elem mix baseFlux cSq cSqAvg
        (elem.evalField (yHat t)) (fun _ _ ↦ y₀) yMinus i thermoIdx by
      simp only [Rtilde, pressDGUncorrectedResidual_apply, hsurf]]
    exact pressDGUncorrectedResidual_thermoIdx_eq_zero_of_const_press_vel elem mix P₀ v₀ cSq cSqAvg
      (fun x _ ↦ elem.differentiableAt_evalField (yHat t) x) (fun x _ ↦ by rw [heval_c x, hP₀])
      (fun x _ ↦ by rw [heval_c x]; exact hρ₀.ne') (fun x _ ↦ by rw [heval_c x, hv₀])
      (fun _ _ _ ↦ hP₀) (fun _ _ _ ↦ hρ₀) (fun _ _ _ ↦ hv₀) hPM hρM hvM i
  have hpep_hat : ∀ i, dyHat i thermoIdx = 0 := fun i ↦ by
    rw [hdy i thermoIdx]; exact pressDGTimeDerivHatOfResidual_eq_zero_of_residual_zero elem hR_P i
  have hvep : ∀ x ∈ elem.cell, ∀ j, consDGTimeDerivVel mix y₀ (elem.evalField dyHat x) j = 0 := by
    have hiff := (pressDGUncorrected_preserves_velocityEquilibrium_iff elem mix P₀ v₀ cSq cSqAvg
      (fun _ _ ↦ y₀) yMinus (continuous_evalField elem (yHat t)).continuousOn
      (fun x _ ↦ by rw [heval_c x, hP₀]) (fun x _ ↦ by rw [heval_c x]; exact hρ₀)
      (fun x _ ↦ by rw [heval_c x, hv₀]) hF_cont).mpr fun i j ↦ ?_
    · intro x hx j; have h1 := hiff x hx j; rw [heval_c x] at h1
      rwa [show elem.evalField dyHat x = pressDGUncorrectedTimeDerivAt elem mix Fdag cSq cSqAvg
          (elem.evalField (yHat t)) (fun _ _ ↦ y₀) yMinus x by
        ext a; simp only [PolyhedralDGElement.evalField_apply, pressDGUncorrectedTimeDerivAt_apply,
          pressDGUncorrectedTimeDerivHat_def, hdy]; rfl]
    · have hbc : Continuous (elem.basis i) := (elem.contDiffBasis i).continuous
      have hzero := sum_facetIntegral_eq_zero_of_sub_add_sub elem
        (a := fun f x ↦ P₀ * (elem.normals f j * elem.basis i x))
        (b := fun f x ↦ elem.basis i x * Fdag f x (momIdx j))
        (c := fun f x ↦ v₀ j * (elem.basis i x *
          ∑ s : Fin ns, mix.molarMass s * Fdag f x (specIdx s))) (e := fun _ _ ↦ 0)
        (fun _ ↦ continuousOn_const.mul (continuousOn_const.mul hbc.continuousOn))
        (fun f ↦ hbc.continuousOn.mul (hF_cont f (momIdx j)))
        (fun f ↦ continuousOn_const.mul (hbc.continuousOn.mul
          (continuousOn_finsetSum Finset.univ fun s _ ↦
            continuousOn_const.mul (hF_cont f (specIdx s)))))
        (fun _ ↦ continuousOn_const) fun f x hx ↦ by
          have hpt := laxFriedrichsFlux_velocityEquilibrium_pointwise mix P₀ v₀
            (waveSpeed f x) hρ₀.ne' hv₀ (hρM f x hx).ne' (hvM f x hx) (elem.normals f) j
          have hcancel : Fdag f x (momIdx j) - v₀ j * ∑ s, mix.molarMass s * Fdag f x (specIdx s) =
              baseFlux f x (momIdx j) - v₀ j * ∑ s, mix.molarMass s * baseFlux f x (specIdx s) := by
            simp only [Fdag, baseFlux, faceCorrectedLaxFriedrichsFlux_apply,
              faceCorrectedNumFlux_apply, hz_mom, congrFun hv₀ j, congrFun (hvM f x hx) j,
              mul_add, Finset.sum_add_distrib]
            set β := faceCorrBeta mix (laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
              y₀ (yMinus f x) (elem.normals f)) y₀ (yMinus f x) (totalEnergyW mix y₀)
              (totalEnergyW mix (yMinus f x)) (zFn y₀) (zFn (yMinus f x)) (elem.normals f)
            rw [show (∑ s, mix.molarMass s * (β * (zFn y₀ (specIdx s) - zFn (yMinus f x)
                (specIdx s)))) = β * ((∑ s, mix.molarMass s * zFn y₀ (specIdx s)) -
                ∑ s, mix.molarMass s * zFn (yMinus f x) (specIdx s)) by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
          dsimp only at hpt
          rw [← laxFriedrichsFlux_press_momIdx_eq_cons mix P₀ (waveSpeed f x) hP₀
            (hPM f x hx) (elem.normals f) j] at hpt
          simp_rw [← laxFriedrichsFlux_press_specIdx_eq_cons mix P₀ (waveSpeed f x) y₀
            (yMinus f x) (elem.normals f)] at hpt
          linear_combination elem.basis i x * (hpt - hcancel)
      rw [show P₀ * (∑ f, elem.normals f j * elem.facetIntegral f (elem.basis i)) =
          ∑ f, elem.facetIntegral f fun x ↦ P₀ * (elem.normals f j * elem.basis i x) by
        rw [Finset.mul_sum]; simp_rw [PolyhedralDGElement.facetIntegral_def, ← integral_const_mul],
        mul_sum_facetIntegral]
      simpa only [PolyhedralDGElement.facetIntegral_def, integral_zero, Finset.sum_const_zero,
        sub_zero] using hzero
  have hcons_eq : ∑ k, projectedTotalEnergyW elem mix (yHat t) k ⬝ᵥ Rtilde k =
      ∑ f, elem.facetIntegral f fun x ↦ modifiedTotalEnergyNumFlux mix (Fdag f x) y₀ (yMinus f x)
        (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x)) (elem.normals f) := by
    have hw_c : ∀ k, projectedTotalEnergyW elem mix (yHat t) k = totalEnergyW mix y₀ := fun k ↦ by
      ext a; simp only [projectedTotalEnergyW_apply, heval_c, PolyhedralDGElement.l2Proj_const]
    have hncJ : ∀ k a, pressDGNonconsJumpTerm elem mix cSqAvg (fun _ _ ↦ y₀) yMinus k a = 0 :=
      fun k a ↦ by
        rcases eq_or_ne a thermoIdx with rfl | h
        · exact pressDGNonconsJumpTerm_eq_zero_of_const_vel elem mix v₀ cSqAvg (fun _ _ _ ↦ hρ₀.ne')
            (fun _ _ _ ↦ hv₀) (fun f x hx ↦ (hρM f x hx).ne') hvM (fun f x hx ↦ by
              rw [densityOfState_smul, densityOfState_add]; linarith [hρ₀, hρM f x hx]) k
        · rw [pressDGNonconsJumpTerm_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    have hncV : ∀ k a, pressDGNonconsVolTerm elem mix cSq (elem.evalField (yHat t)) k a = 0 :=
      fun k a ↦ by
        rcases eq_or_ne a thermoIdx with rfl | h
        · exact pressDGNonconsVolTerm_eq_zero_of_const_vel elem mix v₀ cSq
            (fun x _ ↦ elem.differentiableAt_evalField (yHat t) x)
            (fun x _ ↦ by rw [heval_c x]; exact hρ₀.ne') (fun x _ ↦ by rw [heval_c x, hv₀]) k
        · rw [pressDGNonconsVolTerm_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    simp_rw [hw_c, show ∀ k, totalEnergyW mix y₀ ⬝ᵥ Rtilde k =
        totalEnergyW mix y₀ ⬝ᵥ consDGSurfaceTerm elem Fdag k -
          totalEnergyW mix y₀ ⬝ᵥ consDGVolumeTerm elem (fun _ ↦ pressConvectiveFlux mix y₀) k from
      fun k ↦ by simp only [dotProduct, Rtilde, pressDGUncorrectedResidual_apply, hncJ, hncV,
        add_zero, heval_c, mul_sub, Finset.sum_sub_distrib], Finset.sum_sub_distrib]
    rw [show ∑ k, totalEnergyW mix y₀ ⬝ᵥ consDGVolumeTerm elem (fun _ ↦ pressConvectiveFlux mix y₀)
        k = 0 by simp only [dotProduct]; rw [Finset.sum_comm]
                 exact Finset.sum_eq_zero fun _ _ ↦ by
                   rw [← Finset.mul_sum, consDGVolumeTerm_sum_const, mul_zero],
      sub_zero, sum_w0_dot_consDGSurfaceTerm elem (totalEnergyW mix y₀) hF_cont]
    let c₀ : Fin d → ℝ := fun r ↦
      totalEnergyW mix y₀ ⬝ᵥ pressConvectiveFlux mix y₀ r - pressTotalEnergyFlux mix y₀ r
    have hpt : ∀ f, ∀ x ∈ elem.facet f, totalEnergyW mix y₀ ⬝ᵥ Fdag f x =
        modifiedTotalEnergyNumFlux mix (Fdag f x) y₀ (yMinus f x) (totalEnergyW mix y₀)
          (totalEnergyW mix (yMinus f x)) (elem.normals f) +
        ∑ r : Fin d, c₀ r * elem.normals f r := fun f x hx ↦ by
      have hcompat : totalEnergyW mix y₀ ⬝ᵥ (Fdag f x - ∑ r, elem.normals f r •
            pressConvectiveFlux mix y₀ r) - totalEnergyW mix (yMinus f x) ⬝ᵥ (Fdag f x -
            ∑ r, elem.normals f r • pressConvectiveFlux mix (yMinus f x) r) =
          -(∑ r, (pressTotalEnergyFlux mix y₀ r - pressTotalEnergyFlux mix (yMinus f x) r) *
            elem.normals f r) := by
        rcases hcompat_or f x hx with hne | heq
        · simpa only [Fdag, faceCorrectedLaxFriedrichsFlux_def] using
            faceCorrectedNumFlux_compatibility mix (baseFlux f x) y₀ (yMinus f x)
              (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x))
              (zFn y₀) (zFn (yMinus f x)) (elem.normals f) hne
        · dsimp only [Fdag]; rw [faceCorrectedLaxFriedrichsFlux_def, heq]
          exact faceCorrectedNumFlux_compatibility_of_eq mix _ y₀ (totalEnergyW mix y₀) (zFn y₀)
            (elem.normals f)
      have havg : ((1 / 2 : ℝ) • (totalEnergyW mix y₀ + totalEnergyW mix (yMinus f x))) ⬝ᵥ
          Fdag f x = (1 / 2 : ℝ) * (totalEnergyW mix y₀ ⬝ᵥ Fdag f x +
            totalEnergyW mix (yMinus f x) ⬝ᵥ Fdag f x) := by
        simp only [dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [dotProduct_sub, dotProduct_sub, dotProduct_sum_smul, dotProduct_sum_smul] at hcompat
      rw [modifiedTotalEnergyNumFlux_apply, havg]
      simp only [c₀, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hcompat ⊢
      linarith
    have hsplit_int : ∀ f, elem.facetIntegral f (fun x ↦ totalEnergyW mix y₀ ⬝ᵥ Fdag f x) =
        elem.facetIntegral f (fun x ↦ modifiedTotalEnergyNumFlux mix (Fdag f x) y₀ (yMinus f x)
          (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x)) (elem.normals f)) +
        (∑ r : Fin d, c₀ r * elem.normals f r) * elem.facetIntegral f (fun _ ↦ 1) := fun f ↦ by
      have hint_lhs : IntegrableOn (fun x ↦ totalEnergyW mix y₀ ⬝ᵥ Fdag f x) (elem.facet f)
          μHE[d - 1] := elem.integrableOn_facet_of_continuousOn f
        ((continuousOn_finsetSum Finset.univ fun a _ ↦
          (continuousOn_const (c := totalEnergyW mix y₀ a)).mul (hF_cont f a)).congr fun _ _ ↦ by
            simp only [dotProduct, Pi.mul_apply]; rfl)
      have hint_c : IntegrableOn (fun _ ↦ ∑ r : Fin d, c₀ r * elem.normals f r) (elem.facet f)
          μHE[d - 1] := elem.integrableOn_facet_of_continuousOn f continuousOn_const
      have hint_mod : IntegrableOn (fun x ↦ modifiedTotalEnergyNumFlux mix (Fdag f x) y₀
          (yMinus f x) (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x)) (elem.normals f))
          (elem.facet f) μHE[d - 1] := (hint_lhs.sub hint_c).congr_fun
        (fun x hx ↦ by simp only [Pi.sub_apply]; linarith [hpt f x hx]) (elem.measurableSet_facet f)
      rw [PolyhedralDGElement.facetIntegral_def,
        setIntegral_congr_fun (elem.measurableSet_facet f) (hpt f), integral_add hint_mod hint_c,
        PolyhedralDGElement.facetIntegral_def]
      refine congrArg (_ + ·) ?_
      rw [PolyhedralDGElement.facetIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun (elem.measurableSet_facet f) fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl fun f _ ↦ hsplit_int f, Finset.sum_add_distrib]
    rw [show ∑ f, (∑ r, c₀ r * elem.normals f r) * elem.facetIntegral f (fun _ ↦ 1) = 0 by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [show (∑ f, c₀ r * elem.normals f r * elem.facetIntegral f (fun _ ↦ 1)) =
          c₀ r * ∑ f, elem.normals f r * elem.facetIntegral f (fun _ ↦ 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        elem.elem_const_surface_normal_zero r, mul_zero], add_zero]
  exact ⟨hpep_hat, fun x ↦ by simp [PolyhedralDGElement.evalField_apply, hpep_hat], hvep,
    quadTotalEnergy_conservation_of_residual_constraint elem mix hvalid hyHat
      (fun q ↦ by rw [heval_c (elem.quadPts q)]; exact hphys₀) hsemidisc hcons_eq⟩

/-- In the elementwise-constant regime `yHat t k = y₀` at constant pressure `P₀` and velocity
`v₀`, the pressure-based DG semi-discretization using the face-corrected Lax--Friedrichs flux
preserves PEP, VEP, and semi-discrete local total-energy conservation with
`modifiedTotalEnergyNumFlux`. -/
theorem thm6_modifiedCorrection_uniform
    (hcompat_or : ∀ f, ∀ x ∈ elem.facet f,
      faceCorrDenom (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x))
        (modifiedCorrZ mix y₀) (modifiedCorrZ mix (yMinus f x)) ≠ 0 ∨ yMinus f x = y₀)
    (hF_cont : ∀ f a, ContinuousOn (fun x ↦ faceCorrectedLaxFriedrichsFlux mix (modifiedCorrZ mix)
      (waveSpeed f x) y₀ (yMinus f x) (elem.normals f) a) (elem.facet f))
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k +
      pressDGUncorrectedResidual elem mix (fun f x ↦ faceCorrectedLaxFriedrichsFlux mix
        (modifiedCorrZ mix) (waveSpeed f x) y₀ (yMinus f x) (elem.normals f)) cSq cSqAvg
        (elem.evalField (yHat t)) (fun _ _ ↦ y₀) yMinus k a = 0) :
    let Fdag := fun f x ↦ faceCorrectedLaxFriedrichsFlux mix (modifiedCorrZ mix) (waveSpeed f x)
      y₀ (yMinus f x) (elem.normals f)
    (∀ i : Fin nb, dyHat i thermoIdx = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField dyHat x thermoIdx = 0) ∧
    (∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix y₀ (elem.evalField dyHat x) j = 0) ∧
    HasDerivAt (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
      (-(∑ f : Fin nf, elem.facetIntegral f fun x ↦
        modifiedTotalEnergyNumFlux mix (Fdag f x) y₀ (yMinus f x)
          (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x)) (elem.normals f))) t :=
  faceCorrected_uniform_PEP_VEP_conservation elem mix hvalid P₀ v₀ cSq cSqAvg waveSpeed y₀ yMinus
    hyHat hyConst hphys₀ hP₀ hv₀ hPM hρM hvM (modifiedCorrZ mix) (modifiedCorrZ_thermoIdx mix)
    (fun y j ↦ by simp only [modifiedCorrZ_momIdx, modifiedCorrZ_specIdx])
    hcompat_or hF_cont hsemidisc

/-- Applying `modifiedCorrZMask` to the face-based correction in an elementwise-constant state
simultaneously preserves zero concentration `C_l = 0` for inactive species, PEP, VEP, and
semi-discrete local total-energy conservation with `modifiedTotalEnergyNumFlux`. -/
theorem zeroSpeciesMask_face_preserves_PEP_VEP_conservation_and_zeroSpecies
    (active : Fin ns → Bool)
    (hzero : ∀ l, active l = false →
      y₀ (specIdx l) = 0 ∧ ∀ f, ∀ x ∈ elem.facet f, yMinus f x (specIdx l) = 0)
    (hcompat_or : ∀ f, ∀ x ∈ elem.facet f,
      faceCorrDenom (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x))
        (modifiedCorrZMask mix active y₀) (modifiedCorrZMask mix active (yMinus f x)) ≠ 0 ∨
        yMinus f x = y₀)
    (hF_cont : ∀ f a, ContinuousOn (fun x ↦ faceCorrectedLaxFriedrichsFlux mix
      (modifiedCorrZMask mix active) (waveSpeed f x) y₀ (yMinus f x) (elem.normals f) a)
      (elem.facet f))
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k +
      pressDGUncorrectedResidual elem mix (fun f x ↦ faceCorrectedLaxFriedrichsFlux mix
        (modifiedCorrZMask mix active) (waveSpeed f x) y₀ (yMinus f x) (elem.normals f)) cSq cSqAvg
        (elem.evalField (yHat t)) (fun _ _ ↦ y₀) yMinus k a = 0) :
    let Fdag := fun f x ↦ faceCorrectedLaxFriedrichsFlux mix (modifiedCorrZMask mix active)
      (waveSpeed f x) y₀ (yMinus f x) (elem.normals f)
    (∀ l : Fin ns, active l = false →
      (∀ k : Fin nb, dyHat k (specIdx l) = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField dyHat x (specIdx l) = 0)) ∧
    (∀ i : Fin nb, dyHat i thermoIdx = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField dyHat x thermoIdx = 0) ∧
    (∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix y₀ (elem.evalField dyHat x) j = 0) ∧
    HasDerivAt (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
      (-(∑ f : Fin nf, elem.facetIntegral f fun x ↦
        modifiedTotalEnergyNumFlux mix (Fdag f x) y₀ (yMinus f x)
          (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x)) (elem.normals f))) t := by
  extract_lets Fdag
  have hcore := faceCorrected_uniform_PEP_VEP_conservation elem mix hvalid P₀ v₀ cSq cSqAvg
    waveSpeed y₀ yMinus hyHat hyConst hphys₀ hP₀ hv₀ hPM hρM hvM
    (modifiedCorrZMask mix active) (modifiedCorrZMask_thermoIdx mix active)
    (fun y j ↦ by
      rw [modifiedCorrZMask_momIdx]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by rw [modifiedCorrZMask_specIdx]; split_ifs <;> ring)
    hcompat_or hF_cont hsemidisc
  have heval_c : ∀ x, elem.evalField (yHat t) x = y₀ := fun x ↦ by
    rw [show yHat t = fun _ ↦ y₀ from funext hyConst, elem.evalField_const]
  have hdy := eq_pressDGTimeDerivHatOfResidual_of_semidisc elem hsemidisc
  refine ⟨fun l hl ↦ ?_, hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩
  have ⟨h0_in, h0_fac⟩ := hzero l hl
  have hhat : ∀ k, dyHat k (specIdx l) = 0 := fun k ↦ by
    rw [hdy k (specIdx l)]
    exact pressDGTimeDerivHatOfResidual_eq_zero_of_residual_zero elem
      (pressDGUncorrectedResidual_specIdx_eq_zero_of_zero elem mix Fdag cSq cSqAvg
        (elem.evalField (yHat t)) (fun _ _ ↦ y₀) yMinus l (fun x _ ↦ by rw [heval_c x, h0_in])
        (fun f x hx ↦ by
          simp [Fdag, faceCorrectedLaxFriedrichsFlux_apply, faceCorrectedNumFlux_apply,
            modifiedCorrZMask_specIdx, hl, laxFriedrichsFlux_apply, pressConvectiveFlux_specIdx,
            h0_in, h0_fac f x hx])) k
  exact ⟨hhat, fun x ↦ by simp [PolyhedralDGElement.evalField_apply, hhat]⟩

end UniformRegime

/-! ### Joint non-vacuity witnesses -/

section Theorem6Witnesses

private lemma gaussianWaveMixture_speciesInternalEnergy_0 (T : ℝ) :
    gaussianWaveMixture.speciesInternalEnergy 0 T = (5 / 2 : ℝ) * T := by
  simp only [ThermallyPerfectMixture.speciesInternalEnergy_apply,
    ThermallyPerfectMixture.speciesEnthalpy_apply, ThermallyPerfectMixture.speciesCp_def,
    ThermallyPerfectMixture.speciesGasConst_apply, gaussianWaveMixture_molarMass,
    gaussianWaveMixture_gasConst, gaussianWaveMixture_refTemp, gaussianWaveMixture_refEnthalpy,
    gaussianWaveMixture_cpPoly, Matrix.cons_val_zero, Polynomial.eval_C,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_add]; ring

private lemma unitIntervalP1Element_l2ProjVec_vals (f_q : Fin 2 → ℝ) :
    unitIntervalP1Element.l2ProjVec f_q 0 = 2 * f_q 0 - f_q 1 ∧
    unitIntervalP1Element.l2ProjVec f_q 1 = 2 * f_q 1 - f_q 0 := by
  constructor <;>
  · rw [PolyhedralDGElement.l2ProjVec_def, unitIntervalP1Element_massMatrix_inv]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply,
      PolyhedralDGElement.quadInterpMatrix_apply, PolyhedralDGElement.quadWeightMatrix_apply,
      unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one,
      unitIntervalP1Element_quadPts_zero, unitIntervalP1Element_quadPts_one,
      unitIntervalP1Element_quadWeights_zero, unitIntervalP1Element_quadWeights_one,
      Fin.isValue, ite_true, Fin.reduceEq, ite_false]; ring

private lemma witnessState_vel {c0 c1 : ℝ} (hsum : c0 + c1 = 3) :
    velocityOfState gaussianWaveMixture (mkState 1 2 ![3] 2 ![c0, c1]) = ![1] := by
  ext j; fin_cases j
  simp only [velocityOfState_apply, densityOfState_apply, Fin.sum_univ_two,
    gaussianWaveMixture_molarMass, mkState_momIdx, mkState_specIdx, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]; rw [hsum]; norm_num

private lemma witnessState_specW_diff :
    totalEnergyW gaussianWaveMixture (mkState 1 2 ![3] 2 ![2, 1]) (specIdx 0) -
      totalEnergyW gaussianWaveMixture (mkState 1 2 ![3] 2 ![1, 2]) (specIdx 0) ≠ 0 := by
  have hv0 := congrFun (witnessState_vel (c0 := 2) (c1 := 1) (by norm_num)) 0
  have hv1 := congrFun (witnessState_vel (c0 := 1) (c1 := 2) (by norm_num)) 0
  simp only [totalEnergyW_specIdx, dRhoUdC_apply, Fin.sum_univ_one,
    ThermallyPerfectMixture.mixtureCvDensity_apply, ThermallyPerfectMixture.speciesCv_apply,
    ThermallyPerfectMixture.speciesCp_apply, ThermallyPerfectMixture.speciesGasConst_apply,
    ThermallyPerfectMixture.tempFromPressure_apply, totalMolarConc_apply, speciesConc_apply,
    Fin.sum_univ_two, gaussianWaveMixture_speciesInternalEnergy_0, gaussianWaveMixture_molarMass,
    gaussianWaveMixture_gasConst, gaussianWaveMixture_cpPoly, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.eval_C, mkState_thermoIdx,
    mkState_specIdx, hv0, hv1]; norm_num

private lemma witnessState_phys {c0 c1 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) :
    IsPhysicalPressState gaussianWaveMixture (mkState 1 2 ![3] 2 ![c0, c1]) := by
  rw [isPhysicalPressState_iff]
  refine ⟨by simp [densityOfState_apply, Fin.sum_univ_two]; linarith,
    by simp [totalMolarConc_apply, Fin.sum_univ_two]; linarith,
    fun i ↦ by fin_cases i <;> simp [h0.le, h1.le], by simp, ?_⟩
  simp only [ThermallyPerfectMixture.mixtureCvDensity_apply,
    ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
    ThermallyPerfectMixture.speciesGasConst_apply, gaussianWaveMixture_molarMass,
    gaussianWaveMixture_gasConst, gaussianWaveMixture_cpPoly, speciesConc_apply, mkState_specIdx,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Polynomial.eval_C]; nlinarith

/-- Joint non-vacuity witness for the elementwise non-uniform regime: on `unitIntervalP1Element`
with `gaussianWaveMixture`, the linear equilibrium `P_1` state `P₀ = 2`, `v₀ = 1`,
`C₁(x) = 2 - x`, `C₂(x) = 1 + x` satisfies every hypothesis of `thm6_modifiedCorrection_nonuniform`
simultaneously, including `gaussianWaveMixture.IsValid`, `IsPhysicalPressState`, and
`0 < modCorrDenom ŵ ẑ`. -/
theorem thm6_nonuniform_joint_witness :
    let elem := unitIntervalP1Element
    let mix := gaussianWaveMixture
    let yHat0 : Fin 2 → Fin (1 + 1 + 2) → ℝ :=
      ![mkState 1 2 ![3] 2 ![2, 1], mkState 1 2 ![3] 2 ![1, 2]]
    let wHat := projectedTotalEnergyW elem mix yHat0
    let zHat := projectedModifiedCorrZ elem mix yHat0
    let R := elemCorrectedResidual elem mix (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      yHat0 zHat (fun _ ↦ elem.evalField yHat0) (fun _ ↦ elem.evalField yHat0) 0
    let dyHat := pressDGTimeDerivHatOfResidual elem R
    let yHat : ℝ → Fin 2 → Fin (1 + 1 + 2) → ℝ := fun s k a ↦ yHat0 k a + s * dyHat k a
    mix.IsValid ∧ 0 < modCorrDenom wHat zHat ∧
      (∀ i : Fin 2, dyHat i thermoIdx = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), elem.evalField dyHat x thermoIdx = 0) ∧
      (∀ x ∈ elem.cell, ∀ j : Fin 1,
        consDGTimeDerivVel mix (elem.evalField (yHat 0) x) (elem.evalField dyHat x) j = 0) ∧
      HasDerivAt (fun s ↦ ∑ q : Fin 2, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q))) (-0) 0 := by
  extract_lets elem mix yHat0 wHat zHat R dyHat yHat
  have hvalid : mix.IsValid := gaussianWaveMixture_physical_witness.1
  have hy0_eq : yHat 0 = yHat0 := by ext k a; simp [yHat]
  have heval : ∀ x a, elem.evalField yHat0 x a =
      (1 - x 0) * mkState 1 2 ![3] 2 ![2, 1] a + x 0 * mkState 1 2 ![3] 2 ![1, 2] a := fun x a ↦ by
    simp only [PolyhedralDGElement.evalField_apply, Fin.sum_univ_two, elem, yHat0,
      unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have heval_q0 : elem.evalField yHat0 (elem.quadPts 0) = mkState 1 2 ![3] 2 ![2, 1] := by
    ext a; rw [heval]; simp [elem, unitIntervalP1Element_quadPts_zero]
  have heval_q1 : elem.evalField yHat0 (elem.quadPts 1) = mkState 1 2 ![3] 2 ![1, 2] := by
    ext a; rw [heval]; simp [elem, unitIntervalP1Element_quadPts_one]
  have hP_all : ∀ x, elem.evalField yHat0 x thermoIdx = 2 := fun x ↦ by rw [heval]; simp; ring
  have hρ_all : ∀ x, densityOfState mix (elem.evalField yHat0 x) = 3 := fun x ↦ by
    rw [densityOfState_apply, Fin.sum_univ_two, heval, heval]; simp [mix]; ring
  have hv_all : ∀ x, velocityOfState mix (elem.evalField yHat0 x) = ![1] := fun x ↦ by
    ext j; fin_cases j; rw [velocityOfState_apply, hρ_all x, heval]; simp; ring
  have hdenom_pos : 0 < modCorrDenom wHat zHat := by
    rw [modCorrDenom_eq_sum_specFluct_sq elem mix (by decide) 2 ![1] yHat0
      (fun _ ↦ hP_all _) (fun _ ↦ hv_all _), Fin.sum_univ_two]
    have hp := unitIntervalP1Element_l2ProjVec_vals
      (fun q ↦ totalEnergyW mix (elem.evalField yHat0 (elem.quadPts q)) (specIdx 0))
    have hfl0 : coeffFluct wHat 0 (specIdx 0) = (3 / 2 : ℝ) *
        (totalEnergyW mix (mkState 1 2 ![3] 2 ![2, 1]) (specIdx 0) -
          totalEnergyW mix (mkState 1 2 ![3] 2 ![1, 2]) (specIdx 0)) := by
      simp only [coeffFluct_apply, coeffMean_apply, Fin.sum_univ_two, wHat,
        projectedTotalEnergyW_apply, PolyhedralDGElement.l2Proj_apply, elem, hp.1, hp.2, heval_q0,
        heval_q1]; norm_num; ring
    have hsq : 0 < (coeffFluct wHat 0 (specIdx 0)) ^ 2 := by
      rw [hfl0]; exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) witnessState_specW_diff)
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg (coeffFluct wHat 0 (specIdx 1)),
      sq_nonneg (coeffFluct wHat 1 (specIdx 0)), sq_nonneg (coeffFluct wHat 1 (specIdx 1))]
  have hthm := thm6_modifiedCorrection_nonuniform elem mix hvalid (by decide) 2 ![1]
    (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ ↦ elem.evalField yHat0) (fun _ ↦ elem.evalField yHat0)
    (yHat := yHat) (dyHat := dyHat) (t := 0) (energySurf := 0)
    (fun j a ↦ by simpa [yHat] using (hasDerivAt_const (0 : ℝ) (yHat0 j a)).fun_add
                    ((hasDerivAt_id (0 : ℝ)).mul_const (dyHat j a)))
    (fun q ↦ by
      rw [hy0_eq]; fin_cases q
      · simpa only [Fin.zero_eta, Fin.isValue, heval_q0] using
          witnessState_phys (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
      · simpa only [Fin.mk_one, Fin.isValue, heval_q1] using
          witnessState_phys (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2))
    (fun x _ ↦ by rw [hy0_eq]; exact hP_all x) (fun x _ ↦ by rw [hy0_eq, hρ_all x]; norm_num)
    (fun x _ ↦ by rw [hy0_eq]; exact hv_all x) (fun _ ↦ continuousOn_const)
    (fun f ↦ (continuous_evalField elem yHat0).continuousOn.mono (elem.facet_subset_closure f))
    (fun f ↦ (continuous_evalField elem yHat0).continuousOn.mono (elem.facet_subset_closure f))
    (fun _ x _ ↦ hP_all x) (fun _ x _ ↦ by rw [hρ_all x]; norm_num) (fun _ x _ ↦ hv_all x)
    (fun _ x _ ↦ hP_all x) (fun _ x _ ↦ by rw [hρ_all x]; norm_num) (fun _ x _ ↦ hv_all x)
    (fun q ↦ by rw [hy0_eq]; exact hP_all _) (fun q ↦ by rw [hy0_eq]; exact hv_all _)
    (by simpa [hy0_eq] using hdenom_pos.ne')
    (fun k a ↦ by simpa only [hy0_eq, dyHat, Pi.add_apply, Pi.zero_apply] using
                    congrFun (massMatrix_mulVec_pressDGTimeDerivHatOfResidual elem R a) k)
  exact ⟨hvalid, hdenom_pos, hthm.1, hthm.2.1, hthm.2.2.1, hthm.2.2.2⟩

/-- Joint non-vacuity witness for the elementwise-constant regime with face-based correction: on
`unitIntervalP1Element` with `gaussianWaveMixture`, the interior state `y₀ = (3, 2, 2, 1)` paired
with exterior constant jump state `y⁻ = (3, 2, 1, 2)` (both at `P₀ = 2, v₀ = 1`) satisfies every
hypothesis of `thm6_modifiedCorrection_uniform` simultaneously, including `0 < faceCorrDenom`. -/
theorem thm6_uniform_joint_witness :
    let elem := unitIntervalP1Element
    let mix := gaussianWaveMixture
    let y₀ := mkState 1 2 ![3] 2 ![2, 1]
    let yMinus : Fin 2 → EuclideanSpace ℝ (Fin 1) → Fin (1 + 1 + 2) → ℝ :=
      fun _ _ ↦ mkState 1 2 ![3] 2 ![1, 2]
    let Fdag := fun (f : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
      faceCorrectedLaxFriedrichsFlux mix (modifiedCorrZ mix) 1 y₀ (yMinus f x) (elem.normals f)
    let Rtilde := pressDGUncorrectedResidual elem mix Fdag (fun _ ↦ 1) (fun _ _ ↦ 1)
      (elem.evalField fun _ ↦ y₀) (fun _ _ ↦ y₀) yMinus
    let dyHat := pressDGTimeDerivHatOfResidual elem Rtilde
    let yHat : ℝ → Fin 2 → Fin (1 + 1 + 2) → ℝ := fun s k a ↦ y₀ a + s * dyHat k a
    mix.IsValid ∧
      0 < faceCorrDenom (totalEnergyW mix y₀) (totalEnergyW mix (mkState 1 2 ![3] 2 ![1, 2]))
        (modifiedCorrZ mix y₀) (modifiedCorrZ mix (mkState 1 2 ![3] 2 ![1, 2])) ∧
      (∀ i : Fin 2, dyHat i thermoIdx = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), elem.evalField dyHat x thermoIdx = 0) ∧
      (∀ x ∈ elem.cell, ∀ j : Fin 1, consDGTimeDerivVel mix y₀ (elem.evalField dyHat x) j = 0) ∧
      HasDerivAt (fun s ↦ ∑ q : Fin 2, elem.quadWeights q *
          totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
        (-(∑ f : Fin 2, elem.facetIntegral f fun x ↦
          modifiedTotalEnergyNumFlux mix (Fdag f x) y₀ (yMinus f x)
            (totalEnergyW mix y₀) (totalEnergyW mix (yMinus f x)) (elem.normals f))) 0 := by
  extract_lets elem mix y₀ yMinus Fdag Rtilde dyHat yHat
  let y₁ := mkState 1 2 ![3] 2 ![1, 2]
  have hvalid : mix.IsValid := gaussianWaveMixture_physical_witness.1
  have hP0 : y₀ thermoIdx = 2 := by simp [y₀]
  have hP1 : y₁ thermoIdx = 2 := by simp [y₁]
  have hv0 : velocityOfState mix y₀ = ![1] := witnessState_vel (by norm_num)
  have hv1 : velocityOfState mix y₁ = ![1] := witnessState_vel (by norm_num)
  have hdenom_pos : 0 < faceCorrDenom (totalEnergyW mix y₀) (totalEnergyW mix y₁)
      (modifiedCorrZ mix y₀) (modifiedCorrZ mix y₁) := by
    rw [faceCorrDenom_eq_sum_specJump_sq mix 2 ![1] hP0 hP1 hv0 hv1, Fin.sum_univ_two]
    linarith [sq_pos_of_ne_zero witnessState_specW_diff,
      sq_nonneg (totalEnergyW mix y₀ (specIdx 1) - totalEnergyW mix y₁ (specIdx 1))]
  have hy0_eq : yHat 0 = fun _ ↦ y₀ := by ext k a; simp [yHat]
  have hthm := thm6_modifiedCorrection_uniform elem mix hvalid 2 ![1]
    (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) y₀ yMinus (yHat := yHat) (dyHat := dyHat) (t := 0)
    (fun j a ↦ by simpa [yHat] using (hasDerivAt_const (0 : ℝ) (y₀ a)).fun_add
                    ((hasDerivAt_id (0 : ℝ)).mul_const (dyHat j a)))
    (fun k ↦ by ext a; simp [yHat])
    (witnessState_phys (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)) hP0 hv0
    (fun _ _ _ ↦ hP1)
    (fun _ _ _ ↦ by simp [yMinus, mix, densityOfState_apply, Fin.sum_univ_two]; norm_num)
    (fun _ _ _ ↦ hv1) (fun _ _ _ ↦ Or.inl hdenom_pos.ne')
    (fun _ _ ↦ by dsimp only [Fdag, yMinus]; exact continuousOn_const)
    (fun k a ↦ by simpa only [hy0_eq, dyHat, Pi.add_apply, Pi.zero_apply] using
                    congrFun (massMatrix_mulVec_pressDGTimeDerivHatOfResidual elem Rtilde a) k)
  exact ⟨hvalid, hdenom_pos, hthm.1, hthm.2.1, hthm.2.2.1, hthm.2.2.2⟩

end Theorem6Witnesses

end Papers.arxiv_2501_12532
