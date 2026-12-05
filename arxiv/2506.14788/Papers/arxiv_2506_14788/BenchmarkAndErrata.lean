module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Mamun Miah, Ryuhei Wakida, Masato
   Kimura, "Energy-consistent dynamic fracture phase field models: unilateral constraints and
   finite element simulations", arXiv:2506.14788 (v1), https://arxiv.org/abs/2506.14788.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2506_14788.EnergyDissipation
public import Papers.arxiv_2506_14788.TimeDiscretization
public import Papers.arxiv_2506_14788.UnilateralTimeDiscretization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fault-Rupture Benchmark Setup, Non-Vacuity Witness, and Section 4.2 Errata Counterexamples

Formalizes the two-dimensional compressive fault-rupture setup of Section 5.1, establishes joint
non-vacuity of the classical DF-PFM and unilateral DF-PFM solution hypotheses via an explicit
non-degenerate dynamic radial-expansion witness on the unit disk `B(0, 1) \subset \mathbb{R}^2`,
and provides compiling counterexamples for the three algebraic typos in Section 4.2 of
Miah, Wakida, and Kimura (`arXiv:2506.14788v1`).

## Main declarations

* `Papers.«arxiv-2506.14788».faultDomain`, `Papers.«arxiv-2506.14788».faultDomainOpens`,
  `Papers.«arxiv-2506.14788».faultDirichletBoundary`,
  `Papers.«arxiv-2506.14788».faultNeumannBoundary`,
  `Papers.«arxiv-2506.14788».crackNormalCoord`, `Papers.«arxiv-2506.14788».crackTangentCoord`,
  `Papers.«arxiv-2506.14788».initialCrackProfile`,
  `Papers.«arxiv-2506.14788».initialCrackProfile_pos`,
  `Papers.«arxiv-2506.14788».initialCrackProfile_lt_one`: rectangular fault domain
  `\Omega = (-1/2, 1/2) \times (-1, 1)`, mixed boundary partition, and smooth oblique initial crack
  profile `z_0(x) \in (0, 1)` (Section 5.1).
* `Papers.«arxiv-2506.14788».planeStrainLambda`, `Papers.«arxiv-2506.14788».planeStrainMu`,
  `Papers.«arxiv-2506.14788».isCoerciveElasticityTensor_benchmark`,
  `Papers.«arxiv-2506.14788».pWaveSpeed`, `Papers.«arxiv-2506.14788».incidentPWave`:
  nondimensional benchmark material parameters (`E_Y = 50`, `\nu_P = 0.29`, `\gamma_* = 0.5`,
  `\rho = 5 \times 10^{-4}`, `\alpha = 10^{-4}`, `\tau = 2 \times 10^{-5}`, `\epsilon = 0.01`),
  coercivity of the benchmark isotropic elasticity tensor, P-wave velocity `v_p`, and incident
  plane P-wave profile `u_{\mathrm{ini}}(x, t)`.
* `Papers.«arxiv-2506.14788».radialExpansionDisp`, `Papers.«arxiv-2506.14788».evolvingUniformPhase`,
  `Papers.«arxiv-2506.14788».nondegenerate_classical_dfpfm_witness`,
  `Papers.«arxiv-2506.14788».nondegenerate_classical_unilateral_witness`: concrete non-degenerate
  dynamic radial-expansion solution on `B(0, 1) \subset \mathbb{R}^2` with strictly positive
  damage growth rate `\dot{z}(0) = 1/4 > 0` and strictly negative energy dissipation rate
  `-\alpha \int_\Omega |\dot{z}(0)|^2\,dx < 0`.
* `Papers.«arxiv-2506.14788».counterexample_div_negPart_formula`,
  `Papers.«arxiv-2506.14788».counterexample_linearized_unilateral_energy_factor`,
  `Papers.«arxiv-2506.14788».counterexample_weak_unilateral_step_factor`: compiling counterexamples
  for the three Section 4.2 algebraic discrepancies in `arXiv:2506.14788v1`.

## Source correspondence

* `Wave_NP-F-PFM-arXiv-v3.tex`:
  Section 5.1 (lines 680--726, Figures 1(a)--(b)) and Section 4.2 (lines 598, 607, 663).

## Formalization notes

Documents and disproves three Section 4.2 algebraic typos in `arXiv:2506.14788v1`:
1. Line 598: `(\mathrm{div}\, u)_- = (1 - \xi[u]) \mathrm{div}\, u` has the wrong sign when
   `\mathrm{div}\, u < 0`.
2. Line 607: `\tilde{W}_+(u, \xi) = \lambda^* \xi (\mathrm{div}\, u)^2 + \mu |e_D[u]|^2` omits
   the factor `2` in `2 \mu |e_D[u]|^2`.
3. Eq. `\eqref{uk2}` (line 663): omits the factor `2 \mu (1 - z^{k-1})^2` multiplying
   `e[u^k] : e[v]`.
-/

@[expose] public section

namespace Papers.arxiv_2506_14788

open Elasticity Matrix MeasureTheory Metric Set TauCeti.PDE TopologicalSpace
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Section 5.1 Fault-Rupture Domain, Initial Crack, and P-Wave Setup -/

section FaultBenchmark

/-- Rectangular 2D fault-rupture domain `\Omega = (-1/2, 1/2) \times (-1, 1) \subset \mathbb{R}^2`
(Section 5.1). -/
def faultDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -(1 / 2 : ℝ) < x 0 ∧ x 0 < (1 / 2 : ℝ) ∧ -(1 : ℝ) < x 1 ∧ x 1 < (1 : ℝ)}

theorem isOpen_faultDomain : IsOpen faultDomain := by
  have h0a : IsOpen {x : EuclideanSpace ℝ (Fin 2) | -(1 / 2 : ℝ) < x 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have h0b : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 0 < (1 / 2 : ℝ)} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
  have h1a : IsOpen {x : EuclideanSpace ℝ (Fin 2) | -(1 : ℝ) < x 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have h1b : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 1 < (1 : ℝ)} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const
  rw [faultDomain]
  exact h0a.inter (h0b.inter (h1a.inter h1b))

/-- Open set carrier for the 2D fault-rupture domain `\Omega`. -/
def faultDomainOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨faultDomain, isOpen_faultDomain⟩

/-- Top and bottom Dirichlet boundary `\Gamma_D = \partial\Omega \cap \{x_2 = \pm 1\}`. -/
def faultDirichletBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier faultDomain ∩ {x | x 1 = 1 ∨ x 1 = -1}

/-- Lateral traction-free Neumann boundary `\Gamma_N = \partial\Omega \setminus \Gamma_D`. -/
def faultNeumannBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier faultDomain \ faultDirichletBoundary

/-- Normal coordinate `\eta_1(x) = x_1 \sin\theta + x_2 \cos\theta` across the inclined fault. -/
noncomputable def crackNormalCoord (theta : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * Real.sin theta + x 1 * Real.cos theta

/-- Tangential coordinate `\eta_2(x) = x_1 \cos\theta - x_2 \sin\theta` along the inclined fault. -/
noncomputable def crackTangentCoord (theta : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * Real.cos theta - x 1 * Real.sin theta

/-- Smooth initial crack phase-field profile (Section 5.1):
`z_0(x) = \exp(-\eta_1^2 / \epsilon^2) /`
`(1 + \exp((\eta_2 - 0.15)/\epsilon) + \exp(-(\eta_2 + 0.15)/\epsilon))`. -/
noncomputable def initialCrackProfile (eps theta : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(crackNormalCoord theta x) ^ 2 / eps ^ 2) /
    (1 + Real.exp ((crackTangentCoord theta x - (15 / 100 : ℝ)) / eps) +
      Real.exp (-(crackTangentCoord theta x + (15 / 100 : ℝ)) / eps))

/-- Strict positivity `0 < z_0(x)` of the initial crack profile everywhere on `\mathbb{R}^2`. -/
theorem initialCrackProfile_pos (eps theta : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < initialCrackProfile eps theta x := by
  rw [initialCrackProfile]
  have hnum : 0 < Real.exp (-(crackNormalCoord theta x) ^ 2 / eps ^ 2) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp ((crackTangentCoord theta x - (15 / 100 : ℝ)) / eps) +
      Real.exp (-(crackTangentCoord theta x + (15 / 100 : ℝ)) / eps) := by
    linarith [Real.exp_pos ((crackTangentCoord theta x - (15 / 100 : ℝ)) / eps),
      Real.exp_pos (-(crackTangentCoord theta x + (15 / 100 : ℝ)) / eps)]
  exact div_pos hnum hden

/-- Strict upper bound `z_0(x) < 1` of the initial crack profile everywhere on `\mathbb{R}^2`. -/
theorem initialCrackProfile_lt_one (eps theta : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    initialCrackProfile eps theta x < 1 := by
  rw [initialCrackProfile]
  have hden_gt_one : 1 < 1 + Real.exp ((crackTangentCoord theta x - (15 / 100 : ℝ)) / eps) +
      Real.exp (-(crackTangentCoord theta x + (15 / 100 : ℝ)) / eps) := by
    linarith [Real.exp_pos ((crackTangentCoord theta x - (15 / 100 : ℝ)) / eps),
      Real.exp_pos (-(crackTangentCoord theta x + (15 / 100 : ℝ)) / eps)]
  have hden_pos : 0 < 1 + Real.exp ((crackTangentCoord theta x - (15 / 100 : ℝ)) / eps) +
      Real.exp (-(crackTangentCoord theta x + (15 / 100 : ℝ)) / eps) := by linarith
  have harg_nonpos : -(crackNormalCoord theta x) ^ 2 / eps ^ 2 ≤ 0 := by
    have hnum_le : -(crackNormalCoord theta x) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (crackNormalCoord theta x)]
    exact div_nonpos_of_nonpos_of_nonneg hnum_le (sq_nonneg eps)
  have hnum_le_one : Real.exp (-(crackNormalCoord theta x) ^ 2 / eps ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr harg_nonpos
  rw [div_lt_one hden_pos]
  linarith

/-- Compressive Dirichlet displacement `g(x, t) = (0, -10 x_2 t)` on `\Gamma_D` (Section 5.1). -/
noncomputable def compressiveDirichletDisp (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -10 * x 1 * t]

/-- Nondimensional Young's modulus `E_Y = 50` (Section 5.1). -/
noncomputable def benchmarkYoungModulus : ℝ := 50

/-- Nondimensional Poisson's ratio `\nu_P = 0.29` (Section 5.1). -/
noncomputable def benchmarkPoissonRatio : ℝ := 29 / 100

/-- Nondimensional fracture energy `\gamma_* = 0.5` (Section 5.1). -/
noncomputable def benchmarkFractureEnergy : ℝ := 1 / 2

/-- Nondimensional material density `\rho = 5.0 \times 10^{-4}` (Section 5.1). -/
noncomputable def benchmarkDensity : ℝ := 5 / 10000

/-- Nondimensional time relaxation constant `\alpha = 10^{-4}` (Section 5.1). -/
noncomputable def benchmarkRelaxation : ℝ := 1 / 10000

/-- Nondimensional time increment `\tau = 2 \times 10^{-5}` (Section 5.1). -/
noncomputable def benchmarkTimeStep : ℝ := 2 / 100000

/-- Nondimensional internal length scale `\epsilon = 0.01` (Section 5.1). -/
noncomputable def benchmarkLengthScale : ℝ := 1 / 100

/-- Fixed pre-fracture compressive displacement amplitude `a = 0.240` (Section 5.1). -/
noncomputable def benchmarkCompressionAmp : ℝ := 240 / 1000

/-- Plane-strain first Lamé parameter `\lambda = E_Y \nu_P / ((1 + \nu_P)(1 - 2 \nu_P))`. -/
noncomputable def planeStrainLambda (EY nuP : ℝ) : ℝ :=
  EY * nuP / ((1 + nuP) * (1 - 2 * nuP))

/-- Shear modulus `\mu = E_Y / (2 (1 + \nu_P))`. -/
noncomputable def planeStrainMu (EY nuP : ℝ) : ℝ :=
  EY / (2 * (1 + nuP))

/-- Coercivity of the 2D plane-strain isotropic elasticity tensor for the Section 5.1 parameters
`E_Y = 50`, `\nu_P = 0.29`. -/
theorem isCoerciveElasticityTensor_benchmark :
    let lam := planeStrainLambda benchmarkYoungModulus benchmarkPoissonRatio
    let mu := planeStrainMu benchmarkYoungModulus benchmarkPoissonRatio
    IsCoerciveElasticityTensor (isotropicElasticity (ι := Fin 2) (bulkModulus 2 lam mu) mu)
      (2 * mu + (2 : ℝ) * min lam 0) := by
  intro lam mu
  have hmu : 0 < mu := by
    dsimp only [mu, planeStrainMu, benchmarkYoungModulus, benchmarkPoissonRatio]
    norm_num
  have hlam : 0 < lam := by
    dsimp only [lam, planeStrainLambda, benchmarkYoungModulus, benchmarkPoissonRatio]
    norm_num
  have hbulk : 0 < (2 : ℝ) * lam + 2 * mu := by linarith
  exact isCoerciveElasticityTensor_isotropic (by decide : 0 < 2) hmu hbulk

/-- Longitudinal P-wave propagation speed `v_p = \sqrt{(\lambda + 2 \mu) / \rho}` (Section 5.1). -/
noncomputable def pWaveSpeed (lam mu rho : ℝ) : ℝ :=
  Real.sqrt ((lam + 2 * mu) / rho)

theorem pWaveSpeed_pos {lam mu rho : ℝ} (hmod : 0 < lam + 2 * mu) (hrho : 0 < rho) :
    0 < pWaveSpeed lam mu rho :=
  Real.sqrt_pos.mpr (div_pos hmod hrho)

/-- Downward-propagating incident plane P-wave `u_{\mathrm{ini}}(x, t)` (Section 5.1). -/
noncomputable def incidentPWave (lam mu rho : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, (1 / 100 : ℝ) *
    Real.exp (-((x 1 - pWaveSpeed lam mu rho * t - (1 / 2 : ℝ)) / (1 / 10 : ℝ)) ^ 2)]

end FaultBenchmark

/-! ### 2. Non-Degenerate Classical Solution Instantiation (Joint Non-Vacuity) -/

section NonVacuityWitness

/-- Smooth radial-expansion displacement field `u(t, x) = (t^2 + 1) x` on `\mathbb{R}^2`. -/
noncomputable def radialExpansionDisp (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (t ^ 2 + 1) • x

/-- First time derivative `\dot{u}(t, x) = 2 t x` of `radialExpansionDisp`. -/
noncomputable def radialExpansionVel (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 * t) • x

/-- Second time derivative `\ddot{u}(t, x) = 2 x` of `radialExpansionDisp`. -/
noncomputable def radialExpansionAcc (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • x

/-- Spatially uniform evolving damage variable `z(t, x) = (1 - \exp(-t)) / 4`. -/
noncomputable def evolvingUniformPhase (t : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.exp (-t)) / 4

/-- Time derivative `\dot{z}(t, x) = \exp(-t) / 4` of `evolvingUniformPhase`. -/
noncomputable def evolvingUniformPhaseRate (t : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-t) / 4

private lemma deformationMatrix_smul_id (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • y) x =
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • y) x =
      c • ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id x).const_smul c).fderiv
  have hid : Matrix.toEuclideanLin.symm
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp
  rw [Matrix.deformationMatrix_def, hf]
  change Matrix.toEuclideanLin.symm (c • _) = c • 1
  rw [map_smul, hid]

private lemma pointwiseStrain_smul_id (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseStrain (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • y) x =
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pointwiseStrain_def, Matrix.infinitesimalStrain_def, deformationMatrix_smul_id]
  ext i j
  simp [Matrix.transpose_one]
  ring

private lemma pointwiseStrain_radialExpansionDisp (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseStrain (radialExpansionDisp t) x =
      (t ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  pointwiseStrain_smul_id (t ^ 2 + 1) x

private lemma pointwiseStrain_radialExpansionVel (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseStrain (radialExpansionVel t) x =
      (2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  pointwiseStrain_smul_id (2 * t) x

private lemma elasticEnergyDensity_radialExpansion (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    elasticEnergyDensity (isotropicElasticity (ι := Fin 2) (bulkModulus 2 1 1) 1)
      (pointwiseStrain (radialExpansionDisp t) x) = 8 * (t ^ 2 + 1) ^ 2 := by
  have hsymm : (pointwiseStrain (radialExpansionDisp t) x).IsSymm :=
    isSymm_pointwiseStrain _ _
  rw [elasticEnergyDensity_def, elasticStress_def,
    ← isotropicStress_eq_applyMatrix (by decide : 0 < 2) 1 1 hsymm,
    frobenius_inner_isotropicStress_self, pointwiseStrain_radialExpansionDisp]
  have htr : ((t ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * (t ^ 2 + 1) := by
    simp [Matrix.trace]; ring
  have hnorm : ‖(t ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 * (t ^ 2 + 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two]; ring
  rw [htr, hnorm]
  ring

private lemma unilateralEnergyDensity_radialExpansion (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unilateralEnergyDensity 2 1 1 (pointwiseStrain (radialExpansionDisp t) x) =
      8 * (t ^ 2 + 1) ^ 2 := by
  rw [unilateralEnergyDensity_eq (by decide : 0 < 2), pointwiseStrain_radialExpansionDisp]
  have htr : ((t ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * (t ^ 2 + 1) := by
    simp [Matrix.trace]; ring
  have hpos : posPart (2 * (t ^ 2 + 1)) = 2 * (t ^ 2 + 1) :=
    max_eq_left (by positivity)
  have hdev : deviatoric ((t ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    ext i j
    simp only [deviatoric_apply, htr, Fintype.card_fin, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [htr, hpos, hdev, bulkModulus_def]
  norm_num
  ring

private lemma damagedStress_radialExpansion (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    damagedStress (isotropicElasticity (ι := Fin 2) (bulkModulus 2 1 1) 1)
      (evolvingUniformPhase s x) (pointwiseStrain (radialExpansionDisp s) x) =
      (4 * (1 - (1 - Real.exp (-s)) / 4) ^ 2 * (s ^ 2 + 1)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsymm : (pointwiseStrain (radialExpansionDisp s) x).IsSymm :=
    isSymm_pointwiseStrain _ _
  rw [damagedStress_def, elasticStress_def,
    ← isotropicStress_eq_applyMatrix (by decide : 0 < 2) 1 1 hsymm,
    isotropicStress_def, pointwiseStrain_radialExpansionDisp, evolvingUniformPhase]
  have htr : ((s ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * (s ^ 2 + 1) := by
    simp [Matrix.trace]; ring
  rw [htr]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

private lemma unilateralDamagedStress_radialExpansion (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unilateralDamagedStress 2 1 1 (evolvingUniformPhase s x)
      (pointwiseStrain (radialExpansionDisp s) x) =
      (4 * (1 - (1 - Real.exp (-s)) / 4) ^ 2 * (s ^ 2 + 1)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [unilateralDamagedStress_def, expansionShearStress_def, compressiveStress_def,
    pointwiseStrain_radialExpansionDisp, evolvingUniformPhase]
  have htr : ((s ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * (s ^ 2 + 1) := by
    simp [Matrix.trace]; ring
  have hpos : posPart (2 * (s ^ 2 + 1)) = 2 * (s ^ 2 + 1) := max_eq_left (by positivity)
  have hneg : negPart (2 * (s ^ 2 + 1)) = 0 := max_eq_right (by linarith [sq_nonneg s])
  have hdev : deviatoric ((s ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    ext i j
    simp only [deviatoric_apply, htr, Fintype.card_fin, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [htr, hpos, hneg, hdev, bulkModulus_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; norm_num; ring
  · simp [hij]

/-- **Joint Non-Vacuity Witness for Classical DF-PFM**: on the Euclidean unit disk
`\Omega = B(0, 1) \subset \mathbb{R}^2` with pure Dirichlet boundary `\Gamma_D = S(0, 1)`,
`\Gamma_N = \emptyset`, isotropic Lamé parameters `\lambda = \mu = 1`, `\rho = 1`, `\epsilon = 1`,
`\gamma_* = 1`, and `\alpha = 32`, the radial-expansion displacement `u(t, x) = (t^2 + 1) x` and
evolving damage field `z(t, x) = (1 - \exp(-t)) / 4` satisfy every hypothesis of
`IsClassicalDFPFMSolution` at `t = 0` with strictly positive damage growth rate
`\dot{z}(0, x) = 1/4 > 0` and strictly negative energy dissipation rate
`-\alpha \int_\Omega |\dot{z}(0)|^2\,dx = -2 \pi < 0`. -/
theorem nondegenerate_classical_dfpfm_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let ΓD : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
    let ΓN : Set (EuclideanSpace ℝ (Fin 2)) := ∅
    let C := isotropicElasticity (ι := Fin 2) (bulkModulus 2 1 1) 1
    IsClassicalDFPFMSolution Ω ΓD ΓN (fun x ↦ x) C (fun _ ↦ 1) 1 32 1
      radialExpansionAcc (fun _ _ ↦ 0) radialExpansionDisp
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) radialExpansionVel
      radialExpansionDisp radialExpansionVel radialExpansionAcc
      evolvingUniformPhase evolvingUniformPhaseRate 0 ∧
    (∀ x, 0 < evolvingUniformPhaseRate 0 x) ∧
    -32 * ∫ x, ‖evolvingUniformPhaseRate 0 x‖ ^ 2 ∂domainMeasure Ω < 0 := by
  intro Ω ΓD ΓN C
  let μ := domainMeasure Ω
  have hfin : μ univ < ⊤ := by
    dsimp only [μ]
    rw [domainMeasure_def]
    simp [Ω]
  have : IsFiniteMeasure μ := ⟨hfin⟩
  have hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal = Real.pi := by
    rw [EuclideanSpace.volume_ball]; norm_num [Real.sq_sqrt Real.pi_nonneg]; exact Real.pi_nonneg
  have hmu_univ : (domainMeasure Ω).real univ = Real.pi := by
    rw [Measure.real_def, domainMeasure_def]; simpa [Ω] using hvol
  let I2 : ℝ := ∫ x, ‖x‖ ^ 2 ∂domainMeasure Ω
  have hinner_self : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := fun x ↦
    real_inner_self_eq_norm_sq x
  have h_el_eval : ∀ s : ℝ,
      elasticEnergy Ω ΓN C radialExpansionAcc (fun _ _ ↦ 0) s
        (radialExpansionDisp s) (evolvingUniformPhase s) =
      (4 * Real.pi) * ((1 - (1 - Real.exp (-s)) / 4) ^ 2 * (s ^ 2 + 1) ^ 2) -
        2 * I2 * (s ^ 2 + 1) := by
    intro s
    rw [elasticEnergy_def]
    have hstrain_inner : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪damagedStress C (evolvingUniformPhase s x) (pointwiseStrain (radialExpansionDisp s) x),
          pointwiseStrain (radialExpansionDisp s) x⟫_ℝ =
        8 * (1 - (1 - Real.exp (-s)) / 4) ^ 2 * (s ^ 2 + 1) ^ 2 := fun x ↦ by
      rw [damagedStress_radialExpansion, pointwiseStrain_radialExpansionDisp,
        frobenius_inner_smul_left, frobenius_inner_smul_right_real, RCLike.conj_to_real,
        frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_two]; ring
    have hf_inner : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪radialExpansionAcc s x, radialExpansionDisp s x⟫_ℝ =
          2 * (s ^ 2 + 1) * ‖x‖ ^ 2 := fun x ↦ by
      rw [radialExpansionAcc, radialExpansionDisp, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hinner_self]
      ring
    simp only [hstrain_inner, hf_inner, boundaryPieceMeasure_def, ΓN, Measure.restrict_empty,
      integral_zero_measure, sub_zero, integral_const, integral_const_mul, hmu_univ,
      smul_eq_mul]
    dsimp only [I2]
    ring
  have h_ki_eval : ∀ s : ℝ,
      kineticEnergy Ω 1 (radialExpansionVel s) = (2 * I2) * s ^ 2 := by
    intro s
    rw [kineticEnergy_def]
    have hvel : ∀ x : EuclideanSpace ℝ (Fin 2), ‖radialExpansionVel s x‖ ^ 2 =
        4 * s ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
      rw [radialExpansionVel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp only [hvel, integral_const_mul]
    dsimp only [I2]
    ring
  have h_s_eval : ∀ s : ℝ,
      surfaceEnergy Ω (fun _ ↦ 1) 1 (evolvingUniformPhase s) =
        (Real.pi / 2) * ((1 - Real.exp (-s)) / 4) ^ 2 := by
    intro s
    rw [surfaceEnergy_def]
    have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 2), pointwiseGrad (evolvingUniformPhase s) x = 0 := by
      intro x
      have hc : evolvingUniformPhase s = fun _ ↦ (1 - Real.exp (-s)) / 4 := rfl
      simp [pointwiseGrad_def, hc]
    simp only [hgrad0, norm_zero, evolvingUniformPhase]
    simp [integral_const, hmu_univ, smul_eq_mul]
    ring
  refine ⟨?_, fun _ ↦ by norm_num [evolvingUniformPhaseRate], ?_⟩
  · refine
      { measurableSet_dirichlet := Metric.isClosed_sphere.measurableSet
        measurableSet_neumann := MeasurableSet.empty
        momentum_eq := fun x _ ↦ ?_
        phase_eq := fun x _ ↦ ?_
        neumann_bc := fun x hx ↦ False.elim hx
        dirichlet_vel_bc := fun x _ ↦ rfl
        phase_neumann_bc := fun x _ ↦ ?_
        hasDerivAt_elasticEnergy := ?_
        ibp_stress := ?_
        hasDerivAt_kineticEnergy := ?_
        hasDerivAt_surfaceEnergy := ?_
        integrable_terms := ?_
        integrable_neumann_terms := ?_ }
    · have hconst : (fun y ↦ damagedStress C (evolvingUniformPhase 0 y)
          (pointwiseStrain (radialExpansionDisp 0) y)) =
          fun _ ↦ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext y i j
        rw [damagedStress_radialExpansion]
        norm_num
      have hdiv0 : matrixDiv (fun y ↦ damagedStress C (evolvingUniformPhase 0 y)
          (pointwiseStrain (radialExpansionDisp 0) y)) x = 0 := by
        rw [hconst]
        ext i
        simp [matrixDiv_def]
      rw [hdiv0, zero_add, one_smul]
    · have hgrad0 : (fun y ↦ (1 : ℝ) • pointwiseGrad (evolvingUniformPhase 0) y) = fun _ ↦ 0 := by
        ext y
        have hc : evolvingUniformPhase 0 = fun _ ↦ (0 : ℝ) := by
          ext _; norm_num [evolvingUniformPhase]
        simp [pointwiseGrad_def, hc]
      have hv0 : vecDiv (fun y ↦ (1 : ℝ) • pointwiseGrad (evolvingUniformPhase 0) y) x = 0 := by
        rw [hgrad0]; simp [vecDiv_def]
      rw [hv0, elasticEnergyDensity_radialExpansion]
      norm_num [evolvingUniformPhase, evolvingUniformPhaseRate, posPart_def]
    · have hc : evolvingUniformPhase 0 = fun _ ↦ (0 : ℝ) := by
        ext _; norm_num [evolvingUniformPhase]
      simp [normalDeriv_def, pointwiseGrad_def, hc]
    · have hfun : (fun s ↦ elasticEnergy Ω ΓN C radialExpansionAcc (fun _ _ ↦ 0) s
          (radialExpansionDisp s) (evolvingUniformPhase s)) =
          fun s ↦ (4 * Real.pi) * ((1 - (1 - Real.exp (-s)) / 4) ^ 2 * (s ^ 2 + 1) ^ 2) -
            2 * I2 * (s ^ 2 + 1) := funext h_el_eval
      rw [hfun]
      have h_rhs :
          (∫ x, ⟪damagedStress C (evolvingUniformPhase 0 x)
                  (pointwiseStrain (radialExpansionDisp 0) x),
                pointwiseStrain (radialExpansionVel 0) x⟫_ℝ ∂domainMeasure Ω -
            ∫ x, (1 - evolvingUniformPhase 0 x) *
                elasticEnergyDensity C (pointwiseStrain (radialExpansionDisp 0) x) *
                evolvingUniformPhaseRate 0 x ∂domainMeasure Ω -
            ∫ x, (⟪(0 : EuclideanSpace ℝ (Fin 2)), radialExpansionDisp 0 x⟫_ℝ +
                ⟪radialExpansionAcc 0 x, radialExpansionVel 0 x⟫_ℝ) ∂domainMeasure Ω -
            ∫ x, (⟪(0 : EuclideanSpace ℝ (Fin 2)), radialExpansionDisp 0 x⟫_ℝ +
                ⟪(0 : EuclideanSpace ℝ (Fin 2)), radialExpansionVel 0 x⟫_ℝ)
              ∂boundaryPieceMeasure Ω ΓN) = -2 * Real.pi := by
        have ht1 : ∫ x, ⟪damagedStress C (evolvingUniformPhase 0 x)
              (pointwiseStrain (radialExpansionDisp 0) x),
              pointwiseStrain (radialExpansionVel 0) x⟫_ℝ ∂domainMeasure Ω = 0 := by
          simp [pointwiseStrain_radialExpansionVel]
        have ht2 : ∫ x, (1 - evolvingUniformPhase 0 x) *
              elasticEnergyDensity C (pointwiseStrain (radialExpansionDisp 0) x) *
              evolvingUniformPhaseRate 0 x ∂domainMeasure Ω = 2 * Real.pi := by
          dsimp only [C]
          simp only [elasticEnergyDensity_radialExpansion, evolvingUniformPhase,
            evolvingUniformPhaseRate, neg_zero, Real.exp_zero]
          norm_num
          rw [hmu_univ]
          ring
        have ht3 : ∫ x, (⟪(0 : EuclideanSpace ℝ (Fin 2)), radialExpansionDisp 0 x⟫_ℝ +
              ⟪radialExpansionAcc 0 x, radialExpansionVel 0 x⟫_ℝ) ∂domainMeasure Ω = 0 := by
          simp [radialExpansionVel]
        have ht4 : ∫ x, (⟪(0 : EuclideanSpace ℝ (Fin 2)), radialExpansionDisp 0 x⟫_ℝ +
              ⟪(0 : EuclideanSpace ℝ (Fin 2)), radialExpansionVel 0 x⟫_ℝ)
            ∂boundaryPieceMeasure Ω ΓN = 0 := by
          simp only [boundaryPieceMeasure_def, ΓN, Measure.restrict_empty, integral_zero_measure]
        rw [ht1, ht2, ht3, ht4]
        ring
      rw [h_rhs]
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
        convert (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) using 1
        · rfl
        · norm_num
      have hz_d : HasDerivAt (fun s ↦ 1 - (1 - Real.exp (-s)) / 4) (-1 / 4 : ℝ) 0 := by
        convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1).div_const 4)) using 1
        norm_num
      have hz2_d : HasDerivAt (fun s ↦ (1 - (1 - Real.exp (-s)) / 4) ^ 2) (-1 / 2 : ℝ) 0 := by
        convert hz_d.pow 2 using 1
        norm_num
      have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const (1 : ℝ)
      have hu2_d : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ 2) 0 0 := by
        convert hs2.pow 2 using 1
        norm_num
      have hprod := (hz2_d.mul hu2_d).const_mul (4 * Real.pi)
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * I2 * (s ^ 2 + 1)) 0 0 := by
        simpa using hs2.const_mul (2 * I2)
      convert hprod.sub hlin using 1
      norm_num
      ring
    · have hl : ∫ x, ⟪damagedStress C (evolvingUniformPhase 0 x)
            (pointwiseStrain (radialExpansionDisp 0) x),
            pointwiseStrain (radialExpansionVel 0) x⟫_ℝ ∂domainMeasure Ω = 0 := by
        simp [pointwiseStrain_radialExpansionVel]
      have hr1 : ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (evolvingUniformPhase 0 y)
            (pointwiseStrain (radialExpansionDisp 0) y)) (fun x ↦ x) x,
            radialExpansionVel 0 x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD = 0 := by
        simp [radialExpansionVel]
      have hr2 : ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (evolvingUniformPhase 0 y)
            (pointwiseStrain (radialExpansionDisp 0) y)) (fun x ↦ x) x,
            radialExpansionVel 0 x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN = 0 := by
        simp [radialExpansionVel]
      have hr3 : ∫ x, ⟪matrixDiv (fun y ↦ damagedStress C (evolvingUniformPhase 0 y)
            (pointwiseStrain (radialExpansionDisp 0) y)) x,
            radialExpansionVel 0 x⟫_ℝ ∂domainMeasure Ω = 0 := by
        simp [radialExpansionVel]
      rw [hl, hr1, hr2, hr3]
      ring
    · have hfun : (fun s ↦ kineticEnergy Ω 1 (radialExpansionVel s)) =
          fun s ↦ (2 * I2) * s ^ 2 := funext h_ki_eval
      rw [hfun]
      have hrhs : (1 : ℝ) * ∫ x, ⟪radialExpansionAcc 0 x, radialExpansionVel 0 x⟫_ℝ
          ∂domainMeasure Ω = 0 := by
        simp [radialExpansionVel]
      rw [hrhs]
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * I2))
    · have hfun : (fun s ↦ surfaceEnergy Ω (fun _ ↦ 1) 1 (evolvingUniformPhase s)) =
          fun s ↦ (Real.pi / 2) * ((1 - Real.exp (-s)) / 4) ^ 2 := funext h_s_eval
      rw [hfun]
      have hrhs : (∫ x, (1 : ℝ) * 1 * normalDeriv (evolvingUniformPhase 0) (fun x ↦ x) x *
            evolvingUniformPhaseRate 0 x ∂boundaryPieceMeasure Ω (ΓD ∪ ΓN) -
          ∫ x, (1 * vecDiv (fun y ↦ (1 : ℝ) • pointwiseGrad (evolvingUniformPhase 0) y) x -
                1 * (evolvingUniformPhase 0 x / 1)) *
              evolvingUniformPhaseRate 0 x ∂domainMeasure Ω) = 0 := by
        have hc : evolvingUniformPhase 0 = fun _ ↦ (0 : ℝ) := by
          ext _; norm_num [evolvingUniformPhase]
        simp [normalDeriv_def, pointwiseGrad_def, vecDiv_def, hc]
      rw [hrhs]
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
        convert (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) using 1
        · rfl
        · norm_num
      have hz_d : HasDerivAt (fun s ↦ (1 - Real.exp (-s)) / 4) (1 / 4 : ℝ) 0 := by
        convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1).div_const 4) using 1
        norm_num
      convert (hz_d.pow 2).const_mul (Real.pi / 2) using 1
      norm_num
    · have hc : evolvingUniformPhase 0 = fun _ ↦ (0 : ℝ) := by
        ext _; norm_num [evolvingUniformPhase]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [C]
        simp only [elasticEnergyDensity_radialExpansion]
        norm_num [evolvingUniformPhase, evolvingUniformPhaseRate]
      · simp only [inner_zero_left]
        exact integrable_zero _ _ _
      · simp [radialExpansionVel]
      · simp [radialExpansionVel]
      · simp [radialExpansionVel]
      · simp [pointwiseGrad_def, vecDiv_def, hc]
      · norm_num [evolvingUniformPhaseRate]
    · refine ⟨?_, ?_⟩ <;>
        · simp only [boundaryPieceMeasure_def, ΓN, Measure.restrict_empty]
          exact integrable_zero_measure
  · norm_num [evolvingUniformPhaseRate]
    rw [hmu_univ]
    linarith [Real.pi_pos]

/-- **Joint Non-Vacuity Witness for Classical Unilateral DF-PFM**: the same non-degenerate
radial-expansion solution on `\Omega = B(0, 1) \subset \mathbb{R}^2`
(`\mathrm{div}\, u = 2(t^2 + 1) > 0`) simultaneously satisfies every hypothesis of
`IsClassicalUnilateralDFPFMSolution` at `t = 0`. -/
theorem nondegenerate_classical_unilateral_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let ΓD : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
    let ΓN : Set (EuclideanSpace ℝ (Fin 2)) := ∅
    IsClassicalUnilateralDFPFMSolution Ω ΓD ΓN (fun x ↦ x) 1 1 (fun _ ↦ 1) 1 32 1
      radialExpansionAcc (fun _ _ ↦ 0) radialExpansionDisp
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) radialExpansionVel
      radialExpansionDisp radialExpansionVel radialExpansionAcc
      evolvingUniformPhase evolvingUniformPhaseRate 0 := by
  intro Ω ΓD ΓN
  let C := isotropicElasticity (ι := Fin 2) (bulkModulus 2 1 1) 1
  obtain ⟨hstd, _, _⟩ := nondegenerate_classical_dfpfm_witness
  have hstress_eq : ∀ s x,
      unilateralDamagedStress 2 1 1 (evolvingUniformPhase s x)
        (pointwiseStrain (radialExpansionDisp s) x) =
      damagedStress C (evolvingUniformPhase s x) (pointwiseStrain (radialExpansionDisp s) x) :=
    fun s x ↦ (unilateralDamagedStress_radialExpansion s x).trans
      (damagedStress_radialExpansion s x).symm
  have hen_eq : ∀ s x,
      unilateralEnergyDensity 2 1 1 (pointwiseStrain (radialExpansionDisp s) x) =
        elasticEnergyDensity C (pointwiseStrain (radialExpansionDisp s) x) :=
    fun s x ↦ (unilateralEnergyDensity_radialExpansion s x).trans
      (elasticEnergyDensity_radialExpansion s x).symm
  have hel_fun : (fun s ↦ unilateralElasticEnergy Ω ΓN 1 1 radialExpansionAcc (fun _ _ ↦ 0) s
        (radialExpansionDisp s) (evolvingUniformPhase s)) =
      fun s ↦ elasticEnergy Ω ΓN C radialExpansionAcc (fun _ _ ↦ 0) s
        (radialExpansionDisp s) (evolvingUniformPhase s) := by
    ext s
    simp only [unilateralElasticEnergy_def, elasticEnergy_def, hstress_eq]
  refine
    { measurableSet_dirichlet := hstd.measurableSet_dirichlet
      measurableSet_neumann := hstd.measurableSet_neumann
      momentum_eq := fun x hx ↦ by
        simp only [hstress_eq]; exact hstd.momentum_eq x hx
      phase_eq := fun x hx ↦ by
        simp only [hen_eq]; exact hstd.phase_eq x hx
      neumann_bc := fun x hx ↦ by
        simp only [hstress_eq]; exact hstd.neumann_bc x hx
      dirichlet_vel_bc := hstd.dirichlet_vel_bc
      phase_neumann_bc := hstd.phase_neumann_bc
      hasDerivAt_unilateralElasticEnergy := by
        rw [hel_fun]
        simpa only [hstress_eq, hen_eq] using hstd.hasDerivAt_elasticEnergy
      ibp_unilateralStress := by
        simpa only [hstress_eq] using hstd.ibp_stress
      hasDerivAt_kineticEnergy := hstd.hasDerivAt_kineticEnergy
      hasDerivAt_surfaceEnergy := hstd.hasDerivAt_surfaceEnergy
      integrable_terms := by
        simpa only [hstress_eq, hen_eq] using hstd.integrable_terms
      integrable_neumann_terms := hstd.integrable_neumann_terms }

end NonVacuityWitness

/-! ### 3. Compiling Counterexamples for Section 4.2 Discrepancies -/

section ErrataCounterexamples

/-- **Counterexample 1 (Section 4.2, line 598)**: for the compressive displacement
`u(x) = -x` in `\mathbb{R}^2`, `\mathrm{div}\, u(x) = -2 < 0` and `\xi[u](x) = 0`, so
`(\mathrm{div}\, u)_-(x) = 2 \ne -2 = (1 - \xi[u](x))\,\mathrm{div}\, u(x)`. -/
theorem counterexample_div_negPart_formula :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let divVal := pointwiseDiv u x
    negPart divVal ≠ (1 - pointwiseDivSignIndicator divVal) * divVal := by
  intro u x divVal
  have hu : u = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) • y := by
    ext y i; simp [u]
  have hdiv : divVal = -2 := by
    rw [show divVal = pointwiseDiv u x from rfl, hu, pointwiseDiv_def, pointwiseStrain_smul_id]
    simp [Matrix.trace]
  rw [hdiv]
  norm_num [negPart_def, pointwiseDivSignIndicator_def]

/-- **Counterexample 2 (Section 4.2, line 607)**: for a pure-shear strain
`e = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}` in dimension `d = 2` with `\lambda = \mu = 1`,
`\mathrm{tr}\, e = 0` and `\|e_D\|^2 = 2`, so the unscaled formula
`\lambda^* \xi(\mathrm{tr}\, e)(\mathrm{tr}\, e)^2 + \mu \|e_D\|^2 = 2` differs from
`W_+(e) = \lambda^* (\mathrm{tr}\, e)_+^2 + 2 \mu \|e_D\|^2 = 4`. -/
theorem counterexample_linearized_unilateral_energy_factor :
    let e : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    bulkModulus 2 1 1 * pointwiseDivSignIndicator e.trace * e.trace ^ 2 +
        1 * ‖deviatoric e‖ ^ 2 ≠
      unilateralEnergyDensity 2 1 1 e := by
  intro e
  have htr : e.trace = 0 := by
    simp [e, Matrix.trace]
  have hdev : deviatoric e = e := by
    ext i j
    simp [deviatoric_apply, htr]
  have hnorm : ‖e‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [e, Fin.sum_univ_two]
    norm_num
  rw [unilateralEnergyDensity_eq (by decide : 0 < 2), htr, hdev, hnorm]
  norm_num [posPart_def, pointwiseDivSignIndicator_def]

/-- **Counterexample 3 (Section 4.2, Eq. `\eqref{uk2}` on line 663)**: for `d = 2`,
`\lambda = \mu = 1`, `\xi = 1`, `z = 0`, and pure-shear symmetric matrices
`e_U = e_V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}`, the integrand
`\eta (\mathrm{tr}\, e_U)(\mathrm{tr}\, e_V) + \langle e_U, e_V \rangle = 2` written in
`\eqref{uk2}` differs from the exact stress contraction
`\langle \tilde{\sigma}^\dagger[e_U, \xi, z], e_V \rangle =`
`\eta (\mathrm{tr}\, e_U)(\mathrm{tr}\, e_V) + 2 \mu (1 - z)^2 \langle e_U, e_V \rangle = 4`. -/
theorem counterexample_weak_unilateral_step_factor :
    let e : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    unilateralBulkCoeff 2 1 1 1 0 * e.trace * e.trace + ⟪e, e⟫_ℝ ≠
      ⟪linearizedUnilateralStress 2 1 1 1 0 e, e⟫_ℝ := by
  intro e
  have htr : e.trace = 0 := by
    simp [e, Matrix.trace]
  have hinner : ⟪e, e⟫_ℝ = 2 := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp [e, Fin.sum_univ_two]
    norm_num
  rw [frobenius_inner_linearizedUnilateralStress (by decide : 0 < 2), htr, hinner]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2506_14788
