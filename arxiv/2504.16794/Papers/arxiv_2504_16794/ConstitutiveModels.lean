module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Hakimzadeh, Noel Walkington, Carlos
   Mora-Corral, George Gazonas, Kaushik Dayal, "Crack Face Contact Modeling is Essential to
   Predict Crack-Parallel Stresses", arXiv:2504.16794 (v1), https://arxiv.org/abs/2504.16794,
   DOI: https://doi.org/10.1115/1.4068510. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Phase-Field Fracture Energy Functionals and Constitutive Energy-Splitting Models

Formalization of Section 2 ("Formulation of the Model", `manuscript.tex`,
lines 400–522) of Hakimzadeh, Walkington, Mora-Corral, Gazonas, and Dayal, *Crack Face Contact
Modeling is Essential to Predict Crack-Parallel Stresses* (`arXiv:2504.16794v1`): elastic
moduli, Macaulay brackets, isotropic linear elasticity, Ambrosio–Tortorelli and crack-face
contact phase-field functionals, Miehe-type spectral energy/stress splits, and Amor-type
volumetric-deviatoric energy/stress splits.

## Main declarations

- `Papers.«arxiv-2504.16794».bulkModulus`, `Papers.«arxiv-2504.16794».poissonRatio`,
  `Papers.«arxiv-2504.16794».poissonRatio_pos_iff`,
  `Papers.«arxiv-2504.16794».poissonRatio_neg_iff`,
  `Papers.«arxiv-2504.16794».poissonRatio_eq_zero_iff`,
  `Papers.«arxiv-2504.16794».macaulayPos`, `Papers.«arxiv-2504.16794».macaulayNeg`:
  three-dimensional isotropic Lamé moduli relations and Macaulay brackets.
- `Papers.«arxiv-2504.16794».isotropicStrainEnergy`,
  `Papers.«arxiv-2504.16794».isotropicStress`,
  `Papers.«arxiv-2504.16794».isotropicStress_eq_applyMatrix_isotropicElasticity`,
  `Papers.«arxiv-2504.16794».isotropicStress_infinitesimalStrain`:
  isotropic linear elasticity bridged to `Elasticity.isotropicElasticity` and
  `Matrix.infinitesimalStrain`.
- `Papers.«arxiv-2504.16794».ambrosioTortorelliEnergy`,
  `Papers.«arxiv-2504.16794».crackContactEnergy`:
  phase-field fracture functionals on `Matrix.deformationMatrix`, with intact (`φ ≡ 1`), fractured
  (`φ ≡ 0`), contact (`W_d = W`), and open/sliding (`W_d = 0`) evaluations.
- `Papers.«arxiv-2504.16794».spectralSplitEnergyPos`,
  `Papers.«arxiv-2504.16794».spectralSplitEnergyNeg`,
  `Papers.«arxiv-2504.16794».spectralSplitEnergyPos_add_neg_eq_isotropicStrainEnergy`,
  `Papers.«arxiv-2504.16794».spectralSplitStress`,
  `Papers.«arxiv-2504.16794».spectralSplitStressPos`,
  `Papers.«arxiv-2504.16794».spectralSplitStressPos_add_neg`,
  `Papers.«arxiv-2504.16794».spectralSplitStress_nonpos_quadratic`:
  spectral energy and stress splitting with orthonormal-frame recovery and non-tensile traction.
- `Papers.«arxiv-2504.16794».volDevSplitEnergyNeg`,
  `Papers.«arxiv-2504.16794».volDevSplitEnergyPos`,
  `Papers.«arxiv-2504.16794».volDevSplitEnergy_decomp`,
  `Papers.«arxiv-2504.16794».volDevSplitStress`,
  `Papers.«arxiv-2504.16794».volDevSplitStressPos`,
  `Papers.«arxiv-2504.16794».volDevSplitStressPos_add_neg`,
  `Papers.«arxiv-2504.16794».volDevSplitStress_nonpos_quadratic`:
  volumetric-deviatoric energy and stress splitting via `Elasticity.deviatoric`.
-/

public section

namespace Papers.arxiv_2504_16794

open Matrix MeasureTheory

/-! ### Elastic Moduli and Macaulay Brackets -/

/-- Three-dimensional isotropic bulk modulus `κ = λ + 2 μ / 3` in terms of Lamé moduli `λ, μ`. -/
noncomputable def bulkModulus (lam mu : ℝ) : ℝ := lam + 2 * mu / 3

theorem bulkModulus_def (lam mu : ℝ) : bulkModulus lam mu = lam + 2 * mu / 3 := by rfl

/-- Three-dimensional isotropic Poisson's ratio `ν = λ / (2 (λ + μ))`. -/
noncomputable def poissonRatio (lam mu : ℝ) : ℝ := lam / (2 * (lam + mu))

theorem poissonRatio_def (lam mu : ℝ) : poissonRatio lam mu = lam / (2 * (lam + mu)) := by rfl

/-- For positive shear modulus `μ > 0` and positive bulk modulus `3 λ + 2 μ > 0`, Poisson's ratio
is strictly positive if and only if the first Lamé modulus `λ` is strictly positive. -/
theorem poissonRatio_pos_iff {lam mu : ℝ} (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    0 < poissonRatio lam mu ↔ 0 < lam := by
  have hden : 0 < 2 * (lam + mu) := by linarith
  rw [poissonRatio_def, div_pos_iff_of_pos_right hden]

/-- For positive shear modulus `μ > 0` and positive bulk modulus `3 λ + 2 μ > 0`, Poisson's ratio
is strictly negative if and only if the first Lamé modulus `λ` is strictly negative. -/
theorem poissonRatio_neg_iff {lam mu : ℝ} (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    poissonRatio lam mu < 0 ↔ lam < 0 := by
  have hden : 0 < 2 * (lam + mu) := by linarith
  rw [poissonRatio_def, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · exact hneg
  · intro hlam
    exact Or.inr ⟨hlam, hden⟩

/-- For positive shear modulus `μ > 0` and positive bulk modulus `3 λ + 2 μ > 0`, Poisson's ratio
vanishes if and only if `λ = 0`. -/
theorem poissonRatio_eq_zero_iff {lam mu : ℝ} (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    poissonRatio lam mu = 0 ↔ lam = 0 := by
  have hden : 2 * (lam + mu) ≠ 0 := by linarith
  rw [poissonRatio_def, div_eq_zero_iff, or_iff_left hden]

/-- Positive Macaulay bracket `⟨x⟩₊ = max 0 x`. -/
def macaulayPos (x : ℝ) : ℝ := max 0 x

theorem macaulayPos_def (x : ℝ) : macaulayPos x = max 0 x := by rfl

/-- Negative Macaulay bracket `⟨x⟩₋ = min 0 x`. -/
def macaulayNeg (x : ℝ) : ℝ := min 0 x

theorem macaulayNeg_def (x : ℝ) : macaulayNeg x = min 0 x := by rfl

/-- Additive decomposition `⟨x⟩₊ + ⟨x⟩₋ = x`. -/
@[simp]
theorem macaulayPos_add_macaulayNeg (x : ℝ) : macaulayPos x + macaulayNeg x = x := by
  unfold macaulayPos macaulayNeg
  rcases le_total 0 x with hx | hx
  · simp [max_eq_right hx, min_eq_left hx]
  · simp [max_eq_left hx, min_eq_right hx]

/-- Orthogonality of positive and negative Macaulay brackets `⟨x⟩₊ * ⟨x⟩₋ = 0`. -/
@[simp]
theorem macaulayPos_mul_macaulayNeg (x : ℝ) : macaulayPos x * macaulayNeg x = 0 := by
  unfold macaulayPos macaulayNeg
  rcases le_total 0 x with hx | hx
  · simp [min_eq_left hx]
  · simp [max_eq_left hx]

/-- Quadratic partition `⟨x⟩₊ ^ 2 + ⟨x⟩₋ ^ 2 = x ^ 2`. -/
theorem macaulayPos_sq_add_macaulayNeg_sq (x : ℝ) :
    macaulayPos x ^ 2 + macaulayNeg x ^ 2 = x ^ 2 := by
  have h1 := macaulayPos_add_macaulayNeg x
  have h2 := macaulayPos_mul_macaulayNeg x
  linear_combination (macaulayPos x + macaulayNeg x + x) * h1 - 2 * h2

/-! ### Standard Basis, Rank-One Outer Products, and Isotropic Linear Elasticity -/

/-- First standard unit vector `e₁` in `ℝ³`. -/
def e1 : Fin 3 → ℝ := Pi.single 0 1

/-- Second standard unit vector `e₂` in `ℝ³`. -/
def e2 : Fin 3 → ℝ := Pi.single 1 1

/-- Third standard unit vector `e₃` in `ℝ³`. -/
def e3 : Fin 3 → ℝ := Pi.single 2 1

theorem e1_def : e1 = Pi.single 0 1 := by rfl

theorem e2_def : e2 = Pi.single 1 1 := by rfl

theorem e3_def : e3 = Pi.single 2 1 := by rfl

@[simp]
theorem e1_apply (i : Fin 3) : e1 i = Pi.single (M := fun _ ↦ ℝ) 0 1 i := by rfl

@[simp]
theorem e2_apply (i : Fin 3) : e2 i = Pi.single (M := fun _ ↦ ℝ) 1 1 i := by rfl

@[simp]
theorem e3_apply (i : Fin 3) : e3 i = Pi.single (M := fun _ ↦ ℝ) 2 1 i := by rfl

/-- Rank-one tensor product `u ⊗ v` represented as the `3 × 3` matrix `(u ⊗ v) i j = u i * v j`. -/
def vecOuter (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec u v

theorem vecOuter_def (u v : Fin 3 → ℝ) : vecOuter u v = Matrix.vecMulVec u v := by rfl

@[simp]
theorem vecOuter_apply (u v : Fin 3 → ℝ) (i j : Fin 3) : vecOuter u v i j = u i * v j := by rfl

/-- Isotropic linear elastic strain energy density
`W(ε) = (1 / 2) λ (tr ε)² + μ tr(ε²)` on `3 × 3` strain tensors. -/
noncomputable def isotropicStrainEnergy (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2) * lam * ε.trace ^ 2 + mu * (ε * ε).trace

theorem isotropicStrainEnergy_def (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicStrainEnergy lam mu ε = (1 / 2) * lam * ε.trace ^ 2 + mu * (ε * ε).trace := by rfl

/-- Isotropic Hooke's law Cauchy stress tensor `σ(ε) = λ (tr ε) I + 2 μ ε`. -/
noncomputable def isotropicStress (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (lam * ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * mu) • ε

theorem isotropicStress_def (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicStress lam mu ε =
      (lam * ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * mu) • ε := by rfl

/-- On symmetric strain tensors `ε`, isotropic Hooke's law coincides with contraction against the
fourth-order isotropic elasticity stiffness tensor `Elasticity.isotropicElasticity κ μ` with
bulk modulus `κ = bulkModulus lam mu`. -/
theorem isotropicStress_eq_applyMatrix_isotropicElasticity (lam mu : ℝ)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    isotropicStress lam mu ε =
      Elasticity.applyMatrix (Elasticity.isotropicElasticity (bulkModulus lam mu) mu) ε := by
  rw [Elasticity.isotropicElasticity_def,
    Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hε, Elasticity.deviatoric_def]
  ext i j
  simp [isotropicStress_def, bulkModulus_def]
  ring

/-- Small-strain isotropic Cauchy stress on any gradient matrix `H` via the canonical symmetric
infinitesimal strain tensor `Matrix.infinitesimalStrain H` matches `Elasticity.isotropicElasticity`.
-/
theorem isotropicStress_infinitesimalStrain (lam mu : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicStress lam mu (Matrix.infinitesimalStrain H) =
      Elasticity.applyMatrix (Elasticity.isotropicElasticity (bulkModulus lam mu) mu)
        (Matrix.infinitesimalStrain H) :=
  isotropicStress_eq_applyMatrix_isotropicElasticity lam mu (Matrix.isSymm_infinitesimalStrain H)

/-! ### Phase-Field Fracture Energy Functionals -/

/-- Regularized Ambrosio–Tortorelli phase-field fracture energy functional
`E[y, φ] = ∫_Ω (φ² W(∇y) + G_c ((1 - φ)² / (4 ε) + ε |∇φ|²)) dΩ` using the canonical deformation
gradient `Matrix.deformationMatrix y x`. -/
noncomputable def ambrosioTortorelliEnergy
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x in Ω,
    (phi x ^ 2 * W (Matrix.deformationMatrix y x) +
      gc * ((1 - phi x) ^ 2 / (4 * eps) + eps * ‖fderiv ℝ phi x‖ ^ 2))

theorem ambrosioTortorelliEnergy_def
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ambrosioTortorelliEnergy Ω W gc eps y phi =
      ∫ x in Ω,
        (phi x ^ 2 * W (Matrix.deformationMatrix y x) +
          gc * ((1 - phi x) ^ 2 / (4 * eps) + eps * ‖fderiv ℝ phi x‖ ^ 2)) := by rfl

/-- In the undamaged limit `φ ≡ 1`, the Ambrosio–Tortorelli functional reduces to the intact
bulk elastic energy integral `∫_Ω W(∇y) dΩ`. -/
theorem ambrosioTortorelliEnergy_one_phi
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ambrosioTortorelliEnergy Ω W gc eps y (fun _ ↦ 1) =
      ∫ x in Ω, W (Matrix.deformationMatrix y x) := by
  have hint :
      (fun x ↦
        (1 : ℝ) ^ 2 * W (Matrix.deformationMatrix y x) +
          gc * ((1 - (1 : ℝ)) ^ 2 / (4 * eps) +
            eps * ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x‖ ^ 2)) =
        fun x ↦ W (Matrix.deformationMatrix y x) := by
    funext x
    simp
  rw [ambrosioTortorelliEnergy_def, hint]

/-- In the completely fractured limit `φ ≡ 0`, the Ambrosio–Tortorelli functional collapses to the
pure surface-regularization term `(G_c / (4 ε)) * Vol(Ω)`. -/
theorem ambrosioTortorelliEnergy_zero_phi
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ambrosioTortorelliEnergy Ω W gc eps y (fun _ ↦ 0) =
      volume.real Ω * (gc / (4 * eps)) := by
  have hint :
      (fun x ↦
        (0 : ℝ) ^ 2 * W (Matrix.deformationMatrix y x) +
          gc * ((1 - (0 : ℝ)) ^ 2 / (4 * eps) +
            eps * ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x‖ ^ 2)) =
        fun _ ↦ gc / (4 * eps) := by
    funext x
    simp
    ring
  rw [ambrosioTortorelliEnergy_def, hint, setIntegral_const, smul_eq_mul]

/-- Crack-orientation-dependent phase-field fracture energy functional
`E[y, φ] = ∫_Ω (φ² W(∇y) + (1 - φ²) W_d(∇y, d) + G_c ((1 - φ)² / (2 ε) + (ε / 2) |∇φ|²)) dΩ`
incorporating the effective crack-face contact energy density `W_d` on the deformation gradient
`Matrix.deformationMatrix y x`. -/
noncomputable def crackContactEnergy
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Wd : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (d : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) : ℝ :=
  ∫ x in Ω,
    (phi x ^ 2 * W (Matrix.deformationMatrix y x) +
      (1 - phi x ^ 2) * Wd (Matrix.deformationMatrix y x) (d x) +
      gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2))

theorem crackContactEnergy_def
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Wd : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (d : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :
    crackContactEnergy Ω W Wd gc eps y phi d =
      ∫ x in Ω,
        (phi x ^ 2 * W (Matrix.deformationMatrix y x) +
          (1 - phi x ^ 2) * Wd (Matrix.deformationMatrix y x) (d x) +
          gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2)) := by rfl

/-- In the undamaged limit `φ ≡ 1`, the crack-face contact functional reduces to the intact
bulk elastic strain energy integral `∫_Ω W(∇y) dΩ`. -/
theorem crackContactEnergy_one_phi
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Wd : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (d : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :
    crackContactEnergy Ω W Wd gc eps y (fun _ ↦ 1) d =
      ∫ x in Ω, W (Matrix.deformationMatrix y x) := by
  have hint :
      (fun x ↦
        (1 : ℝ) ^ 2 * W (Matrix.deformationMatrix y x) +
          (1 - (1 : ℝ) ^ 2) * Wd (Matrix.deformationMatrix y x) (d x) +
          gc * ((1 - (1 : ℝ)) ^ 2 / (2 * eps) +
            (eps / 2) * ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x‖ ^ 2)) =
        fun x ↦ W (Matrix.deformationMatrix y x) := by
    funext x
    simp
  rw [crackContactEnergy_def, hint]

/-- In the completely fractured limit `φ ≡ 0`, the crack-face contact functional reduces to the
effective crack energy integral `∫_Ω (W_d(∇y, d) + G_c / (2 ε)) dΩ`. -/
theorem crackContactEnergy_zero_phi
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Wd : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (d : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :
    crackContactEnergy Ω W Wd gc eps y (fun _ ↦ 0) d =
      ∫ x in Ω, (Wd (Matrix.deformationMatrix y x) (d x) + gc / (2 * eps)) := by
  have hint :
      (fun x ↦
        (0 : ℝ) ^ 2 * W (Matrix.deformationMatrix y x) +
          (1 - (0 : ℝ) ^ 2) * Wd (Matrix.deformationMatrix y x) (d x) +
          gc * ((1 - (0 : ℝ)) ^ 2 / (2 * eps) +
            (eps / 2) * ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x‖ ^ 2)) =
        fun x ↦ Wd (Matrix.deformationMatrix y x) (d x) + gc / (2 * eps) := by
    funext x
    simp
    ring
  rw [crackContactEnergy_def, hint]

/-- When crack faces contact and `W_d` equals the intact energy density `W` (modes (c)–(e)), the
elastic energy contribution reduces identically to `W(∇y)` for every phase field `φ`. -/
theorem crackContactEnergy_contact_mode
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (d : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :
    crackContactEnergy Ω W (fun H _ ↦ W H) gc eps y phi d =
      ∫ x in Ω,
        (W (Matrix.deformationMatrix y x) +
          gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2)) := by
  have hint :
      (fun x ↦
        phi x ^ 2 * W (Matrix.deformationMatrix y x) +
          (1 - phi x ^ 2) * W (Matrix.deformationMatrix y x) +
          gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2)) =
        fun x ↦
          W (Matrix.deformationMatrix y x) +
            gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2) := by
    funext x
    ring
  rw [crackContactEnergy_def, hint]

/-- When crack faces open or slide past each other and `W_d = 0` (modes (a)–(b)), the elastic energy
density carries purely the degraded bulk energy `φ² W(∇y)`. -/
theorem crackContactEnergy_open_or_slide_mode
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (gc eps : ℝ) (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (d : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :
    crackContactEnergy Ω W (fun _ _ ↦ 0) gc eps y phi d =
      ∫ x in Ω,
        (phi x ^ 2 * W (Matrix.deformationMatrix y x) +
          gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2)) := by
  have hint :
      (fun x ↦
        phi x ^ 2 * W (Matrix.deformationMatrix y x) + (1 - phi x ^ 2) * 0 +
          gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2)) =
        fun x ↦
          phi x ^ 2 * W (Matrix.deformationMatrix y x) +
            gc * ((1 - phi x) ^ 2 / (2 * eps) + (eps / 2) * ‖fderiv ℝ phi x‖ ^ 2) := by
    funext x
    ring
  rw [crackContactEnergy_def, hint]

/-! ### Spectral Energy and Stress Decomposition -/

/-- Tensile spectral strain energy density
`ψ₀⁺ = (1 / 2) λ ⟨ε₁ + ε₂ + ε₃⟩₊² + μ (⟨ε₁⟩₊² + ⟨ε₂⟩₊² + ⟨ε₃⟩₊²)`. -/
noncomputable def spectralSplitEnergyPos (lam mu e1 e2 e3 : ℝ) : ℝ :=
  (1 / 2) * lam * macaulayPos (e1 + e2 + e3) ^ 2 +
    mu * (macaulayPos e1 ^ 2 + macaulayPos e2 ^ 2 + macaulayPos e3 ^ 2)

theorem spectralSplitEnergyPos_def (lam mu e1 e2 e3 : ℝ) :
    spectralSplitEnergyPos lam mu e1 e2 e3 =
      (1 / 2) * lam * macaulayPos (e1 + e2 + e3) ^ 2 +
        mu * (macaulayPos e1 ^ 2 + macaulayPos e2 ^ 2 + macaulayPos e3 ^ 2) := by rfl

/-- Compressive spectral strain energy density
`ψ₀⁻ = (1 / 2) λ ⟨ε₁ + ε₂ + ε₃⟩₋² + μ (⟨ε₁⟩₋² + ⟨ε₂⟩₋² + ⟨ε₃⟩₋²)`. -/
noncomputable def spectralSplitEnergyNeg (lam mu e1 e2 e3 : ℝ) : ℝ :=
  (1 / 2) * lam * macaulayNeg (e1 + e2 + e3) ^ 2 +
    mu * (macaulayNeg e1 ^ 2 + macaulayNeg e2 ^ 2 + macaulayNeg e3 ^ 2)

theorem spectralSplitEnergyNeg_def (lam mu e1 e2 e3 : ℝ) :
    spectralSplitEnergyNeg lam mu e1 e2 e3 =
      (1 / 2) * lam * macaulayNeg (e1 + e2 + e3) ^ 2 +
        mu * (macaulayNeg e1 ^ 2 + macaulayNeg e2 ^ 2 + macaulayNeg e3 ^ 2) := by rfl

/-- Exact additive partition `ψ₀⁺ + ψ₀⁻ = (1 / 2) λ (ε₁ + ε₂ + ε₃)² + μ (ε₁² + ε₂² + ε₃²)`. -/
theorem spectralSplitEnergyPos_add_neg (lam mu e1 e2 e3 : ℝ) :
    spectralSplitEnergyPos lam mu e1 e2 e3 + spectralSplitEnergyNeg lam mu e1 e2 e3 =
      (1 / 2) * lam * (e1 + e2 + e3) ^ 2 + mu * (e1 ^ 2 + e2 ^ 2 + e3 ^ 2) := by
  rw [spectralSplitEnergyPos_def, spectralSplitEnergyNeg_def]
  have hs := macaulayPos_sq_add_macaulayNeg_sq (e1 + e2 + e3)
  have h1 := macaulayPos_sq_add_macaulayNeg_sq e1
  have h2 := macaulayPos_sq_add_macaulayNeg_sq e2
  have h3 := macaulayPos_sq_add_macaulayNeg_sq e3
  linear_combination (1 / 2) * lam * hs + mu * (h1 + h2 + h3)

/-- Orthonormal spectral frame bridge: for `ε = ∑ a, e a • n a ⊗ n a` with `(n a)_{a=1}^3`
orthonormal in `ℝ³`, the spectral split energies sum to `isotropicStrainEnergy lam mu ε`. -/
theorem spectralSplitEnergyPos_add_neg_eq_isotropicStrainEnergy (lam mu : ℝ) (e : Fin 3 → ℝ)
    (n : Fin 3 → Fin 3 → ℝ) (hn : Orthonormal ℝ (fun a ↦ WithLp.toLp 2 (n a))) :
    spectralSplitEnergyPos lam mu (e 0) (e 1) (e 2) +
        spectralSplitEnergyNeg lam mu (e 0) (e 1) (e 2) =
      isotropicStrainEnergy lam mu (∑ a : Fin 3, e a • vecOuter (n a) (n a)) := by
  have horth : ∀ a b : Fin 3, ∑ i : Fin 3, n a i * n b i = if a = b then 1 else 0 := by
    intro a b
    have hinner := orthonormal_iff_ite.mp hn a b
    simpa [PiLp.inner_apply, mul_comm] using hinner
  have houter_mul :
      ∀ a b : Fin 3, vecOuter (n a) (n a) * vecOuter (n b) (n b) =
        if a = b then vecOuter (n a) (n a) else 0 := by
    intro a b
    ext i j
    have hsum : (∑ k : Fin 3, n a i * n a k * (n b k * n b j)) =
        n a i * (∑ k : Fin 3, n a k * n b k) * n b j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp only [Matrix.mul_apply, vecOuter_apply, hsum, horth a b]
    split_ifs with hab <;> simp [hab]
  have houter_trace : ∀ a : Fin 3, (vecOuter (n a) (n a)).trace = 1 := by
    intro a
    simpa [Matrix.trace, Matrix.diag, vecOuter_apply] using horth a a
  have htr : (∑ a : Fin 3, e a • vecOuter (n a) (n a)).trace = e 0 + e 1 + e 2 := by
    rw [trace_sum]
    simp only [trace_smul, smul_eq_mul, houter_trace, mul_one, Fin.sum_univ_three, add_assoc]
  have hsq_tr :
      ((∑ a : Fin 3, e a • vecOuter (n a) (n a)) *
        (∑ b : Fin 3, e b • vecOuter (n b) (n b))).trace =
      e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 := by
    rw [Finset.sum_mul, trace_sum]
    have hrow :
        ∀ a : Fin 3,
          (e a • vecOuter (n a) (n a) * ∑ b : Fin 3, e b • vecOuter (n b) (n b)).trace =
            e a ^ 2 := by
      intro a
      rw [Finset.mul_sum, trace_sum, Finset.sum_eq_single a]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, houter_mul a a]
        simp [houter_trace, sq]
      · intro b _ hba
        rw [Matrix.smul_mul, Matrix.mul_smul, houter_mul a b]
        simp [hba.symm]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [Finset.sum_congr rfl fun a _ ↦ hrow a]
    simp only [Fin.sum_univ_three, add_assoc]
  rw [isotropicStrainEnergy_def, htr, hsq_tr, spectralSplitEnergyPos_add_neg]

/-- Damaged-region Cauchy stress tensor under spectral splitting:
`σ_split = ∑_{a=1}^3 (λ ⟨ε₁ + ε₂ + ε₃⟩₋ + 2 μ ⟨ε_a⟩₋) n_a ⊗ n_a`. -/
def spectralSplitStress (lam mu : ℝ) (e : Fin 3 → ℝ) (n : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 3,
    (lam * macaulayNeg (∑ b : Fin 3, e b) + 2 * mu * macaulayNeg (e a)) •
      vecOuter (n a) (n a)

theorem spectralSplitStress_def (lam mu : ℝ) (e : Fin 3 → ℝ) (n : Fin 3 → Fin 3 → ℝ) :
    spectralSplitStress lam mu e n =
      ∑ a : Fin 3,
        (lam * macaulayNeg (∑ b : Fin 3, e b) + 2 * mu * macaulayNeg (e a)) •
          vecOuter (n a) (n a) := by rfl

/-- Non-tensile traction property: for nonnegative Lamé moduli `0 ≤ λ` and `0 ≤ μ`, the
spectral-split damaged stress tensor induces non-positive normal traction `vᵀ σ_split v ≤ 0` along
every direction `v : Fin 3 → ℝ`. -/
theorem spectralSplitStress_nonpos_quadratic {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (e : Fin 3 → ℝ) (n : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    dotProduct v (spectralSplitStress lam mu e n *ᵥ v) ≤ 0 := by
  have hquad_outer :
      ∀ a : Fin 3, dotProduct v (vecOuter (n a) (n a) *ᵥ v) = (dotProduct (n a) v) ^ 2 := by
    intro a
    simp only [dotProduct, Matrix.mulVec, vecOuter_apply, sq]
    calc
      ∑ i : Fin 3, v i * ∑ j : Fin 3, n a i * n a j * v j
          = ∑ i : Fin 3, ∑ j : Fin 3, (n a i * v i) * (n a j * v j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      _ = (∑ i : Fin 3, n a i * v i) * (∑ j : Fin 3, n a j * v j) :=
            (Finset.sum_mul_sum _ _ _ _).symm
  have hterm :
      ∀ a : Fin 3,
        (lam * macaulayNeg (∑ b : Fin 3, e b) + 2 * mu * macaulayNeg (e a)) *
          (dotProduct (n a) v) ^ 2 ≤ 0 := by
    intro a
    have hcoeff :
        lam * macaulayNeg (∑ b : Fin 3, e b) + 2 * mu * macaulayNeg (e a) ≤ 0 := by
      have hs : macaulayNeg (∑ b : Fin 3, e b) ≤ 0 := min_le_left _ _
      have ha : macaulayNeg (e a) ≤ 0 := min_le_left _ _
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
  rw [spectralSplitStress_def]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    hquad_outer]
  exact Finset.sum_nonpos fun a _ ↦ hterm a

/-- Tensile Cauchy stress tensor under spectral splitting:
`σ⁺ = ∑_{a=1}^3 (λ ⟨ε₁ + ε₂ + ε₃⟩₊ + 2 μ ⟨ε_a⟩₊) n_a ⊗ n_a`. -/
def spectralSplitStressPos (lam mu : ℝ) (e : Fin 3 → ℝ) (n : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 3,
    (lam * macaulayPos (∑ b : Fin 3, e b) + 2 * mu * macaulayPos (e a)) •
      vecOuter (n a) (n a)

theorem spectralSplitStressPos_def (lam mu : ℝ) (e : Fin 3 → ℝ) (n : Fin 3 → Fin 3 → ℝ) :
    spectralSplitStressPos lam mu e n =
      ∑ a : Fin 3,
        (lam * macaulayPos (∑ b : Fin 3, e b) + 2 * mu * macaulayPos (e a)) •
          vecOuter (n a) (n a) := by rfl

/-- Additive stress recovery `σ⁺ + σ_split = σ(∑_a ε_a n_a ⊗ n_a)` whenever `(n_a)_{a=1}^3` is an
orthonormal frame in `ℝ³`. -/
theorem spectralSplitStressPos_add_neg (lam mu : ℝ) (e : Fin 3 → ℝ) (n : Fin 3 → Fin 3 → ℝ)
    (hn : Orthonormal ℝ (fun a ↦ WithLp.toLp 2 (n a))) :
    spectralSplitStressPos lam mu e n + spectralSplitStress lam mu e n =
      isotropicStress lam mu (∑ a : Fin 3, e a • vecOuter (n a) (n a)) := by
  have horth : ∀ a b : Fin 3, ∑ i : Fin 3, n a i * n b i = if a = b then 1 else 0 := by
    intro a b
    have hinner := orthonormal_iff_ite.mp hn a b
    simpa [PiLp.inner_apply, mul_comm] using hinner
  have hsum_outer : ∑ a : Fin 3, vecOuter (n a) (n a) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have hgram :
        (Matrix.of fun a k ↦ n a k)ᵀ * (Matrix.of fun a k ↦ n a k) =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [← mul_eq_one_comm]
      ext a b
      simp [Matrix.mul_apply, Matrix.one_apply, horth a b]
    simpa [Matrix.sum_apply, vecOuter_apply, Matrix.mul_apply, mul_comm] using
      congr_fun (congr_fun hgram i) j
  have htr : (∑ a : Fin 3, e a • vecOuter (n a) (n a)).trace = ∑ b : Fin 3, e b := by
    simp only [trace_sum, trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hna : (vecOuter (n a) (n a)).trace = 1 := by
      simpa [Matrix.trace, Matrix.diag, vecOuter_apply] using horth a a
    rw [hna, mul_one]
  rw [isotropicStress_def, htr, ← hsum_outer, spectralSplitStressPos_def, spectralSplitStress_def]
  rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_smul, ← add_smul]
  congr 1
  have hs := macaulayPos_add_macaulayNeg (∑ b : Fin 3, e b)
  have ha := macaulayPos_add_macaulayNeg (e a)
  linear_combination lam * hs + 2 * mu * ha

/-! ### Volumetric-Deviatoric (VolDev) Energy and Stress Decomposition -/

/-- Damaged-region volumetric-deviatoric energy density `(1 / 2) κ ⟨tr ε⟩₋²` retaining only
compressive hydrostatic energy. -/
noncomputable def volDevSplitEnergyNeg (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2) * bulkModulus lam mu * macaulayNeg ε.trace ^ 2

theorem volDevSplitEnergyNeg_def (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    volDevSplitEnergyNeg lam mu ε =
      (1 / 2) * bulkModulus lam mu * macaulayNeg ε.trace ^ 2 := by rfl

/-- Tensile and deviatoric energy density `(1 / 2) κ ⟨tr ε⟩₊² + μ |ε_D|²` using the canonical
deviatoric strain `Elasticity.deviatoric ε`. -/
noncomputable def volDevSplitEnergyPos (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2) * bulkModulus lam mu * macaulayPos ε.trace ^ 2 +
    mu * (Elasticity.deviatoric ε * Elasticity.deviatoric ε).trace

theorem volDevSplitEnergyPos_def (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    volDevSplitEnergyPos lam mu ε =
      (1 / 2) * bulkModulus lam mu * macaulayPos ε.trace ^ 2 +
        mu * (Elasticity.deviatoric ε * Elasticity.deviatoric ε).trace := by rfl

/-- Orthogonal volumetric-deviatoric energy decomposition: on any `3 × 3` strain tensor `ε`,
`volDevSplitEnergyNeg lam mu ε + volDevSplitEnergyPos lam mu ε = isotropicStrainEnergy lam mu ε`.
-/
theorem volDevSplitEnergy_decomp (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    volDevSplitEnergyNeg lam mu ε + volDevSplitEnergyPos lam mu ε =
      isotropicStrainEnergy lam mu ε := by
  have hdev_sq : (Elasticity.deviatoric ε * Elasticity.deviatoric ε).trace =
      (ε * ε).trace - (1 / 3 : ℝ) * ε.trace ^ 2 := by
    rw [Elasticity.deviatoric_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, trace_sub, trace_smul, trace_one, smul_eq_mul]
    ring
  rw [volDevSplitEnergyNeg_def, volDevSplitEnergyPos_def, isotropicStrainEnergy_def,
    bulkModulus_def, hdev_sq]
  have htr := macaulayPos_sq_add_macaulayNeg_sq ε.trace
  linear_combination (1 / 2) * (lam + 2 * mu / 3) * htr

/-- Damaged-region Cauchy stress tensor under volumetric-deviatoric splitting:
`σ_split = (κ ⟨tr ε⟩₋) I`. -/
noncomputable def volDevSplitStress (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (bulkModulus lam mu * macaulayNeg ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem volDevSplitStress_def (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    volDevSplitStress lam mu ε =
      (bulkModulus lam mu * macaulayNeg ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Non-tensile traction property for VolDev splitting: whenever the bulk modulus is nonnegative
(`0 ≤ 3 λ + 2 μ`, covering auxetic as well as standard isotropic materials), `vᵀ σ_split v ≤ 0`
in every direction `v : Fin 3 → ℝ`. -/
theorem volDevSplitStress_nonpos_quadratic {lam mu : ℝ} (hbulk : 0 ≤ 3 * lam + 2 * mu)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    dotProduct v (volDevSplitStress lam mu ε *ᵥ v) ≤ 0 := by
  have hkappa : 0 ≤ bulkModulus lam mu := by
    rw [bulkModulus_def]
    linarith
  have hneg : macaulayNeg ε.trace ≤ 0 := min_le_left _ _
  have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  rw [volDevSplitStress_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hkappa hneg) hvv

/-- Tensile and deviatoric Cauchy stress tensor under volumetric-deviatoric splitting:
`σ⁺ = (κ ⟨tr ε⟩₊) I + 2 μ ε_D`. -/
noncomputable def volDevSplitStressPos (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (bulkModulus lam mu * macaulayPos ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (2 * mu) • Elasticity.deviatoric ε

theorem volDevSplitStressPos_def (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    volDevSplitStressPos lam mu ε =
      (bulkModulus lam mu * macaulayPos ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 * mu) • Elasticity.deviatoric ε := by rfl

/-- Additive stress recovery `σ⁺ + σ_split = σ(ε)` under volumetric-deviatoric splitting. -/
theorem volDevSplitStressPos_add_neg (lam mu : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    volDevSplitStressPos lam mu ε + volDevSplitStress lam mu ε =
      isotropicStress lam mu ε := by
  rw [volDevSplitStressPos_def, volDevSplitStress_def, Elasticity.deviatoric_def]
  ext i j
  have htr := macaulayPos_add_macaulayNeg ε.trace
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    isotropicStress_def, bulkModulus_def, Fintype.card_fin]
  norm_num
  linear_combination (lam + 2 * mu / 3) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * htr

end Papers.arxiv_2504_16794
