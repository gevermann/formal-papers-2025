module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.FlattenedMHD

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Constant-Coefficient 3D Linearized MHD and Second-Order Wave-Jump System

This module formalizes the constant-coefficient 3D linearized compressible MHD system, linearized
Rankine–Hugoniot/Kelvin–Helmholtz jump conditions, and second-order 3D front and pressure-magnetic
wave-jump system (`(2.1)`–`(2.8)`) from Subsection 2.1 of Binqiang Xie, Yueyang Feng, and Ying
Zhang, *"The stability of current vortex sheets with transverse magnetic field"*,
`arXiv:2504.18303v1`, under standard Lean axioms.

## Main declarations

- **Rectilinear current-vortex sheet in flattened coordinates (`(2.1)`–`(2.4)` & Remark 2.1)**:
  `flatteningPullback_zero_front`, `RectilinearConfig.logSoundSpeedSq_ofPolytropic`,
  `RectilinearConfig.isFlattenedMHDSolutionOn_upper`,
  `RectilinearConfig.isFlattenedMHDSolutionOn_lower`,
  `RectilinearConfig.satisfiesFlattenedKHBoundary`,
  `RectilinearConfig.flattenedPullback_const_state`.
- **Constant-coefficient 3D linearized MHD and jump conditions (`(2.5)`–`(2.8)`)**:
  `spatialLaplacian`, `spatialLaplacian_xz`, `linearConvectiveOp`, `IsLinearizedMHDBulk3D`,
  `IsForcedLinearizedMHDBulk3D`, `SatisfiesLinearizedJump3D`, `SatisfiesLinearizedFrontEq3D`,
  `IsLinearizedWaveJump3D`, `linearizedJump3D_vel_jump_of_kinematic`,
  `first_variation_flattenedKHBoundary`, `linearized_wave_jump_3d_forced`,
  `linearized_front_and_wave_jump_3d`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 2.1, Equations `(2.1)`–`(2.4)` and Remark 2.1 (lines 539–571):
  `flatteningPullback_zero_front`, `RectilinearConfig.flattenedPullback_const_state`,
  `RectilinearConfig.isFlattenedMHDSolutionOn_upper`,
  `RectilinearConfig.isFlattenedMHDSolutionOn_lower`,
  `RectilinearConfig.satisfiesFlattenedKHBoundary`.
- Equations `(2.5)`–`(2.8)` and first-variation derivation (lines 572–620):
  `IsLinearizedMHDBulk3D`, `IsForcedLinearizedMHDBulk3D`, `SatisfiesLinearizedJump3D`,
  `linearizedJump3D_vel_jump_of_kinematic`, `first_variation_flattenedKHBoundary`,
  `SatisfiesLinearizedFrontEq3D`, `IsLinearizedWaveJump3D`, `linearized_wave_jump_3d_forced`,
  `linearized_front_and_wave_jump_3d`.

## Formalization Notes

None in `(2.1)`–`(2.8)`. The $x_2$-independent 2D reduction `(2.10)`–`(2.12)` and exponentially
damped system `(3.5*)`–`(3.6*)` continue in `Papers/arxiv_2504_18303/TangentialReduction.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Filter Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_coord_sum3 (u v : E3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma norm_sq_eq_coord_sum3 (u : E3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord_sum3]; ring

/-! ### 1. Rectilinear Background State in Flattened Coordinates (`(2.1)`–`(2.4)`, Remark 2.1) -/

/-- Pulling back any space-time field across the flat interface $f = 0$ leaves it unchanged. -/
theorem flatteningPullback_zero_front {α : Type*} (χ : ℝ → ℝ) (a : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → α) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    flatteningPullback χ a 0 Φ t x = Φ t x := by
  rw [flatteningPullback_apply, flatteningMap_zero_front]

namespace RectilinearConfig

/-- For a polytropic `RectilinearConfig`, `logSoundSpeedSq γGas (log ρ₀) = c ^ 2`. -/
theorem logSoundSpeedSq_ofPolytropic (γGas ρ₀ v₁Pos B₂Pos B₂Neg : ℝ)
    (hγ : 1 ≤ γGas) (hρ₀ : 0 < ρ₀) (hB : |B₂Pos| = |B₂Neg|) :
    logSoundSpeedSq γGas
        (Real.log (ofPolytropic γGas ρ₀ v₁Pos B₂Pos B₂Neg hγ hρ₀ hB).ρ₀) =
      (ofPolytropic γGas ρ₀ v₁Pos B₂Pos B₂Neg hγ hρ₀ hB).c ^ 2 := by
  rw [ofPolytropic_ρ₀, ofPolytropic_c, soundSpeed_sq_eq_logSoundSpeedSq hγ hρ₀]

/-- Remark 2.1 (`(2.1)`–`(2.3)`): pulling back the Eulerian rectilinear constant states across
`f = 0` produces the identical constant states in flattened coordinates. -/
theorem flattenedPullback_const_state (cfg : RectilinearConfig) (χ : ℝ → ℝ) (a : ℝ) :
    flatteningPullback χ a 0 (fun _ _ ↦ Real.log cfg.ρ₀) = (fun _ _ ↦ Real.log cfg.ρ₀) ∧
    flatteningPullback χ a 0 (fun _ _ ↦ cfg.upperVelVec) = (fun _ _ ↦ cfg.upperVelVec) ∧
    flatteningPullback χ a 0 (fun _ _ ↦ cfg.lowerVelVec) = (fun _ _ ↦ cfg.lowerVelVec) ∧
    flatteningPullback χ a 0 (fun _ _ ↦ cfg.upperMagVec) = (fun _ _ ↦ cfg.upperMagVec) ∧
    flatteningPullback χ a 0 (fun _ _ ↦ cfg.lowerMagVec) = (fun _ _ ↦ cfg.lowerMagVec) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext t x <;> simp

/-- The upper constant rectilinear state solves `IsFlattenedMHDSolutionOn` on `upperHalfSpace`
with flat interface `f = 0`. -/
theorem isFlattenedMHDSolutionOn_upper (cfg : RectilinearConfig) (γGas : ℝ) (χ : ℝ → ℝ) (a : ℝ)
    (I : Set ℝ) :
    IsFlattenedMHDSolutionOn γGas (frontExtension χ a 0) I upperHalfSpace
      (fun _ _ ↦ Real.log cfg.ρ₀) (fun _ _ ↦ cfg.upperVelVec) (fun _ _ ↦ cfg.upperMagVec) := by
  rw [isFlattenedMHDSolutionOn_def]
  intro t _ x _
  refine ⟨by simp, ?_, by simp, by simp⟩
  simp

/-- The lower constant rectilinear state solves `IsFlattenedMHDSolutionOn` on `lowerHalfSpace`
with flat interface `f = 0`. -/
theorem isFlattenedMHDSolutionOn_lower (cfg : RectilinearConfig) (γGas : ℝ) (χ : ℝ → ℝ) (a : ℝ)
    (I : Set ℝ) :
    IsFlattenedMHDSolutionOn γGas (frontExtension χ a 0) I lowerHalfSpace
      (fun _ _ ↦ Real.log cfg.ρ₀) (fun _ _ ↦ cfg.lowerVelVec) (fun _ _ ↦ cfg.lowerMagVec) := by
  rw [isFlattenedMHDSolutionOn_def]
  intro t _ x _
  refine ⟨by simp, ?_, by simp, by simp⟩
  simp

/-- Every `RectilinearConfig` satisfies `SatisfiesFlattenedKHBoundary` across `f = 0`. -/
theorem satisfiesFlattenedKHBoundary (cfg : RectilinearConfig) (γGas : ℝ) (t : ℝ) :
    SatisfiesFlattenedKHBoundary γGas 0 t
      (fun _ _ ↦ Real.log cfg.ρ₀) (fun _ _ ↦ Real.log cfg.ρ₀)
      (fun _ _ ↦ cfg.upperVelVec) (fun _ _ ↦ cfg.lowerVelVec)
      (fun _ _ ↦ cfg.upperMagVec) (fun _ _ ↦ cfg.lowerMagVec) := by
  rw [satisfiesFlattenedKHBoundary_def]
  intro x _
  have hnorm : ‖cfg.upperMagVec‖ ^ 2 = ‖cfg.lowerMagVec‖ ^ 2 := by
    rw [norm_sq_eq_coord_sum3, norm_sq_eq_coord_sum3]
    simp [cfg.B₂Neg_sq_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [frontNormal_zero, inner_eq_coord_sum3]
  · simp [hnorm]
  · simp [frontNormal_zero, inner_eq_coord_sum3]
  · simp [frontNormal_zero, inner_eq_coord_sum3]
  · simp [frontNormal_zero, inner_eq_coord_sum3]

end RectilinearConfig

/-! ### 2. 3D Constant-Coefficient Linearized MHD and Jump Conditions (`(2.5)`–`(2.8)`) -/

/-- Three-dimensional spatial Laplacian $\Delta \varphi = \sum_{i=1}^3 \partial_i^2 \varphi$. -/
def spatialLaplacian (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, partialDeriv i (partialDeriv i φ) x

lemma spatialLaplacian_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian φ x = ∑ i : Fin 3, partialDeriv i (partialDeriv i φ) x := by
  unfold spatialLaplacian; rfl

@[simp, grind =]
lemma spatialLaplacian_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian φ x = ∑ i : Fin 3, partialDeriv i (partialDeriv i φ) x :=
  spatialLaplacian_def φ x

/-- Tangential-normal $(x_1, x_3)$ Laplacian $(\partial_{11}^2 + \partial_{33}^2)\varphi$. -/
def spatialLaplacian_xz (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  partialDeriv 0 (partialDeriv 0 φ) x + partialDeriv 2 (partialDeriv 2 φ) x

lemma spatialLaplacian_xz_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian_xz φ x =
      partialDeriv 0 (partialDeriv 0 φ) x + partialDeriv 2 (partialDeriv 2 φ) x := by
  unfold spatialLaplacian_xz; rfl

@[simp, grind =]
lemma spatialLaplacian_xz_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian_xz φ x =
      partialDeriv 0 (partialDeriv 0 φ) x + partialDeriv 2 (partialDeriv 2 φ) x :=
  spatialLaplacian_xz_def φ x

/-- Linearized convective derivative $(\partial_t + \dot{v}_1 \partial_1)\Phi$. -/
def linearConvectiveOp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v₁ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : G :=
  deriv (fun s ↦ Φ s x) t + v₁ • partialDeriv 0 (Φ t) x

lemma linearConvectiveOp_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v₁ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    linearConvectiveOp v₁ Φ t x = deriv (fun s ↦ Φ s x) t + v₁ • partialDeriv 0 (Φ t) x := by
  unfold linearConvectiveOp; rfl

@[simp, grind =]
lemma linearConvectiveOp_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v₁ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → G) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    linearConvectiveOp v₁ Φ t x = deriv (fun s ↦ Φ s x) t + v₁ • partialDeriv 0 (Φ t) x :=
  linearConvectiveOp_def v₁ Φ t x

/-- Interior constant-coefficient 3D linearized MHD equations in `(2.5)` on $I \times U$ around
background velocity $(\dot{v}_1, 0, 0)$ and transverse magnetic field $(0, \dot{B}_2, 0)$. -/
def IsLinearizedMHDBulk3D (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    linearConvectiveOp v₁ h t x + spatialDiv (v t) x = 0 ∧
    linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
      (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x =
        (B₂ / cfg.ρ₀) • partialDeriv 1 (B t) x ∧
    linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 =
      B₂ • partialDeriv 1 (v t) x ∧
    spatialDiv (B t) x = 0

lemma isLinearizedMHDBulk3D_def (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsLinearizedMHDBulk3D cfg v₁ B₂ I U h v B ↔
      ∀ t ∈ I, ∀ x ∈ U,
        linearConvectiveOp v₁ h t x + spatialDiv (v t) x = 0 ∧
        linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
          (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x =
            (B₂ / cfg.ρ₀) • partialDeriv 1 (B t) x ∧
        linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 =
          B₂ • partialDeriv 1 (v t) x ∧
        spatialDiv (B t) x = 0 := by
  unfold IsLinearizedMHDBulk3D; rfl

@[simp]
lemma isLinearizedMHDBulk3D_iff (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsLinearizedMHDBulk3D cfg v₁ B₂ I U h v B ↔
      ∀ t ∈ I, ∀ x ∈ U,
        linearConvectiveOp v₁ h t x + spatialDiv (v t) x = 0 ∧
        linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
          (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x =
            (B₂ / cfg.ρ₀) • partialDeriv 1 (B t) x ∧
        linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 =
          B₂ • partialDeriv 1 (v t) x ∧
        spatialDiv (B t) x = 0 :=
  isLinearizedMHDBulk3D_def cfg v₁ B₂ I U h v B

/-- Linearized kinematic and Rankine–Hugoniot/Kelvin–Helmholtz jump conditions on `flatInterface`
from `(2.5)` and `(2.6)`. -/
def SatisfiesLinearizedJump3D (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ flatInterface,
    let x' := tangentialProj x
    deriv (fun s ↦ f s x') t = vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
    deriv (fun s ↦ f s x') t = vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' ∧
    interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1)
      (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1) = 0 ∧
    interfaceJump (vPos t x 2) (vNeg t x 2) = 2 * cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
    BPos t x 2 - cfg.B₂Pos * tangentialPartial 1 (f t) x' = 0 ∧
    BNeg t x 2 - cfg.B₂Neg * tangentialPartial 1 (f t) x' = 0

lemma satisfiesLinearizedJump3D_def (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedJump3D cfg f t hPos hNeg vPos vNeg BPos BNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (fun s ↦ f s x') t = vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        deriv (fun s ↦ f s x') t = vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' ∧
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1) = 0 ∧
        interfaceJump (vPos t x 2) (vNeg t x 2) = 2 * cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        BPos t x 2 - cfg.B₂Pos * tangentialPartial 1 (f t) x' = 0 ∧
        BNeg t x 2 - cfg.B₂Neg * tangentialPartial 1 (f t) x' = 0 := by
  unfold SatisfiesLinearizedJump3D; rfl

@[simp]
lemma satisfiesLinearizedJump3D_iff (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedJump3D cfg f t hPos hNeg vPos vNeg BPos BNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (fun s ↦ f s x') t = vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        deriv (fun s ↦ f s x') t = vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' ∧
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1) = 0 ∧
        interfaceJump (vPos t x 2) (vNeg t x 2) = 2 * cfg.v₁Pos * tangentialPartial 0 (f t) x' ∧
        BPos t x 2 - cfg.B₂Pos * tangentialPartial 1 (f t) x' = 0 ∧
        BNeg t x 2 - cfg.B₂Neg * tangentialPartial 1 (f t) x' = 0 :=
  satisfiesLinearizedJump3D_def cfg f t hPos hNeg vPos vNeg BPos BNeg

/-- The normal-velocity jump condition `[v_3] = 2 \dot{v}_1^+ \partial_1 f` in `(2.6)` follows
algebraically from the two kinematic boundary conditions in `(2.5)` and
`\dot{v}_1^+ + \dot{v}_1^- = 0` (`(2.4)`). -/
theorem linearizedJump3D_vel_jump_of_kinematic (cfg : RectilinearConfig)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {vPos vNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hkinPos : deriv (fun s ↦ f s (tangentialProj x)) t =
      vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) (tangentialProj x))
    (hkinNeg : deriv (fun s ↦ f s (tangentialProj x)) t =
      vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) (tangentialProj x)) :
    interfaceJump (vPos t x 2) (vNeg t x 2) =
      2 * cfg.v₁Pos * tangentialPartial 0 (f t) (tangentialProj x) := by
  rw [interfaceJump_apply]
  have hv := cfg.v₁Neg_eq_neg
  rw [hv] at hkinNeg
  linarith

/-- First-variation linearization of the flattened Kelvin–Helmholtz boundary conditions around a
rectilinear current-vortex sheet (`main.tex` lines 583–599, deriving `(2.5)`–`(2.6)` on $\Gamma$):
differentiating `SatisfiesFlattenedKHBoundary` along $(\varepsilon f, \log\dot{\varrho} +
\varepsilon h^\pm, \dot{v}^\pm + \varepsilon v^\pm, \dot{B}^\pm + \varepsilon B^\pm)$ at
$\varepsilon = 0$ yields `SatisfiesLinearizedJump3D`. -/
theorem first_variation_flattenedKHBoundary {γGas : ℝ} (cfg : RectilinearConfig)
    (hc : cfg.c ^ 2 = logSoundSpeedSq γGas (Real.log cfg.ρ₀))
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hft : ∀ x', DifferentiableAt ℝ (fun s ↦ f s x') t)
    (hfx : ∀ x', DifferentiableAt ℝ (f t) x')
    (hKH : ∀ᶠ ε : ℝ in 𝓝 0, SatisfiesFlattenedKHBoundary γGas (fun s x' ↦ ε * f s x') t
      (fun s y ↦ Real.log cfg.ρ₀ + ε * hPos s y)
      (fun s y ↦ Real.log cfg.ρ₀ + ε * hNeg s y)
      (fun s y ↦ cfg.upperVelVec + ε • vPos s y)
      (fun s y ↦ cfg.lowerVelVec + ε • vNeg s y)
      (fun s y ↦ cfg.upperMagVec + ε • BPos s y)
      (fun s y ↦ cfg.lowerMagVec + ε • BNeg s y)) :
    SatisfiesLinearizedJump3D cfg f t hPos hNeg vPos vNeg BPos BNeg := by
  rw [satisfiesLinearizedJump3D_def]
  intro x hx
  set x' := tangentialProj x
  have hρne : cfg.ρ₀ ≠ 0 := cfg.hρ₀.ne'
  have hexp_c : Real.exp (Real.log cfg.ρ₀ * γGas) * γGas = cfg.ρ₀ * cfg.c ^ 2 := by
    rw [hc, logSoundSpeedSq_apply]
    calc Real.exp (Real.log cfg.ρ₀ * γGas) * γGas
        = Real.exp (Real.log cfg.ρ₀ + Real.log cfg.ρ₀ * (γGas - 1)) * γGas := by
          congr 2; ring
      _ = cfg.ρ₀ * (γGas * Real.exp (Real.log cfg.ρ₀ * (γGas - 1))) := by
          rw [Real.exp_add, Real.exp_log cfg.hρ₀]; ring
  have htp : ∀ (i : Fin 2) (ε : ℝ),
      tangentialPartial i (fun y ↦ ε * f t y) x' = ε * tangentialPartial i (f t) x' := by
    intro i ε
    have hline : HasDerivAt (fun s : ℝ ↦ x' + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x'
    have hf0 : HasFDerivAt (f t) (fderiv ℝ (f t) x')
        (x' + (0 : ℝ) • EuclideanSpace.single i 1) := by
      simpa using (hfx x').hasFDerivAt
    have hd1 : HasDerivAt (fun s : ℝ ↦ f t (x' + s • EuclideanSpace.single i 1))
        (fderiv ℝ (f t) x' (EuclideanSpace.single i 1)) 0 := hf0.comp_hasDerivAt 0 hline
    rw [tangentialPartial_def, tangentialPartial_def, (hd1.const_mul ε).deriv, hd1.deriv]
  have hdt : ∀ ε : ℝ, deriv (fun s ↦ ε * f s x') t = ε * deriv (fun s ↦ f s x') t := fun ε ↦
    ((hft x').hasDerivAt.const_mul ε).deriv
  have hKHx : ∀ᶠ ε : ℝ in 𝓝 0,
      deriv (fun s ↦ ε * f s x') t =
        ⟪cfg.upperVelVec + ε • vPos t x, frontNormal (fun s y ↦ ε * f s y) t x'⟫_ℝ ∧
      interfaceJump
        (Real.exp ((Real.log cfg.ρ₀ + ε * hPos t x) * γGas) +
          ‖cfg.upperMagVec + ε • BPos t x‖ ^ 2 / 2)
        (Real.exp ((Real.log cfg.ρ₀ + ε * hNeg t x) * γGas) +
          ‖cfg.lowerMagVec + ε • BNeg t x‖ ^ 2 / 2) = 0 ∧
      interfaceJump
        ⟪cfg.upperVelVec + ε • vPos t x, frontNormal (fun s y ↦ ε * f s y) t x'⟫_ℝ
        ⟪cfg.lowerVelVec + ε • vNeg t x, frontNormal (fun s y ↦ ε * f s y) t x'⟫_ℝ = 0 ∧
      ⟪cfg.upperMagVec + ε • BPos t x, frontNormal (fun s y ↦ ε * f s y) t x'⟫_ℝ = 0 ∧
      ⟪cfg.lowerMagVec + ε • BNeg t x, frontNormal (fun s y ↦ ε * f s y) t x'⟫_ℝ = 0 := by
    filter_upwards [hKH] with ε hε
    exact (satisfiesFlattenedKHBoundary_def _ _ _ _ _ _ _ _ _).mp hε x hx
  have hquad_deriv : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ ↦ a * ε + b * ε ^ 2) a 0 := fun a b ↦ by
    have h1 : HasDerivAt (fun ε : ℝ ↦ a * ε) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have h2 : HasDerivAt (fun ε : ℝ ↦ b * ε ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul b
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hkinP : deriv (fun s ↦ f s x') t =
      vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' := by
    let g : ℝ → ℝ := fun ε ↦
      (vPos t x 2 - cfg.v₁Pos * tangentialPartial 0 (f t) x' - deriv (fun s ↦ f s x') t) * ε +
        (-(vPos t x 0 * tangentialPartial 0 (f t) x' +
          vPos t x 1 * tangentialPartial 1 (f t) x')) * ε ^ 2
    have hev : g =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKHx] with ε hε
      have h1 := hε.1
      rw [hdt ε, inner_eq_coord_sum3, frontNormal_def] at h1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RectilinearConfig.upperVelVec_zero,
        RectilinearConfig.upperVelVec_one, RectilinearConfig.upperVelVec_two, vec3_zero, vec3_one,
        vec3_two, htp] at h1
      dsimp only [g]
      linarith
    have hd0 : deriv g 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [(hquad_deriv _ _).deriv] at hd0
    linarith
  have hkinN : deriv (fun s ↦ f s x') t =
      vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' := by
    let g : ℝ → ℝ := fun ε ↦
      (vNeg t x 2 - cfg.v₁Neg * tangentialPartial 0 (f t) x' - deriv (fun s ↦ f s x') t) * ε +
        (-(vNeg t x 0 * tangentialPartial 0 (f t) x' +
          vNeg t x 1 * tangentialPartial 1 (f t) x')) * ε ^ 2
    have hev : g =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKHx] with ε hε
      have h1 := hε.1
      have h3 := hε.2.2.1
      rw [interfaceJump_apply, sub_eq_zero, ← h1, hdt ε, inner_eq_coord_sum3, frontNormal_def] at h3
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RectilinearConfig.lowerVelVec_zero,
        RectilinearConfig.lowerVelVec_one, RectilinearConfig.lowerVelVec_two, vec3_zero, vec3_one,
        vec3_two, htp] at h3
      dsimp only [g]
      linarith
    have hd0 : deriv g 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [(hquad_deriv _ _).deriv] at hd0
    linarith
  have hBP : BPos t x 2 - cfg.B₂Pos * tangentialPartial 1 (f t) x' = 0 := by
    let g : ℝ → ℝ := fun ε ↦
      (BPos t x 2 - cfg.B₂Pos * tangentialPartial 1 (f t) x') * ε +
        (-(BPos t x 0 * tangentialPartial 0 (f t) x' +
          BPos t x 1 * tangentialPartial 1 (f t) x')) * ε ^ 2
    have hev : g =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKHx] with ε hε
      have h4 := hε.2.2.2.1
      rw [inner_eq_coord_sum3, frontNormal_def] at h4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RectilinearConfig.upperMagVec_zero,
        RectilinearConfig.upperMagVec_one, RectilinearConfig.upperMagVec_two, vec3_zero, vec3_one,
        vec3_two, htp] at h4
      dsimp only [g]
      linarith
    have hd0 : deriv g 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    rwa [(hquad_deriv _ _).deriv] at hd0
  have hBN : BNeg t x 2 - cfg.B₂Neg * tangentialPartial 1 (f t) x' = 0 := by
    let g : ℝ → ℝ := fun ε ↦
      (BNeg t x 2 - cfg.B₂Neg * tangentialPartial 1 (f t) x') * ε +
        (-(BNeg t x 0 * tangentialPartial 0 (f t) x' +
          BNeg t x 1 * tangentialPartial 1 (f t) x')) * ε ^ 2
    have hev : g =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKHx] with ε hε
      have h5 := hε.2.2.2.2
      rw [inner_eq_coord_sum3, frontNormal_def] at h5
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RectilinearConfig.lowerMagVec_zero,
        RectilinearConfig.lowerMagVec_one, RectilinearConfig.lowerMagVec_two, vec3_zero, vec3_one,
        vec3_two, htp] at h5
      dsimp only [g]
      linarith
    have hd0 : deriv g 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    rwa [(hquad_deriv _ _).deriv] at hd0
  have hP : interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1)
      (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1) = 0 := by
    let qSide : ℝ → ℝ → E3 → E3 → ℝ → ℝ := fun hVal B₂Val B0 BVal ε ↦
      Real.exp ((Real.log cfg.ρ₀ + ε * hVal) * γGas) + ‖B0 + ε • BVal‖ ^ 2 / 2
    have hq_deriv : ∀ (hVal B₂Val : ℝ) (B0 BVal : E3),
        B0 = vec3 0 B₂Val 0 →
        HasDerivAt (qSide hVal B₂Val B0 BVal)
          (cfg.ρ₀ * cfg.c ^ 2 * hVal + B₂Val * BVal 1) 0 := by
      intro hVal B₂Val B0 BVal hB0
      have hexp_d : HasDerivAt (fun ε : ℝ ↦ Real.exp ((Real.log cfg.ρ₀ + ε * hVal) * γGas))
          (cfg.ρ₀ * cfg.c ^ 2 * hVal) 0 := by
        have hlin : HasDerivAt (fun ε : ℝ ↦ (Real.log cfg.ρ₀ + ε * hVal) * γGas)
            (hVal * γGas) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const hVal).const_add
            (Real.log cfg.ρ₀)).mul_const γGas
        refine hlin.exp.congr_deriv ?_
        simp only [zero_mul, add_zero]
        linear_combination hVal * hexp_c
      have hmag_eq : (fun ε : ℝ ↦ ‖B0 + ε • BVal‖ ^ 2 / 2) = fun ε ↦
          B₂Val ^ 2 / 2 + ((B₂Val * BVal 1) * ε +
            ((BVal 0 ^ 2 + BVal 1 ^ 2 + BVal 2 ^ 2) / 2) * ε ^ 2) := by
        ext ε
        rw [norm_sq_eq_coord_sum3, hB0]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
        ring
      have hmag_d : HasDerivAt (fun ε : ℝ ↦ ‖B0 + ε • BVal‖ ^ 2 / 2) (B₂Val * BVal 1) 0 := by
        rw [hmag_eq]
        simpa using (hquad_deriv (B₂Val * BVal 1)
          ((BVal 0 ^ 2 + BVal 1 ^ 2 + BVal 2 ^ 2) / 2)).const_add (B₂Val ^ 2 / 2)
      exact hexp_d.add hmag_d
    have hgP_d := (hq_deriv (hPos t x) cfg.B₂Pos cfg.upperMagVec (BPos t x) rfl).sub
      (hq_deriv (hNeg t x) cfg.B₂Neg cfg.lowerMagVec (BNeg t x) rfl)
    have hev : (fun ε ↦ qSide (hPos t x) cfg.B₂Pos cfg.upperMagVec (BPos t x) ε -
        qSide (hNeg t x) cfg.B₂Neg cfg.lowerMagVec (BNeg t x) ε) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKHx] with ε hε
      simpa [qSide, interfaceJump_apply] using hε.2.1
    have hd0 : cfg.ρ₀ * cfg.c ^ 2 * hPos t x + cfg.B₂Pos * BPos t x 1 -
        (cfg.ρ₀ * cfg.c ^ 2 * hNeg t x + cfg.B₂Neg * BNeg t x 1) = 0 := by
      have h0 := hgP_d.deriv
      change deriv (fun ε ↦ qSide (hPos t x) cfg.B₂Pos cfg.upperMagVec (BPos t x) ε -
        qSide (hNeg t x) cfg.B₂Neg cfg.lowerMagVec (BNeg t x) ε) 0 = _ at h0
      rw [hev.deriv_eq, deriv_const] at h0
      exact h0.symm
    rw [interfaceJump_apply]
    have hmul : cfg.ρ₀ * ((cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1) -
        (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1)) = 0 := by
      have h1 : cfg.ρ₀ * ((cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * BPos t x 1) -
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * BNeg t x 1)) =
        (cfg.ρ₀ * cfg.c ^ 2 * hPos t x + cfg.B₂Pos * BPos t x 1) -
          (cfg.ρ₀ * cfg.c ^ 2 * hNeg t x + cfg.B₂Neg * BNeg t x 1) := by
        field_simp [hρne]
      rw [h1]
      exact hd0
    exact (mul_eq_zero.mp hmul).resolve_left hρne
  exact ⟨hkinP, hkinN, hP, linearizedJump3D_vel_jump_of_kinematic cfg hkinP hkinN, hBP, hBN⟩

/-- Second-order 3D linearized front evolution equation `(2.7)` on `flatInterface`. -/
def SatisfiesLinearizedFrontEq3D (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ flatInterface,
    let x' := tangentialProj x
    deriv (deriv fun s ↦ f s x') t +
      cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) x' +
      (1 / 2 : ℝ) * cfg.c ^ 2 * (partialDeriv3 (hPos t) x + partialDeriv3 (hNeg t) x) +
      (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (fun y ↦ BPos t y 1) x +
        (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (fun y ↦ BNeg t y 1) x) =
      (cfg.B₂Pos ^ 2 / cfg.ρ₀) * tangentialPartial 1 (tangentialPartial 1 (f t)) x'

lemma satisfiesLinearizedFrontEq3D_def (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedFrontEq3D cfg f t hPos hNeg BPos BNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (deriv fun s ↦ f s x') t +
          cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) x' +
          (1 / 2 : ℝ) * cfg.c ^ 2 * (partialDeriv3 (hPos t) x + partialDeriv3 (hNeg t) x) +
          (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (fun y ↦ BPos t y 1) x +
            (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (fun y ↦ BNeg t y 1) x) =
          (cfg.B₂Pos ^ 2 / cfg.ρ₀) * tangentialPartial 1 (tangentialPartial 1 (f t)) x' := by
  unfold SatisfiesLinearizedFrontEq3D; rfl

@[simp]
lemma satisfiesLinearizedFrontEq3D_iff (cfg : RectilinearConfig)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedFrontEq3D cfg f t hPos hNeg BPos BNeg ↔
      ∀ x ∈ flatInterface,
        let x' := tangentialProj x
        deriv (deriv fun s ↦ f s x') t +
          cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) x' +
          (1 / 2 : ℝ) * cfg.c ^ 2 * (partialDeriv3 (hPos t) x + partialDeriv3 (hNeg t) x) +
          (1 / 2 : ℝ) * ((cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (fun y ↦ BPos t y 1) x +
            (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (fun y ↦ BNeg t y 1) x) =
          (cfg.B₂Pos ^ 2 / cfg.ρ₀) * tangentialPartial 1 (tangentialPartial 1 (f t)) x' :=
  satisfiesLinearizedFrontEq3D_def cfg f t hPos hNeg BPos BNeg

/-- Second-order 3D linearized pressure-magnetic wave-jump system `(2.8)` with interior source
terms `KPos`, `KNeg`. -/
def IsLinearizedWaveJump3D (cfg : RectilinearConfig) (I : Set ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hPos hNeg B₂PosField B₂NegField KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
    linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x -
      cfg.c ^ 2 * spatialLaplacian (hPos t) x -
      (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian (B₂PosField t) x = KPos t x ∧
    linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos B₂PosField) t x -
      cfg.B₂Pos * linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x +
      cfg.c ^ 2 * cfg.B₂Pos * partialDeriv 1 (partialDeriv 1 (hPos t)) x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
    linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x -
      cfg.c ^ 2 * spatialLaplacian (hNeg t) x -
      (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian (B₂NegField t) x = KNeg t x ∧
    linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg B₂NegField) t x -
      cfg.B₂Neg * linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x +
      cfg.c ^ 2 * cfg.B₂Neg * partialDeriv 1 (partialDeriv 1 (hNeg t)) x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ flatInterface,
    interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂PosField t x)
      (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂NegField t x) = 0 ∧
    interfaceJump
      (cfg.c ^ 2 * partialDeriv3 (hPos t) x +
        cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂PosField t) x)
      (cfg.c ^ 2 * partialDeriv3 (hNeg t) x +
        cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂NegField t) x) =
      -4 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t)

lemma isLinearizedWaveJump3D_def (cfg : RectilinearConfig) (I : Set ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hPos hNeg B₂PosField B₂NegField KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsLinearizedWaveJump3D cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg ↔
      (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x -
          cfg.c ^ 2 * spatialLaplacian (hPos t) x -
          (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian (B₂PosField t) x = KPos t x ∧
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos B₂PosField) t x -
          cfg.B₂Pos * linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x +
          cfg.c ^ 2 * cfg.B₂Pos * partialDeriv 1 (partialDeriv 1 (hPos t)) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x -
          cfg.c ^ 2 * spatialLaplacian (hNeg t) x -
          (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian (B₂NegField t) x = KNeg t x ∧
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg B₂NegField) t x -
          cfg.B₂Neg * linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x +
          cfg.c ^ 2 * cfg.B₂Neg * partialDeriv 1 (partialDeriv 1 (hNeg t)) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ flatInterface,
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂PosField t x)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂NegField t x) = 0 ∧
        interfaceJump
          (cfg.c ^ 2 * partialDeriv3 (hPos t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂PosField t) x)
          (cfg.c ^ 2 * partialDeriv3 (hNeg t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂NegField t) x) =
          -4 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t) := by
  unfold IsLinearizedWaveJump3D; rfl

@[simp]
lemma isLinearizedWaveJump3D_iff (cfg : RectilinearConfig) (I : Set ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hPos hNeg B₂PosField B₂NegField KPos KNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsLinearizedWaveJump3D cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg ↔
      (∀ t ∈ I, ∀ x ∈ upperHalfSpace,
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x -
          cfg.c ^ 2 * spatialLaplacian (hPos t) x -
          (cfg.B₂Pos / cfg.ρ₀) * spatialLaplacian (B₂PosField t) x = KPos t x ∧
        linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos B₂PosField) t x -
          cfg.B₂Pos * linearConvectiveOp cfg.v₁Pos (linearConvectiveOp cfg.v₁Pos hPos) t x +
          cfg.c ^ 2 * cfg.B₂Pos * partialDeriv 1 (partialDeriv 1 (hPos t)) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ lowerHalfSpace,
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x -
          cfg.c ^ 2 * spatialLaplacian (hNeg t) x -
          (cfg.B₂Neg / cfg.ρ₀) * spatialLaplacian (B₂NegField t) x = KNeg t x ∧
        linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg B₂NegField) t x -
          cfg.B₂Neg * linearConvectiveOp cfg.v₁Neg (linearConvectiveOp cfg.v₁Neg hNeg) t x +
          cfg.c ^ 2 * cfg.B₂Neg * partialDeriv 1 (partialDeriv 1 (hNeg t)) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ flatInterface,
        interfaceJump (cfg.c ^ 2 * hPos t x + cfg.ρ₀⁻¹ * cfg.B₂Pos * B₂PosField t x)
          (cfg.c ^ 2 * hNeg t x + cfg.ρ₀⁻¹ * cfg.B₂Neg * B₂NegField t x) = 0 ∧
        interfaceJump
          (cfg.c ^ 2 * partialDeriv3 (hPos t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Pos * partialDeriv3 (B₂PosField t) x)
          (cfg.c ^ 2 * partialDeriv3 (hNeg t) x +
            cfg.ρ₀⁻¹ * cfg.B₂Neg * partialDeriv3 (B₂NegField t) x) =
          -4 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t) :=
  isLinearizedWaveJump3D_def cfg I f hPos hNeg B₂PosField B₂NegField KPos KNeg

private def lineDeriv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (w : E) (F : E → G) (p : E) : G :=
  deriv (fun s : ℝ ↦ F (p + s • w)) 0

private lemma lineDeriv_eq_fderiv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {p : E}
    (hF : DifferentiableAt ℝ F p) (w : E) :
    lineDeriv w F p = fderiv ℝ F p w := by
  have hl : HasDerivAt (fun s : ℝ ↦ p + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hf : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • w) := by simpa using hF.hasFDerivAt
  exact (hf.comp_hasDerivAt 0 hl).deriv

private lemma contDiff_one_lineDeriv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : ContDiff ℝ 2 F) (w : E) :
    ContDiff ℝ 1 (lineDeriv w F) := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have heq : lineDeriv w F = (ContinuousLinearMap.apply ℝ G w) ∘ fderiv ℝ F :=
    funext fun p ↦ lineDeriv_eq_fderiv (hd p) w
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ G w).contDiff.comp (hF.fderiv_right (m := 1) (by norm_num))

private lemma lineDeriv_comm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : ContDiff ℝ 2 F)
    (u v : E) (p : E) :
    lineDeriv u (lineDeriv v F) p = lineDeriv v (lineDeriv u F) p := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have h2 : ∀ a b : E, lineDeriv a (lineDeriv b F) p = fderiv ℝ (fderiv ℝ F) p a b := fun a b ↦ by
    have heq : lineDeriv b F = (ContinuousLinearMap.apply ℝ G b) ∘ fderiv ℝ F :=
      funext fun q ↦ lineDeriv_eq_fderiv (hd q) b
    have hdf : HasFDerivAt (lineDeriv b F)
        ((ContinuousLinearMap.apply ℝ G b).comp (fderiv ℝ (fderiv ℝ F) p)) p := by
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ G b).hasFDerivAt.comp p hF'.hasFDerivAt
    rw [lineDeriv_eq_fderiv hdf.differentiableAt a, hdf.fderiv]
    rfl
  rw [h2 u v, h2 v u, (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v]

private lemma timeDeriv_eq_lineDeriv_prod {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × E → G} {t : ℝ} {x : E}
    (hF : DifferentiableAt ℝ F (t, x)) :
    deriv (fun s ↦ F (s, x)) t = lineDeriv (1, 0) F (t, x) := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd := hF.hasFDerivAt.comp_hasDerivAt t hp
  change deriv (F ∘ fun s ↦ (s, x)) t = _
  rw [hd.deriv, lineDeriv_eq_fderiv hF]

private lemma timeDeriv_eq_lineDeriv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : ℝ → E → G} {t : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    deriv (fun s ↦ Φ s x) t = lineDeriv (1, 0) (Function.uncurry Φ) (t, x) :=
  timeDeriv_eq_lineDeriv_prod hΦ

private lemma partialDeriv_eq_lineDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : Fin 3) (Φ : ℝ → E3 → G) (t : ℝ) (x : E3) :
    partialDeriv i (Φ t) x =
      lineDeriv (0, EuclideanSpace.single i 1) (Function.uncurry Φ) (t, x) := by
  rw [partialDeriv_def, lineDeriv]
  congr 1; ext s; simp

private lemma tangentialPartial_eq_lineDeriv (i : Fin 2) (f : ℝ → E2 → ℝ) (t : ℝ) (x' : E2) :
    tangentialPartial i (f t) x' =
      lineDeriv (0, EuclideanSpace.single i 1) (Function.uncurry f) (t, x') := by
  rw [tangentialPartial_def, lineDeriv]
  congr 1; ext s; simp

private lemma linearConvectiveOp_eq_lineDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v₁ : ℝ) {Φ : ℝ → E3 → G} {t : ℝ} {x : E3}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    linearConvectiveOp v₁ Φ t x =
      lineDeriv (1, v₁ • EuclideanSpace.single 0 1) (Function.uncurry Φ) (t, x) := by
  rw [linearConvectiveOp_apply, timeDeriv_eq_lineDeriv hΦ, partialDeriv_eq_lineDeriv,
    lineDeriv_eq_fderiv hΦ, lineDeriv_eq_fderiv hΦ, lineDeriv_eq_fderiv hΦ]
  have hw : ((1 : ℝ), v₁ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      (1, 0) + v₁ • (0, EuclideanSpace.single 0 1) := by simp
  rw [hw, map_add, map_smul]

private lemma hasDerivAt_lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p : E} (hF : DifferentiableAt ℝ F p) (w : E) :
    HasDerivAt (fun s : ℝ ↦ F (p + s • w)) (fderiv ℝ F p w) 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ p + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hf : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • w) := by simpa using hF.hasFDerivAt
  exact hf.comp_hasDerivAt 0 hl

private lemma lineDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {p : E} (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) (w : E) :
    lineDeriv w (fun q ↦ F q + G q) p = lineDeriv w F p + lineDeriv w G p := by
  have hd := (hasDerivAt_lineDeriv hF w).add (hasDerivAt_lineDeriv hG w)
  change HasDerivAt (fun s : ℝ ↦ F (p + s • w) + G (p + s • w)) _ 0 at hd
  rw [lineDeriv, hd.deriv, lineDeriv_eq_fderiv hF, lineDeriv_eq_fderiv hG]

private lemma lineDeriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {p : E} (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) (w : E) :
    lineDeriv w (fun q ↦ F q - G q) p = lineDeriv w F p - lineDeriv w G p := by
  have hd := (hasDerivAt_lineDeriv hF w).sub (hasDerivAt_lineDeriv hG w)
  change HasDerivAt (fun s : ℝ ↦ F (p + s • w) - G (p + s • w)) _ 0 at hd
  rw [lineDeriv, hd.deriv, lineDeriv_eq_fderiv hF, lineDeriv_eq_fderiv hG]

private lemma lineDeriv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p : E} (hF : DifferentiableAt ℝ F p) (c : ℝ) (w : E) :
    lineDeriv w (fun q ↦ c * F q) p = c * lineDeriv w F p := by
  rw [lineDeriv, ((hasDerivAt_lineDeriv hF w).const_mul c).deriv, lineDeriv_eq_fderiv hF]

private lemma lineDeriv_sum_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Fin 3 → E → ℝ} {p : E} (hF : ∀ i : Fin 3, DifferentiableAt ℝ (F i) p) (w : E) :
    lineDeriv w (fun q ↦ ∑ i : Fin 3, F i q) p = ∑ i : Fin 3, lineDeriv w (F i) p := by
  simp only [Fin.sum_univ_three]
  rw [lineDeriv_add ((hF 0).fun_add (hF 1)) (hF 2), lineDeriv_add (hF 0) (hF 1)]

private lemma diffAt_snd {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × E → G}
    (hF : Differentiable ℝ F) (t : ℝ) (x : E) :
    DifferentiableAt ℝ (fun y ↦ F (t, y)) x :=
  (hF (t, x)).comp x (hasFDerivAt_prodMk_right t x).differentiableAt

private lemma diffAt_space_of_uncurry {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : ℝ → E → G}
    (hΦ : Differentiable ℝ (Function.uncurry Φ)) (t : ℝ) (x : E) :
    DifferentiableAt ℝ (Φ t) x :=
  diffAt_snd hΦ t x

private lemma contDiff_coord_uncurry {V : ℝ → E3 → E3} {n : WithTop ℕ∞}
    (hV : ContDiff ℝ n (Function.uncurry V)) (i : Fin 3) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ V t x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hV

private lemma spatialDiv_eq_sum_lineDeriv {V : ℝ → E3 → E3}
    (hV : Differentiable ℝ (Function.uncurry V)) (t : ℝ) (x : E3) :
    spatialDiv (V t) x =
      ∑ i : Fin 3, lineDeriv (0, EuclideanSpace.single i 1)
        (Function.uncurry fun s y ↦ V s y i) (t, x) := by
  rw [spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hVt := diffAt_space_of_uncurry hV t x
  have hi : HasFDerivAt (fun y ↦ V t y i) ((EuclideanSpace.proj i).comp (fderiv ℝ (V t) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hVt.hasFDerivAt
  rw [← partialDeriv_eq_lineDeriv i (fun s y ↦ V s y i) t x,
    partialDeriv_eq_fderiv hi.differentiableAt, hi.fderiv]
  rfl

private lemma partialDeriv_vec_coord {V : ℝ → E3 → E3}
    (hV : Differentiable ℝ (Function.uncurry V)) (k i : Fin 3) (t : ℝ) (x : E3) :
    partialDeriv k (V t) x i =
      lineDeriv (0, EuclideanSpace.single k 1)
        (Function.uncurry fun s y ↦ V s y i) (t, x) := by
  have hVt := diffAt_space_of_uncurry hV t x
  have hi : HasFDerivAt (fun y ↦ V t y i) ((EuclideanSpace.proj i).comp (fderiv ℝ (V t) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hVt.hasFDerivAt
  rw [partialDeriv_eq_fderiv hVt, ← partialDeriv_eq_lineDeriv k (fun s y ↦ V s y i) t x,
    partialDeriv_eq_fderiv hi.differentiableAt, hi.fderiv]
  rfl

private lemma linearConvectiveOp_vec_coord (v₁ : ℝ) {V : ℝ → E3 → E3}
    (hV : Differentiable ℝ (Function.uncurry V)) (i : Fin 3) (t : ℝ) (x : E3) :
    linearConvectiveOp v₁ V t x i =
      lineDeriv (1, v₁ • EuclideanSpace.single 0 1)
        (Function.uncurry fun s y ↦ V s y i) (t, x) := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hdV := (hV (t, x)).hasFDerivAt.comp_hasDerivAt t hp
  have hdVi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hdV
  have hdt : deriv (fun s ↦ V s x) t i = deriv (fun s ↦ V s x i) t := by
    change (deriv ((Function.uncurry V) ∘ fun s ↦ (s, x)) t) i =
      deriv ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ (Function.uncurry V) ∘ fun s ↦ (s, x)) t
    rw [hdV.deriv, hdVi.deriv]; rfl
  have hVi : DifferentiableAt ℝ (Function.uncurry fun s y ↦ V s y i) (t, x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (t, x) (hV (t, x))
  let φ : ℝ → E3 → ℝ := fun s y ↦ V s y i
  have hφ : linearConvectiveOp v₁ φ t x =
      deriv (fun s ↦ V s x i) t + v₁ * partialDeriv 0 (fun y ↦ V t y i) x :=
    linearConvectiveOp_apply v₁ φ t x
  rw [linearConvectiveOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdt,
    partialDeriv_vec_coord hV 0 i t x, ← partialDeriv_eq_lineDeriv 0 φ t x]
  change deriv (fun s ↦ V s x i) t + v₁ * partialDeriv 0 (φ t) x = _
  rw [← hφ, linearConvectiveOp_eq_lineDeriv v₁ hVi]

private lemma lineDeriv_eq_zero_of_eq_zero_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (hO : IsOpen O) {p : E} (hp : p ∈ O) (w : E) {F : E → ℝ}
    (hF : ∀ q ∈ O, F q = 0) : lineDeriv w F p = 0 := by
  have hcont : Continuous fun s : ℝ ↦ p + s • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : (fun s : ℝ ↦ F (p + s • w)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    have hmem : p + (0 : ℝ) • w ∈ O := by simpa using hp
    filter_upwards [hcont.continuousAt.eventually (hO.mem_nhds hmem)] with s hs
    exact hF _ hs
  rw [lineDeriv, hev.deriv_eq, deriv_const]

/-- Interior constant-coefficient 3D linearized MHD system with mass source `Sh` and momentum
source `Sv`, reducing at `Sh = 0`, `Sv = 0` to `IsLinearizedMHDBulk3D` and generating the
inhomogeneous wave source `K = (\partial_t + \dot{v}_1 \partial_1) Sh - \nabla \cdot Sv` in
`(2.8)`. -/
def IsForcedLinearizedMHDBulk3D (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Sh : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Sv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    linearConvectiveOp v₁ h t x + spatialDiv (v t) x = Sh t x ∧
    linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
      (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x =
        (B₂ / cfg.ρ₀) • partialDeriv 1 (B t) x + Sv t x ∧
    linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 =
      B₂ • partialDeriv 1 (v t) x + Sh t x • vec3 0 B₂ 0 ∧
    spatialDiv (B t) x = 0 ∧
    Sv t x 1 = 0

lemma isForcedLinearizedMHDBulk3D_def (cfg : RectilinearConfig) (v₁ B₂ : ℝ) (I : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Sh : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Sv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsForcedLinearizedMHDBulk3D cfg v₁ B₂ I U h v B Sh Sv ↔
      ∀ t ∈ I, ∀ x ∈ U,
        linearConvectiveOp v₁ h t x + spatialDiv (v t) x = Sh t x ∧
        linearConvectiveOp v₁ v t x + cfg.c ^ 2 • spatialGrad (h t) x +
          (B₂ / cfg.ρ₀) • spatialGrad (fun y ↦ B t y 1) x =
            (B₂ / cfg.ρ₀) • partialDeriv 1 (B t) x + Sv t x ∧
        linearConvectiveOp v₁ B t x + spatialDiv (v t) x • vec3 0 B₂ 0 =
          B₂ • partialDeriv 1 (v t) x + Sh t x • vec3 0 B₂ 0 ∧
        spatialDiv (B t) x = 0 ∧
        Sv t x 1 = 0 := by
  unfold IsForcedLinearizedMHDBulk3D; rfl

private lemma linearized_bulk_wave_side (cfg : RectilinearConfig) (v₁ B₂ : ℝ)
    {I : Set ℝ} (hI : IsOpen I) {U : Set E3} (hU : IsOpen U)
    {h : ℝ → E3 → ℝ} {v B : ℝ → E3 → E3} {Sh : ℝ → E3 → ℝ} {Sv : ℝ → E3 → E3}
    (hh : ContDiff ℝ 2 (Function.uncurry h))
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hB : ContDiff ℝ 2 (Function.uncurry B))
    (hSh : ContDiff ℝ 1 (Function.uncurry Sh))
    (hSv : ContDiff ℝ 1 (Function.uncurry Sv))
    (hBulk : IsForcedLinearizedMHDBulk3D cfg v₁ B₂ I U h v B Sh Sv) :
    ∀ t ∈ I, ∀ x ∈ U,
      linearConvectiveOp v₁ (linearConvectiveOp v₁ h) t x -
        cfg.c ^ 2 * spatialLaplacian (h t) x -
        (B₂ / cfg.ρ₀) * spatialLaplacian (fun y ↦ B t y 1) x =
        linearConvectiveOp v₁ Sh t x - spatialDiv (Sv t) x ∧
      linearConvectiveOp v₁ (linearConvectiveOp v₁ (fun s y ↦ B s y 1)) t x -
        B₂ * linearConvectiveOp v₁ (linearConvectiveOp v₁ h) t x +
        cfg.c ^ 2 * B₂ * partialDeriv 1 (partialDeriv 1 (h t)) x = 0 := by
  intro t ht x hx
  let w : ℝ × E3 := (1, v₁ • EuclideanSpace.single 0 1)
  let e : Fin 3 → ℝ × E3 := fun i ↦ (0, EuclideanSpace.single i 1)
  have hIU : IsOpen (I ×ˢ U) := hI.prod hU
  have hdh : Differentiable ℝ (Function.uncurry h) := hh.differentiable (by norm_num)
  have hdv : Differentiable ℝ (Function.uncurry v) := hv.differentiable (by norm_num)
  have hdB : Differentiable ℝ (Function.uncurry B) := hB.differentiable (by norm_num)
  have hdSh : Differentiable ℝ (Function.uncurry Sh) := hSh.differentiable one_ne_zero
  have hdSv : Differentiable ℝ (Function.uncurry Sv) := hSv.differentiable one_ne_zero
  have hB1_cd : ContDiff ℝ 2 (Function.uncurry fun s y ↦ B s y 1) := contDiff_coord_uncurry hB 1
  have hdB1 : Differentiable ℝ (Function.uncurry fun s y ↦ B s y 1) :=
    hB1_cd.differentiable (by norm_num)
  have hLh_eq : Function.uncurry (linearConvectiveOp v₁ h) = lineDeriv w (Function.uncurry h) :=
    funext fun ⟨s, y⟩ ↦ linearConvectiveOp_eq_lineDeriv v₁ (hdh (s, y))
  have hLB1_eq : Function.uncurry (linearConvectiveOp v₁ fun s y ↦ B s y 1) =
      lineDeriv w (Function.uncurry fun s y ↦ B s y 1) :=
    funext fun ⟨s, y⟩ ↦ linearConvectiveOp_eq_lineDeriv v₁ (hdB1 (s, y))
  have hL2h : linearConvectiveOp v₁ (linearConvectiveOp v₁ h) t x =
      lineDeriv w (lineDeriv w (Function.uncurry h)) (t, x) := by
    have hd : DifferentiableAt ℝ (Function.uncurry (linearConvectiveOp v₁ h)) (t, x) := by
      rw [hLh_eq]; exact (contDiff_one_lineDeriv hh w).differentiable one_ne_zero (t, x)
    rw [linearConvectiveOp_eq_lineDeriv v₁ hd, hLh_eq]
  have hL2B1 : linearConvectiveOp v₁ (linearConvectiveOp v₁ fun s y ↦ B s y 1) t x =
      lineDeriv w (lineDeriv w (Function.uncurry fun s y ↦ B s y 1)) (t, x) := by
    have hd : DifferentiableAt ℝ
        (Function.uncurry (linearConvectiveOp v₁ fun s y ↦ B s y 1)) (t, x) := by
      rw [hLB1_eq]; exact (contDiff_one_lineDeriv hB1_cd w).differentiable one_ne_zero (t, x)
    rw [linearConvectiveOp_eq_lineDeriv v₁ hd, hLB1_eq]
  have hcont_w : lineDeriv w (lineDeriv w (Function.uncurry h)) (t, x) +
      (∑ i : Fin 3, lineDeriv (e i)
        (lineDeriv w (Function.uncurry fun r z ↦ v r z i)) (t, x)) =
      linearConvectiveOp v₁ Sh t x := by
    have hdv_e : ∀ i : Fin 3, DifferentiableAt ℝ
        (lineDeriv (e i) (Function.uncurry fun r z ↦ v r z i)) (t, x) :=
      fun i ↦ (contDiff_one_lineDeriv (contDiff_coord_uncurry hv i) _).differentiable
        one_ne_zero (t, x)
    have hdhw : DifferentiableAt ℝ (lineDeriv w (Function.uncurry h)) (t, x) :=
      (contDiff_one_lineDeriv hh w).differentiable one_ne_zero (t, x)
    let G1 : ℝ × E3 → ℝ := fun p ↦
      lineDeriv w (Function.uncurry h) p +
        (∑ i : Fin 3, lineDeriv (e i) (Function.uncurry fun r z ↦ v r z i) p) -
        Function.uncurry Sh p
    have hz : lineDeriv w G1 (t, x) = 0 := by
      refine lineDeriv_eq_zero_of_eq_zero_on hIU ⟨ht, hx⟩ w fun ⟨s, y⟩ hsy ↦ ?_
      have hc := ((isForcedLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _ _ _).mp hBulk s hsy.1 y hsy.2).1
      rw [linearConvectiveOp_eq_lineDeriv v₁ (hdh (s, y)), spatialDiv_eq_sum_lineDeriv hdv] at hc
      dsimp only [G1, e, Function.uncurry]; linarith
    rw [lineDeriv_sub (hdhw.fun_add (DifferentiableAt.fun_sum fun i _ ↦ hdv_e i)) (hdSh (t, x)),
      lineDeriv_add hdhw (DifferentiableAt.fun_sum fun i _ ↦ hdv_e i),
      lineDeriv_sum_fin3 hdv_e, ← linearConvectiveOp_eq_lineDeriv v₁ (hdSh (t, x))] at hz
    have hcomm : (∑ i : Fin 3, lineDeriv w
        (lineDeriv (e i) (Function.uncurry fun r z ↦ v r z i)) (t, x)) =
        ∑ i : Fin 3, lineDeriv (e i)
          (lineDeriv w (Function.uncurry fun r z ↦ v r z i)) (t, x) :=
      Finset.sum_congr rfl fun i _ ↦ lineDeriv_comm (contDiff_coord_uncurry hv i) w (e i) (t, x)
    rw [hcomm] at hz; linarith
  have hdiv_B_p1 : (∑ i : Fin 3, lineDeriv (e i)
      (lineDeriv (e 1) (Function.uncurry fun r z ↦ B r z i)) (t, x)) = 0 := by
    have hdB_e : ∀ i : Fin 3, DifferentiableAt ℝ
        (lineDeriv (e i) (Function.uncurry fun r z ↦ B r z i)) (t, x) :=
      fun i ↦ (contDiff_one_lineDeriv (contDiff_coord_uncurry hB i) _).differentiable
        one_ne_zero (t, x)
    have hz : lineDeriv (e 1)
        (fun p ↦ ∑ i : Fin 3, lineDeriv (e i) (Function.uncurry fun r z ↦ B r z i) p)
        (t, x) = 0 := by
      refine lineDeriv_eq_zero_of_eq_zero_on hIU ⟨ht, hx⟩ (e 1) fun ⟨s, y⟩ hsy ↦ ?_
      have hd := ((isForcedLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _ _ _).mp
        hBulk s hsy.1 y hsy.2).2.2.2.1
      rwa [spatialDiv_eq_sum_lineDeriv hdB] at hd
    rw [lineDeriv_sum_fin3 hdB_e] at hz
    rw [← hz]
    exact Finset.sum_congr rfl fun i _ ↦
      lineDeriv_comm (contDiff_coord_uncurry hB i) (e i) (e 1) (t, x)
  have hlap_eq : ∀ {φ : ℝ → E3 → ℝ}, ContDiff ℝ 2 (Function.uncurry φ) →
      (∑ i : Fin 3, lineDeriv (e i) (lineDeriv (e i) (Function.uncurry φ)) (t, x)) =
        spatialLaplacian (φ t) x := fun {φ} _ ↦ by
    rw [spatialLaplacian_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp1 : partialDeriv i (partialDeriv i (φ t)) x =
        lineDeriv (e i) (Function.uncurry fun s y ↦ partialDeriv i (φ s) y) (t, x) :=
      partialDeriv_eq_lineDeriv i (fun s y ↦ partialDeriv i (φ s) y) t x
    rw [hp1]
    congr 2; ext ⟨s, y⟩; exact (partialDeriv_eq_lineDeriv i φ s y).symm
  have hmom_sum : (∑ i : Fin 3, lineDeriv (e i)
      (lineDeriv w (Function.uncurry fun r z ↦ v r z i)) (t, x)) +
      cfg.c ^ 2 * spatialLaplacian (h t) x +
      (B₂ / cfg.ρ₀) * spatialLaplacian (fun y ↦ B t y 1) x = spatialDiv (Sv t) x := by
    have hcoord_zero : ∀ i : Fin 3,
        lineDeriv (e i) (lineDeriv w (Function.uncurry fun r z ↦ v r z i)) (t, x) +
          cfg.c ^ 2 * lineDeriv (e i) (lineDeriv (e i) (Function.uncurry h)) (t, x) +
          (B₂ / cfg.ρ₀) * lineDeriv (e i)
            (lineDeriv (e i) (Function.uncurry fun r z ↦ B r z 1)) (t, x) -
          (B₂ / cfg.ρ₀) * lineDeriv (e i)
            (lineDeriv (e 1) (Function.uncurry fun r z ↦ B r z i)) (t, x) -
          lineDeriv (e i) (Function.uncurry fun r z ↦ Sv r z i) (t, x) = 0 := fun i ↦ by
      have hd1 : DifferentiableAt ℝ
          (lineDeriv w (Function.uncurry fun r z ↦ v r z i)) (t, x) :=
        (contDiff_one_lineDeriv (contDiff_coord_uncurry hv i) w).differentiable one_ne_zero (t, x)
      have hd2 : DifferentiableAt ℝ (lineDeriv (e i) (Function.uncurry h)) (t, x) :=
        (contDiff_one_lineDeriv hh (e i)).differentiable one_ne_zero (t, x)
      have hd3 : DifferentiableAt ℝ
          (lineDeriv (e i) (Function.uncurry fun r z ↦ B r z 1)) (t, x) :=
        (contDiff_one_lineDeriv hB1_cd (e i)).differentiable one_ne_zero (t, x)
      have hd4 : DifferentiableAt ℝ
          (lineDeriv (e 1) (Function.uncurry fun r z ↦ B r z i)) (t, x) :=
        (contDiff_one_lineDeriv (contDiff_coord_uncurry hB i) (e 1)).differentiable
          one_ne_zero (t, x)
      have hd5 : DifferentiableAt ℝ (Function.uncurry fun r z ↦ Sv r z i) (t, x) :=
        (contDiff_coord_uncurry hSv i).differentiable one_ne_zero (t, x)
      let Gi : ℝ × E3 → ℝ := fun p ↦
        lineDeriv w (Function.uncurry fun r z ↦ v r z i) p +
          cfg.c ^ 2 * lineDeriv (e i) (Function.uncurry h) p +
          (B₂ / cfg.ρ₀) * lineDeriv (e i) (Function.uncurry fun r z ↦ B r z 1) p -
          (B₂ / cfg.ρ₀) * lineDeriv (e 1) (Function.uncurry fun r z ↦ B r z i) p -
          Function.uncurry (fun r z ↦ Sv r z i) p
      have hzi : lineDeriv (e i) Gi (t, x) = 0 := by
        refine lineDeriv_eq_zero_of_eq_zero_on hIU ⟨ht, hx⟩ (e i) fun ⟨s, y⟩ hsy ↦ ?_
        have hm := congr_arg (fun u : E3 ↦ u i)
          ((isForcedLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _ _ _).mp hBulk s hsy.1 y hsy.2).2.1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply] at hm
        rw [← partialDeriv_eq_fderiv (diffAt_space_of_uncurry hdh s y),
          ← partialDeriv_eq_fderiv (diffAt_space_of_uncurry hdB1 s y),
          partialDeriv_eq_lineDeriv i h s y,
          partialDeriv_eq_lineDeriv i (fun r z ↦ B r z 1) s y,
          linearConvectiveOp_vec_coord v₁ hdv i s y,
          partialDeriv_vec_coord hdB 1 i s y] at hm
        dsimp only [Gi, e, Function.uncurry]; linarith
      have hd12 := hd1.fun_add (hd2.const_mul (cfg.c ^ 2))
      have hd123 := hd12.fun_add (hd3.const_mul (B₂ / cfg.ρ₀))
      have hd1234 := hd123.fun_sub (hd4.const_mul (B₂ / cfg.ρ₀))
      rw [lineDeriv_sub hd1234 hd5, lineDeriv_sub hd123 (hd4.const_mul _),
        lineDeriv_add hd12 (hd3.const_mul _), lineDeriv_add hd1 (hd2.const_mul _),
        lineDeriv_const_mul hd2, lineDeriv_const_mul hd3, lineDeriv_const_mul hd4] at hzi
      exact hzi
    have hsum0 : (∑ i : Fin 3, (lineDeriv (e i)
        (lineDeriv w (Function.uncurry fun r z ↦ v r z i)) (t, x) +
        cfg.c ^ 2 * lineDeriv (e i) (lineDeriv (e i) (Function.uncurry h)) (t, x) +
        (B₂ / cfg.ρ₀) * lineDeriv (e i)
          (lineDeriv (e i) (Function.uncurry fun r z ↦ B r z 1)) (t, x) -
        (B₂ / cfg.ρ₀) * lineDeriv (e i)
          (lineDeriv (e 1) (Function.uncurry fun r z ↦ B r z i)) (t, x) -
        lineDeriv (e i) (Function.uncurry fun r z ↦ Sv r z i) (t, x))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcoord_zero i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hlap_eq hh, hlap_eq hB1_cd, hdiv_B_p1, mul_zero, sub_zero] at hsum0
    have hdivSv := spatialDiv_eq_sum_lineDeriv hdSv t x
    dsimp only [e] at hsum0
    linarith
  have heq1 : linearConvectiveOp v₁ (linearConvectiveOp v₁ h) t x -
      cfg.c ^ 2 * spatialLaplacian (h t) x -
      (B₂ / cfg.ρ₀) * spatialLaplacian (fun y ↦ B t y 1) x =
      linearConvectiveOp v₁ Sh t x - spatialDiv (Sv t) x := by
    rw [hL2h]; linarith
  have heq2 : linearConvectiveOp v₁ (linearConvectiveOp v₁ (fun s y ↦ B s y 1)) t x -
      B₂ * linearConvectiveOp v₁ (linearConvectiveOp v₁ h) t x +
      cfg.c ^ 2 * B₂ * partialDeriv 1 (partialDeriv 1 (h t)) x = 0 := by
    have hv1_cd : ContDiff ℝ 2 (Function.uncurry fun s y ↦ v s y 1) := contDiff_coord_uncurry hv 1
    have hdB1w : DifferentiableAt ℝ (lineDeriv w (Function.uncurry fun s y ↦ B s y 1)) (t, x) :=
      (contDiff_one_lineDeriv hB1_cd w).differentiable one_ne_zero (t, x)
    have hdhw : DifferentiableAt ℝ (lineDeriv w (Function.uncurry h)) (t, x) :=
      (contDiff_one_lineDeriv hh w).differentiable one_ne_zero (t, x)
    have hdv1p : DifferentiableAt ℝ
        (lineDeriv (e 1) (Function.uncurry fun s y ↦ v s y 1)) (t, x) :=
      (contDiff_one_lineDeriv hv1_cd _).differentiable one_ne_zero (t, x)
    let G2 : ℝ × E3 → ℝ := fun p ↦
      lineDeriv w (Function.uncurry fun s y ↦ B s y 1) p -
        B₂ * lineDeriv w (Function.uncurry h) p -
        B₂ * lineDeriv (e 1) (Function.uncurry fun s y ↦ v s y 1) p
    have hz2 : lineDeriv w G2 (t, x) = 0 := by
      refine lineDeriv_eq_zero_of_eq_zero_on hIU ⟨ht, hx⟩ w fun ⟨s, y⟩ hsy ↦ ?_
      obtain ⟨hc, _, hind, _, _⟩ :=
        (isForcedLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _ _ _).mp hBulk s hsy.1 y hsy.2
      have hind1 := congr_arg (fun u : E3 ↦ u 1) hind
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_one,
        linearConvectiveOp_vec_coord v₁ hdB 1 s y, partialDeriv_vec_coord hdv 1 1 s y] at hind1
      rw [linearConvectiveOp_eq_lineDeriv v₁ (hdh (s, y))] at hc
      dsimp only [G2, e]; linear_combination hind1 - B₂ * hc
    rw [lineDeriv_sub (hdB1w.fun_sub (hdhw.const_mul B₂)) (hdv1p.const_mul B₂),
      lineDeriv_sub hdB1w (hdhw.const_mul B₂), lineDeriv_const_mul hdhw,
      lineDeriv_const_mul hdv1p, lineDeriv_comm hv1_cd w (e 1) (t, x)] at hz2
    have hmom1 : lineDeriv (e 1) (lineDeriv w (Function.uncurry fun s y ↦ v s y 1)) (t, x) =
        -cfg.c ^ 2 * partialDeriv 1 (partialDeriv 1 (h t)) x := by
      have hdv1w : DifferentiableAt ℝ
          (lineDeriv w (Function.uncurry fun s y ↦ v s y 1)) (t, x) :=
        (contDiff_one_lineDeriv hv1_cd w).differentiable one_ne_zero (t, x)
      have hp1h_d : DifferentiableAt ℝ (lineDeriv (e 1) (Function.uncurry h)) (t, x) :=
        (contDiff_one_lineDeriv hh (e 1)).differentiable one_ne_zero (t, x)
      let G3 : ℝ × E3 → ℝ := fun p ↦
        lineDeriv w (Function.uncurry fun s y ↦ v s y 1) p +
          cfg.c ^ 2 * lineDeriv (e 1) (Function.uncurry h) p
      have hz3 : lineDeriv (e 1) G3 (t, x) = 0 := by
        refine lineDeriv_eq_zero_of_eq_zero_on hIU ⟨ht, hx⟩ (e 1) fun ⟨s, y⟩ hsy ↦ ?_
        obtain ⟨_, hmom, _, _, hSv1⟩ :=
          (isForcedLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _ _ _).mp hBulk s hsy.1 y hsy.2
        have hm1 := congr_arg (fun u : E3 ↦ u 1) hmom
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply] at hm1
        rw [← partialDeriv_eq_fderiv (diffAt_space_of_uncurry hdh s y),
          ← partialDeriv_eq_fderiv (diffAt_space_of_uncurry hdB1 s y),
          partialDeriv_eq_lineDeriv 1 h s y,
          partialDeriv_eq_lineDeriv 1 (fun r z ↦ B r z 1) s y,
          linearConvectiveOp_vec_coord v₁ hdv 1 s y,
          partialDeriv_vec_coord hdB 1 1 s y, hSv1] at hm1
        dsimp only [G3, e]; linarith
      rw [lineDeriv_add hdv1w (hp1h_d.const_mul _), lineDeriv_const_mul hp1h_d] at hz3
      have hp11h : lineDeriv (e 1) (lineDeriv (e 1) (Function.uncurry h)) (t, x) =
          partialDeriv 1 (partialDeriv 1 (h t)) x := by
        have hp1 := partialDeriv_eq_lineDeriv 1 (fun s y ↦ partialDeriv 1 (h s) y) t x
        rw [hp1]; congr 2; ext ⟨s, y⟩; exact (partialDeriv_eq_lineDeriv 1 h s y).symm
      rw [hp11h] at hz3; linarith
    rw [hL2B1, hL2h]; rw [hmom1] at hz2; linarith
  exact ⟨heq1, heq2⟩

private lemma linearized_front_side (cfg : RectilinearConfig) (v₁ B₂ sgn : ℝ)
    {I : Set ℝ} (hI : IsOpen I) {U : Set E3}
    {f : ℝ → E2 → ℝ} {h : ℝ → E3 → ℝ} {v B Sv : ℝ → E3 → E3}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hh : ContDiff ℝ 2 (Function.uncurry h))
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hB : ContDiff ℝ 2 (Function.uncurry B))
    (hSv_cont : Continuous (Function.uncurry Sv))
    {t : ℝ} (ht : t ∈ I) {x : E3} (hx : x ∈ flatInterface)
    (hray : ∀ ε > (0 : ℝ), x + (sgn * ε) • EuclideanSpace.single 2 1 ∈ U)
    (hmom2 : ∀ y ∈ U,
      linearConvectiveOp v₁ v t y 2 + cfg.c ^ 2 * spatialGrad (h t) y 2 +
        (B₂ / cfg.ρ₀) * spatialGrad (fun z ↦ B t z 1) y 2 =
        (B₂ / cfg.ρ₀) * partialDeriv 1 (B t) y 2 + Sv t y 2)
    (hSv0 : Sv t x 2 = 0)
    (hkin : ∀ s ∈ I, ∀ z ∈ flatInterface,
      deriv (fun r ↦ f r (tangentialProj z)) s =
        v s z 2 - v₁ * tangentialPartial 0 (f s) (tangentialProj z))
    (hBn : ∀ z ∈ flatInterface, B t z 2 - B₂ * tangentialPartial 1 (f t) (tangentialProj z) = 0) :
    deriv (deriv fun s ↦ f s (tangentialProj x)) t +
      2 * v₁ * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t +
      v₁ ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) (tangentialProj x) +
      cfg.c ^ 2 * partialDeriv3 (h t) x +
      (B₂ / cfg.ρ₀) * partialDeriv3 (fun y ↦ B t y 1) x =
      (B₂ ^ 2 / cfg.ρ₀) * tangentialPartial 1 (tangentialPartial 1 (f t)) (tangentialProj x) := by
  set x' := tangentialProj x
  have hdf : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by norm_num)
  have hdh : Differentiable ℝ (Function.uncurry h) := hh.differentiable (by norm_num)
  have hdv : Differentiable ℝ (Function.uncurry v) := hv.differentiable (by norm_num)
  have hdB : Differentiable ℝ (Function.uncurry B) := hB.differentiable (by norm_num)
  have hB1_cd : ContDiff ℝ 2 (Function.uncurry fun s y ↦ B s y 1) := contDiff_coord_uncurry hB 1
  have hdB1 : Differentiable ℝ (Function.uncurry fun s y ↦ B s y 1) :=
    hB1_cd.differentiable (by norm_num)
  have hv2_cd : ContDiff ℝ 2 (Function.uncurry fun s y ↦ v s y 2) := contDiff_coord_uncurry hv 2
  have hB2_cd : ContDiff ℝ 2 (Function.uncurry fun s y ↦ B s y 2) := contDiff_coord_uncurry hB 2
  -- Step 1: Extend normal momentum equation from U to x ∈ flatInterface by continuity
  have hmom_bdry :
      lineDeriv (1, v₁ • EuclideanSpace.single 0 1)
        (Function.uncurry fun s y ↦ v s y 2) (t, x) +
      cfg.c ^ 2 * partialDeriv3 (h t) x +
      (B₂ / cfg.ρ₀) * partialDeriv3 (fun y ↦ B t y 1) x =
      (B₂ / cfg.ρ₀) * lineDeriv (0, EuclideanSpace.single 1 1)
        (Function.uncurry fun s y ↦ B s y 2) (t, x) := by
    let γ : ℝ → E3 := fun ε ↦ x + (sgn * ε) • EuclideanSpace.single 2 1
    have hγ_cont : Continuous fun ε : ℝ ↦ (t, γ ε) :=
      continuous_const.prodMk
        (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))
    have hγ_lim : Tendsto (fun ε : ℝ ↦ (t, γ ε)) (𝓝[>] 0) (𝓝 (t, x)) := by
      have hc := (hγ_cont.continuousAt (x := (0 : ℝ))).tendsto
      have h0 : (t, γ 0) = (t, x) := by simp [γ]
      rw [h0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have ht1 := ((contDiff_one_lineDeriv hv2_cd
      (1, v₁ • EuclideanSpace.single 0 1)).continuous.continuousAt.tendsto |>.comp hγ_lim)
    have ht2 := ((contDiff_one_lineDeriv hh
      (0, EuclideanSpace.single 2 1)).continuous.continuousAt.tendsto
        |>.comp hγ_lim).const_mul (cfg.c ^ 2)
    have ht3 := ((contDiff_one_lineDeriv hB1_cd
      (0, EuclideanSpace.single 2 1)).continuous.continuousAt.tendsto
        |>.comp hγ_lim).const_mul (B₂ / cfg.ρ₀)
    have ht4 := ((contDiff_one_lineDeriv hB2_cd
      (0, EuclideanSpace.single 1 1)).continuous.continuousAt.tendsto
        |>.comp hγ_lim).const_mul (B₂ / cfg.ρ₀)
    have ht5 := (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hSv_cont).continuousAt.tendsto
      |>.comp hγ_lim)
    have hL_lim := (ht1.add ht2).add ht3
    have hR_lim := ht4.add ht5
    have hev : (fun ε : ℝ ↦
        (lineDeriv (1, v₁ • EuclideanSpace.single 0 1)
          (Function.uncurry fun s z ↦ v s z 2) (t, γ ε) +
        cfg.c ^ 2 * lineDeriv (0, EuclideanSpace.single 2 1) (Function.uncurry h) (t, γ ε)) +
        (B₂ / cfg.ρ₀) * lineDeriv (0, EuclideanSpace.single 2 1)
          (Function.uncurry fun s z ↦ B s z 1) (t, γ ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦
          (B₂ / cfg.ρ₀) * lineDeriv (0, EuclideanSpace.single 1 1)
            (Function.uncurry fun s z ↦ B s z 2) (t, γ ε) + Sv t (γ ε) 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hm := hmom2 (γ ε) (hray ε hε)
      rw [linearConvectiveOp_vec_coord v₁ hdv 2 t (γ ε),
        partialDeriv_vec_coord hdB 1 2 t (γ ε),
        spatialGrad_apply, spatialGrad_apply,
        ← partialDeriv_eq_fderiv (diffAt_space_of_uncurry hdh t (γ ε)),
        ← partialDeriv_eq_fderiv (diffAt_space_of_uncurry hdB1 t (γ ε)),
        partialDeriv_eq_lineDeriv 2 h t (γ ε),
        partialDeriv_eq_lineDeriv 2 (fun s z ↦ B s z 1) t (γ ε)] at hm
      exact hm
    have hLR := tendsto_nhds_unique hL_lim (hR_lim.congr' hev.symm)
    dsimp only [Function.comp_apply, Function.uncurry, EuclideanSpace.proj] at hLR
    rw [← partialDeriv_eq_lineDeriv, ← partialDeriv3_apply,
      ← partialDeriv_eq_lineDeriv, ← partialDeriv3_apply] at hLR
    simpa [PiLp.proj_apply, hSv0] using hLR
  -- Step 2: Differentiate B_3 = B₂ ∂_2 f along x₂ on flatInterface
  have hp1_B3 :
      lineDeriv (0, EuclideanSpace.single 1 1)
        (Function.uncurry fun s y ↦ B s y 2) (t, x) =
      B₂ * tangentialPartial 1 (tangentialPartial 1 (f t)) x' := by
    have heq_s : ∀ s : ℝ,
        B t (x + s • EuclideanSpace.single 1 1) 2 =
          B₂ * tangentialPartial 1 (f t) (x' + s • EuclideanSpace.single 1 1) := fun s ↦ by
      have hmem : x + s • EuclideanSpace.single 1 (1 : ℝ) ∈ flatInterface := by
        rw [mem_flatInterface]; simp [mem_flatInterface.mp hx]
      have hproj : tangentialProj (x + s • EuclideanSpace.single 1 (1 : ℝ)) =
          x' + s • EuclideanSpace.single 1 1 := by
        ext j; fin_cases j <;> simp [x', tangentialProj_def]
      have hb := hBn _ hmem
      rw [hproj] at hb; linarith
    have hd_tp : DifferentiableAt ℝ (tangentialPartial 1 (f t)) x' := by
      have htp_eq : tangentialPartial 1 (f t) =
          fun y' ↦ lineDeriv (0, EuclideanSpace.single 1 1) (Function.uncurry f) (t, y') :=
        funext fun y' ↦ tangentialPartial_eq_lineDeriv 1 f t y'
      rw [htp_eq]
      exact diffAt_snd ((contDiff_one_lineDeriv hf _).differentiable one_ne_zero) t x'
    have hline : HasDerivAt (fun s : ℝ ↦ x' + s • EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 1 1) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 1 (1 : ℝ))).const_add x'
    have htp0 : HasFDerivAt (tangentialPartial 1 (f t))
        (fderiv ℝ (tangentialPartial 1 (f t)) x')
        (x' + (0 : ℝ) • EuclideanSpace.single 1 1) := by
      simpa using hd_tp.hasFDerivAt
    have hd1 : HasDerivAt
        (fun s : ℝ ↦ tangentialPartial 1 (f t) (x' + s • EuclideanSpace.single 1 1))
        (fderiv ℝ (tangentialPartial 1 (f t)) x' (EuclideanSpace.single 1 1)) 0 := by
      simpa [Function.comp_def] using htp0.comp_hasDerivAt 0 hline
    have hd1B := hd1.const_mul B₂
    rw [← partialDeriv_eq_lineDeriv 1 (fun s y ↦ B s y 2) t x, partialDeriv_def,
      show (fun s : ℝ ↦ B t (x + s • EuclideanSpace.single 1 1) 2) =
        fun s ↦ B₂ * tangentialPartial 1 (f t) (x' + s • EuclideanSpace.single 1 1) from
        funext heq_s,
      hd1B.deriv, tangentialPartial_def, hd1.deriv]
  -- Step 3: Differentiate kinematic condition along (1, v₁ • e_0) on I × flatInterface
  have hkin_2nd :
      lineDeriv (1, v₁ • EuclideanSpace.single 0 1)
        (Function.uncurry fun s y ↦ v s y 2) (t, x) =
      deriv (deriv fun s ↦ f s x') t +
        2 * v₁ * deriv (fun s ↦ tangentialPartial 0 (f s) x') t +
        v₁ ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) x' := by
    let ut : ℝ × E2 := (1, 0)
    let u0 : ℝ × E2 := (0, EuclideanSpace.single 0 1)
    let wf : ℝ × E2 := (1, v₁ • EuclideanSpace.single 0 1)
    have hwf_split : ∀ p : ℝ × E2,
        lineDeriv wf (Function.uncurry f) p =
          lineDeriv ut (Function.uncurry f) p + v₁ * lineDeriv u0 (Function.uncurry f) p := by
      intro p
      rw [lineDeriv_eq_fderiv (hdf p), lineDeriv_eq_fderiv (hdf p), lineDeriv_eq_fderiv (hdf p)]
      have hwf : wf = ut + v₁ • u0 := by simp [wf, ut, u0]
      rw [hwf, map_add, map_smul, smul_eq_mul]
    have hev_kin : (fun s : ℝ ↦
        Function.uncurry (fun r z ↦ v r z 2)
          ((t, x) + s • ((1 : ℝ), v₁ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) =ᶠ[𝓝 0]
        fun s : ℝ ↦ lineDeriv wf (Function.uncurry f) ((t, x') + s • wf) := by
      have ht_cont : Continuous fun s : ℝ ↦ t + s := continuous_const.add continuous_id
      have ht_mem : t + (0 : ℝ) ∈ I := by simpa using ht
      filter_upwards [ht_cont.continuousAt.eventually (hI.mem_nhds ht_mem)] with s hs
      have hz_mem : x + s • (v₁ • EuclideanSpace.single 0 (1 : ℝ)) ∈ flatInterface := by
        rw [mem_flatInterface]; simp [mem_flatInterface.mp hx]
      have hproj : tangentialProj (x + s • (v₁ • EuclideanSpace.single 0 (1 : ℝ))) =
          x' + s • (v₁ • EuclideanSpace.single 0 1) := by
        ext j; fin_cases j <;> simp [x', tangentialProj_def, mul_comm]
      have hk := hkin (t + s) hs (x + s • (v₁ • EuclideanSpace.single 0 1)) hz_mem
      rw [hproj] at hk
      dsimp only [Function.uncurry, wf]
      have hpt : (t, x') + s • ((1 : ℝ), v₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
          (t + s, x' + s • (v₁ • EuclideanSpace.single 0 1)) := by simp
      have hpx : (t, x) + s • ((1 : ℝ), v₁ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
          (t + s, x + s • (v₁ • EuclideanSpace.single 0 1)) := by simp
      rw [hpx, hpt, hwf_split, ← timeDeriv_eq_lineDeriv (hdf _), ← tangentialPartial_eq_lineDeriv]
      linarith
    have hLHS_eq : lineDeriv (1, v₁ • EuclideanSpace.single 0 1)
        (Function.uncurry fun s y ↦ v s y 2) (t, x) =
        lineDeriv wf (lineDeriv wf (Function.uncurry f)) (t, x') := by
      rw [lineDeriv, hev_kin.deriv_eq, ← lineDeriv]
    have hd_ut : ContDiff ℝ 1 (lineDeriv ut (Function.uncurry f)) := contDiff_one_lineDeriv hf ut
    have hd_u0 : ContDiff ℝ 1 (lineDeriv u0 (Function.uncurry f)) := contDiff_one_lineDeriv hf u0
    have hexp_G : ∀ {G : ℝ × E2 → ℝ}, DifferentiableAt ℝ G (t, x') →
        lineDeriv wf G (t, x') = lineDeriv ut G (t, x') + v₁ * lineDeriv u0 G (t, x') := by
      intro G hG
      rw [lineDeriv_eq_fderiv hG, lineDeriv_eq_fderiv hG, lineDeriv_eq_fderiv hG,
        show wf = ut + v₁ • u0 by simp [wf, ut, u0], map_add, map_smul, smul_eq_mul]
    have hwf2 : lineDeriv wf (lineDeriv wf (Function.uncurry f)) (t, x') =
        lineDeriv ut (lineDeriv ut (Function.uncurry f)) (t, x') +
        2 * v₁ * lineDeriv ut (lineDeriv u0 (Function.uncurry f)) (t, x') +
        v₁ ^ 2 * lineDeriv u0 (lineDeriv u0 (Function.uncurry f)) (t, x') := by
      rw [show lineDeriv wf (Function.uncurry f) = fun p ↦
          lineDeriv ut (Function.uncurry f) p + v₁ * lineDeriv u0 (Function.uncurry f) p from
          funext hwf_split,
        lineDeriv_add (hd_ut.differentiable one_ne_zero (t, x'))
          ((hd_u0.differentiable one_ne_zero (t, x')).const_mul v₁),
        lineDeriv_const_mul (hd_u0.differentiable one_ne_zero (t, x')),
        hexp_G (hd_ut.differentiable one_ne_zero (t, x')),
        hexp_G (hd_u0.differentiable one_ne_zero (t, x')),
        lineDeriv_comm hf u0 ut (t, x')]
      ring
    have hut2 : lineDeriv ut (lineDeriv ut (Function.uncurry f)) (t, x') =
        deriv (deriv fun s ↦ f s x') t := by
      have hfn : (fun s ↦ lineDeriv ut (Function.uncurry f) (s, x')) =
          deriv fun s ↦ f s x' := funext fun s ↦ (timeDeriv_eq_lineDeriv (hdf (s, x'))).symm
      rw [← timeDeriv_eq_lineDeriv_prod (hd_ut.differentiable one_ne_zero (t, x')), hfn]
    have hutu0 : lineDeriv ut (lineDeriv u0 (Function.uncurry f)) (t, x') =
        deriv (fun s ↦ tangentialPartial 0 (f s) x') t := by
      have hfn : (fun s ↦ lineDeriv u0 (Function.uncurry f) (s, x')) =
          fun s ↦ tangentialPartial 0 (f s) x' :=
        funext fun s ↦ (tangentialPartial_eq_lineDeriv 0 f s x').symm
      rw [← timeDeriv_eq_lineDeriv_prod (hd_u0.differentiable one_ne_zero (t, x')), hfn]
    have hu02 : lineDeriv u0 (lineDeriv u0 (Function.uncurry f)) (t, x') =
        tangentialPartial 0 (tangentialPartial 0 (f t)) x' := by
      have hfn : lineDeriv u0 (Function.uncurry f) =
          Function.uncurry fun s y' ↦ tangentialPartial 0 (f s) y' :=
        funext fun ⟨s, y'⟩ ↦ (tangentialPartial_eq_lineDeriv 0 f s y').symm
      rw [hfn, ← tangentialPartial_eq_lineDeriv 0 (fun s y' ↦ tangentialPartial 0 (f s) y') t x']
    rw [hLHS_eq, hwf2, hut2, hutu0, hu02]
  rw [hkin_2nd, hp1_B3] at hmom_bdry
  linear_combination hmom_bdry

/-- Inhomogeneous derivation of the 3D linearized front equation `(2.7)` and second-order
pressure-magnetic wave-jump system `(2.8)` for $C^2$ solutions of `IsForcedLinearizedMHDBulk3D` and
`SatisfiesLinearizedJump3D` whose momentum source has vanishing normal component on $\Gamma$. -/
theorem linearized_wave_jump_3d_forced (cfg : RectilinearConfig)
    {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {ShPos ShNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {SvPos SvNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hhPos : ContDiff ℝ 2 (Function.uncurry hPos))
    (hhNeg : ContDiff ℝ 2 (Function.uncurry hNeg))
    (hvPos : ContDiff ℝ 2 (Function.uncurry vPos))
    (hvNeg : ContDiff ℝ 2 (Function.uncurry vNeg))
    (hBPos : ContDiff ℝ 2 (Function.uncurry BPos))
    (hBNeg : ContDiff ℝ 2 (Function.uncurry BNeg))
    (hShPos : ContDiff ℝ 1 (Function.uncurry ShPos))
    (hShNeg : ContDiff ℝ 1 (Function.uncurry ShNeg))
    (hSvPos : ContDiff ℝ 1 (Function.uncurry SvPos))
    (hSvNeg : ContDiff ℝ 1 (Function.uncurry SvNeg))
    (hBulkPos : IsForcedLinearizedMHDBulk3D cfg cfg.v₁Pos cfg.B₂Pos I upperHalfSpace
      hPos vPos BPos ShPos SvPos)
    (hBulkNeg : IsForcedLinearizedMHDBulk3D cfg cfg.v₁Neg cfg.B₂Neg I lowerHalfSpace
      hNeg vNeg BNeg ShNeg SvNeg)
    (hSvGamma : ∀ t ∈ I, ∀ x ∈ flatInterface, SvPos t x 2 = 0 ∧ SvNeg t x 2 = 0)
    (hJump : ∀ t ∈ I, SatisfiesLinearizedJump3D cfg f t hPos hNeg vPos vNeg BPos BNeg) :
    (∀ t ∈ I, SatisfiesLinearizedFrontEq3D cfg f t hPos hNeg BPos BNeg) ∧
    IsLinearizedWaveJump3D cfg I f hPos hNeg
      (fun t x ↦ BPos t x 1) (fun t x ↦ BNeg t x 1)
      (fun t x ↦ linearConvectiveOp cfg.v₁Pos ShPos t x - spatialDiv (SvPos t) x)
      (fun t x ↦ linearConvectiveOp cfg.v₁Neg ShNeg t x - spatialDiv (SvNeg t) x) := by
  have hWavePos := linearized_bulk_wave_side cfg cfg.v₁Pos cfg.B₂Pos hI isOpen_upperHalfSpace
    hhPos hvPos hBPos hShPos hSvPos hBulkPos
  have hWaveNeg := linearized_bulk_wave_side cfg cfg.v₁Neg cfg.B₂Neg hI isOpen_lowerHalfSpace
    hhNeg hvNeg hBNeg hShNeg hSvNeg hBulkNeg
  have hSides : ∀ t ∈ I, ∀ x ∈ flatInterface,
      (deriv (deriv fun s ↦ f s (tangentialProj x)) t +
        2 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t +
        cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) (tangentialProj x) +
        cfg.c ^ 2 * partialDeriv3 (hPos t) x +
        (cfg.B₂Pos / cfg.ρ₀) * partialDeriv3 (fun y ↦ BPos t y 1) x =
        (cfg.B₂Pos ^ 2 / cfg.ρ₀) *
          tangentialPartial 1 (tangentialPartial 1 (f t)) (tangentialProj x)) ∧
      (deriv (deriv fun s ↦ f s (tangentialProj x)) t -
        2 * cfg.v₁Pos * deriv (fun s ↦ tangentialPartial 0 (f s) (tangentialProj x)) t +
        cfg.v₁Pos ^ 2 * tangentialPartial 0 (tangentialPartial 0 (f t)) (tangentialProj x) +
        cfg.c ^ 2 * partialDeriv3 (hNeg t) x +
        (cfg.B₂Neg / cfg.ρ₀) * partialDeriv3 (fun y ↦ BNeg t y 1) x =
        (cfg.B₂Pos ^ 2 / cfg.ρ₀) *
          tangentialPartial 1 (tangentialPartial 1 (f t)) (tangentialProj x)) := by
    intro t ht x hx
    have hPosSide := linearized_front_side cfg cfg.v₁Pos cfg.B₂Pos 1 hI hf hhPos hvPos hBPos
      hSvPos.continuous ht hx
      (fun ε hε ↦ by rw [mem_upperHalfSpace]; simp [mem_flatInterface.mp hx, hε])
      (fun y hy ↦ congr_arg (fun u : E3 ↦ u 2)
        ((isForcedLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _ _ _).mp hBulkPos t ht y hy).2.1)
      (hSvGamma t ht x hx).1
      (fun s hs z hz ↦ ((satisfiesLinearizedJump3D_def _ _ _ _ _ _ _ _ _).mp (hJump s hs) z hz).1)
      (fun z hz ↦
        ((satisfiesLinearizedJump3D_def _ _ _ _ _ _ _ _ _).mp (hJump t ht) z hz).2.2.2.2.1)
    have hNegSide := linearized_front_side cfg cfg.v₁Neg cfg.B₂Neg (-1) hI hf hhNeg hvNeg hBNeg
      hSvNeg.continuous ht hx
      (fun ε hε ↦ by rw [mem_lowerHalfSpace]; simp [mem_flatInterface.mp hx, hε])
      (fun y hy ↦ congr_arg (fun u : E3 ↦ u 2)
        ((isForcedLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _ _ _).mp hBulkNeg t ht y hy).2.1)
      (hSvGamma t ht x hx).2
      (fun s hs z hz ↦ ((satisfiesLinearizedJump3D_def _ _ _ _ _ _ _ _ _).mp (hJump s hs) z hz).2.1)
      (fun z hz ↦
        ((satisfiesLinearizedJump3D_def _ _ _ _ _ _ _ _ _).mp (hJump t ht) z hz).2.2.2.2.2)
    rw [cfg.v₁Neg_eq_neg, cfg.B₂Neg_sq_eq] at hNegSide
    exact ⟨hPosSide, by linarith⟩
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [satisfiesLinearizedFrontEq3D_def]
    intro x hx
    obtain ⟨hP, hN⟩ := hSides t ht x hx
    dsimp only
    linarith
  · rw [isLinearizedWaveJump3D_def]
    refine ⟨hWavePos, hWaveNeg, fun t ht x hx ↦ ?_⟩
    obtain ⟨hP, hN⟩ := hSides t ht x hx
    have hJ0 := ((satisfiesLinearizedJump3D_def _ _ _ _ _ _ _ _ _).mp (hJump t ht) x hx).2.2.1
    refine ⟨hJ0, ?_⟩
    rw [interfaceJump_apply]
    have hρ : cfg.ρ₀ ≠ 0 := cfg.hρ₀.ne'
    have hdivP : cfg.B₂Pos / cfg.ρ₀ = cfg.ρ₀⁻¹ * cfg.B₂Pos := by ring
    have hdivN : cfg.B₂Neg / cfg.ρ₀ = cfg.ρ₀⁻¹ * cfg.B₂Neg := by ring
    rw [hdivP] at hP
    rw [hdivN] at hN
    linarith

/-- Homogeneous derivation of Equations `(2.7)` and `(2.8)` (`K = 0`) from the 3D linearized MHD
system `(2.5)` and jump conditions `(2.6)`. -/
theorem linearized_front_and_wave_jump_3d (cfg : RectilinearConfig)
    {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hhPos : ContDiff ℝ 2 (Function.uncurry hPos))
    (hhNeg : ContDiff ℝ 2 (Function.uncurry hNeg))
    (hvPos : ContDiff ℝ 2 (Function.uncurry vPos))
    (hvNeg : ContDiff ℝ 2 (Function.uncurry vNeg))
    (hBPos : ContDiff ℝ 2 (Function.uncurry BPos))
    (hBNeg : ContDiff ℝ 2 (Function.uncurry BNeg))
    (hBulkPos : IsLinearizedMHDBulk3D cfg cfg.v₁Pos cfg.B₂Pos I upperHalfSpace hPos vPos BPos)
    (hBulkNeg : IsLinearizedMHDBulk3D cfg cfg.v₁Neg cfg.B₂Neg I lowerHalfSpace hNeg vNeg BNeg)
    (hJump : ∀ t ∈ I, SatisfiesLinearizedJump3D cfg f t hPos hNeg vPos vNeg BPos BNeg) :
    (∀ t ∈ I, SatisfiesLinearizedFrontEq3D cfg f t hPos hNeg BPos BNeg) ∧
    IsLinearizedWaveJump3D cfg I f hPos hNeg
      (fun t x ↦ BPos t x 1) (fun t x ↦ BNeg t x 1) 0 0 := by
  have hFPos : IsForcedLinearizedMHDBulk3D cfg cfg.v₁Pos cfg.B₂Pos I upperHalfSpace
      hPos vPos BPos 0 0 := by
    rw [isForcedLinearizedMHDBulk3D_def]
    intro t ht x hx
    obtain ⟨h1, h2, h3, h4⟩ := (isLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _).mp hBulkPos t ht x hx
    exact ⟨h1, by simpa using h2, by simpa using h3, h4, rfl⟩
  have hFNeg : IsForcedLinearizedMHDBulk3D cfg cfg.v₁Neg cfg.B₂Neg I lowerHalfSpace
      hNeg vNeg BNeg 0 0 := by
    rw [isForcedLinearizedMHDBulk3D_def]
    intro t ht x hx
    obtain ⟨h1, h2, h3, h4⟩ := (isLinearizedMHDBulk3D_def _ _ _ _ _ _ _ _).mp hBulkNeg t ht x hx
    exact ⟨h1, by simpa using h2, by simpa using h3, h4, rfl⟩
  have h0_sc : ContDiff ℝ 1 (Function.uncurry (0 : ℝ → E3 → ℝ)) := contDiff_const
  have h0_vec : ContDiff ℝ 1 (Function.uncurry (0 : ℝ → E3 → E3)) := contDiff_const
  obtain ⟨hFront, hWave⟩ := linearized_wave_jump_3d_forced cfg hI hf hhPos hhNeg hvPos hvNeg
    hBPos hBNeg h0_sc h0_sc h0_vec h0_vec hFPos hFNeg (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hJump
  have hz : (fun t x ↦ linearConvectiveOp cfg.v₁Pos (0 : ℝ → E3 → ℝ) t x -
      spatialDiv ((0 : ℝ → E3 → E3) t) x) = 0 := by
    ext t x; simp [linearConvectiveOp_apply, partialDeriv_def, spatialDiv_apply]
  have hz' : (fun t x ↦ linearConvectiveOp cfg.v₁Neg (0 : ℝ → E3 → ℝ) t x -
      spatialDiv ((0 : ℝ → E3 → E3) t) x) = 0 := by
    ext t x; simp [linearConvectiveOp_apply, partialDeriv_def, spatialDiv_apply]
  rw [hz, hz'] at hWave
  exact ⟨hFront, hWave⟩

end Papers.arxiv_2504_18303
