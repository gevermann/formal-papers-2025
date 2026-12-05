module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2501_16660.StabilizingFunction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Symmetric Surface Energy Matrix and Local Energy Estimate (`arXiv:2501.16660v1`)

This module formalizes the planar Frenet frame, symmetric surface energy matrix, geometric
curvature identity, conservative formulation, optimal local energy estimate, and benchmark
anisotropy profiles for two-dimensional anisotropic surface diffusion (`arXiv:2501.16660v1`,
Sections 1, 2.1, 4.2, and 6) on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

Given an inclination angle $\theta \in \mathbb{R}$, we define the unit tangent vector
$\boldsymbol{\tau}(\theta) = (\cos\theta, \sin\theta)^T$, the outward unit normal vector
$\boldsymbol{n}(\theta) = (-\sin\theta, \cos\theta)^T$, the clockwise perpendicular rotation
$(v_0, v_1)^\perp = (v_1, -v_0)^T$, and the principal inclination angle
$\mathrm{arg}(v_0 + i v_1) \in (-\pi, \pi]$ of a planar vector. For a surface energy density
$\gamma : \mathbb{R} \to \mathbb{R}$ and stabilizing function $k : \mathbb{R} \to \mathbb{R}$, we
construct the $2 \times 2$ symmetric surface energy matrix
$\hat{\boldsymbol{Z}}_k(\theta) = \gamma(\theta) I_2 + \gamma'(\theta) L_\theta +
k(\theta)\boldsymbol{n}(\theta)\boldsymbol{n}(\theta)^T$ and its Euclidean linear operator
`Papers.arxiv_2501_16660.surfaceEnergyLin`, establishing:
1. Symmetry, $2\pi$-periodicity, normal-vector parameterization on the unit circle via
   `Real.Angle ≃ Metric.sphere 0 1`, action on the Frenet frame
   $\hat{\boldsymbol{Z}}_k(\theta)\boldsymbol{\tau}(\theta) =
   \gamma(\theta)\boldsymbol{\tau}(\theta) + \gamma'(\theta)\boldsymbol{n}(\theta)$ (independent of
   $k$), and polar bilinear identities in terms of `Papers.arxiv_2501_16660.auxP` and
   `Papers.arxiv_2501_16660.auxQ`.
2. The geometric identity
   $\mu \boldsymbol{n} + \partial_s(\hat{\boldsymbol{Z}}_k(\theta)\partial_s\boldsymbol{X}) = 0$
   for any $C^2$ surface energy density $\gamma$ and arbitrary stabilizing function $k$, together
   with equivalence between strong normal evolution and the conservative PDE system.
3. The local energy estimate whenever $k(\theta) \ge k_0(\theta)$ under
   $3\gamma(\theta) - \gamma(\theta - \pi) \ge 0$, its coordinate-free `vecAngle` form valid for
   all $\boldsymbol{p} \in \mathbb{R}^2$ (including $\boldsymbol{p} = \boldsymbol{0}$), and
   matrix-independent necessity and optimality of $3\gamma(\theta) - \gamma(\theta - \pi) \ge 0$.
4. Sharp parameter thresholds for $m$-fold and $3$-fold anisotropies, admissibility of regularized
   crystalline anisotropies for arbitrary fold $m \in \mathbb{N}$, and the symmetric-difference
   manifold distance identity.

## Main declarations

* `Papers.arxiv_2501_16660.unitTangent`, `Papers.arxiv_2501_16660.unitNormal`,
  `Papers.arxiv_2501_16660.perpVec`, `Papers.arxiv_2501_16660.vecAngle`: planar Frenet frame,
  orthogonal rotation, and inclination angle.
* `Papers.arxiv_2501_16660.reflectionMatrix`, `Papers.arxiv_2501_16660.normalProjMatrix`,
  `Papers.arxiv_2501_16660.surfaceEnergyMatrix`, `Papers.arxiv_2501_16660.surfaceEnergyLin`:
  symmetric surface energy matrix $\hat{\boldsymbol{Z}}_k(\theta)$ and its Euclidean linear
  operator.
* `Papers.arxiv_2501_16660.unitNormalAngleEquiv`: bijection between `Real.Angle` and the unit
  circle in `EuclideanSpace ℝ (Fin 2)` induced by `unitNormal`.
* `Papers.arxiv_2501_16660.arclengthCurvature`, `Papers.arxiv_2501_16660.weightedCurvature`:
  arc-length curvature $\kappa = -(\partial_{ss}\boldsymbol{X})\cdot\boldsymbol{n}$ and weighted
  curvature $\mu = [\gamma(\theta) + \gamma''(\theta)]\kappa$.
* `Papers.arxiv_2501_16660.hasDerivAt_surfaceEnergyLin_tangent`,
  `Papers.arxiv_2501_16660.weightedCurvature_smul_unitNormal_add_deriv_surfaceEnergyLin`:
  geometric divergence identity for $\hat{\boldsymbol{Z}}_k(\theta)\partial_s\boldsymbol{X}$.
* `Papers.arxiv_2501_16660.conservative_system_iff_strong_evolution`: equivalence between strong
  normal surface diffusion and the conservative PDE system.
* `Papers.arxiv_2501_16660.local_energy_estimate_polar`,
  `Papers.arxiv_2501_16660.exists_stabilizing_local_energy_estimate`,
  `Papers.arxiv_2501_16660.local_energy_estimate_vecAngle`: optimal local energy estimates.
* `Papers.arxiv_2501_16660.three_mul_sub_shift_pi_nonneg_of_local_energy_estimate`,
  `Papers.arxiv_2501_16660.exists_local_energy_estimate_iff_three_mul_sub_shift_pi_nonneg`:
  matrix-independent necessity and equivalence of $3\gamma(\theta) - \gamma(\theta - \pi) \ge 0$.
* `Papers.arxiv_2501_16660.mFoldAnisotropy`, `Papers.arxiv_2501_16660.threeFoldAnisotropy`,
  `Papers.arxiv_2501_16660.regCrystallineAnisotropy`,
  `Papers.arxiv_2501_16660.toReal_measure_symmDiff`: anisotropy benchmarks, sharp
  stability/convexity thresholds, and manifold distance identity.

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* `\eqref{eqn:surf diffusion}`, `\eqref{eqn:weighted curvature}`:
  `Papers.arxiv_2501_16660.arclengthCurvature`, `Papers.arxiv_2501_16660.weightedCurvature`,
  `Papers.arxiv_2501_16660.weightedCurvature_const_one`
* `\eqref{def:surf energy mat}`, `\eqref{eqn:Gk*tau}`:
  `Papers.arxiv_2501_16660.reflectionMatrix`, `Papers.arxiv_2501_16660.normalProjMatrix`,
  `Papers.arxiv_2501_16660.surfaceEnergyMatrix`, `Papers.arxiv_2501_16660.surfaceEnergyLin`,
  `Papers.arxiv_2501_16660.surfaceEnergyMatrix_eq_decomp`,
  `Papers.arxiv_2501_16660.surfaceEnergyLin_unitTangent`,
  `Papers.arxiv_2501_16660.unitNormalAngleEquiv`,
  `Papers.arxiv_2501_16660.normalProjMatrix_eq_of_unitNormal`,
  `Papers.arxiv_2501_16660.reflectionMatrix_eq_of_unitNormal`
* `\eqref{eqn:geo id}`, `\eqref{eqn:weighted curvature vec}`, `\eqref{eqn:mu*n}`:
  `Papers.arxiv_2501_16660.hasDerivAt_surfaceEnergyLin_tangent`,
  `Papers.arxiv_2501_16660.weightedCurvature_smul_unitNormal_add_deriv_surfaceEnergyLin`
* `\eqref{eqn:conservative form}`, `\eqref{eqn:conservative form a}`,
  `\eqref{eqn:conservative form b}`:
  `Papers.arxiv_2501_16660.smul_unitNormal_add_deriv_surfaceEnergyLin_eq_zero_iff`,
  `Papers.arxiv_2501_16660.conservative_system_iff_strong_evolution`
* `\label{thm:loc energy est}`, `\eqref{eqn:loc energy est}`:
  `Papers.arxiv_2501_16660.inner_surfaceEnergyLin_unitTangent_self`,
  `Papers.arxiv_2501_16660.inner_surfaceEnergyLin_unitTangent_unitTangent`,
  `Papers.arxiv_2501_16660.local_energy_estimate_polar`,
  `Papers.arxiv_2501_16660.exists_stabilizing_local_energy_estimate`,
  `Papers.arxiv_2501_16660.local_energy_estimate_vecAngle`
* `\label{rem:indep of Z}`, `\eqref{eqn:energy stab cond b}`:
  `Papers.arxiv_2501_16660.three_mul_sub_shift_pi_nonneg_of_local_energy_estimate`,
  `Papers.arxiv_2501_16660.exists_local_energy_estimate_iff_three_mul_sub_shift_pi_nonneg`
* `\label{sec:numer}`:
  `Papers.arxiv_2501_16660.mFoldAnisotropy`, `Papers.arxiv_2501_16660.threeFoldAnisotropy`,
  `Papers.arxiv_2501_16660.forall_three_mul_threeFoldAnisotropy_sub_shift_pi_nonneg_iff`,
  `Papers.arxiv_2501_16660.forall_mFoldAnisotropy_add_iteratedDeriv_two_pos_iff`,
  `Papers.arxiv_2501_16660.mFoldAnisotropy_two_mul_sub_pi`,
  `Papers.arxiv_2501_16660.regCrystallineAnisotropy`,
  `Papers.arxiv_2501_16660.contDiff_regCrystallineAnisotropy`,
  `Papers.arxiv_2501_16660.periodic_regCrystallineAnisotropy`,
  `Papers.arxiv_2501_16660.three_mul_regCrystallineAnisotropy_sub_shift_pi_nonneg`,
  `Papers.arxiv_2501_16660.toReal_measure_symmDiff`
-/

public section

namespace Papers.arxiv_2501_16660

open Filter MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology

/-! ### Planar frame, orthogonal rotation, and inclination angle -/

/-- The unit tangent vector `τ(θ) = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- Definitional expansion of `unitTangent`. -/
theorem unitTangent_def (θ : ℝ) : unitTangent θ = !₂[Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =] theorem unitTangent_apply_zero (θ : ℝ) : unitTangent θ 0 = Real.cos θ := by rfl

@[simp, grind =] theorem unitTangent_apply_one (θ : ℝ) : unitTangent θ 1 = Real.sin θ := by rfl

/-- The outward unit normal vector `n(θ) = (-sin θ, cos θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin θ, Real.cos θ]

/-- Definitional expansion of `unitNormal`. -/
theorem unitNormal_def (θ : ℝ) : unitNormal θ = !₂[-Real.sin θ, Real.cos θ] := by rfl

@[simp, grind =] theorem unitNormal_apply_zero (θ : ℝ) : unitNormal θ 0 = -Real.sin θ := by rfl

@[simp, grind =] theorem unitNormal_apply_one (θ : ℝ) : unitNormal θ 1 = Real.cos θ := by rfl

/-- The clockwise perpendicular rotation `v^⊥ = (v₁, -v₀)` on `EuclideanSpace ℝ (Fin 2)`, chosen
so that `-perpVec (unitTangent θ) = unitNormal θ`. -/
noncomputable def perpVec (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 1, -v 0]

/-- Definitional expansion of `perpVec`. -/
theorem perpVec_def (v : EuclideanSpace ℝ (Fin 2)) : perpVec v = !₂[v 1, -v 0] := by rfl

@[simp, grind =] theorem perpVec_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : perpVec v 0 = v 1 := by
  rfl

@[simp, grind =] theorem perpVec_apply_one (v : EuclideanSpace ℝ (Fin 2)) : perpVec v 1 = -v 0 := by
  rfl

/-- The principal inclination angle `arg(v₀ + i v₁) ∈ (-π, π]` of a planar vector `v`, defaulting
to `0` at `v = 0`. -/
noncomputable def vecAngle (v : EuclideanSpace ℝ (Fin 2)) : ℝ := Complex.arg ⟨v 0, v 1⟩

/-- Definitional expansion of `vecAngle`. -/
theorem vecAngle_def (v : EuclideanSpace ℝ (Fin 2)) : vecAngle v = Complex.arg ⟨v 0, v 1⟩ := by rfl

@[simp, grind =] theorem vecAngle_zero : vecAngle 0 = 0 := by
  have hz : (⟨(0 : EuclideanSpace ℝ (Fin 2)) 0, (0 : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp
  rw [vecAngle_def, hz, Complex.arg_zero]

private lemma inner_euclideanFin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_euclideanFin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

/-- Self-inner product `⟪τ(θ), τ(θ)⟫ = 1` of the unit tangent vector. -/
theorem inner_unitTangent_self (θ : ℝ) : ⟪unitTangent θ, unitTangent θ⟫_ℝ = 1 := by
  rw [inner_euclideanFin2]
  simp only [unitTangent_apply_zero, unitTangent_apply_one, ← sq]
  exact Real.cos_sq_add_sin_sq θ

/-- Self-inner product `⟪n(θ), n(θ)⟫ = 1` of the unit normal vector. -/
theorem inner_unitNormal_self (θ : ℝ) : ⟪unitNormal θ, unitNormal θ⟫_ℝ = 1 := by
  rw [inner_euclideanFin2]
  simp only [unitNormal_apply_zero, unitNormal_apply_one]
  linear_combination Real.sin_sq_add_cos_sq θ

@[simp, grind =] theorem norm_unitTangent (θ : ℝ) : ‖unitTangent θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [unitTangent_apply_zero, unitTangent_apply_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp, grind =] theorem norm_unitNormal (θ : ℝ) : ‖unitNormal θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [unitNormal_apply_zero, unitNormal_apply_one, Real.norm_eq_abs, abs_neg, sq_abs]
  rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- `unitTangent θ` is nonzero for every angle `θ`. -/
theorem unitTangent_ne_zero (θ : ℝ) : unitTangent θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_unitTangent]; exact one_ne_zero

/-- `unitNormal θ` is nonzero for every angle `θ`. -/
theorem unitNormal_ne_zero (θ : ℝ) : unitNormal θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_unitNormal]; exact one_ne_zero

@[simp, grind =] theorem norm_perpVec (v : EuclideanSpace ℝ (Fin 2)) : ‖perpVec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perpVec_apply_zero, perpVec_apply_one, Real.norm_eq_abs, abs_neg, sq_abs, add_comm]

@[simp, grind =] theorem perpVec_eq_zero_iff {v : EuclideanSpace ℝ (Fin 2)} :
    perpVec v = 0 ↔ v = 0 := by
  rw [← norm_eq_zero, norm_perpVec, norm_eq_zero]

@[simp, grind =] theorem inner_unitTangent_unitNormal (θ : ℝ) :
    ⟪unitTangent θ, unitNormal θ⟫_ℝ = 0 := by
  rw [inner_euclideanFin2]; simp; ring

@[simp, grind =] theorem inner_unitNormal_unitTangent (θ : ℝ) :
    ⟪unitNormal θ, unitTangent θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_unitTangent_unitNormal]

/-- Inner product of two unit tangent vectors in terms of the angle difference `θ - φ`. -/
theorem inner_unitTangent_unitTangent (φ θ : ℝ) :
    ⟪unitTangent φ, unitTangent θ⟫_ℝ = Real.cos (θ - φ) := by
  rw [inner_euclideanFin2, Real.cos_sub]; simp; ring

/-- Inner product of `unitTangent φ` with `unitNormal θ` in terms of `θ - φ`. -/
theorem inner_unitTangent_unitNormal_sub (φ θ : ℝ) :
    ⟪unitTangent φ, unitNormal θ⟫_ℝ = -Real.sin (θ - φ) := by
  rw [inner_euclideanFin2, Real.sin_sub]; simp; ring

@[simp, grind =] theorem inner_perpVec_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpVec v, v⟫_ℝ = 0 := by
  rw [inner_euclideanFin2]; simp; ring

@[simp, grind =] theorem inner_self_perpVec (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, perpVec v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perpVec_self]

/-- Orthonormal frame expansion of any vector `v : EuclideanSpace ℝ (Fin 2)` in the basis
`(unitTangent θ, unitNormal θ)`. -/
theorem eq_inner_unitTangent_add_inner_unitNormal (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, unitTangent θ⟫_ℝ • unitTangent θ + ⟪v, unitNormal θ⟫_ℝ • unitNormal θ := by
  ext i
  rw [inner_euclideanFin2, inner_euclideanFin2]
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitTangent_apply_zero, unitTangent_apply_one, unitNormal_apply_zero, unitNormal_apply_one]
    linear_combination -v 0 * Real.cos_sq_add_sin_sq θ
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitTangent_apply_zero, unitTangent_apply_one, unitNormal_apply_zero, unitNormal_apply_one]
    linear_combination -v 1 * Real.cos_sq_add_sin_sq θ

/-- Expansion of `unitTangent φ` in the orthonormal frame `(unitTangent θ, unitNormal θ)`. -/
theorem unitTangent_eq_cos_smul_sub_sin_smul (φ θ : ℝ) :
    unitTangent φ = Real.cos (θ - φ) • unitTangent θ - Real.sin (θ - φ) • unitNormal θ := by
  have hexp := eq_inner_unitTangent_add_inner_unitNormal θ (unitTangent φ)
  rwa [inner_unitTangent_unitTangent, inner_unitTangent_unitNormal_sub, neg_smul,
    ← sub_eq_add_neg] at hexp

/-- `unitTangent` is `2π`-periodic. -/
theorem periodic_unitTangent : Function.Periodic unitTangent (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `unitNormal` is `2π`-periodic. -/
theorem periodic_unitNormal : Function.Periodic unitNormal (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

@[simp, grind =] theorem unitTangent_add_two_pi (θ : ℝ) :
    unitTangent (θ + 2 * Real.pi) = unitTangent θ := periodic_unitTangent θ

@[simp, grind =] theorem unitNormal_add_two_pi (θ : ℝ) :
    unitNormal (θ + 2 * Real.pi) = unitNormal θ := periodic_unitNormal θ

@[simp, grind =] theorem unitTangent_sub_pi (θ : ℝ) :
    unitTangent (θ - Real.pi) = -unitTangent θ := by
  ext i; fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

@[simp, grind =] theorem unitNormal_sub_pi (θ : ℝ) : unitNormal (θ - Real.pi) = -unitNormal θ := by
  ext i; fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

@[simp, grind =] theorem unitTangent_add_pi (θ : ℝ) :
    unitTangent (θ + Real.pi) = -unitTangent θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

@[simp, grind =] theorem unitNormal_add_pi (θ : ℝ) : unitNormal (θ + Real.pi) = -unitNormal θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma hasDerivAt_euclideanFin2 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (h0 : HasDerivAt (fun t ↦ f t 0) (f' 0) x) (h1 : HasDerivAt (fun t ↦ f t 1) (f' 1) x) :
    HasDerivAt f f' x := by
  have hsum := (h0.smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).add
    (h1.smul_const (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)))
  have hf'_eq : f' 0 • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
      f' 1 • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = f' := by ext i; fin_cases i <;> simp
  refine (hsum.congr_deriv hf'_eq).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  ext i; fin_cases i <;> simp

/-- Derivative of `unitTangent`: `∂_θ τ(θ) = n(θ)`. -/
theorem hasDerivAt_unitTangent (θ : ℝ) : HasDerivAt unitTangent (unitNormal θ) θ :=
  hasDerivAt_euclideanFin2 (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)

/-- Derivative of `unitNormal`: `∂_θ n(θ) = -τ(θ)`. -/
theorem hasDerivAt_unitNormal (θ : ℝ) : HasDerivAt unitNormal (-unitTangent θ) θ :=
  hasDerivAt_euclideanFin2 (Real.hasDerivAt_sin θ).neg (Real.hasDerivAt_cos θ)

@[simp, grind =] theorem deriv_unitTangent (θ : ℝ) : deriv unitTangent θ = unitNormal θ :=
  (hasDerivAt_unitTangent θ).deriv

@[simp, grind =] theorem deriv_unitNormal (θ : ℝ) : deriv unitNormal θ = -unitTangent θ :=
  (hasDerivAt_unitNormal θ).deriv

@[simp, grind =] theorem perpVec_zero : perpVec 0 = 0 := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem perpVec_neg (v : EuclideanSpace ℝ (Fin 2)) :
    perpVec (-v) = -perpVec v := by
  ext i; fin_cases i <;> simp

/-- `perpVec` is additive. -/
theorem perpVec_add (u v : EuclideanSpace ℝ (Fin 2)) : perpVec (u + v) = perpVec u + perpVec v := by
  ext i; fin_cases i <;> simp [add_comm]

/-- `perpVec` preserves subtraction. -/
theorem perpVec_sub (u v : EuclideanSpace ℝ (Fin 2)) : perpVec (u - v) = perpVec u - perpVec v := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg, add_comm]

/-- `perpVec` commutes with real scalar multiplication. -/
theorem perpVec_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : perpVec (c • v) = c • perpVec v := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem perpVec_perpVec (v : EuclideanSpace ℝ (Fin 2)) :
    perpVec (perpVec v) = -v := by ext i; fin_cases i <;> simp

/-- Negative clockwise perpendicular of `unitTangent θ` equals `unitNormal θ`. -/
theorem neg_perpVec_unitTangent (θ : ℝ) :
    -perpVec (unitTangent θ) = unitNormal θ := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem perpVec_unitTangent (θ : ℝ) : perpVec (unitTangent θ) = -unitNormal θ := by
  rw [← neg_perpVec_unitTangent, neg_neg]

@[simp, grind =] theorem perpVec_unitNormal (θ : ℝ) : perpVec (unitNormal θ) = unitTangent θ := by
  rw [← neg_perpVec_unitTangent, perpVec_neg, perpVec_perpVec, neg_neg]

/-- Two-dimensional cross-product identity `⟪-perpVec u, v⟫_ℝ = u 0 * v 1 - u 1 * v 0`. -/
theorem inner_neg_perpVec (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪-perpVec u, v⟫_ℝ = u 0 * v 1 - u 1 * v 0 := by
  rw [inner_euclideanFin2]; simp; ring

private lemma norm_complex_mk_eq_norm (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
  have hc : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  rw [← Real.sqrt_sq (norm_nonneg (⟨v 0, v 1⟩ : ℂ)), hc, ← norm_sq_euclideanFin2,
    Real.sqrt_sq (norm_nonneg v)]

/-- Polar decomposition `‖v‖ • unitTangent (vecAngle v) = v`, valid for every vector
`v : EuclideanSpace ℝ (Fin 2)` including `v = 0`. -/
@[simp, grind =] theorem norm_smul_unitTangent_vecAngle (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ • unitTangent (vecAngle v) = v := by
  ext i
  rw [← norm_complex_mk_eq_norm v, vecAngle_def]
  fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]

/-- For a nonzero planar vector `v`, `cos (vecAngle v) = v 0 / ‖v‖`. -/
theorem cos_vecAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Real.cos (vecAngle v) = v 0 / ‖v‖ := by
  have h0 := congr_fun (congr_arg WithLp.ofLp (norm_smul_unitTangent_vecAngle v)) 0
  simp only [PiLp.smul_apply, smul_eq_mul, unitTangent_apply_zero] at h0
  rw [eq_div_iff (norm_ne_zero_iff.mpr hv), mul_comm, h0]

/-- For a nonzero planar vector `v`, `sin (vecAngle v) = v 1 / ‖v‖`. -/
theorem sin_vecAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Real.sin (vecAngle v) = v 1 / ‖v‖ := by
  have h1 := congr_fun (congr_arg WithLp.ofLp (norm_smul_unitTangent_vecAngle v)) 1
  simp only [PiLp.smul_apply, smul_eq_mul, unitTangent_apply_one] at h1
  rw [eq_div_iff (norm_ne_zero_iff.mpr hv), mul_comm, h1]

/-- Normalized tangent formula `unitTangent (vecAngle v) = ‖v‖⁻¹ • v` for `v ≠ 0`. -/
theorem unitTangent_vecAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    unitTangent (vecAngle v) = ‖v‖⁻¹ • v := by
  calc
    unitTangent (vecAngle v) = ‖v‖⁻¹ • (‖v‖ • unitTangent (vecAngle v)) :=
      (inv_smul_smul₀ (norm_ne_zero_iff.mpr hv) _).symm
    _ = ‖v‖⁻¹ • v := by rw [norm_smul_unitTangent_vecAngle]

/-- Normalized normal formula `unitNormal (vecAngle v) = -(‖v‖⁻¹ • perpVec v)` for `v ≠ 0`. -/
theorem unitNormal_vecAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    unitNormal (vecAngle v) = -(‖v‖⁻¹ • perpVec v) := by
  rw [← neg_perpVec_unitTangent, unitTangent_vecAngle hv, perpVec_smul]

/-- Any `2π`-periodic function `f` takes the same value at `vecAngle v` and `θ` whenever
`v = r • unitTangent θ` with `0 < r`. -/
theorem periodic_apply_vecAngle_of_pos_smul {α : Type*} {f : ℝ → α}
    (hf : Function.Periodic f (2 * Real.pi)) {v : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hr : 0 < r) (hv : v = r • unitTangent θ) : f (vecAngle v) = f θ := by
  have hz : (⟨v 0, v 1⟩ : ℂ) = (r : ℂ) * Complex.exp (θ * Complex.I) := by
    subst hv
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [vecAngle_def, hz, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
  have hmod := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ
  rw [zsmul_eq_mul] at hmod
  nth_rw 2 [← hmod]
  exact (hf.int_mul (toIocDiv Real.two_pi_pos (-Real.pi) θ) _).symm

/-! ### Symmetric surface energy matrix and normal-vector parameterization -/

/-- The `2 × 2` reflection matrix `L_θ = !![-sin(2θ), cos(2θ); cos(2θ), sin(2θ)]` mapping
`unitTangent θ` to `unitNormal θ`. -/
noncomputable def reflectionMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin (2 * θ), Real.cos (2 * θ); Real.cos (2 * θ), Real.sin (2 * θ)]

/-- Definitional expansion of `reflectionMatrix`. -/
theorem reflectionMatrix_def (θ : ℝ) :
    reflectionMatrix θ =
      !![-Real.sin (2 * θ), Real.cos (2 * θ); Real.cos (2 * θ), Real.sin (2 * θ)] := by rfl

@[simp, grind =] theorem reflectionMatrix_apply_zero_zero (θ : ℝ) :
    reflectionMatrix θ 0 0 = -Real.sin (2 * θ) := by rfl

@[simp, grind =] theorem reflectionMatrix_apply_zero_one (θ : ℝ) :
    reflectionMatrix θ 0 1 = Real.cos (2 * θ) := by rfl

@[simp, grind =] theorem reflectionMatrix_apply_one_zero (θ : ℝ) :
    reflectionMatrix θ 1 0 = Real.cos (2 * θ) := by rfl

@[simp, grind =] theorem reflectionMatrix_apply_one_one (θ : ℝ) :
    reflectionMatrix θ 1 1 = Real.sin (2 * θ) := by rfl

/-- `reflectionMatrix θ` is symmetric. -/
theorem isSymm_reflectionMatrix (θ : ℝ) : (reflectionMatrix θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `reflectionMatrix` is `2π`-periodic. -/
theorem periodic_reflectionMatrix : Function.Periodic reflectionMatrix (2 * Real.pi) := fun θ ↦ by
  have h2 : 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi := by ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [h2, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The rank-one normal projection matrix `n(θ) n(θ)^T` with entries
`!![sin² θ, -cos θ sin θ; -cos θ sin θ, cos² θ]`. -/
noncomputable def normalProjMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sin θ ^ 2, -Real.cos θ * Real.sin θ; -Real.cos θ * Real.sin θ, Real.cos θ ^ 2]

/-- Definitional expansion of `normalProjMatrix`. -/
theorem normalProjMatrix_def (θ : ℝ) :
    normalProjMatrix θ =
      !![Real.sin θ ^ 2, -Real.cos θ * Real.sin θ; -Real.cos θ * Real.sin θ, Real.cos θ ^ 2] := by
  rfl

@[simp, grind =] theorem normalProjMatrix_apply_zero_zero (θ : ℝ) :
    normalProjMatrix θ 0 0 = Real.sin θ ^ 2 := by rfl

@[simp, grind =] theorem normalProjMatrix_apply_zero_one (θ : ℝ) :
    normalProjMatrix θ 0 1 = -Real.cos θ * Real.sin θ := by rfl

@[simp, grind =] theorem normalProjMatrix_apply_one_zero (θ : ℝ) :
    normalProjMatrix θ 1 0 = -Real.cos θ * Real.sin θ := by rfl

@[simp, grind =] theorem normalProjMatrix_apply_one_one (θ : ℝ) :
    normalProjMatrix θ 1 1 = Real.cos θ ^ 2 := by rfl

/-- `normalProjMatrix θ` is symmetric. -/
theorem isSymm_normalProjMatrix (θ : ℝ) : (normalProjMatrix θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `normalProjMatrix` is `2π`-periodic. -/
theorem periodic_normalProjMatrix : Function.Periodic normalProjMatrix (2 * Real.pi) := fun θ ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The `2 × 2` symmetric surface energy matrix `Ẑ_k(θ)` associated with surface energy density
`γ` and stabilizing function `k`. -/
noncomputable def surfaceEnergyMatrix (γ k : ℝ → ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ θ - deriv γ θ * Real.sin (2 * θ), deriv γ θ * Real.cos (2 * θ);
     deriv γ θ * Real.cos (2 * θ), γ θ + deriv γ θ * Real.sin (2 * θ)] + k θ • normalProjMatrix θ

/-- Definitional expansion of `surfaceEnergyMatrix`. -/
theorem surfaceEnergyMatrix_def (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyMatrix γ k θ =
      !![γ θ - deriv γ θ * Real.sin (2 * θ), deriv γ θ * Real.cos (2 * θ);
         deriv γ θ * Real.cos (2 * θ), γ θ + deriv γ θ * Real.sin (2 * θ)] +
        k θ • normalProjMatrix θ := by rfl

@[simp, grind =] theorem surfaceEnergyMatrix_apply_zero_zero (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyMatrix γ k θ 0 0 =
      γ θ - deriv γ θ * Real.sin (2 * θ) + k θ * Real.sin θ ^ 2 := by simp [surfaceEnergyMatrix]

@[simp, grind =] theorem surfaceEnergyMatrix_apply_zero_one (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyMatrix γ k θ 0 1 =
      deriv γ θ * Real.cos (2 * θ) + k θ * (-Real.cos θ * Real.sin θ) := by
  simp [surfaceEnergyMatrix]

@[simp, grind =] theorem surfaceEnergyMatrix_apply_one_zero (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyMatrix γ k θ 1 0 =
      deriv γ θ * Real.cos (2 * θ) + k θ * (-Real.cos θ * Real.sin θ) := by
  simp [surfaceEnergyMatrix]

@[simp, grind =] theorem surfaceEnergyMatrix_apply_one_one (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyMatrix γ k θ 1 1 =
      γ θ + deriv γ θ * Real.sin (2 * θ) + k θ * Real.cos θ ^ 2 := by simp [surfaceEnergyMatrix]

/-- Decomposition `Ẑ_k(θ) = γ(θ) I_2 + γ'(θ) L_θ + k(θ) n(θ) n(θ)^T`. -/
theorem surfaceEnergyMatrix_eq_decomp (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyMatrix γ k θ =
      γ θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + deriv γ θ • reflectionMatrix θ +
        k θ • normalProjMatrix θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- `surfaceEnergyMatrix γ k θ` is symmetric for all `γ`, `k`, and `θ`. -/
theorem isSymm_surfaceEnergyMatrix (γ k : ℝ → ℝ) (θ : ℝ) :
    (surfaceEnergyMatrix γ k θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- When `γ` and `k` are `2π`-periodic, `surfaceEnergyMatrix γ k` is `2π`-periodic. -/
theorem periodic_surfaceEnergyMatrix {γ k : ℝ → ℝ}
    (hγ : Function.Periodic γ (2 * Real.pi)) (hk : Function.Periodic k (2 * Real.pi)) :
    Function.Periodic (surfaceEnergyMatrix γ k) (2 * Real.pi) := fun θ ↦ by
  simp only [surfaceEnergyMatrix_eq_decomp, hγ θ, hγ.deriv θ, hk θ,
    periodic_reflectionMatrix θ, periodic_normalProjMatrix θ]

/-- The symmetric Euclidean linear operator on `EuclideanSpace ℝ (Fin 2)` induced by
`surfaceEnergyMatrix γ k θ`. -/
noncomputable def surfaceEnergyLin (γ k : ℝ → ℝ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (surfaceEnergyMatrix γ k θ)

/-- Definitional expansion of `surfaceEnergyLin`. -/
theorem surfaceEnergyLin_def (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyLin γ k θ = Matrix.toEuclideanLin (surfaceEnergyMatrix γ k θ) := by rfl

private lemma toEuclideanLin_apply_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Matrix.toEuclideanLin A v i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `reflectionMatrix θ` maps `unitTangent θ` to `unitNormal θ`. -/
@[simp, grind =] theorem toEuclideanLin_reflectionMatrix_unitTangent (θ : ℝ) :
    Matrix.toEuclideanLin (reflectionMatrix θ) (unitTangent θ) = unitNormal θ := by
  ext i
  rw [toEuclideanLin_apply_fin2]
  fin_cases i
  · simp only [Fin.zero_eta, reflectionMatrix_apply_zero_zero, reflectionMatrix_apply_zero_one,
      unitTangent_apply_zero, unitTangent_apply_one, unitNormal_apply_zero, Real.sin_two_mul,
      Real.cos_two_mul']
    linear_combination -Real.sin θ * Real.cos_sq_add_sin_sq θ
  · simp only [Fin.mk_one, reflectionMatrix_apply_one_zero, reflectionMatrix_apply_one_one,
      unitTangent_apply_zero, unitTangent_apply_one, unitNormal_apply_one, Real.sin_two_mul,
      Real.cos_two_mul']
    linear_combination Real.cos θ * Real.cos_sq_add_sin_sq θ

/-- `reflectionMatrix θ` maps `unitNormal θ` to `unitTangent θ`. -/
@[simp, grind =] theorem toEuclideanLin_reflectionMatrix_unitNormal (θ : ℝ) :
    Matrix.toEuclideanLin (reflectionMatrix θ) (unitNormal θ) = unitTangent θ := by
  ext i
  rw [toEuclideanLin_apply_fin2]
  fin_cases i
  · simp only [Fin.zero_eta, reflectionMatrix_apply_zero_zero, reflectionMatrix_apply_zero_one,
      unitNormal_apply_zero, unitNormal_apply_one, unitTangent_apply_zero, Real.sin_two_mul,
      Real.cos_two_mul']
    linear_combination Real.cos θ * Real.cos_sq_add_sin_sq θ
  · simp only [Fin.mk_one, reflectionMatrix_apply_one_zero, reflectionMatrix_apply_one_one,
      unitNormal_apply_zero, unitNormal_apply_one, unitTangent_apply_one, Real.sin_two_mul,
      Real.cos_two_mul']
    linear_combination Real.sin θ * Real.cos_sq_add_sin_sq θ

/-- `normalProjMatrix θ` acts on any planar vector `v` as orthogonal projection onto
`unitNormal θ`. -/
theorem toEuclideanLin_normalProjMatrix_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (normalProjMatrix θ) v = ⟪v, unitNormal θ⟫_ℝ • unitNormal θ := by
  ext i
  rw [toEuclideanLin_apply_fin2, inner_euclideanFin2]
  fin_cases i
  · simp only [Fin.zero_eta, normalProjMatrix_apply_zero_zero, normalProjMatrix_apply_zero_one,
      PiLp.smul_apply, smul_eq_mul, unitNormal_apply_zero, unitNormal_apply_one]; ring
  · simp only [Fin.mk_one, normalProjMatrix_apply_one_zero, normalProjMatrix_apply_one_one,
      PiLp.smul_apply, smul_eq_mul, unitNormal_apply_zero, unitNormal_apply_one]; ring

@[simp, grind =] theorem toEuclideanLin_normalProjMatrix_unitTangent (θ : ℝ) :
    Matrix.toEuclideanLin (normalProjMatrix θ) (unitTangent θ) = 0 := by
  rw [toEuclideanLin_normalProjMatrix_apply, inner_unitTangent_unitNormal, zero_smul]

@[simp, grind =] theorem toEuclideanLin_normalProjMatrix_unitNormal (θ : ℝ) :
    Matrix.toEuclideanLin (normalProjMatrix θ) (unitNormal θ) = unitNormal θ := by
  rw [toEuclideanLin_normalProjMatrix_apply, inner_unitNormal_self, one_smul]

/-- Self-adjointness of `surfaceEnergyLin γ k θ` with respect to the Euclidean inner product. -/
theorem inner_surfaceEnergyLin_left (γ k : ℝ → ℝ) (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪surfaceEnergyLin γ k θ u, v⟫_ℝ = ⟪u, surfaceEnergyLin γ k θ v⟫_ℝ := by
  rw [inner_euclideanFin2, inner_euclideanFin2, surfaceEnergyLin_def,
    toEuclideanLin_apply_fin2, toEuclideanLin_apply_fin2,
    toEuclideanLin_apply_fin2, toEuclideanLin_apply_fin2]
  have h01 : surfaceEnergyMatrix γ k θ 1 0 = surfaceEnergyMatrix γ k θ 0 1 := by
    have hs := congr_fun (congr_fun (isSymm_surfaceEnergyMatrix γ k θ) 0) 1
    simpa only [Matrix.transpose_apply] using hs
  rw [h01]; ring

/-- When `γ` and `k` are `2π`-periodic, `surfaceEnergyLin γ k` is `2π`-periodic. -/
theorem periodic_surfaceEnergyLin {γ k : ℝ → ℝ}
    (hγ : Function.Periodic γ (2 * Real.pi)) (hk : Function.Periodic k (2 * Real.pi)) :
    Function.Periodic (surfaceEnergyLin γ k) (2 * Real.pi) := fun θ ↦ by
  simp [surfaceEnergyLin_def, periodic_surfaceEnergyMatrix hγ hk θ]

/-- Action of `surfaceEnergyLin γ k θ` on `unitTangent θ`:
`Ẑ_k(θ) τ(θ) = γ(θ) τ(θ) + γ'(θ) n(θ)`, independent of the stabilizing function `k`. -/
@[simp, grind =] theorem surfaceEnergyLin_unitTangent (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyLin γ k θ (unitTangent θ) = γ θ • unitTangent θ + deriv γ θ • unitNormal θ := by
  rw [surfaceEnergyLin_def, surfaceEnergyMatrix_eq_decomp]; simp

/-- Action of `surfaceEnergyLin γ k θ` on `unitNormal θ`:
`Ẑ_k(θ) n(θ) = γ'(θ) τ(θ) + (γ(θ) + k(θ)) n(θ)`. -/
@[simp, grind =] theorem surfaceEnergyLin_unitNormal (γ k : ℝ → ℝ) (θ : ℝ) :
    surfaceEnergyLin γ k θ (unitNormal θ) =
      deriv γ θ • unitTangent θ + (γ θ + k θ) • unitNormal θ := by
  rw [surfaceEnergyLin_def, surfaceEnergyMatrix_eq_decomp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, toEuclideanLin_reflectionMatrix_unitNormal,
    toEuclideanLin_normalProjMatrix_unitNormal, add_smul]
  abel

/-- Tangential Rayleigh quotient identity `⟪τ(θ), Ẑ_k(θ) τ(θ)⟫ = γ(θ)`. -/
theorem inner_unitTangent_surfaceEnergyLin_unitTangent (γ k : ℝ → ℝ) (θ : ℝ) :
    ⟪unitTangent θ, surfaceEnergyLin γ k θ (unitTangent θ)⟫_ℝ = γ θ := by
  rw [surfaceEnergyLin_unitTangent, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_unitTangent_self, inner_unitTangent_unitNormal]; ring

/-- Polar quadratic identity `⟪Ẑ_k(θ) τ(φ), τ(φ)⟫ = P_{k(θ)}(θ - φ, θ)`. -/
theorem inner_surfaceEnergyLin_unitTangent_self (γ k : ℝ → ℝ) (θ φ : ℝ) :
    ⟪surfaceEnergyLin γ k θ (unitTangent φ), unitTangent φ⟫_ℝ = auxP γ (k θ) (θ - φ) θ := by
  rw [unitTangent_eq_cos_smul_sub_sin_smul φ θ]
  simp only [map_sub, map_smul, surfaceEnergyLin_unitTangent, surfaceEnergyLin_unitNormal,
    inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    inner_unitTangent_self, inner_unitNormal_self, inner_unitTangent_unitNormal,
    inner_unitNormal_unitTangent]
  rw [auxP_def, Real.sin_two_mul]
  linear_combination γ θ * Real.cos_sq_add_sin_sq (θ - φ)

/-- Polar cross-term identity `⟪Ẑ_k(θ) τ(φ), τ(θ)⟫ = Q(θ - φ, θ) - γ(φ)`. -/
theorem inner_surfaceEnergyLin_unitTangent_unitTangent (γ k : ℝ → ℝ) (θ φ : ℝ) :
    ⟪surfaceEnergyLin γ k θ (unitTangent φ), unitTangent θ⟫_ℝ = auxQ γ (θ - φ) θ - γ φ := by
  rw [inner_surfaceEnergyLin_left, surfaceEnergyLin_unitTangent, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_unitTangent_unitTangent,
    inner_unitTangent_unitNormal_sub, auxQ_def]
  have hsub : θ - (θ - φ) = φ := by ring
  rw [hsub]; ring

/-- `unitNormal θ` lies on the unit circle `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem unitNormal_mem_sphere (θ : ℝ) : unitNormal θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_unitNormal]

private noncomputable def unitNormalAngleToSphere (ϑ : Real.Angle) :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[-Real.Angle.sin ϑ, Real.Angle.cos ϑ], by
    induction ϑ using Real.Angle.induction_on with
    | _ θ =>
      have heq : (!₂[-Real.Angle.sin (θ : Real.Angle), Real.Angle.cos (θ : Real.Angle)] :
          EuclideanSpace ℝ (Fin 2)) = unitNormal θ := by ext i; fin_cases i <;> simp
      rw [heq]; exact unitNormal_mem_sphere θ⟩

private lemma coe_unitNormalAngleToSphere_coe (θ : ℝ) :
    (unitNormalAngleToSphere (θ : Real.Angle) : EuclideanSpace ℝ (Fin 2)) = unitNormal θ := by
  ext i; fin_cases i <;> simp [unitNormalAngleToSphere]

/-- Bijection between `Real.Angle = ℝ / 2πℤ` and the unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` induced by `θ ↦ unitNormal θ`. -/
noncomputable def unitNormalAngleEquiv : Real.Angle ≃ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun := unitNormalAngleToSphere
  invFun u := (vecAngle (perpVec (u : EuclideanSpace ℝ (Fin 2))) : Real.Angle)
  left_inv ϑ := by
    induction ϑ using Real.Angle.induction_on with
    | _ θ =>
      dsimp only
      rw [coe_unitNormalAngleToSphere_coe, perpVec_unitNormal]
      have hper_coe : Function.Periodic (fun x : ℝ ↦ (x : Real.Angle)) (2 * Real.pi) :=
        fun x ↦ by simp
      exact periodic_apply_vecAngle_of_pos_smul hper_coe zero_lt_one
        (one_smul ℝ (unitTangent θ)).symm
  right_inv u := by
    refine Subtype.ext ?_
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv_norm : ‖perpVec (u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by rw [norm_perpVec, hu_norm]
    have hv_ne : perpVec (u : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [← norm_ne_zero_iff, hv_norm]; exact one_ne_zero
    rw [coe_unitNormalAngleToSphere_coe, unitNormal_vecAngle hv_ne, hv_norm, inv_one, one_smul,
      perpVec_perpVec, neg_neg]

@[simp, grind =] theorem coe_unitNormalAngleEquiv_coe (θ : ℝ) :
    (unitNormalAngleEquiv (θ : Real.Angle) : EuclideanSpace ℝ (Fin 2)) = unitNormal θ :=
  coe_unitNormalAngleToSphere_coe θ

@[simp, grind =] theorem unitNormalAngleEquiv_symm_apply
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    unitNormalAngleEquiv.symm u =
      (vecAngle (perpVec (u : EuclideanSpace ℝ (Fin 2))) : Real.Angle) := by rfl

/-- Outer-product representation `normalProjMatrix θ = n(θ) n(θ)^T` via `Matrix.vecMulVec`. -/
theorem normalProjMatrix_eq_vecMulVec_unitNormal (θ : ℝ) :
    normalProjMatrix θ = Matrix.vecMulVec (unitNormal θ) (unitNormal θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, sq, mul_comm]

/-- Entrywise algebraic representation of `normalProjMatrix θ` in terms of `n = unitNormal θ`. -/
theorem normalProjMatrix_eq_of_unitNormal (θ : ℝ) :
    normalProjMatrix θ =
      !![unitNormal θ 0 ^ 2, unitNormal θ 0 * unitNormal θ 1;
         unitNormal θ 1 * unitNormal θ 0, unitNormal θ 1 ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Entrywise algebraic representation of `reflectionMatrix θ` in terms of `n = unitNormal θ`,
showing that `Ẑ_k(θ)` transforms directly into a matrix function of `n ∈ S¹`. -/
theorem reflectionMatrix_eq_of_unitNormal (θ : ℝ) :
    reflectionMatrix θ =
      !![2 * unitNormal θ 0 * unitNormal θ 1, unitNormal θ 1 ^ 2 - unitNormal θ 0 ^ 2;
         unitNormal θ 1 ^ 2 - unitNormal θ 0 ^ 2, -(2 * unitNormal θ 0 * unitNormal θ 1)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sin_two_mul, Real.cos_two_mul']

/-! ### Weighted curvature, geometric identity, and conservative formulation -/

/-- The scalar curvature `κ(s) = -⟪∂_{ss} X(s), n(θ(s))⟫` of a planar curve `X` parameterized by
arc length `s` with inclination angle `θ`. -/
noncomputable def arclengthCurvature (X : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -⟪deriv (deriv X) s, unitNormal (θ s)⟫_ℝ

/-- Definitional expansion of `arclengthCurvature`. -/
theorem arclengthCurvature_def (X : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (s : ℝ) :
    arclengthCurvature X θ s = -⟪deriv (deriv X) s, unitNormal (θ s)⟫_ℝ := by rfl

/-- Frenet curvature relation: if `deriv X = unitTangent ∘ θ` in a neighborhood of `s` and `θ` is
differentiable at `s`, then `arclengthCurvature X θ s = -deriv θ s`. -/
theorem arclengthCurvature_eq_neg_deriv {X : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hX : ∀ᶠ s' in 𝓝 s, deriv X s' = unitTangent (θ s')) :
    arclengthCurvature X θ s = -deriv θ s := by
  have hddX : HasDerivAt (deriv X) (deriv θ s • unitNormal (θ s)) s :=
    ((hasDerivAt_unitTangent (θ s)).scomp s hθ.hasDerivAt).congr_of_eventuallyEq hX
  rw [arclengthCurvature_def, hddX.deriv, real_inner_smul_left, inner_unitNormal_self, mul_one]

/-- The anisotropic weighted curvature `μ = (γ(θ) + γ''(θ)) κ`. -/
noncomputable def weightedCurvature (γ : ℝ → ℝ) (θ κ : ℝ) : ℝ := (γ θ + iteratedDeriv 2 γ θ) * κ

/-- Definitional expansion of `weightedCurvature`. -/
theorem weightedCurvature_def (γ : ℝ → ℝ) (θ κ : ℝ) :
    weightedCurvature γ θ κ = (γ θ + iteratedDeriv 2 γ θ) * κ := by rfl

/-- Isotropic reduction: for `γ ≡ 1`, `weightedCurvature (fun _ ↦ 1) θ κ = κ`. -/
@[simp, grind =] theorem weightedCurvature_const_one (θ κ : ℝ) :
    weightedCurvature (fun _ ↦ 1) θ κ = κ := by
  rw [weightedCurvature_def, iteratedDeriv_succ, iteratedDeriv_one]; simp

@[simp, grind =] theorem weightedCurvature_zero_right (γ : ℝ → ℝ) (θ : ℝ) :
    weightedCurvature γ θ 0 = 0 := by simp [weightedCurvature_def]

/-- `HasDerivAt` form of the geometric divergence identity: for any `C²` surface energy density
`γ` and any stabilizing function `k : ℝ → ℝ` (with no regularity assumption on `k`), if `θ` has
derivative `θ'` at `s` and `deriv X = unitTangent ∘ θ` near `s`, then
`r ↦ Ẑ_k(θ(r)) ∂_s X(r)` has derivative `-weightedCurvature γ (θ s) (-θ') • n(θ(s))` at `s`. -/
theorem hasDerivAt_surfaceEnergyLin_tangent {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (k : ℝ → ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {θ' s : ℝ}
    (hθ : HasDerivAt θ θ' s) (hX : ∀ᶠ r in 𝓝 s, deriv X r = unitTangent (θ r)) :
    HasDerivAt (fun r ↦ surfaceEnergyLin γ k (θ r) (deriv X r))
      (-weightedCurvature γ (θ s) (-θ') • unitNormal (θ s)) s := by
  have hdγ : DifferentiableAt ℝ γ (θ s) := (hγ.differentiable (by norm_num)).differentiableAt
  have hdγ' : DifferentiableAt ℝ (deriv γ) (θ s) := by
    have h1 : Differentiable ℝ (deriv γ) := by
      simpa only [iteratedDeriv_one] using hγ.differentiable_iteratedDeriv 1 (by norm_num)
    exact h1.differentiableAt
  have h_γθ : HasDerivAt (fun r ↦ γ (θ r)) (deriv γ (θ s) * θ') s := hdγ.hasDerivAt.comp s hθ
  have h_dγθ : HasDerivAt (fun r ↦ deriv γ (θ r)) (iteratedDeriv 2 γ (θ s) * θ') s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hdγ'.hasDerivAt.comp s hθ
  have h_τθ := (hasDerivAt_unitTangent (θ s)).scomp s hθ
  have h_nθ := (hasDerivAt_unitNormal (θ s)).scomp s hθ
  have h_sum := (h_γθ.smul h_τθ).add (h_dγθ.smul h_nθ)
  have h_vec_eq :
      γ (θ s) • (θ' • unitNormal (θ s)) + (deriv γ (θ s) * θ') • unitTangent (θ s) +
        (deriv γ (θ s) • (θ' • -unitTangent (θ s)) +
          (iteratedDeriv 2 γ (θ s) * θ') • unitNormal (θ s)) =
      -weightedCurvature γ (θ s) (-θ') • unitNormal (θ s) := by
    rw [weightedCurvature_def]; ext i; fin_cases i <;> simp <;> ring
  refine (h_sum.congr_deriv h_vec_eq).congr_of_eventuallyEq ?_
  filter_upwards [hX] with r hr
  rw [hr, surfaceEnergyLin_unitTangent]; rfl

/-- Geometric identity `μ n + ∂_s (Ẑ_k(θ) ∂_s X) = 0`: for any `C²` surface energy density `γ`
and arbitrary stabilizing function `k : ℝ → ℝ`, if `θ` is differentiable at `s` and
`deriv X = unitTangent ∘ θ` in a neighborhood of `s`, then the weighted curvature normal vector
cancels `∂_s (Ẑ_k(θ) ∂_s X)`. -/
theorem weightedCurvature_smul_unitNormal_add_deriv_surfaceEnergyLin {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 2 γ) (k : ℝ → ℝ) {X : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hX : ∀ᶠ r in 𝓝 s, deriv X r = unitTangent (θ r)) :
    weightedCurvature γ (θ s) (arclengthCurvature X θ s) • unitNormal (θ s) +
      deriv (fun r ↦ surfaceEnergyLin γ k (θ r) (deriv X r)) s = 0 := by
  have hd := (hasDerivAt_surfaceEnergyLin_tangent hγ k hθ.hasDerivAt hX).deriv
  rw [hd, arclengthCurvature_eq_neg_deriv hθ hX, neg_smul, add_neg_cancel]

/-- Characterization of the conservative curvature equation `μ(s) n(θ(s)) + ∂_s(Ẑ_k(θ) ∂_s X) = 0`
as `μ(s) = weightedCurvature γ (θ s) (arclengthCurvature X θ s)`. -/
theorem smul_unitNormal_add_deriv_surfaceEnergyLin_eq_zero_iff {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 2 γ) (k : ℝ → ℝ) {X : ℝ → EuclideanSpace ℝ (Fin 2)} {θ μ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hX : ∀ᶠ r in 𝓝 s, deriv X r = unitTangent (θ r)) :
    μ s • unitNormal (θ s) + deriv (fun r ↦ surfaceEnergyLin γ k (θ r) (deriv X r)) s = 0 ↔
      μ s = weightedCurvature γ (θ s) (arclengthCurvature X θ s) := by
  have hd := (hasDerivAt_surfaceEnergyLin_tangent hγ k hθ.hasDerivAt hX).deriv
  rw [hd, ← arclengthCurvature_eq_neg_deriv hθ hX, ← add_smul,
    smul_eq_zero_iff_left (unitNormal_ne_zero (θ s)), add_neg_eq_zero]

/-- A purely normal planar velocity `v` satisfies `⟪v, n(θ)⟫ - ∂_{ss} μ(s) = 0` if and only if
`v = ∂_{ss} μ(s) • n(θ)`. -/
theorem normal_velocity_eq_smul_iff {v : EuclideanSpace ℝ (Fin 2)} {μ : ℝ → ℝ} (θ s : ℝ) :
    (⟪v, unitTangent θ⟫_ℝ = 0 ∧ ⟪v, unitNormal θ⟫_ℝ - iteratedDeriv 2 μ s = 0) ↔
      v = iteratedDeriv 2 μ s • unitNormal θ := by
  constructor
  · rintro ⟨hτ, hn⟩
    have hexp := eq_inner_unitTangent_add_inner_unitNormal θ v
    rwa [hτ, sub_eq_zero.mp hn, zero_smul, zero_add] at hexp
  · rintro rfl; simp [real_inner_smul_left]

/-- Equivalence between the strong normal evolution system
`v = (∂_{ss} μ(s)) • n(θ(s))`, `μ(s) = [γ(θ(s)) + γ''(θ(s))] κ(s)` and the conservative PDE
formulation `⟪v, n(θ(s))⟫ - ∂_{ss} μ(s) = 0`, `μ(s) n(θ(s)) + ∂_s(Ẑ_k(θ) ∂_s X)(s) = 0` for
purely normal velocities `⟪v, τ(θ(s))⟫ = 0`. -/
theorem conservative_system_iff_strong_evolution {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (k : ℝ → ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {θ μ : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hX : ∀ᶠ r in 𝓝 s, deriv X r = unitTangent (θ r)) :
    (⟪v, unitTangent (θ s)⟫_ℝ = 0 ∧
        ⟪v, unitNormal (θ s)⟫_ℝ - iteratedDeriv 2 μ s = 0 ∧
        μ s • unitNormal (θ s) + deriv (fun r ↦ surfaceEnergyLin γ k (θ r) (deriv X r)) s = 0) ↔
      (v = iteratedDeriv 2 μ s • unitNormal (θ s) ∧
        μ s = weightedCurvature γ (θ s) (arclengthCurvature X θ s)) := by
  rw [← and_assoc, normal_velocity_eq_smul_iff,
    smul_unitNormal_add_deriv_surfaceEnergyLin_eq_zero_iff hγ k hθ hX]

/-! ### Local energy estimate and matrix-independent optimality -/

/-- Polar local energy estimate: for a positive `2π`-periodic `C²` surface energy density `γ`
satisfying `3 γ(θ) - γ(θ - π) ≥ 0`, nonzero planar vectors `p = ‖p‖ τ(φ)` and `q = ‖q‖ τ(θ)`,
and any stabilizing value `k(θ) ≥ minStabilizingFun γ θ`,
`γ(φ) ‖p‖ - γ(θ) ‖q‖ ≤ (1 / ‖q‖) ⟪Ẑ_k(θ) p, p - q⟫`. -/
theorem local_energy_estimate_polar {γ k : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) {p q : EuclideanSpace ℝ (Fin 2)} {φ θ : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpφ : p = ‖p‖ • unitTangent φ) (hqθ : q = ‖q‖ • unitTangent θ)
    (hk : minStabilizingFun γ θ ≤ k θ) :
    γ φ * ‖p‖ - γ θ * ‖q‖ ≤ (1 / ‖q‖) * ⟪surfaceEnergyLin γ k θ p, p - q⟫_ℝ := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hγθ_pos : 0 < γ θ := hpos θ
  have hpp : ⟪surfaceEnergyLin γ k θ p, p⟫_ℝ = ‖p‖ ^ 2 * auxP γ (k θ) (θ - φ) θ := by
    nth_rw 1 [hpφ]; nth_rw 2 [hpφ]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_surfaceEnergyLin_unitTangent_self]; ring
  have hpq : ⟪surfaceEnergyLin γ k θ p, q⟫_ℝ = ‖p‖ * ‖q‖ * (auxQ γ (θ - φ) θ - γ φ) := by
    nth_rw 1 [hpφ]; nth_rw 1 [hqθ]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_surfaceEnergyLin_unitTangent_unitTangent]; ring
  have hrhs : (1 / ‖q‖) * ⟪surfaceEnergyLin γ k θ p, p - q⟫_ℝ =
      ‖p‖ ^ 2 / ‖q‖ * auxP γ (k θ) (θ - φ) θ - ‖p‖ * auxQ γ (θ - φ) θ + γ φ * ‖p‖ := by
    rw [inner_sub_right, hpp, hpq]
    have hq_ne : ‖q‖ ≠ 0 := hq_pos.ne'
    field_simp [hq_ne]; ring
  have hQP := auxQ_sq_le_four_mul_auxP_of_minStabilizingFun_le hγ hper hpos hstab hk (θ - φ)
  have hQP_scaled := mul_le_mul_of_nonneg_left hQP (sq_pos_of_pos (div_pos hp_pos hq_pos)).le
  have hquad4 :
      0 ≤ 4 * γ θ * (‖p‖ / ‖q‖ * (‖p‖ / ‖q‖ * auxP γ (k θ) (θ - φ) θ - auxQ γ (θ - φ) θ) +
        γ θ) := by nlinarith [sq_nonneg (‖p‖ / ‖q‖ * auxQ γ (θ - φ) θ - 2 * γ θ)]
  have hmul_q := mul_nonneg (nonneg_of_mul_nonneg_right hquad4 (by positivity)) hq_pos.le
  have hsimp_q :
      (‖p‖ / ‖q‖ * (‖p‖ / ‖q‖ * auxP γ (k θ) (θ - φ) θ - auxQ γ (θ - φ) θ) + γ θ) * ‖q‖ =
        ‖p‖ ^ 2 / ‖q‖ * auxP γ (k θ) (θ - φ) θ - ‖p‖ * auxQ γ (θ - φ) θ + γ θ * ‖q‖ := by
    have hq_ne : ‖q‖ ≠ 0 := hq_pos.ne'
    field_simp [hq_ne]
  rw [hsimp_q] at hmul_q; linarith

/-- Existential threshold form of the local energy estimate: for a positive `2π`-periodic `C²`
surface energy density `γ` satisfying `3 γ(θ) - γ(θ - π) ≥ 0`, there exists a `2π`-periodic,
nonnegative, globally bounded-above threshold `k` such that every function `k' ≥ k` satisfies the
local energy estimate for all nonzero vectors `p` and `q`. -/
theorem exists_stabilizing_local_energy_estimate {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    ∃ k : ℝ → ℝ, Function.Periodic k (2 * Real.pi) ∧ (∀ θ : ℝ, 0 ≤ k θ) ∧
      BddAbove (Set.range k) ∧
      ∀ (k' : ℝ → ℝ), (∀ θ : ℝ, k θ ≤ k' θ) →
        ∀ (p q : EuclideanSpace ℝ (Fin 2)) (φ θ : ℝ),
          p ≠ 0 → q ≠ 0 → p = ‖p‖ • unitTangent φ → q = ‖q‖ • unitTangent θ →
          γ φ * ‖p‖ - γ θ * ‖q‖ ≤ (1 / ‖q‖) * ⟪surfaceEnergyLin γ k' θ p, p - q⟫_ℝ := by
  refine ⟨stabilizingUpperBound γ, periodic_stabilizingUpperBound hper,
    fun θ ↦ stabilizingUpperBound_nonneg (hpos θ).le,
    bddAbove_range_stabilizingUpperBound hγ hper hpos,
    fun k' hk' p q φ θ hp hq hpφ hqθ ↦ local_energy_estimate_polar hγ hper hpos hstab hp hq hpφ hqθ
      ((minStabilizingFun_le_stabilizingUpperBound hγ hper hpos hstab θ).trans (hk' θ))⟩

/-- Coordinate-free local energy estimate via `vecAngle`, valid for every
`p : EuclideanSpace ℝ (Fin 2)` (including `p = 0`) and any nonzero `q ≠ 0` whenever
`minStabilizingFun γ (vecAngle q) ≤ k (vecAngle q)`. -/
theorem local_energy_estimate_vecAngle {γ k : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi))
    (p : EuclideanSpace ℝ (Fin 2)) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0)
    (hk : minStabilizingFun γ (vecAngle q) ≤ k (vecAngle q)) :
    γ (vecAngle p) * ‖p‖ - γ (vecAngle q) * ‖q‖ ≤
      (1 / ‖q‖) * ⟪surfaceEnergyLin γ k (vecAngle q) p, p - q⟫_ℝ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [norm_zero, mul_zero, zero_sub, map_zero, inner_zero_left, neg_nonpos]
    exact mul_nonneg (hpos (vecAngle q)).le (norm_nonneg q)
  · exact local_energy_estimate_polar hγ hper hpos hstab hp hq
      (norm_smul_unitTangent_vecAngle p).symm (norm_smul_unitTangent_vecAngle q).symm hk

/-- Matrix-independent necessity of `3 γ(θ) - γ(θ - π) ≥ 0`: for any function `γ : ℝ → ℝ` and any
linear operator `Z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)` satisfying the
tangential consistency relation `⟪τ(θ), Z τ(θ)⟫ = γ(θ)`, if the local energy estimate holds at the
antiparallel pair `p = -q` for some nonzero `q = ‖q‖ τ(θ)`, then `0 ≤ 3 γ(θ) - γ(θ - π)`. -/
theorem three_mul_sub_shift_pi_nonneg_of_local_energy_estimate {γ : ℝ → ℝ}
    {Z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hZ : ⟪unitTangent θ, Z (unitTangent θ)⟫_ℝ = γ θ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) (hqθ : q = ‖q‖ • unitTangent θ)
    (hest : γ (θ - Real.pi) * ‖-q‖ - γ θ * ‖q‖ ≤ (1 / ‖q‖) * ⟪Z (-q), (-q) - q⟫_ℝ) :
    0 ≤ 3 * γ θ - γ (θ - Real.pi) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hZq : Z (-q) = (-‖q‖) • Z (unitTangent θ) := by rw [map_neg, neg_smul, ← map_smul, ← hqθ]
  have hqq : (-q) - q = (-2 * ‖q‖) • unitTangent θ := by
    have htwo : (-q) - q = (-2 : ℝ) • q := by
      ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [htwo]; nth_rw 1 [hqθ]; rw [smul_smul]
  have hinner : ⟪Z (-q), (-q) - q⟫_ℝ = 2 * ‖q‖ ^ 2 * γ θ := by
    rw [hZq, hqq, real_inner_smul_left, real_inner_smul_right, real_inner_comm, hZ]; ring
  rw [norm_neg, hinner] at hest
  have hrhs : (1 / ‖q‖) * (2 * ‖q‖ ^ 2 * γ θ) = 2 * γ θ * ‖q‖ := by
    have hq_ne : ‖q‖ ≠ 0 := hq_pos.ne'
    field_simp [hq_ne]
  rw [hrhs] at hest
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (3 * γ θ - γ (θ - Real.pi)) * ‖q‖) hq_pos

/-- Necessary and sufficient optimality theorem: for a positive `2π`-periodic `C²` surface energy
density `γ`, there exists a stabilizing function `k : ℝ → ℝ` satisfying the local energy estimate
for `surfaceEnergyLin γ k` if and only if `3 γ(θ) - γ(θ - π) ≥ 0` holds for all `θ ∈ ℝ`. -/
theorem exists_local_energy_estimate_iff_three_mul_sub_shift_pi_nonneg {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x) :
    (∃ k : ℝ → ℝ, ∀ (p q : EuclideanSpace ℝ (Fin 2)) (φ θ : ℝ),
        p ≠ 0 → q ≠ 0 → p = ‖p‖ • unitTangent φ → q = ‖q‖ • unitTangent θ →
        γ φ * ‖p‖ - γ θ * ‖q‖ ≤ (1 / ‖q‖) * ⟪surfaceEnergyLin γ k θ p, p - q⟫_ℝ) ↔
      ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi) := by
  constructor
  · rintro ⟨k, hk⟩ θ
    let q : EuclideanSpace ℝ (Fin 2) := unitTangent θ
    have hq : q ≠ 0 := unitTangent_ne_zero θ
    exact three_mul_sub_shift_pi_nonneg_of_local_energy_estimate
      (inner_unitTangent_surfaceEnergyLin_unitTangent γ k θ) hq (by simp [q])
      (hk (-q) q (θ - Real.pi) θ (neg_ne_zero.mpr hq) hq (by simp [q]) (by simp [q]))
  · intro hstab
    exact ⟨minStabilizingFun γ, fun p q φ θ hp hq hpφ hqθ ↦
      local_energy_estimate_polar hγ hper hpos hstab hp hq hpφ hqθ le_rfl⟩

/-! ### Anisotropy benchmarks and manifold symmetric-difference distance -/

/-- The `m`-fold cosine anisotropy profile `γ(θ) = 1 + β cos(m (θ - θ₀))`. -/
noncomputable def mFoldAnisotropy (m : ℕ) (β θ₀ θ : ℝ) : ℝ :=
  1 + β * Real.cos ((m : ℝ) * (θ - θ₀))

/-- Definitional expansion of `mFoldAnisotropy`. -/
theorem mFoldAnisotropy_def (m : ℕ) (β θ₀ θ : ℝ) :
    mFoldAnisotropy m β θ₀ θ = 1 + β * Real.cos ((m : ℝ) * (θ - θ₀)) := by rfl

/-- The canonical `3`-fold anisotropy profile `γ(θ) = 1 + β cos(3θ)`. -/
noncomputable def threeFoldAnisotropy (β θ : ℝ) : ℝ := mFoldAnisotropy 3 β 0 θ

/-- Definitional expansion of `threeFoldAnisotropy`. -/
theorem threeFoldAnisotropy_def (β θ : ℝ) : threeFoldAnisotropy β θ = mFoldAnisotropy 3 β 0 θ := by
  rfl

@[simp, grind =] theorem threeFoldAnisotropy_apply (β θ : ℝ) :
    threeFoldAnisotropy β θ = 1 + β * Real.cos (3 * θ) := by
  simp [threeFoldAnisotropy, mFoldAnisotropy]

/-- `mFoldAnisotropy m β θ₀` is `C²` for all parameters `m`, `β`, and `θ₀`. -/
theorem contDiff_mFoldAnisotropy (m : ℕ) (β θ₀ : ℝ) : ContDiff ℝ 2 (mFoldAnisotropy m β θ₀) := by
  unfold mFoldAnisotropy; fun_prop

/-- `mFoldAnisotropy m β θ₀` is `2π`-periodic for every `m : ℕ`. -/
theorem periodic_mFoldAnisotropy (m : ℕ) (β θ₀ : ℝ) :
    Function.Periodic (mFoldAnisotropy m β θ₀) (2 * Real.pi) := fun θ ↦ by
  have hm : (m : ℝ) * (θ + 2 * Real.pi - θ₀) =
      (m : ℝ) * (θ - θ₀) + (m : ℕ) * (2 * Real.pi) := by ring
  rw [mFoldAnisotropy_def, mFoldAnisotropy_def, hm, Real.cos_periodic.nat_mul m]

/-- `mFoldAnisotropy m β θ₀` is strictly positive everywhere when `|β| < 1`. -/
theorem mFoldAnisotropy_pos_of_abs_lt_one {m : ℕ} {β : ℝ} (hβ : |β| < 1) (θ₀ θ : ℝ) :
    0 < mFoldAnisotropy m β θ₀ θ := by
  rw [mFoldAnisotropy_def]
  have hprod : |β * Real.cos ((m : ℝ) * (θ - θ₀))| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one _)).trans_lt hβ
  linarith [(abs_lt.mp hprod).1]

private lemma hasDerivAt_mFoldAnisotropy (m : ℕ) (β θ₀ θ : ℝ) :
    HasDerivAt (mFoldAnisotropy m β θ₀) (-β * (m : ℝ) * Real.sin ((m : ℝ) * (θ - θ₀))) θ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * (x - θ₀)) ((m : ℝ) * 1) θ :=
    ((hasDerivAt_id θ).sub_const θ₀).const_mul (m : ℝ)
  exact ((hasDerivAt_const θ (1 : ℝ)).add (hlin.cos.const_mul β)).congr_deriv (by ring)

/-- First derivative of `mFoldAnisotropy m β θ₀`. -/
theorem deriv_mFoldAnisotropy (m : ℕ) (β θ₀ θ : ℝ) :
    deriv (mFoldAnisotropy m β θ₀) θ = -β * (m : ℝ) * Real.sin ((m : ℝ) * (θ - θ₀)) :=
  (hasDerivAt_mFoldAnisotropy m β θ₀ θ).deriv

/-- Second derivative of `mFoldAnisotropy m β θ₀`. -/
theorem iteratedDeriv_two_mFoldAnisotropy (m : ℕ) (β θ₀ θ : ℝ) :
    iteratedDeriv 2 (mFoldAnisotropy m β θ₀) θ =
      -β * (m : ℝ) ^ 2 * Real.cos ((m : ℝ) * (θ - θ₀)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_mFoldAnisotropy m β θ₀)]
  have hlin : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * (x - θ₀)) ((m : ℝ) * 1) θ :=
    ((hasDerivAt_id θ).sub_const θ₀).const_mul (m : ℝ)
  exact (hlin.sin.const_mul (-β * (m : ℝ))).deriv.trans (by ring)

/-- Even-fold symmetry: `mFoldAnisotropy (2 * m) β θ₀` is `π`-periodic, satisfying
`γ(θ - π) = γ(θ)`. -/
@[simp, grind =] theorem mFoldAnisotropy_two_mul_sub_pi (m : ℕ) (β θ₀ θ : ℝ) :
    mFoldAnisotropy (2 * m) β θ₀ (θ - Real.pi) = mFoldAnisotropy (2 * m) β θ₀ θ := by
  rw [mFoldAnisotropy_def, mFoldAnisotropy_def]
  have heq : ((2 * m : ℕ) : ℝ) * (θ - Real.pi - θ₀) =
      ((2 * m : ℕ) : ℝ) * (θ - θ₀) - (m : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [heq, (Real.cos_periodic.nat_mul m).sub_eq]

/-- Sharp optimal energy stability threshold for `threeFoldAnisotropy`:
`3 γ(θ) - γ(θ - π) ≥ 0` holds for all `θ ∈ ℝ` if and only if `|β| ≤ 1 / 2`. -/
theorem forall_three_mul_threeFoldAnisotropy_sub_shift_pi_nonneg_iff (β : ℝ) :
    (∀ θ : ℝ, 0 ≤ 3 * threeFoldAnisotropy β θ - threeFoldAnisotropy β (θ - Real.pi)) ↔
      |β| ≤ 1 / 2 := by
  have hshift : ∀ θ : ℝ, 3 * threeFoldAnisotropy β θ - threeFoldAnisotropy β (θ - Real.pi) =
      2 + 4 * β * Real.cos (3 * θ) := fun θ ↦ by
    simp only [threeFoldAnisotropy_apply]
    have hc : Real.cos (3 * (θ - Real.pi)) = -Real.cos (3 * θ) := by
      have heq : 3 * (θ - Real.pi) = 3 * θ - Real.pi - 2 * Real.pi := by ring
      rw [heq, Real.cos_periodic.sub_eq, Real.cos_sub_pi]
    rw [hc]; ring
  simp_rw [hshift]
  constructor
  · intro h
    have h0 := h 0; rw [mul_zero, Real.cos_zero, mul_one] at h0
    have hpi := h (Real.pi / 3); rw [show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi] at hpi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hβ θ
    have hprod : |β * Real.cos (3 * θ)| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one _)).trans hβ
    linarith [(abs_le.mp hprod).1]

/-- Sharp weak-anisotropy (strict convexity) threshold for `mFoldAnisotropy` when `2 ≤ m`:
`γ(θ) + γ''(θ) > 0` holds for all `θ ∈ ℝ` if and only if `|β| < 1 / (m² - 1)`. -/
theorem forall_mFoldAnisotropy_add_iteratedDeriv_two_pos_iff {m : ℕ} (hm : 2 ≤ m) (β θ₀ : ℝ) :
    (∀ θ : ℝ, 0 < mFoldAnisotropy m β θ₀ θ + iteratedDeriv 2 (mFoldAnisotropy m β θ₀) θ) ↔
      |β| < 1 / ((m : ℝ) ^ 2 - 1) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm_sq : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hstiff : ∀ θ : ℝ,
      mFoldAnisotropy m β θ₀ θ + iteratedDeriv 2 (mFoldAnisotropy m β θ₀) θ =
        1 - β * ((m : ℝ) ^ 2 - 1) * Real.cos ((m : ℝ) * (θ - θ₀)) := fun θ ↦ by
    rw [mFoldAnisotropy_def, iteratedDeriv_two_mFoldAnisotropy]; ring
  simp_rw [hstiff]
  constructor
  · intro h
    have h0 := h θ₀; rw [sub_self, mul_zero, Real.cos_zero, mul_one] at h0
    have hpi := h (θ₀ + Real.pi / (m : ℝ))
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hm_ne, Real.cos_pi] at hpi
    exact abs_lt.mpr ⟨by rw [← neg_div, div_lt_iff₀ hm_sq]; linarith,
      by rw [lt_div_iff₀ hm_sq]; linarith⟩
  · intro hβ θ
    have hβ_mul : |β| * ((m : ℝ) ^ 2 - 1) < 1 := (lt_div_iff₀ hm_sq).mp hβ
    have hprod : |β * ((m : ℝ) ^ 2 - 1) * Real.cos ((m : ℝ) * (θ - θ₀))| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hm_sq]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans_lt hβ_mul
    linarith [(abs_lt.mp hprod).2]

/-- The regularized `m`-fold crystalline anisotropy profile
`γ(θ) = 1 + √(ε² + (1 - ε²) sin²((m / 2) θ))`. -/
noncomputable def regCrystallineAnisotropy (ε : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  1 + Real.sqrt (ε ^ 2 + (1 - ε ^ 2) * Real.sin ((m : ℝ) / 2 * θ) ^ 2)

/-- Definitional expansion of `regCrystallineAnisotropy`. -/
theorem regCrystallineAnisotropy_def (ε : ℝ) (m : ℕ) (θ : ℝ) :
    regCrystallineAnisotropy ε m θ =
      1 + Real.sqrt (ε ^ 2 + (1 - ε ^ 2) * Real.sin ((m : ℝ) / 2 * θ) ^ 2) := by rfl

private lemma regCrystallineRadicand_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) (θ : ℝ) :
    0 < ε ^ 2 + (1 - ε ^ 2) * Real.sin ((m : ℝ) / 2 * θ) ^ 2 := by
  have h2 : 0 ≤ (1 - ε ^ 2) * Real.sin ((m : ℝ) / 2 * θ) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith [sq_pos_of_pos hε0]

/-- For `0 < ε` and `ε ≤ 1`, `regCrystallineAnisotropy ε m` is `C²` for every `m : ℕ`. -/
theorem contDiff_regCrystallineAnisotropy {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    ContDiff ℝ 2 (regCrystallineAnisotropy ε m) := by
  unfold regCrystallineAnisotropy
  exact contDiff_const.add (ContDiff.sqrt (by fun_prop) fun θ ↦
    (regCrystallineRadicand_pos hε0 hε1 m θ).ne')

private lemma sin_add_nat_mul_pi_sq (m : ℕ) (x : ℝ) :
    Real.sin (x + (m : ℝ) * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : x + ((m + 1 : ℕ) : ℝ) * Real.pi = (x + (m : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_add_pi, neg_sq, ih]

/-- `regCrystallineAnisotropy ε m` is `2π`-periodic for all `ε : ℝ` and all `m : ℕ` (including odd
`m`, such as `m = 7`). -/
theorem periodic_regCrystallineAnisotropy (ε : ℝ) (m : ℕ) :
    Function.Periodic (regCrystallineAnisotropy ε m) (2 * Real.pi) := fun θ ↦ by
  rw [regCrystallineAnisotropy_def, regCrystallineAnisotropy_def]
  rw [show (m : ℝ) / 2 * (θ + 2 * Real.pi) = (m : ℝ) / 2 * θ + (m : ℝ) * Real.pi by ring,
    sin_add_nat_mul_pi_sq]

/-- `regCrystallineAnisotropy ε m` is bounded below by `1`, hence strictly positive everywhere. -/
theorem regCrystallineAnisotropy_pos (ε : ℝ) (m : ℕ) (θ : ℝ) :
    0 < regCrystallineAnisotropy ε m θ := by
  rw [regCrystallineAnisotropy_def]
  linarith [Real.sqrt_nonneg (ε ^ 2 + (1 - ε ^ 2) * Real.sin ((m : ℝ) / 2 * θ) ^ 2)]

/-- For `0 < ε` and `ε ≤ 1`, `regCrystallineAnisotropy ε m` satisfies the optimal energy stability
condition `0 ≤ 3 γ(θ) - γ(θ - π)` for every `m : ℕ` and `θ ∈ ℝ`. -/
theorem three_mul_regCrystallineAnisotropy_sub_shift_pi_nonneg {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) (θ : ℝ) :
    0 ≤ 3 * regCrystallineAnisotropy ε m θ - regCrystallineAnisotropy ε m (θ - Real.pi) := by
  rw [regCrystallineAnisotropy_def, regCrystallineAnisotropy_def]
  have h1 : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have hsin_le : Real.sin ((m : ℝ) / 2 * (θ - Real.pi)) ^ 2 ≤ 1 := by
    have hs := Real.abs_sin_le_one ((m : ℝ) / 2 * (θ - Real.pi))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rwa [sq_abs, one_pow] at hsq
  have hsqrt_le :
      Real.sqrt (ε ^ 2 + (1 - ε ^ 2) * Real.sin ((m : ℝ) / 2 * (θ - Real.pi)) ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
  linarith [Real.sqrt_nonneg (ε ^ 2 + (1 - ε ^ 2) * Real.sin ((m : ℝ) / 2 * θ) ^ 2)]

/-- Joint benchmark admissibility of `regCrystallineAnisotropy ε m` for `0 < ε ≤ 1` and arbitrary
`m : ℕ` (including the asymmetric 7-fold profile `ε = 1 / 10`, `m = 7`): it is `C²`,
`2π`-periodic, strictly positive, satisfies `3 γ(θ) - γ(θ - π) ≥ 0`, and possesses a globally
bounded minimal stabilizing function satisfying the coordinate-free local energy estimate. -/
theorem regCrystallineAnisotropy_local_energy_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    let γ := regCrystallineAnisotropy ε m
    ContDiff ℝ 2 γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ θ : ℝ, 0 < γ θ) ∧
      (∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) ∧ BddAbove (Set.range (minStabilizingFun γ)) ∧
      ∀ (p q : EuclideanSpace ℝ (Fin 2)), q ≠ 0 →
        γ (vecAngle p) * ‖p‖ - γ (vecAngle q) * ‖q‖ ≤
          (1 / ‖q‖) * ⟪surfaceEnergyLin γ (minStabilizingFun γ) (vecAngle q) p, p - q⟫_ℝ := by
  intro γ
  have hγ : ContDiff ℝ 2 γ := contDiff_regCrystallineAnisotropy hε0 hε1 m
  have hper : Function.Periodic γ (2 * Real.pi) := periodic_regCrystallineAnisotropy ε m
  have hpos : ∀ θ : ℝ, 0 < γ θ := regCrystallineAnisotropy_pos ε m
  have hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi) :=
    three_mul_regCrystallineAnisotropy_sub_shift_pi_nonneg hε0 hε1 m
  exact ⟨hγ, hper, hpos, hstab, bddAbove_range_minStabilizingFun hγ hper hpos hstab,
    fun p q hq ↦ local_energy_estimate_vecAngle hγ hper hpos hstab p hq le_rfl⟩

/-- Manifold symmetric-difference identity: for measurable sets `Ω₁` and `Ω₂` of finite measure,
`μ(Ω₁ ∆ Ω₂) = 2 μ(Ω₁ ∪ Ω₂) - μ(Ω₁) - μ(Ω₂)` as real numbers. -/
theorem toReal_measure_symmDiff {α : Type*} [MeasurableSpace α] (μ : Measure α) {Ω₁ Ω₂ : Set α}
    (h₁ : MeasurableSet Ω₁) (h₂ : MeasurableSet Ω₂) (hfin₁ : μ Ω₁ ≠ ⊤) (hfin₂ : μ Ω₂ ≠ ⊤) :
    (μ (symmDiff Ω₁ Ω₂)).toReal =
      2 * (μ (Ω₁ ∪ Ω₂)).toReal - (μ Ω₁).toReal - (μ Ω₂).toReal := by
  have hd₁_fin : μ (Ω₁ \ Ω₂) ≠ ⊤ := ne_top_of_le_ne_top hfin₁ (measure_mono Set.sdiff_subset)
  have hd₂_fin : μ (Ω₂ \ Ω₁) ≠ ⊤ := ne_top_of_le_ne_top hfin₂ (measure_mono Set.sdiff_subset)
  have hsymm_eq : μ (symmDiff Ω₁ Ω₂) = μ (Ω₁ \ Ω₂) + μ (Ω₂ \ Ω₁) := by
    rw [Set.symmDiff_def, measure_union disjoint_sdiff_sdiff (h₂.diff h₁)]
  have hunion₁ : μ (Ω₁ ∪ Ω₂) = μ (Ω₁ \ Ω₂) + μ Ω₂ := by
    rw [← Set.sdiff_union_self, measure_union disjoint_sdiff_self_left h₂]
  have hunion₂ : μ (Ω₁ ∪ Ω₂) = μ Ω₁ + μ (Ω₂ \ Ω₁) := by
    rw [← Set.union_sdiff_self, measure_union disjoint_sdiff_self_right (h₂.diff h₁)]
  have hsymm_toReal :
      (μ (symmDiff Ω₁ Ω₂)).toReal = (μ (Ω₁ \ Ω₂)).toReal + (μ (Ω₂ \ Ω₁)).toReal := by
    rw [hsymm_eq, ENNReal.toReal_add hd₁_fin hd₂_fin]
  have hunion₁_toReal : (μ (Ω₁ ∪ Ω₂)).toReal = (μ (Ω₁ \ Ω₂)).toReal + (μ Ω₂).toReal := by
    rw [hunion₁, ENNReal.toReal_add hd₁_fin hfin₂]
  have hunion₂_toReal : (μ (Ω₁ ∪ Ω₂)).toReal = (μ Ω₁).toReal + (μ (Ω₂ \ Ω₁)).toReal := by
    rw [hunion₂, ENNReal.toReal_add hfin₁ hd₂_fin]
  linarith

end Papers.arxiv_2501_16660
