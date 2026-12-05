module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import Papers.arxiv_2501_03083.PorousMedium
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arbitrary Lagrangian–Eulerian Weak Formulation and X-Mesh Discretization (`arXiv:2501.03083v1`)

This module formalizes Sections 3 and 3.1 of Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës,
and Jean-François Remacle, *Solving the Porous Medium Equation with the eXtreme Mesh deformation
approach (X-Mesh)* (`arXiv:2501.03083v1`).

## Main declarations

* **ALE kinematics and admissibility (`sec:xmesh`, `eq:condX`)**:
  `aleDomain`, `aleVelocity`, `aleDefGrad`, `aleJacobian`, `IsAdmissibleALEMap`,
  `isAdmissibleALEMap_id`, `aleVelocity1D`, `aleDefGrad1D`, `IsAdmissibleALEMap1D`,
  `isAdmissibleALEMap1D_id`.
* **ALE test function space (`eq:defTestSpace`)**:
  `IsALETestFunction`, `isALETestFunction_const`, `hasDerivWithinAt_comp_aleMap`,
  `isALETestFunction_iff_trajectory_const`, `IsALETestFunction1D`, `isALETestFunction1D_const`.
* **Reynolds transport and ALE weak formulation (`eq:varform`)**:
  `aleWeakForm_of_isSignedPMESolution`, `aleWeakForm_of_isPMESolution`, `aleWeakForm_signed_1d`,
  `aleWeakForm_1d`.
* **`θ`-scheme time integration, P1 residual, and Algorithm 1 (`eq:timediscr`–`alg:xm`)**:
  `thetaSchemeStep`, `thetaSchemeStep_half_iff`, `thetaSchemeStep_one_iff`,
  `thetaSchemeStep_zero_iff`, `p1Reconstruct`, `gradient_p1Reconstruct`, `discretePMEResidual`,
  `discretePMEResidual_add_test`, `discretePMEResidual_smul_test`,
  `discretePMEResidual_p1Reconstruct_test`, `xmeshResidualNorm`, `xmeshResidualNorm_eq_zero_iff`,
  `xmeshResidualNorm_eq_zero_iff_forall_p1Reconstruct`, `xmeshInitIterate`, `xmeshOuterStep`,
  `xmeshIterate`, `xmeshConverged`, `xmeshIterate_fixedPoint`, and concrete 1D witnesses
  (`witness1D_isAdmissibleALEMap`, `witness1D_isALETestFunction`, `witness1D_aleWeakForm`,
  `witness1D_xmeshResidualNorm`, `witness1D_xmeshIterate`).

## Source correspondence

* Section 3 (`sec:xmesh`, `eq:condX`): `aleDomain`, `aleVelocity`, `aleDefGrad`, `aleJacobian`,
  `IsAdmissibleALEMap`, `isAdmissibleALEMap_id`.
* Section 3 (`eq:defTestSpace`): `IsALETestFunction`, `hasDerivWithinAt_comp_aleMap`,
  `isALETestFunction_iff_trajectory_const`.
* Section 3 (`eq:varform`): `aleWeakForm_of_isSignedPMESolution`, `aleWeakForm_of_isPMESolution`,
  `aleWeakForm_signed_1d`, `aleWeakForm_1d`.
* Section 3 (`eq:timediscr`, `eq:defXp`, `eq:spacediscr`, `eq:spacediscrtest`,
  `eq:defDiscrTestSpace`, `eq:defr`, `eq:pbXM0`, `eq:pbXM`): `thetaSchemeStep`,
  `thetaSchemeStep_half_iff`, `thetaSchemeStep_one_iff`, `p1Reconstruct`, `discretePMEResidual`,
  `xmeshResidualNorm`, `xmeshResidualNorm_eq_zero_iff`,
  `xmeshResidualNorm_eq_zero_iff_forall_p1Reconstruct`.
* Section 3.1 (`alg:xm`): `xmeshInitIterate`, `xmeshOuterStep`, `xmeshIterate`,
  `xmeshConverged`, `xmeshIterate_fixedPoint`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2501_03083

/-! ### Section 3: ALE Kinematics and Admissible Mappings -/

section ALEKinematics

variable {d : ℕ}
  (X : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (X₀ : EuclideanSpace ℝ (Fin d)) (t₀ T t : ℝ)

/-- Deformed spatial domain `Ω_t = { X(X₀, t) | X₀ ∈ Ω₀ }` induced by an ALE mapping `X`. -/
def aleDomain : Set (EuclideanSpace ℝ (Fin d)) := (fun Z ↦ X Z t) '' Ω₀

theorem aleDomain_def : aleDomain X Ω₀ t = (fun Z ↦ X Z t) '' Ω₀ := rfl

@[simp, grind =]
theorem mem_aleDomain_iff (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ aleDomain X Ω₀ t ↔ ∃ Z ∈ Ω₀, X Z t = x := Iff.rfl

/-- Material mesh velocity `w(X₀, t) = ∂_t X(X₀, t)` at reference point `X₀` and time `t`. -/
def aleVelocity : EuclideanSpace ℝ (Fin d) := deriv (X X₀) t

theorem aleVelocity_def : aleVelocity X X₀ t = deriv (X X₀) t := rfl

@[simp, grind =]
theorem aleVelocity_id : aleVelocity (fun Z _ ↦ Z) X₀ t = 0 := by simp [aleVelocity_def]

/-- ALE deformation gradient `F(X₀, t) = ∂_{X₀} X(X₀, t)` as a `d × d` real matrix. -/
def aleDefGrad : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (fderiv ℝ (fun Z ↦ X Z t) X₀).toLinearMap

theorem aleDefGrad_def :
    aleDefGrad X X₀ t = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (fderiv ℝ (fun Z ↦ X Z t) X₀).toLinearMap := rfl

@[simp, grind =]
theorem aleDefGrad_id : aleDefGrad (fun Z _ ↦ Z) X₀ t = 1 := by
  rw [aleDefGrad_def, fderiv_fun_id]; exact LinearMap.toMatrix_id _

/-- ALE Jacobian determinant `J(X₀, t) = det F(X₀, t)`. -/
def aleJacobian : ℝ := (aleDefGrad X X₀ t).det

theorem aleJacobian_def : aleJacobian X X₀ t = (aleDefGrad X X₀ t).det := rfl

@[simp, grind =]
theorem aleJacobian_id : aleJacobian (fun Z _ ↦ Z) X₀ t = 1 := by simp [aleJacobian_def]

/-- Admissibility of an ALE mapping `X` on `Ω₀ × [t₀, T]`: initial identity `X(X₀, t₀) = X₀`,
domain invariance `X(·, t) '' Ω₀ = Ω₀`, and non-negative Jacobian `0 ≤ J(X₀, t)`. -/
def IsAdmissibleALEMap (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (t₀ T : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ Z ∈ Ω₀, X Z t₀ = Z) ∧ (∀ s ∈ Icc t₀ T, aleDomain X Ω₀ s = Ω₀) ∧
    (∀ Z ∈ Ω₀, ∀ s ∈ Icc t₀ T, 0 ≤ aleJacobian X Z s)

theorem isAdmissibleALEMap_def (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (t₀ T : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleALEMap Ω₀ t₀ T X = ((∀ Z ∈ Ω₀, X Z t₀ = Z) ∧
      (∀ s ∈ Icc t₀ T, aleDomain X Ω₀ s = Ω₀) ∧
      (∀ Z ∈ Ω₀, ∀ s ∈ Icc t₀ T, 0 ≤ aleJacobian X Z s)) := rfl

@[simp, grind =]
theorem isAdmissibleALEMap_iff {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} {t₀ T : ℝ}
    {X : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsAdmissibleALEMap Ω₀ t₀ T X ↔ (∀ Z ∈ Ω₀, X Z t₀ = Z) ∧
      (∀ s ∈ Icc t₀ T, aleDomain X Ω₀ s = Ω₀) ∧
      (∀ Z ∈ Ω₀, ∀ s ∈ Icc t₀ T, 0 ≤ aleJacobian X Z s) := Iff.rfl

/-- The stationary identity mapping `(X₀, t) ↦ X₀` is an admissible ALE mapping. -/
theorem isAdmissibleALEMap_id (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (t₀ T : ℝ) :
    IsAdmissibleALEMap Ω₀ t₀ T (fun Z _ ↦ Z) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ Set.image_id Ω₀, fun _ _ _ _ ↦ by simp⟩

/-- One-dimensional material mesh velocity `w(X₀, t) = ∂_t X(X₀, t)`. -/
def aleVelocity1D (X1 : ℝ → ℝ → ℝ) (Z s : ℝ) : ℝ := deriv (X1 Z) s

theorem aleVelocity1D_def (X1 : ℝ → ℝ → ℝ) (Z s : ℝ) : aleVelocity1D X1 Z s = deriv (X1 Z) s := rfl

@[simp, grind =]
theorem aleVelocity1D_id (Z s : ℝ) : aleVelocity1D (fun Y _ ↦ Y) Z s = 0 := by
  simp [aleVelocity1D_def]

/-- One-dimensional ALE deformation gradient / Jacobian `J(X₀, t) = ∂_{X₀} X(X₀, t)`. -/
def aleDefGrad1D (X1 : ℝ → ℝ → ℝ) (Z s : ℝ) : ℝ := deriv (fun Y ↦ X1 Y s) Z

theorem aleDefGrad1D_def (X1 : ℝ → ℝ → ℝ) (Z s : ℝ) :
    aleDefGrad1D X1 Z s = deriv (fun Y ↦ X1 Y s) Z := rfl

@[simp, grind =]
theorem aleDefGrad1D_id (Z s : ℝ) : aleDefGrad1D (fun Y _ ↦ Y) Z s = 1 := by
  simp [aleDefGrad1D_def]

/-- Admissibility predicate for a 1D ALE mapping `X` on `[a, b] × [t₀, T]`. -/
def IsAdmissibleALEMap1D (a b t₀ T : ℝ) (X1 : ℝ → ℝ → ℝ) : Prop :=
  (∀ Z ∈ Icc a b, X1 Z t₀ = Z) ∧ (∀ s ∈ Icc t₀ T, (fun Z ↦ X1 Z s) '' Icc a b = Icc a b) ∧
    (∀ Z ∈ Icc a b, ∀ s ∈ Icc t₀ T, 0 ≤ aleDefGrad1D X1 Z s)

theorem isAdmissibleALEMap1D_def (a b t₀ T : ℝ) (X1 : ℝ → ℝ → ℝ) :
    IsAdmissibleALEMap1D a b t₀ T X1 = ((∀ Z ∈ Icc a b, X1 Z t₀ = Z) ∧
      (∀ s ∈ Icc t₀ T, (fun Z ↦ X1 Z s) '' Icc a b = Icc a b) ∧
      (∀ Z ∈ Icc a b, ∀ s ∈ Icc t₀ T, 0 ≤ aleDefGrad1D X1 Z s)) := rfl

@[simp, grind =]
theorem isAdmissibleALEMap1D_iff {a b t₀ T : ℝ} {X1 : ℝ → ℝ → ℝ} :
    IsAdmissibleALEMap1D a b t₀ T X1 ↔ (∀ Z ∈ Icc a b, X1 Z t₀ = Z) ∧
      (∀ s ∈ Icc t₀ T, (fun Z ↦ X1 Z s) '' Icc a b = Icc a b) ∧
      (∀ Z ∈ Icc a b, ∀ s ∈ Icc t₀ T, 0 ≤ aleDefGrad1D X1 Z s) := Iff.rfl

/-- The stationary 1D identity mapping `(X₀, t) ↦ X₀` is an admissible ALE mapping. -/
theorem isAdmissibleALEMap1D_id (a b : ℝ) : IsAdmissibleALEMap1D a b t₀ T (fun Z _ ↦ Z) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ Set.image_id (Icc a b), fun _ _ _ _ ↦ by simp⟩

end ALEKinematics

/-! ### Section 3: ALE Test Function Space and Material Derivative Equivalence -/

section ALETestSpace

variable {d : ℕ}
  (Ω : Set (EuclideanSpace ℝ (Fin d))) (t₀ T : ℝ)
  (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (ubar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)

/-- ALE test function predicate `ubar ∈ Ū` on `Ω × [t₀, T]` with Eulerian mesh velocity `w`:
`∂_t ubar(x, t) + ⟨w(x, t), ∇ ubar(x, t)⟩ = 0` on `Ω × [t₀, T]`. -/
def IsALETestFunction : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ ubar z t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (ubar x) (-⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ) (Icc t₀ T) t)

theorem isALETestFunction_def :
    IsALETestFunction Ω t₀ T w ubar =
      ((∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ ubar z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (ubar x) (-⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ) (Icc t₀ T) t)) :=
  rfl

@[simp, grind =]
theorem isALETestFunction_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {t₀ T : ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ubar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsALETestFunction Ω t₀ T w ubar ↔
      (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ ubar z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (ubar x) (-⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ) (Icc t₀ T) t) :=
  Iff.rfl

/-- Any spacetime-constant function `(x, t) ↦ c` belongs to the ALE test space. -/
theorem isALETestFunction_const (c : ℝ) : IsALETestFunction Ω t₀ T w (fun _ _ ↦ c) := by
  refine ⟨fun _ _ _ _ ↦ differentiableAt_const c, fun x _ t _ ↦ ?_⟩
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by simp [gradient]
  rw [hgrad, inner_zero_right, neg_zero]; exact hasDerivWithinAt_const t (Icc t₀ T) c

/-- Multivariable chain rule along an ALE trajectory `s ↦ X(X₀, s)`: the Lagrangian time
derivative of `s ↦ ubar(X(X₀, s), s)` equals `∂_t ubar + ⟨w, ∇ ubar⟩`. -/
theorem hasDerivWithinAt_comp_aleMap
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))} {t₀ T : ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ubar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX_mem : ∀ X₀ ∈ Ω₀, ∀ t ∈ Icc t₀ T, X X₀ t ∈ Ω)
    (hX_deriv : ∀ X₀ ∈ Ω₀, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (X X₀) (w (X X₀ t) t) (Icc t₀ T) t)
    (hubar_diff : ∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (Function.uncurry ubar) (x, t))
    {X₀ : EuclideanSpace ℝ (Fin d)} (hX₀ : X₀ ∈ Ω₀) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    HasDerivWithinAt (fun s ↦ ubar (X X₀ s) s)
      (deriv (ubar (X X₀ t)) t + ⟪w (X X₀ t) t, gradient (fun z ↦ ubar z t) (X X₀ t)⟫_ℝ)
      (Icc t₀ T) t := by
  set x := X X₀ t
  have hd := hubar_diff x (hX_mem X₀ hX₀ t ht) t ht
  have hcomp : HasDerivWithinAt (fun s ↦ ubar (X X₀ s) s)
      ((fderiv ℝ (Function.uncurry ubar) (x, t)) (w x t, (1 : ℝ))) (Icc t₀ T) t := by
    simpa only [Function.comp_def, Function.uncurry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (HasFDerivAt.comp_hasFDerivWithinAt (f := fun s ↦ (X X₀ s, s)) t hd.hasFDerivAt
        ((hX_deriv X₀ hX₀ t ht).prodMk
          (show HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Icc t₀ T) t from
            hasDerivWithinAt_id t (Icc t₀ T)))).hasDerivWithinAt
  have hsplit : (w x t, (1 : ℝ)) =
      (w x t, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) := by ext <;> simp
  have hsp : HasFDerivAt (fun z ↦ ubar z t)
      ((fderiv ℝ (Function.uncurry ubar) (x, t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) x :=
    HasFDerivAt.comp (f := fun z ↦ (z, t)) x hd.hasFDerivAt
      ((show HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x from
        hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  have htm : HasDerivAt (ubar x)
      ((fderiv ℝ (Function.uncurry ubar) (x, t)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))) t :=
    hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hgrad_inner : ⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ =
      (fderiv ℝ (Function.uncurry ubar) (x, t)) (w x t, (0 : ℝ)) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hsp.fderiv]; rfl
  rw [hsplit, map_add, ← htm.deriv, ← hgrad_inner, add_comm] at hcomp; exact hcomp

/-- Equivalence between `∂_t ubar + ⟨w, ∇ ubar⟩ = 0` (`IsALETestFunction`) and Lagrangian
constancy `ubar(X(X₀, t), t) = ubar(X(X₀, t₀), t₀)` along ALE trajectories. -/
theorem isALETestFunction_iff_trajectory_const
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))} {t₀ T : ℝ} (ht₀T : t₀ < T)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ubar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX_mem : ∀ X₀ ∈ Ω₀, ∀ t ∈ Icc t₀ T, X X₀ t ∈ Ω)
    (hX_surj : ∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, ∃ X₀ ∈ Ω₀, X X₀ t = x)
    (hX_deriv : ∀ X₀ ∈ Ω₀, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (X X₀) (w (X X₀ t) t) (Icc t₀ T) t)
    (hubar_diff : ∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (Function.uncurry ubar) (x, t)) :
    IsALETestFunction Ω t₀ T w ubar ↔
      ∀ X₀ ∈ Ω₀, ∀ t ∈ Icc t₀ T, ubar (X X₀ t) t = ubar (X X₀ t₀) t₀ := by
  have hubar_sp : ∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ ubar z t) x :=
    fun x hx t ht ↦ (show DifferentiableAt ℝ (Function.uncurry ubar ∘ fun z ↦ (z, t)) x from
      (hubar_diff x hx t ht).comp x (differentiableAt_fun_id.prodMk (differentiableAt_const t)))
  have hubar_tm : ∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (ubar x) t := fun x hx t ht ↦
    (show DifferentiableAt ℝ (Function.uncurry ubar ∘ fun s ↦ (x, s)) t from
      (hubar_diff x hx t ht).comp t ((differentiableAt_const x).prodMk differentiableAt_fun_id))
  constructor
  · rintro ⟨-, hmat⟩ X₀ hX₀ t ht
    have hzero : ∀ s ∈ Icc t₀ T, HasDerivWithinAt (fun r ↦ ubar (X X₀ r) r) 0 (Icc t₀ T) s := by
      intro s hs
      have hchain := hasDerivWithinAt_comp_aleMap hX_mem hX_deriv hubar_diff hX₀ hs
      have hs_eq : deriv (ubar (X X₀ s)) s =
          -⟪w (X X₀ s) s, gradient (fun z ↦ ubar z s) (X X₀ s)⟫_ℝ := by
        rw [← (hubar_tm (X X₀ s) (hX_mem X₀ hX₀ s hs) s hs).derivWithin
          (uniqueDiffOn_Icc ht₀T s hs)]
        exact (hmat (X X₀ s) (hX_mem X₀ hX₀ s hs) s hs).derivWithin (uniqueDiffOn_Icc ht₀T s hs)
      rw [hs_eq, neg_add_cancel] at hchain; exact hchain
    exact (convex_Icc t₀ T).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hzero s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hzero s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht₀T s hs)]; ext; simp)
      ht (left_mem_Icc.mpr ht₀T.le)
  · intro hconst
    refine ⟨hubar_sp, fun x hx t ht ↦ ?_⟩
    rcases hX_surj x hx t ht with ⟨X₀, hX₀, rfl⟩
    have hzero : HasDerivWithinAt (fun r ↦ ubar (X X₀ r) r) 0 (Icc t₀ T) t :=
      (hasDerivWithinAt_const t (Icc t₀ T) (ubar (X X₀ t₀) t₀)).congr
        (fun r hr ↦ hconst X₀ hX₀ r hr) (hconst X₀ hX₀ t ht)
    have hchain := hasDerivWithinAt_comp_aleMap hX_mem hX_deriv hubar_diff hX₀ ht
    have hval : deriv (ubar (X X₀ t)) t +
        ⟪w (X X₀ t) t, gradient (fun z ↦ ubar z t) (X X₀ t)⟫_ℝ = 0 := by
      rw [← hzero.derivWithin (uniqueDiffOn_Icc ht₀T t ht),
        hchain.derivWithin (uniqueDiffOn_Icc ht₀T t ht)]
    have hderiv_t : HasDerivAt (ubar (X X₀ t))
        (-⟪w (X X₀ t) t, gradient (fun z ↦ ubar z t) (X X₀ t)⟫_ℝ) t := by
      have hd := (hubar_tm (X X₀ t) hx t ht).hasDerivAt
      have heq : deriv (ubar (X X₀ t)) t =
          -⟪w (X X₀ t) t, gradient (fun z ↦ ubar z t) (X X₀ t)⟫_ℝ := by linarith
      rwa [heq] at hd
    exact hderiv_t.hasDerivWithinAt

/-- One-dimensional ALE test function predicate `∂_t ubar + w * ∂_x ubar = 0`. -/
def IsALETestFunction1D (a b t₀ T : ℝ) (w1 ubar1 : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ ubar1 z t) x) ∧
    (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (ubar1 x) (-(w1 x t * deriv (fun z ↦ ubar1 z t) x)) (Icc t₀ T) t)

theorem isALETestFunction1D_def (a b t₀ T : ℝ) (w1 ubar1 : ℝ → ℝ → ℝ) :
    IsALETestFunction1D a b t₀ T w1 ubar1 =
      ((∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ ubar1 z t) x) ∧
        (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (ubar1 x) (-(w1 x t * deriv (fun z ↦ ubar1 z t) x)) (Icc t₀ T) t)) :=
  rfl

@[simp, grind =]
theorem isALETestFunction1D_iff {a b t₀ T : ℝ} {w1 ubar1 : ℝ → ℝ → ℝ} :
    IsALETestFunction1D a b t₀ T w1 ubar1 ↔
      (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ ubar1 z t) x) ∧
        (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (ubar1 x) (-(w1 x t * deriv (fun z ↦ ubar1 z t) x)) (Icc t₀ T) t) :=
  Iff.rfl

/-- Any constant function `(x, t) ↦ c` satisfies `IsALETestFunction1D`. -/
theorem isALETestFunction1D_const (a b : ℝ) (w1 : ℝ → ℝ → ℝ) (c : ℝ) :
    IsALETestFunction1D a b t₀ T w1 (fun _ _ ↦ c) :=
  ⟨fun _ _ _ _ ↦ differentiableAt_const c, fun _ _ t _ ↦ by simp [hasDerivWithinAt_const]⟩

end ALETestSpace

/-! ### Section 3: Reynolds Transport and ALE Weak Formulation (`eq:varform`) -/

section ALEWeakForm

private lemma hasDerivWithinAt_setIntegral_Icc {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {t₀ T : ℝ}
    {F F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ F p.2 p.1)
      (closure Ω ×ˢ Icc t₀ T))
    (hF'_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ F' p.2 p.1)
      (closure Ω ×ˢ Icc t₀ T))
    (hderiv : ∀ x ∈ Ω, ∀ s ∈ Icc t₀ T, HasDerivWithinAt (fun r ↦ F r x) (F' s x) (Icc t₀ T) s)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    HasDerivWithinAt (fun s ↦ ∫ x in Ω, F s x) (∫ x in Ω, F' t x) (Icc t₀ T) t := by
  obtain ⟨C, hC⟩ := (hΩ.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_int : ∀ s ∈ Icc t₀ T, IntegrableOn (F s) Ω := fun s hs ↦
    ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, hs⟩).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcongr : ∀ᶠ s in 𝓝[Icc t₀ T \ {t}] t,
      ∫ x in Ω, slope (fun r ↦ F r x) t s = slope (fun r ↦ ∫ x in Ω, F r x) t s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp_rw [slope_def_field]; rw [← integral_sub (hF_int s hs.1) (hF_int t ht), ← integral_div]
  have hmeas_lt : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0) ?_ ?_
    (integrableOn_const (hs := hmeas_lt.ne)) ?_).congr' hcongr
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [slope_def_field, Pi.sub_apply] using
      ((hF_int s hs.1).sub (hF_int t ht)).div_const (s - t) |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    have hlip := (convex_Icc t₀ T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ hderiv x hx r hr)
      (fun r hr ↦ (hC (x, r) ⟨subset_closure hx, hr⟩).trans (le_max_left C 0)) ht hs.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    exact div_le_of_le_mul₀ (abs_nonneg _) (le_max_right C 0) hlip
  · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    exact (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv x hx t ht)).mono_left
      (nhdsWithin_mono t (sdiff_subset_sdiff_left fun _ h ↦ h))

private lemma hasDerivWithinAt_intervalIntegral_Icc {a b t₀ T : ℝ} (hab : a ≤ b)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2 p.1) (Icc a b ×ˢ Icc t₀ T))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.2 p.1) (Icc a b ×ˢ Icc t₀ T))
    (hderiv : ∀ x ∈ Ioo a b, ∀ s ∈ Icc t₀ T, HasDerivWithinAt (fun r ↦ F r x) (F' s x) (Icc t₀ T) s)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    HasDerivWithinAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, F' t x) (Icc t₀ T) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_int : ∀ s ∈ Icc t₀ T, IntervalIntegrable (F s) volume a b := fun s hs ↦
    (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, hs⟩).intervalIntegrable_of_Icc hab
  have hsing : ({b} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp [compl_compl])
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcongr : ∀ᶠ s in 𝓝[Icc t₀ T \ {t}] t,
      ∫ x in a..b, slope (fun r ↦ F r x) t s = slope (fun r ↦ ∫ x in a..b, F r x) t s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp_rw [slope_def_field]
    rw [← intervalIntegral.integral_sub (hF_int s hs.1) (hF_int t ht),
      ← intervalIntegral.integral_div]
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0) ?_ ?_
    intervalIntegrable_const ?_).congr' hcongr
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hmeas : AEStronglyMeasurable (fun x ↦ (F s x - F t x) / (s - t))
        (volume.restrict (uIoc a b)) := by
      rw [uIoc_of_le hab]
      exact ((hF_int s hs.1).sub (hF_int t ht)).div_const (s - t) |>.aestronglyMeasurable
    simpa only [slope_def_field] using hmeas
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hsing] with x hxb hx_ioc
    rw [uIoc_of_le hab] at hx_ioc
    have hx : x ∈ Ioo a b := ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hxb⟩
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    have hlip := (convex_Icc t₀ T).norm_image_sub_le_of_norm_hasDerivWithin_le (hderiv x hx)
      (fun r hr ↦ (hC (x, r) ⟨Ioo_subset_Icc_self hx, hr⟩).trans (le_max_left C 0)) ht hs.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    exact div_le_of_le_mul₀ (abs_nonneg _) (le_max_right C 0) hlip
  · filter_upwards [hsing] with x hxb hx_ioc
    rw [uIoc_of_le hab] at hx_ioc
    exact (hasDerivWithinAt_iff_tendsto_slope.mp
      (hderiv x ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hxb⟩ t ht)).mono_left
      (nhdsWithin_mono t (sdiff_subset_sdiff_left fun _ h ↦ h))

section MultiD

variable {d : ℕ} (hn : 2 ≤ d)
  {κ m : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
  {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
  (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
  (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
  {t₀ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {ubar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2)
    (closure Ω ×ˢ Icc t₀ T))
  (hubar_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ubar p.1 p.2)
    (closure Ω ×ˢ Icc t₀ T))
  (hut_cont : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
    (closure Ω ×ˢ Icc t₀ T))
  (hubart_cont : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ derivWithin (ubar p.1) (Icc t₀ T) p.2)
    (closure Ω ×ˢ Icc t₀ T))
  (hflux_cd : ∀ s ∈ Icc t₀ T,
    ContDiff ℝ 1 (fun x ↦ ubar x s • pmeSignedFlux κ m (fun z ↦ u z s) x))
  (hflux_cont : ∀ s ∈ Icc t₀ T, ContinuousOn (pmeSignedFlux κ m (fun z ↦ u z s)) (closure Ω))
  (hgrad_ubar_cont : ∀ s ∈ Icc t₀ T,
    ContinuousOn (fun x ↦ gradient (fun z ↦ ubar z s) x) (closure Ω))
  (hw_cont : ∀ s ∈ Icc t₀ T, ContinuousOn (fun x ↦ w x s) (closure Ω))

include hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu_cont hubar_cont hut_cont hubart_cont
  hflux_cd hflux_cont hgrad_ubar_cont hw_cont in
/-- Reynolds transport and ALE weak formulation (`eq:varform`) for classical solutions of the
signed porous medium equation on a smooth bounded domain `Ω ⊆ ℝᵈ` (`d ≥ 2`). -/
theorem aleWeakForm_of_isSignedPMESolution
    (hsol : IsSignedPMESolution κ m Ω ρ t₀ T u₀ u) (htest : IsALETestFunction Ω t₀ T w ubar) :
    ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (fun s ↦ ∫ x in Ω, u x s * ubar x s)
        (-(∫ x in Ω, (κ * |u x t| ^ m) *
            ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ) -
          ∫ x in Ω, u x t * ⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ)
        (Icc t₀ T) t := by
  rcases hsol with ⟨ht₀T, -, hdflux, -, hpde, -, hbc⟩
  rcases htest with ⟨hdubar, hmat⟩
  intro t ht
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    derivWithin (u x) (Icc t₀ T) s * ubar x s + u x s * derivWithin (ubar x) (Icc t₀ T) s
  have hleib := hasDerivWithinAt_setIntegral_Icc hΩ (hu_cont.mul hubar_cont)
    ((hut_cont.mul hubar_cont).add (hu_cont.mul hubart_cont))
    (fun x hx s hs ↦ by
      have h1 : HasDerivWithinAt (u x) (derivWithin (u x) (Icc t₀ T) s) (Icc t₀ T) s := by
        rw [(hpde x hx s hs).derivWithin (uniqueDiffOn_Icc ht₀T s hs)]; exact hpde x hx s hs
      have h2 : HasDerivWithinAt (ubar x) (derivWithin (ubar x) (Icc t₀ T) s) (Icc t₀ T) s := by
        rw [(hmat x hx s hs).derivWithin (uniqueDiffOn_Icc ht₀T s hs)]; exact hmat x hx s hs
      exact h1.mul h2) ht
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ubar x t • pmeSignedFlux κ m (fun z ↦ u z t) x
  have hdiv_G_zero : ∫ x in Ω, TauCeti.PDE.divVec G x = 0 := by
    rw [TauCeti.PDE.gaussGreen_smoothDomain hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm (hflux_cd t ht)]
    have hsurf : ∫ x, ⟪G x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      change ⟪ubar x t • pmeSignedFlux κ m (fun z ↦ u z t) x, gradient ρ x⟫_ℝ = 0
      rw [pmeSignedFlux_def, real_inner_smul_left, real_inner_smul_left, hbc x hx t ht,
        mul_zero, mul_zero]
    rw [hsurf, neg_zero]
  have hint_divG : IntegrableOn (TauCeti.PDE.divVec G) Ω :=
    ((TauCeti.PDE.continuous_divVec (hflux_cd t ht)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint_diff : IntegrableOn
      (fun x ↦ (κ * |u x t| ^ m) *
        ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ) Ω := by
    have heq : EqOn
        (fun x ↦ ⟪gradient (fun z ↦ ubar z t) x, pmeSignedFlux κ m (fun z ↦ u z t) x⟫_ℝ)
        (fun x ↦ (κ * |u x t| ^ m) *
          ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ) (closure Ω) := fun x _ ↦ by
      dsimp only; rw [pmeSignedFlux_def, real_inner_smul_right, real_inner_comm]
    exact (((hgrad_ubar_cont t ht).inner (hflux_cont t ht)).congr
      heq.symm).integrableOn_compact hΩ.isCompact_closure |>.mono_set subset_closure
  have hint_adv : IntegrableOn (fun x ↦ u x t * ⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ) Ω :=
    ((hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩).mul
      ((hw_cont t ht).inner (hgrad_ubar_cont t ht))).integrableOn_compact
      hΩ.isCompact_closure |>.mono_set subset_closure
  have hpt : EqOn (F' t)
      (fun x ↦ TauCeti.PDE.divVec G x -
        (κ * |u x t| ^ m) * ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ -
        u x t * ⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ) Ω := by
    intro x hx; dsimp only [F', G]
    have hdflux' : DifferentiableAt ℝ (pmeSignedFlux κ m (fun z ↦ u z t)) x := hdflux x hx t ht
    rw [(hpde x hx t ht).derivWithin (uniqueDiffOn_Icc ht₀T t ht),
      (hmat x hx t ht).derivWithin (uniqueDiffOn_Icc ht₀T t ht)]
    change TauCeti.PDE.divVec (pmeSignedFlux κ m (fun z ↦ u z t)) x * ubar x t +
      u x t * -⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ = _
    rw [TauCeti.PDE.divVec_smul_fun (hdubar x hx t ht) hdflux', mul_comm (ubar x t),
      pmeSignedFlux_def, real_inner_smul_right,
      real_inner_comm (gradient (fun z ↦ ubar z t) x) (gradient (fun z ↦ u z t) x)]; ring
  have hsub1 : (∫ x in Ω, (TauCeti.PDE.divVec G x -
      (κ * |u x t| ^ m) * ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ)) =
      (∫ x in Ω, TauCeti.PDE.divVec G x) -
        ∫ x in Ω, (κ * |u x t| ^ m) *
          ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ :=
    integral_sub hint_divG hint_diff
  have hint1 : IntegrableOn
      (fun x ↦ TauCeti.PDE.divVec G x -
        (κ * |u x t| ^ m) * ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ) Ω :=
    hint_divG.sub hint_diff
  have hint_eq : (∫ x in Ω, F' t x) =
      -(∫ x in Ω, (κ * |u x t| ^ m) *
          ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ) -
        ∫ x in Ω, u x t * ⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt,
      integral_sub hint1 hint_adv, hsub1, hdiv_G_zero, zero_sub]
  rwa [hint_eq] at hleib

include hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu_cont hubar_cont hut_cont hubart_cont
  hflux_cd hflux_cont hgrad_ubar_cont hw_cont in
/-- Reynolds transport and ALE weak formulation (`eq:varform`) for nonnegative classical solutions
of the porous medium equation (`IsPMESolution`). -/
theorem aleWeakForm_of_isPMESolution
    (hsol : IsPMESolution κ m Ω ρ t₀ T u₀ u) (htest : IsALETestFunction Ω t₀ T w ubar) :
    ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (fun s ↦ ∫ x in Ω, u x s * ubar x s)
        (-(∫ x in Ω, (κ * u x t ^ m) *
            ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ) -
          ∫ x in Ω, u x t * ⟪w x t, gradient (fun z ↦ ubar z t) x⟫_ℝ)
        (Icc t₀ T) t := by
  obtain ⟨hsigned, hnn⟩ :=
    (isPMESolution_iff_isSignedPMESolution_and_nonneg κ m hΩ.isOpen ρ t₀ T u₀ u).mp hsol
  intro t ht
  have hbase := aleWeakForm_of_isSignedPMESolution hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hu_cont hubar_cont hut_cont hubart_cont hflux_cd hflux_cont hgrad_ubar_cont hw_cont
    hsigned htest t ht
  have hint_eq : (∫ x in Ω, (κ * |u x t| ^ m) *
      ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ) =
      ∫ x in Ω, (κ * u x t ^ m) *
        ⟪gradient (fun z ↦ u z t) x, gradient (fun z ↦ ubar z t) x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by rw [abs_of_nonneg (hnn x hx t ht)]
  convert hbase using 2; linarith [hint_eq]

end MultiD

section OneD

variable {κ m a b t₀ T : ℝ} {u₀ : ℝ → ℝ} {u w ubar : ℝ → ℝ → ℝ}
  (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
  (hubar_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ubar p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
  (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
    (Icc a b ×ˢ Icc t₀ T))
  (hubart_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (ubar p.1) (Icc t₀ T) p.2)
    (Icc a b ×ˢ Icc t₀ T))
  (hdubar_cont : ∀ s ∈ Icc t₀ T, ContinuousOn (fun y ↦ deriv (fun z ↦ ubar z s) y) (Icc a b))
  (hw_cont : ∀ s ∈ Icc t₀ T, ContinuousOn (fun y ↦ w y s) (Icc a b))

include hu_cont hubar_cont hut_cont hubart_cont hdubar_cont hw_cont in
/-- One-dimensional Reynolds transport and ALE weak formulation on `[a, b]` for classical
solutions of the signed porous medium equation (`IsSignedPMESolution1D`). -/
theorem aleWeakForm_signed_1d
    (hsol : IsSignedPMESolution1D κ m a b t₀ T u₀ u)
    (htest : IsALETestFunction1D a b t₀ T w ubar)
    (hflux_cont : ∀ s ∈ Icc t₀ T,
      ContinuousOn (fun y ↦ κ * |u y s| ^ m * deriv (fun z ↦ u z s) y) (Icc a b)) :
    ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (fun s ↦ ∫ x in a..b, u x s * ubar x s)
        (-(∫ x in a..b, (κ * |u x t| ^ m) *
            (deriv (fun z ↦ u z t) x * deriv (fun z ↦ ubar z t) x)) -
          ∫ x in a..b, u x t * (w x t * deriv (fun z ↦ ubar z t) x))
        (Icc t₀ T) t := by
  rcases hsol with ⟨hab, ht₀T, -, hdflux, hpde, -, hbc⟩
  rcases htest with ⟨hdubar, hmat⟩
  intro t ht
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    derivWithin (u x) (Icc t₀ T) s * ubar x s + u x s * derivWithin (ubar x) (Icc t₀ T) s
  have hleib := hasDerivWithinAt_intervalIntegral_Icc hab.le (hu_cont.mul hubar_cont)
    ((hut_cont.mul hubar_cont).add (hu_cont.mul hubart_cont))
    (fun x hx r hr ↦ by
      have h1 : HasDerivWithinAt (u x) (derivWithin (u x) (Icc t₀ T) r) (Icc t₀ T) r := by
        rw [(hpde x hx r hr).derivWithin (uniqueDiffOn_Icc ht₀T r hr)]; exact hpde x hx r hr
      have h2 : HasDerivWithinAt (ubar x) (derivWithin (ubar x) (Icc t₀ T) r) (Icc t₀ T) r := by
        rw [(hmat x (Ioo_subset_Icc_self hx) r hr).derivWithin (uniqueDiffOn_Icc ht₀T r hr)]
        exact hmat x (Ioo_subset_Icc_self hx) r hr
      exact h1.mul h2) ht
  let q : ℝ → ℝ := fun x ↦ κ * |u x t| ^ m * deriv (fun z ↦ u z t) x
  have hubar_t : ContinuousOn (fun y ↦ ubar y t) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hubar_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩
  have hdq_int : IntervalIntegrable (deriv q) volume a b := by
    refine ((hut_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, ht⟩).intervalIntegrable_of_Icc hab.le).congr_ae ?_
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact (hpde x hx t ht).derivWithin (uniqueDiffOn_Icc ht₀T t ht)
  have hibp : (∫ x in a..b, deriv q x * ubar x t) =
      -(∫ x in a..b, q x * deriv (fun z ↦ ubar z t) x) := by
    have hint1 := hdq_int.mul_continuousOn hubar_t
    have hint2 : IntervalIntegrable (fun y ↦ q y * deriv (fun z ↦ ubar z t) y) volume a b :=
      ((hflux_cont t ht).mul (hdubar_cont t ht)).intervalIntegrable_of_Icc hab.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      ((hflux_cont t ht).mul (by rwa [uIcc_of_le hab.le] at hubar_t))
      (fun x hx ↦ (hdflux x hx t ht).hasDerivAt.mul
        (hdubar x (Ioo_subset_Icc_self hx) t ht).hasDerivAt) (hint1.add hint2)
    have hqa : ((fun y ↦ κ * |u y t| ^ m * deriv (fun z ↦ u z t) y) * fun z ↦ ubar z t) a = 0 := by
      simp [(hbc t ht).1]
    have hqb : ((fun y ↦ κ * |u y t| ^ m * deriv (fun z ↦ u z t) y) * fun z ↦ ubar z t) b = 0 := by
      simp [(hbc t ht).2]
    rw [hqa, hqb, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc; linarith
  have hint_adv : IntervalIntegrable
      (fun x ↦ u x t * (w x t * deriv (fun z ↦ ubar z t) x)) volume a b :=
    ((hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩).mul
      ((hw_cont t ht).mul (hdubar_cont t ht))).intervalIntegrable_of_Icc hab.le
  have h1 : (∫ x in a..b, F' t x) =
      ∫ x in a..b, (deriv q x * ubar x t - u x t * (w x t * deriv (fun z ↦ ubar z t) x)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsing : ({b} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp [compl_compl])
    filter_upwards [hsing] with x hxb hx_ioc
    rw [uIoc_of_le hab.le] at hx_ioc
    have hx : x ∈ Ioo a b := ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hxb⟩
    dsimp only [F', q]
    rw [(hpde x hx t ht).derivWithin (uniqueDiffOn_Icc ht₀T t ht),
      (hmat x (Ioo_subset_Icc_self hx) t ht).derivWithin (uniqueDiffOn_Icc ht₀T t ht)]; ring
  have hq_eq : (∫ x in a..b, q x * deriv (fun z ↦ ubar z t) x) =
      ∫ x in a..b, (κ * |u x t| ^ m) *
        (deriv (fun z ↦ u z t) x * deriv (fun z ↦ ubar z t) x) :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp only [q]; ring
  have hint_eq : (∫ x in a..b, F' t x) =
      -(∫ x in a..b, (κ * |u x t| ^ m) *
          (deriv (fun z ↦ u z t) x * deriv (fun z ↦ ubar z t) x)) -
        ∫ x in a..b, u x t * (w x t * deriv (fun z ↦ ubar z t) x) := by
    rw [h1, intervalIntegral.integral_sub (hdq_int.mul_continuousOn hubar_t) hint_adv, hibp, hq_eq]
  rwa [hint_eq] at hleib

include hu_cont hubar_cont hut_cont hubart_cont hdubar_cont hw_cont in
/-- One-dimensional Reynolds transport and ALE weak formulation on `[a, b]` for nonnegative
classical solutions of the porous medium equation (`IsPMESolution1D`). -/
theorem aleWeakForm_1d
    (hsol : IsPMESolution1D κ m a b t₀ T u₀ u)
    (htest : IsALETestFunction1D a b t₀ T w ubar)
    (hflux_cont : ∀ s ∈ Icc t₀ T,
      ContinuousOn (fun y ↦ κ * u y s ^ m * deriv (fun z ↦ u z s) y) (Icc a b)) :
    ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (fun s ↦ ∫ x in a..b, u x s * ubar x s)
        (-(∫ x in a..b, (κ * u x t ^ m) *
            (deriv (fun z ↦ u z t) x * deriv (fun z ↦ ubar z t) x)) -
          ∫ x in a..b, u x t * (w x t * deriv (fun z ↦ ubar z t) x))
        (Icc t₀ T) t := by
  obtain ⟨hsigned, hnn⟩ :=
    (isPMESolution1D_iff_isSignedPMESolution1D_and_nonneg κ m a b t₀ T u₀ u).mp hsol
  have hflux_signed : ∀ s ∈ Icc t₀ T,
      ContinuousOn (fun y ↦ κ * |u y s| ^ m * deriv (fun z ↦ u z s) y) (Icc a b) := by
    intro s hs
    refine (hflux_cont s hs).congr fun y hy ↦ ?_
    by_cases hy_eq : y = a ∨ y = b
    · rcases hy_eq with rfl | rfl <;> simp [(hsigned.2.2.2.2.2.2 s hs).1,
        (hsigned.2.2.2.2.2.2 s hs).2]
    · push Not at hy_eq
      simp [abs_of_nonneg (hnn y ⟨lt_of_le_of_ne hy.1 (Ne.symm hy_eq.1),
        lt_of_le_of_ne hy.2 hy_eq.2⟩ s hs)]
  intro t ht
  have hbase := aleWeakForm_signed_1d hu_cont hubar_cont hut_cont hubart_cont
    hdubar_cont hw_cont hsigned htest hflux_signed t ht
  have hcongr : (∫ x in a..b, (κ * |u x t| ^ m) *
      (deriv (fun z ↦ u z t) x * deriv (fun z ↦ ubar z t) x)) =
      ∫ x in a..b, (κ * u x t ^ m) *
        (deriv (fun z ↦ u z t) x * deriv (fun z ↦ ubar z t) x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsing : ({b} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp [compl_compl])
    filter_upwards [hsing] with x hxb hx_ioc
    rw [uIoc_of_le hsigned.1.le] at hx_ioc
    simp [abs_of_nonneg (hnn x ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hxb⟩ t ht)]
  convert hbase using 2; linarith [hcongr]

end OneD

end ALEWeakForm

/-! ### Section 3 & 3.1: `θ`-Scheme, P1 Discrete Residual, and X-Mesh Outer Loop (`alg:xm`) -/

section DiscreteXMesh

variable {d : ℕ}

private lemma gradient_const_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    gradient (fun z ↦ c * f z) x = c • gradient f x := by
  rw [gradient, fderiv_const_mul hf c, map_smul, gradient]

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i ∈ s, IntegrableOn (g i) Ω) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, g i x) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_mul_inner_smul
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (u : ℝ) (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (h : IntegrableOn (fun x ↦ c x * ⟪V x, gradient f x⟫_ℝ) Ω) :
    IntegrableOn (fun x ↦ c x * ⟪V x, gradient (fun z ↦ u * f z) x⟫_ℝ) Ω :=
  IntegrableOn.congr_fun (h.const_mul u)
    (fun x hx ↦ by rw [gradient_const_mul (hd x hx) u, real_inner_smul_right]; ring) hΩ

private lemma integrableOn_mul_inner_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (Ubar : ι → ℝ)
    (hd : ∀ i : ι, ∀ x ∈ Ω, DifferentiableAt ℝ (φ i) x)
    (h : ∀ i : ι, IntegrableOn (fun x ↦ c x * ⟪V x, gradient (φ i) x⟫_ℝ) Ω) :
    IntegrableOn (fun x ↦ c x * ⟪V x, gradient (fun z ↦ ∑ i ∈ s, Ubar i * φ i z) x⟫_ℝ) Ω := by
  classical
  have hgrad_sum : ∀ x ∈ Ω, gradient (fun z ↦ ∑ i ∈ s, Ubar i * φ i z) x =
      ∑ i ∈ s, Ubar i • gradient (φ i) x := by
    intro x hx
    rw [gradient, show (fun z ↦ ∑ i ∈ s, Ubar i * φ i z) = ∑ i ∈ s, fun z ↦ Ubar i * φ i z from
      funext fun _ ↦ by simp, fderiv_sum (fun i _ ↦ (hd i x hx).const_mul (Ubar i)), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [fderiv_const_mul (hd i x hx) (Ubar i), map_smul, gradient]
  refine IntegrableOn.congr_fun
    (integrableOn_finset_sum s fun i _ ↦ (h i).const_mul (Ubar i)) (fun x hx ↦ ?_) hΩ
  simp only [hgrad_sum x hx, inner_sum, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `θ`-scheme time integration relation (`eq:timediscr`) on a time step `Δt_n`. -/
def thetaSchemeStep (dt θ lhsNext lhsCurr rhsNext rhsCurr : ℝ) : Prop :=
  lhsNext - lhsCurr = dt * (θ * rhsNext + (1 - θ) * rhsCurr)

theorem thetaSchemeStep_def (dt θ lhsNext lhsCurr rhsNext rhsCurr : ℝ) :
    thetaSchemeStep dt θ lhsNext lhsCurr rhsNext rhsCurr =
      (lhsNext - lhsCurr = dt * (θ * rhsNext + (1 - θ) * rhsCurr)) := rfl

@[simp, grind =]
theorem thetaSchemeStep_iff {dt θ lhsNext lhsCurr rhsNext rhsCurr : ℝ} :
    thetaSchemeStep dt θ lhsNext lhsCurr rhsNext rhsCurr ↔
      lhsNext - lhsCurr = dt * (θ * rhsNext + (1 - θ) * rhsCurr) := Iff.rfl

/-- Crank–Nicolson specialization (`θ = 1 / 2`) of `thetaSchemeStep`. -/
theorem thetaSchemeStep_half_iff {dt lhsNext lhsCurr rhsNext rhsCurr : ℝ} :
    thetaSchemeStep dt (1 / 2) lhsNext lhsCurr rhsNext rhsCurr ↔
      lhsNext - lhsCurr = dt * ((rhsNext + rhsCurr) / 2) := by
  rw [thetaSchemeStep_iff]; constructor <;> intro h <;> linarith

/-- Backward-Euler specialization (`θ = 1`) of `thetaSchemeStep`. -/
theorem thetaSchemeStep_one_iff {dt lhsNext lhsCurr rhsNext rhsCurr : ℝ} :
    thetaSchemeStep dt 1 lhsNext lhsCurr rhsNext rhsCurr ↔ lhsNext - lhsCurr = dt * rhsNext := by
  rw [thetaSchemeStep_iff]; constructor <;> intro h <;> linarith

/-- Forward-Euler specialization (`θ = 0`) of `thetaSchemeStep`. -/
theorem thetaSchemeStep_zero_iff {dt lhsNext lhsCurr rhsNext rhsCurr : ℝ} :
    thetaSchemeStep dt 0 lhsNext lhsCurr rhsNext rhsCurr ↔ lhsNext - lhsCurr = dt * rhsCurr := by
  rw [thetaSchemeStep_iff]; constructor <;> intro h <;> linarith

/-- P1 finite-element spatial reconstruction `∑ i ∈ N, U^i φ_i(x)` (`eq:spacediscr`). -/
def p1Reconstruct {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : ι, U i * φ i x

theorem p1Reconstruct_def {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p1Reconstruct φ U x = ∑ i : ι, U i * φ i x := rfl

@[simp, grind =]
theorem p1Reconstruct_apply {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p1Reconstruct φ U x = ∑ i : ι, U i * φ i x := rfl

theorem p1Reconstruct_zero {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : p1Reconstruct φ 0 x = 0 := by simp

theorem p1Reconstruct_add {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (U V : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p1Reconstruct φ (U + V) x = p1Reconstruct φ U x + p1Reconstruct φ V x := by
  simp [add_mul, Finset.sum_add_distrib]

theorem p1Reconstruct_smul {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (U : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p1Reconstruct φ (c • U) x = c * p1Reconstruct φ U x := by
  simp [mul_assoc, Finset.mul_sum]

theorem p1Reconstruct_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (i : ι) (x : EuclideanSpace ℝ (Fin d)) :
    p1Reconstruct φ (Pi.single i 1) x = φ i x := by
  rw [p1Reconstruct_def, Finset.sum_eq_single i] <;> simp +contextual

/-- Spatial gradient of a P1 reconstruction: `∇(∑ i, U^i φ_i)(x) = ∑ i, U^i • ∇φ_i(x)`. -/
theorem gradient_p1Reconstruct {ι : Type*} [Fintype ι]
    {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (U : ι → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i : ι, DifferentiableAt ℝ (φ i) x) :
    gradient (p1Reconstruct φ U) x = ∑ i : ι, U i • gradient (φ i) x := by
  have hfun : p1Reconstruct φ U = ∑ i : ι, fun y ↦ U i * φ i y := by ext y; simp
  have hfderiv : fderiv ℝ (p1Reconstruct φ U) x = ∑ i : ι, U i • fderiv ℝ (φ i) x := by
    rw [hfun, fderiv_sum fun i _ ↦ (hφ i).const_mul (U i)]
    exact Finset.sum_congr rfl fun i _ ↦ fderiv_const_mul (hφ i) (U i)
  rw [gradient, hfderiv, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, gradient]

section Residual

variable (κ m dt θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (uNext uCurr : EuclideanSpace ℝ (Fin d) → ℝ)
  (wNext wCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Discrete ALE porous-medium residual `r(ubar, u_{n+1}, X_{n+1}, u_n, X_n)` (`eq:defr`). -/
def discretePMEResidual (ubar : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, uNext x * ubar x) - (∫ x in Ω, uCurr x * ubar x) +
    dt * θ * ((∫ x in Ω, (κ * |uNext x| ^ m) * ⟪gradient uNext x, gradient ubar x⟫_ℝ) +
      (∫ x in Ω, uNext x * ⟪wNext x, gradient ubar x⟫_ℝ)) +
    dt * (1 - θ) * ((∫ x in Ω, (κ * |uCurr x| ^ m) * ⟪gradient uCurr x, gradient ubar x⟫_ℝ) +
      (∫ x in Ω, uCurr x * ⟪wCurr x, gradient ubar x⟫_ℝ))

theorem discretePMEResidual_def (ubar : EuclideanSpace ℝ (Fin d) → ℝ) :
    discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr ubar =
      (∫ x in Ω, uNext x * ubar x) - (∫ x in Ω, uCurr x * ubar x) +
        dt * θ * ((∫ x in Ω, (κ * |uNext x| ^ m) * ⟪gradient uNext x, gradient ubar x⟫_ℝ) +
          (∫ x in Ω, uNext x * ⟪wNext x, gradient ubar x⟫_ℝ)) +
        dt * (1 - θ) * ((∫ x in Ω, (κ * |uCurr x| ^ m) * ⟪gradient uCurr x, gradient ubar x⟫_ℝ) +
          (∫ x in Ω, uCurr x * ⟪wCurr x, gradient ubar x⟫_ℝ)) := rfl

@[simp]
theorem discretePMEResidual_zero_test :
    discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr 0 = 0 := by
  simp [discretePMEResidual_def, gradient]

/-- Additivity of `discretePMEResidual` in the test function `ubar`. -/
theorem discretePMEResidual_add_test {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {ubar₁ ubar₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd₁ : ∀ x ∈ Ω, DifferentiableAt ℝ ubar₁ x) (hd₂ : ∀ x ∈ Ω, DifferentiableAt ℝ ubar₂ x)
    (h1 : IntegrableOn (fun x ↦ uNext x * ubar₁ x) Ω)
    (h2 : IntegrableOn (fun x ↦ uNext x * ubar₂ x) Ω)
    (h3 : IntegrableOn (fun x ↦ uCurr x * ubar₁ x) Ω)
    (h4 : IntegrableOn (fun x ↦ uCurr x * ubar₂ x) Ω)
    (h5 : IntegrableOn (fun x ↦ (κ * |uNext x| ^ m) * ⟪gradient uNext x, gradient ubar₁ x⟫_ℝ) Ω)
    (h6 : IntegrableOn (fun x ↦ (κ * |uNext x| ^ m) * ⟪gradient uNext x, gradient ubar₂ x⟫_ℝ) Ω)
    (h7 : IntegrableOn (fun x ↦ uNext x * ⟪wNext x, gradient ubar₁ x⟫_ℝ) Ω)
    (h8 : IntegrableOn (fun x ↦ uNext x * ⟪wNext x, gradient ubar₂ x⟫_ℝ) Ω)
    (h9 : IntegrableOn (fun x ↦ (κ * |uCurr x| ^ m) * ⟪gradient uCurr x, gradient ubar₁ x⟫_ℝ) Ω)
    (h10 : IntegrableOn (fun x ↦ (κ * |uCurr x| ^ m) * ⟪gradient uCurr x, gradient ubar₂ x⟫_ℝ) Ω)
    (h11 : IntegrableOn (fun x ↦ uCurr x * ⟪wCurr x, gradient ubar₁ x⟫_ℝ) Ω)
    (h12 : IntegrableOn (fun x ↦ uCurr x * ⟪wCurr x, gradient ubar₂ x⟫_ℝ) Ω) :
    discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (fun x ↦ ubar₁ x + ubar₂ x) =
      discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr ubar₁ +
        discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr ubar₂ := by
  have hgrad : ∀ x ∈ Ω, gradient (fun z ↦ ubar₁ z + ubar₂ z) x =
      gradient ubar₁ x + gradient ubar₂ x := fun x hx ↦ by
    have hfn : (fun z ↦ ubar₁ z + ubar₂ z) = ubar₁ + ubar₂ := rfl
    rw [gradient, hfn, fderiv_add (hd₁ x hx) (hd₂ x hx), map_add, gradient, gradient]
  have hinner : ∀ (c : EuclideanSpace ℝ (Fin d) → ℝ)
      (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ c x * ⟪V x, gradient ubar₁ x⟫_ℝ) Ω →
      IntegrableOn (fun x ↦ c x * ⟪V x, gradient ubar₂ x⟫_ℝ) Ω →
      (∫ x in Ω, c x * ⟪V x, gradient (fun z ↦ ubar₁ z + ubar₂ z) x⟫_ℝ) =
        (∫ x in Ω, c x * ⟪V x, gradient ubar₁ x⟫_ℝ) +
          ∫ x in Ω, c x * ⟪V x, gradient ubar₂ x⟫_ℝ := fun c V ha hb ↦ by
    rw [← integral_add ha hb]
    exact setIntegral_congr_fun hΩ fun x hx ↦ by rw [hgrad x hx, inner_add_right, mul_add]
  have i1 : (∫ x in Ω, uNext x * (ubar₁ x + ubar₂ x)) =
      (∫ x in Ω, uNext x * ubar₁ x) + ∫ x in Ω, uNext x * ubar₂ x := by
    simp_rw [mul_add]; exact integral_add h1 h2
  have i2 : (∫ x in Ω, uCurr x * (ubar₁ x + ubar₂ x)) =
      (∫ x in Ω, uCurr x * ubar₁ x) + ∫ x in Ω, uCurr x * ubar₂ x := by
    simp_rw [mul_add]; exact integral_add h3 h4
  simp only [discretePMEResidual_def, i1, i2, hinner _ _ h5 h6, hinner _ _ h7 h8,
    hinner _ _ h9 h10, hinner _ _ h11 h12]; ring

/-- Scalar homogeneity of `discretePMEResidual` in the test function `ubar`. -/
theorem discretePMEResidual_smul_test {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (c : ℝ) {ubar : EuclideanSpace ℝ (Fin d) → ℝ} (hd : ∀ x ∈ Ω, DifferentiableAt ℝ ubar x) :
    discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (fun x ↦ c * ubar x) =
      c * discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr ubar := by
  have hmul : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      (∫ x in Ω, u x * (c * ubar x)) = c * ∫ x in Ω, u x * ubar x := fun u ↦ by
    rw [show (fun x ↦ u x * (c * ubar x)) = fun x ↦ c * (u x * ubar x) from
      funext fun _ ↦ by ring, integral_const_mul]
  have hinner : ∀ (a : EuclideanSpace ℝ (Fin d) → ℝ)
      (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∫ x in Ω, a x * ⟪V x, gradient (fun z ↦ c * ubar z) x⟫_ℝ) =
        c * ∫ x in Ω, a x * ⟪V x, gradient ubar x⟫_ℝ := fun a V ↦ by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hΩ fun x hx ↦ by
      rw [gradient_const_mul (hd x hx) c, real_inner_smul_right]; ring
  simp only [discretePMEResidual_def, hmul, hinner]; ring

private lemma discretePMEResidual_finset_sum_test {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (Ubar : ι → ℝ)
    (hd : ∀ i : ι, ∀ x ∈ Ω, DifferentiableAt ℝ (φ i) x)
    (h1 : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * φ i x) Ω)
    (h2 : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * φ i x) Ω)
    (h3 : ∀ i : ι, IntegrableOn (fun x ↦ (κ * |uNext x| ^ m) *
      ⟪gradient uNext x, gradient (φ i) x⟫_ℝ) Ω)
    (h4 : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * ⟪wNext x, gradient (φ i) x⟫_ℝ) Ω)
    (h5 : ∀ i : ι, IntegrableOn (fun x ↦ (κ * |uCurr x| ^ m) *
      ⟪gradient uCurr x, gradient (φ i) x⟫_ℝ) Ω)
    (h6 : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * ⟪wCurr x, gradient (φ i) x⟫_ℝ) Ω)
    (s : Finset ι) :
    discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (fun x ↦ ∑ i ∈ s, Ubar i * φ i x) =
      ∑ i ∈ s, Ubar i * discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 := rfl
    simp [hzero]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, Ubar i * φ i x) =
        fun x ↦ Ubar a * φ a x + ∑ i ∈ s, Ubar i * φ i x := by ext x; exact Finset.sum_insert ha
    have hi1 : IntegrableOn (fun x ↦ uNext x * (Ubar a * φ a x)) Ω :=
      IntegrableOn.congr_fun ((h1 a).const_mul (Ubar a)) (fun x _ ↦ by ring) hΩ
    have hi2 : IntegrableOn (fun x ↦ uNext x * ∑ i ∈ s, Ubar i * φ i x) Ω :=
      IntegrableOn.congr_fun (integrableOn_finset_sum s fun i _ ↦ (h1 i).const_mul (Ubar i))
        (fun x _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring) hΩ
    have hi3 : IntegrableOn (fun x ↦ uCurr x * (Ubar a * φ a x)) Ω :=
      IntegrableOn.congr_fun ((h2 a).const_mul (Ubar a)) (fun x _ ↦ by ring) hΩ
    have hi4 : IntegrableOn (fun x ↦ uCurr x * ∑ i ∈ s, Ubar i * φ i x) Ω :=
      IntegrableOn.congr_fun (integrableOn_finset_sum s fun i _ ↦ (h2 i).const_mul (Ubar i))
        (fun x _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring) hΩ
    rw [hfun, discretePMEResidual_add_test κ m dt θ uNext uCurr wNext wCurr hΩ
        (fun x hx ↦ (hd a x hx).const_mul (Ubar a))
        (fun x hx ↦ DifferentiableAt.fun_sum fun i _ ↦ (hd i x hx).const_mul (Ubar i))
        hi1 hi2 hi3 hi4
        (integrableOn_mul_inner_smul hΩ (Ubar a) (hd a) (h3 a))
        (integrableOn_mul_inner_sum s hΩ Ubar hd h3)
        (integrableOn_mul_inner_smul hΩ (Ubar a) (hd a) (h4 a))
        (integrableOn_mul_inner_sum s hΩ Ubar hd h4)
        (integrableOn_mul_inner_smul hΩ (Ubar a) (hd a) (h5 a))
        (integrableOn_mul_inner_sum s hΩ Ubar hd h5)
        (integrableOn_mul_inner_smul hΩ (Ubar a) (hd a) (h6 a))
        (integrableOn_mul_inner_sum s hΩ Ubar hd h6),
      discretePMEResidual_smul_test κ m dt θ uNext uCurr wNext wCurr hΩ (Ubar a) (hd a),
      ih, Finset.sum_insert ha]

/-- Expansion of `discretePMEResidual` on a P1 test function `p1Reconstruct φ Ubar` as
`∑ i, Ubar i * discretePMEResidual ... (φ i)`. -/
theorem discretePMEResidual_p1Reconstruct_test {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (Ubar : ι → ℝ)
    (hd : ∀ i : ι, ∀ x ∈ Ω, DifferentiableAt ℝ (φ i) x)
    (h1 : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * φ i x) Ω)
    (h2 : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * φ i x) Ω)
    (h3 : ∀ i : ι, IntegrableOn (fun x ↦ (κ * |uNext x| ^ m) *
      ⟪gradient uNext x, gradient (φ i) x⟫_ℝ) Ω)
    (h4 : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * ⟪wNext x, gradient (φ i) x⟫_ℝ) Ω)
    (h5 : ∀ i : ι, IntegrableOn (fun x ↦ (κ * |uCurr x| ^ m) *
      ⟪gradient uCurr x, gradient (φ i) x⟫_ℝ) Ω)
    (h6 : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * ⟪wCurr x, gradient (φ i) x⟫_ℝ) Ω) :
    discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (p1Reconstruct φ Ubar) =
      ∑ i : ι, Ubar i * discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (φ i) :=
  discretePMEResidual_finset_sum_test κ m dt θ uNext uCurr wNext wCurr hΩ φ Ubar
    hd h1 h2 h3 h4 h5 h6 Finset.univ

/-- Euclidean residual norm `R((U_n, X_n), (U_{n+1}, X_{n+1})) = (∑_{i ∈ N} r(φ_i, ...)^2)^{1/2}`
(`eq:pbXM`). -/
def xmeshResidualNorm {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (φ i)) ^ 2)

theorem xmeshResidualNorm_def {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    xmeshResidualNorm κ m dt θ Ω uNext uCurr wNext wCurr φ =
      Real.sqrt (∑ i : ι, (discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (φ i)) ^ 2) :=
  rfl

theorem xmeshResidualNorm_nonneg {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ xmeshResidualNorm κ m dt θ Ω uNext uCurr wNext wCurr φ := Real.sqrt_nonneg _

/-- Power `1 / 2` representation of `xmeshResidualNorm` matching `eq:pbXM`. -/
theorem xmeshResidualNorm_eq_rpow {ι : Type*} [Fintype ι] (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    xmeshResidualNorm κ m dt θ Ω uNext uCurr wNext wCurr φ =
      (∑ i : ι, (discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (φ i)) ^ 2) ^
        ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _

/-- Vanishing of `xmeshResidualNorm` is equivalent to vanishing of all nodal residuals `r(φ_i)`. -/
theorem xmeshResidualNorm_eq_zero_iff {ι : Type*} [Fintype ι]
    (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    xmeshResidualNorm κ m dt θ Ω uNext uCurr wNext wCurr φ = 0 ↔
      ∀ i : ι, discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (φ i) = 0 := by
  have hnonneg : 0 ≤ ∑ i : ι, (discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (φ i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [xmeshResidualNorm_def, Real.sqrt_eq_zero hnonneg,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp

/-- Equivalence between `eq:pbXM0` (`∀ ubar^h ∈ Ū^h, r(ubar^h, ...) = 0`) and `eq:pbXM`
(`R((U_n, X_n), (U_{n+1}, X_{n+1})) = 0`). -/
theorem xmeshResidualNorm_eq_zero_iff_forall_p1Reconstruct {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hd : ∀ i : ι, ∀ x ∈ Ω, DifferentiableAt ℝ (φ i) x)
    (h1 : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * φ i x) Ω)
    (h2 : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * φ i x) Ω)
    (h3 : ∀ i : ι, IntegrableOn (fun x ↦ (κ * |uNext x| ^ m) *
      ⟪gradient uNext x, gradient (φ i) x⟫_ℝ) Ω)
    (h4 : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * ⟪wNext x, gradient (φ i) x⟫_ℝ) Ω)
    (h5 : ∀ i : ι, IntegrableOn (fun x ↦ (κ * |uCurr x| ^ m) *
      ⟪gradient uCurr x, gradient (φ i) x⟫_ℝ) Ω)
    (h6 : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * ⟪wCurr x, gradient (φ i) x⟫_ℝ) Ω) :
    xmeshResidualNorm κ m dt θ Ω uNext uCurr wNext wCurr φ = 0 ↔
      ∀ Ubar : ι → ℝ,
        discretePMEResidual κ m dt θ Ω uNext uCurr wNext wCurr (p1Reconstruct φ Ubar) = 0 := by
  classical
  rw [xmeshResidualNorm_eq_zero_iff]
  constructor
  · intro hbasis Ubar
    rw [discretePMEResidual_p1Reconstruct_test κ m dt θ uNext uCurr wNext wCurr hΩ φ Ubar
      hd h1 h2 h3 h4 h5 h6]; simp [hbasis]
  · intro hall i
    have hfun : p1Reconstruct φ (Pi.single i 1) = φ i := funext (p1Reconstruct_single φ i)
    simpa [hfun] using hall (Pi.single i 1)

end Residual

section Algorithm1

variable {ι α : Type*}
  (updateInterface : α → (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
    (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
    (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
  (solve : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
    (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → (ι → ℝ))
  (localizeInterface : (ι → ℝ) → (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → α)
  (interfaceNodes : α)
  (stateCurr stateK : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
  (X₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Initialization stage (`k = 0`) of Algorithm 1 (`alg:xm`). -/
def xmeshInitIterate : ((ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) × α :=
  let U₀ := solve stateCurr X₀; ((U₀, X₀), localizeInterface U₀ X₀)

theorem xmeshInitIterate_def :
    xmeshInitIterate solve localizeInterface stateCurr X₀ =
      ((solve stateCurr X₀, X₀), localizeInterface (solve stateCurr X₀) X₀) := rfl

@[simp, grind =]
theorem xmeshInitIterate_fst :
    (xmeshInitIterate solve localizeInterface stateCurr X₀).1 = (solve stateCurr X₀, X₀) := rfl

@[simp, grind =]
theorem xmeshInitIterate_snd :
    (xmeshInitIterate solve localizeInterface stateCurr X₀).2 =
      localizeInterface (solve stateCurr X₀) X₀ := rfl

/-- Single outer step `(U_{n+1}^k, X_{n+1}^k) ↦ (U_{n+1}^{k+1}, X_{n+1}^{k+1})` of Algorithm 1. -/
def xmeshOuterStep : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  let XNext := updateInterface interfaceNodes stateCurr stateK; (solve stateCurr XNext, XNext)

theorem xmeshOuterStep_def :
    xmeshOuterStep updateInterface solve interfaceNodes stateCurr stateK =
      (solve stateCurr (updateInterface interfaceNodes stateCurr stateK),
        updateInterface interfaceNodes stateCurr stateK) := rfl

@[simp, grind =]
theorem xmeshOuterStep_fst :
    (xmeshOuterStep updateInterface solve interfaceNodes stateCurr stateK).1 =
      solve stateCurr (updateInterface interfaceNodes stateCurr stateK) := rfl

@[simp, grind =]
theorem xmeshOuterStep_snd :
    (xmeshOuterStep updateInterface solve interfaceNodes stateCurr stateK).2 =
      updateInterface interfaceNodes stateCurr stateK := rfl

/-- `k`-th outer iterate `(U_{n+1}^k, X_{n+1}^k)` produced by Algorithm 1 (`alg:xm`). -/
def xmeshIterate (k : ℕ) : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  let init := xmeshInitIterate solve localizeInterface stateCurr X₀
  (xmeshOuterStep updateInterface solve init.2 stateCurr)^[k] init.1

theorem xmeshIterate_def (k : ℕ) :
    xmeshIterate updateInterface solve localizeInterface stateCurr X₀ k =
      let init := xmeshInitIterate solve localizeInterface stateCurr X₀
      (xmeshOuterStep updateInterface solve init.2 stateCurr)^[k] init.1 := rfl

@[simp, grind =]
theorem xmeshIterate_zero :
    xmeshIterate updateInterface solve localizeInterface stateCurr X₀ 0 =
      (solve stateCurr X₀, X₀) := rfl

@[simp, grind =]
theorem xmeshIterate_succ (k : ℕ) :
    xmeshIterate updateInterface solve localizeInterface stateCurr X₀ (k + 1) =
      xmeshOuterStep updateInterface solve (localizeInterface (solve stateCurr X₀) X₀)
        stateCurr (xmeshIterate updateInterface solve localizeInterface stateCurr X₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Convergence stopping criterion `ε ≤ tol` for Algorithm 1 (`alg:xm`). -/
def xmeshConverged
    (residual : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → ℝ)
    (tol : ℝ) (state : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) : Prop :=
  residual state ≤ tol

theorem xmeshConverged_def
    (residual : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → ℝ)
    (tol : ℝ) (state : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    xmeshConverged residual tol state = (residual state ≤ tol) := rfl

@[simp, grind =]
theorem xmeshConverged_iff
    {residual : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → ℝ}
    {tol : ℝ} {state : (ι → ℝ) × (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} :
    xmeshConverged residual tol state ↔ residual state ≤ tol := Iff.rfl

/-- Fixed-point invariance of Algorithm 1 (`alg:xm`). -/
theorem xmeshIterate_fixedPoint
    (hfix : xmeshOuterStep updateInterface solve (localizeInterface (solve stateCurr X₀) X₀)
      stateCurr (solve stateCurr X₀, X₀) = (solve stateCurr X₀, X₀)) (k : ℕ) :
    xmeshIterate updateInterface solve localizeInterface stateCurr X₀ k =
      (solve stateCurr X₀, X₀) := Function.iterate_fixed hfix k

end Algorithm1

/-- One-dimensional discrete ALE porous-medium residual on `[a, b]`. -/
def discretePMEResidual1D (κ m dt θ a b : ℝ) (uNext uCurr wNext wCurr ubar : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, uNext x * ubar x) - (∫ x in a..b, uCurr x * ubar x) +
    dt * θ * ((∫ x in a..b, (κ * |uNext x| ^ m) * (deriv uNext x * deriv ubar x)) +
      (∫ x in a..b, uNext x * (wNext x * deriv ubar x))) +
    dt * (1 - θ) * ((∫ x in a..b, (κ * |uCurr x| ^ m) * (deriv uCurr x * deriv ubar x)) +
      (∫ x in a..b, uCurr x * (wCurr x * deriv ubar x)))

theorem discretePMEResidual1D_def (κ m dt θ a b : ℝ) (uNext uCurr wNext wCurr ubar : ℝ → ℝ) :
    discretePMEResidual1D κ m dt θ a b uNext uCurr wNext wCurr ubar =
      (∫ x in a..b, uNext x * ubar x) - (∫ x in a..b, uCurr x * ubar x) +
        dt * θ * ((∫ x in a..b, (κ * |uNext x| ^ m) * (deriv uNext x * deriv ubar x)) +
          (∫ x in a..b, uNext x * (wNext x * deriv ubar x))) +
        dt * (1 - θ) * ((∫ x in a..b, (κ * |uCurr x| ^ m) * (deriv uCurr x * deriv ubar x)) +
          (∫ x in a..b, uCurr x * (wCurr x * deriv ubar x))) := rfl

/-- One-dimensional X-Mesh residual norm `R = (∑_i r(φ_i, ...)^2)^{1/2}` on `[a, b]`. -/
def xmeshResidualNorm1D {ι : Type*} [Fintype ι] (κ m dt θ a b : ℝ)
    (φ : ι → ℝ → ℝ) (uNext uCurr wNext wCurr : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (discretePMEResidual1D κ m dt θ a b uNext uCurr wNext wCurr (φ i)) ^ 2)

theorem xmeshResidualNorm1D_def {ι : Type*} [Fintype ι] (κ m dt θ a b : ℝ)
    (φ : ι → ℝ → ℝ) (uNext uCurr wNext wCurr : ℝ → ℝ) :
    xmeshResidualNorm1D κ m dt θ a b φ uNext uCurr wNext wCurr =
      Real.sqrt (∑ i : ι, (discretePMEResidual1D κ m dt θ a b uNext uCurr wNext wCurr (φ i)) ^ 2) :=
  rfl

/-- Vanishing of `xmeshResidualNorm1D` is equivalent to vanishing of each nodal residual. -/
theorem xmeshResidualNorm1D_eq_zero_iff {ι : Type*} [Fintype ι] (κ m dt θ a b : ℝ)
    (φ : ι → ℝ → ℝ) (uNext uCurr wNext wCurr : ℝ → ℝ) :
    xmeshResidualNorm1D κ m dt θ a b φ uNext uCurr wNext wCurr = 0 ↔
      ∀ i : ι, discretePMEResidual1D κ m dt θ a b uNext uCurr wNext wCurr (φ i) = 0 := by
  have hnonneg : 0 ≤ ∑ i : ι,
      (discretePMEResidual1D κ m dt θ a b uNext uCurr wNext wCurr (φ i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [xmeshResidualNorm1D_def, Real.sqrt_eq_zero hnonneg,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp

/-! ### Concrete One-Dimensional Witness -/

/-- Concrete 1D witness: the stationary identity mapping on `[0, 1] × [0, 1]` is admissible. -/
theorem witness1D_isAdmissibleALEMap : IsAdmissibleALEMap1D 0 1 0 1 (fun X₀ _ ↦ X₀) :=
  isAdmissibleALEMap1D_id 0 1 0 1

/-- Concrete 1D witness: the constant test function `(x, t) ↦ 1` satisfies `IsALETestFunction1D`
on `[0, 1] × [0, 1]` with zero mesh velocity. -/
theorem witness1D_isALETestFunction :
    IsALETestFunction1D 0 1 0 1 (fun _ _ ↦ 0) (fun _ _ ↦ 1) :=
  isALETestFunction1D_const 0 1 0 1 (fun _ _ ↦ 0) 1

/-- Concrete 1D witness: the steady state `u(x, t) = 1` with `ubar(x, t) = 1` and `w(x, t) = 0`
satisfies the 1D Reynolds transport / ALE weak form identity with zero time derivative. -/
theorem witness1D_aleWeakForm :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun _ ↦ ∫ _ in (0 : ℝ)..1, (1 : ℝ) * 1)
        (-(∫ _ in (0 : ℝ)..1, ((1 : ℝ) * |(1 : ℝ)| ^ (1 : ℝ)) *
            (deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 * deriv (fun _ : ℝ ↦ (1 : ℝ)) 0)) -
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) * ((0 : ℝ) * deriv (fun _ : ℝ ↦ (1 : ℝ)) 0))
        (Icc (0 : ℝ) 1) t := by
  intro t _
  have hzero : (-(∫ _ in (0 : ℝ)..1, ((1 : ℝ) * |(1 : ℝ)| ^ (1 : ℝ)) *
      (deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 * deriv (fun _ : ℝ ↦ (1 : ℝ)) 0)) -
    ∫ _ in (0 : ℝ)..1, (1 : ℝ) * ((0 : ℝ) * deriv (fun _ : ℝ ↦ (1 : ℝ)) 0)) = 0 := by simp
  rw [hzero]; exact hasDerivWithinAt_const t (Icc (0 : ℝ) 1) _

/-- Concrete 1D witness: on the two-node P1 mesh `φ 0 x = 1 - x`, `φ 1 x = x` on `[0, 1]`, the
steady state `uNext = uCurr = 1` with zero velocity has zero X-Mesh residual norm `R = 0`. -/
theorem witness1D_xmeshResidualNorm :
    let φ : Fin 2 → ℝ → ℝ := ![fun x ↦ 1 - x, fun x ↦ x]
    xmeshResidualNorm1D 1 1 1 (1 / 2) 0 1 φ (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  intro φ; rw [xmeshResidualNorm1D_eq_zero_iff]; intro i; simp [discretePMEResidual1D_def]

/-- Concrete 1D witness: Algorithm 1 (`xmeshIterate`) initialized at a stationary fixed point
converges at step `k = 0` for every tolerance `0 ≤ tol`. -/
theorem witness1D_xmeshIterate (tol : ℝ) (htol : 0 ≤ tol) :
    let X₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun Z ↦ Z
    let U₀ : Fin 2 → ℝ := fun _ ↦ 1
    let solve : (Fin 2 → ℝ) × (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) → (Fin 2 → ℝ) := fun _ _ ↦ U₀
    let localize : (Fin 2 → ℝ) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) → Finset (Fin 2) := fun _ _ ↦ ∅
    let update : Finset (Fin 2) →
        (Fin 2 → ℝ) × (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) →
        (Fin 2 → ℝ) × (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) := fun _ _ _ ↦ X₀
    let residual : (Fin 2 → ℝ) × (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun _ ↦ 0
    ∀ k : ℕ,
      xmeshIterate update solve localize (U₀, X₀) X₀ k = (U₀, X₀) ∧
        xmeshConverged residual tol (xmeshIterate update solve localize (U₀, X₀) X₀ k) := by
  intro X₀ U₀ solve localize update residual k
  have hfix : xmeshOuterStep update solve (localize (solve (U₀, X₀) X₀) X₀) (U₀, X₀)
      (solve (U₀, X₀) X₀, X₀) = (solve (U₀, X₀) X₀, X₀) := rfl
  exact ⟨xmeshIterate_fixedPoint update solve localize (U₀, X₀) X₀ hfix k, htol⟩

end DiscreteXMesh

end Papers.arxiv_2501_03083
