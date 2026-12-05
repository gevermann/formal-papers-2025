module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.InverseScattering.GreenReciprocity
public import Papers.arxiv_2503_17535.InverseScattering.SineBasisAndSensors
public import Papers.arxiv_2503_17535.InverseScattering.SensorAdjointReciprocity
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Two-Dimensional Helmholtz Inverse Scattering, Adjoint PDEs, and Gauss–Newton Descent

Formalization under standard Lean axioms of the two-dimensional Helmholtz inverse scattering
model, Fréchet derivative, adjoint state equation, and Gauss–Newton optimization framework
from Section 5.3 (inverse scattering subsection) and Appendix D of Melia, Fortunato, Hoskins,
and Willett (arXiv:2503.17535v2).

## Main declarations

- `Papers.arxiv_2503_17535.sineModeSet`, `Papers.arxiv_2503_17535.sineBasisFn`,
  `Papers.arxiv_2503_17535.discreteSineTransform`,
  `Papers.arxiv_2503_17535.sineBasisFn_eq_zero_on_boundary`,
  `Papers.arxiv_2503_17535.card_sineModeSet_five`,
  `Papers.arxiv_2503_17535.card_sineModeSet_twentyFive`: bandlimited 2D sine basis on
  `[-1, 1]^2`, homogeneous Dirichlet boundary vanishing, and exact basis cardinalities (`15` for
  `γ = 5` and `465` for `γ = 25`).
- `Papers.arxiv_2503_17535.sensorRingPt`, `Papers.arxiv_2503_17535.norm_sensorRingPt`,
  `Papers.arxiv_2503_17535.injective_sensorRingPt`,
  `Papers.arxiv_2503_17535.singleGaussianPotential`,
  `Papers.arxiv_2503_17535.multiGaussianPotential`: 100-point sensor ring of radius `5` and
  single- and multi-Gaussian bump scattering potentials.
- `Papers.arxiv_2503_17535.IsOutgoingSommerfeld`,
  `Papers.arxiv_2503_17535.IsIncomingSommerfeld`,
  `Papers.arxiv_2503_17535.conj_isIncomingSommerfeld_iff`,
  `Papers.arxiv_2503_17535.helmholtzExteriorUnique`: outgoing and incoming 2D Sommerfeld
  radiation conditions, complex conjugation equivalence, and exterior Helmholtz uniqueness via
  Green's identity and the scalar Rellich lemma.
- `Papers.arxiv_2503_17535.lippmannSchwingerField`,
  `Papers.arxiv_2503_17535.lippmannSchwingerDerivCLM`,
  `Papers.arxiv_2503_17535.hasFDerivAt_lippmannSchwingerResolvent`,
  `Papers.arxiv_2503_17535.hasFDerivAt_forwardComposeSineTransform`: Banach-space
  Lippmann–Schwinger resolvent Fréchet differentiability and chain rule with the discrete sine
  transform.
- `Papers.arxiv_2503_17535.HasRepairedDerivPDE`, `Papers.arxiv_2503_17535.HasLiteralDerivPDE`,
  `Papers.arxiv_2503_17535.HasRepairedAdjointPDE`,
  `Papers.arxiv_2503_17535.HasLiteralAdjointPDE`,
  `Papers.arxiv_2503_17535.HasRepairedSensorAdjointPDE`,
  `Papers.arxiv_2503_17535.HasLiteralSensorAdjointPDE`,
  `Papers.arxiv_2503_17535.hasRepairedForwardDerivPDE`,
  `Papers.arxiv_2503_17535.hasRepairedDerivPDE_of_differentiable_family`,
  `Papers.arxiv_2503_17535.frechet_sensor_eval_eq_repairedDeriv`,
  `Papers.arxiv_2503_17535.repairedForwardDerivPDE_unique_at_sensors`,
  `Papers.arxiv_2503_17535.repairedAdjoint_reciprocity_pairing`,
  `Papers.arxiv_2503_17535.repairedSensorAdjoint_reciprocity_pairing_of_hasRepairedDerivPDE`,
  `Papers.arxiv_2503_17535.repairedSensorAdjoint_discreteSine_unitSquare_pairing`: repaired
  `-k^2`-sourced forward derivative PDE (via compactly supported resolvent submodule and direct
  differentiable forward-scattering families), sensor uniqueness, smooth and point-source sensor
  adjoint Green reciprocity pairings, and refutations of the literal `+k^2` source signs.
- `Papers.arxiv_2503_17535.inverseScatteringObjective`,
  `Papers.arxiv_2503_17535.IsGaussNewtonStep`,
  `Papers.arxiv_2503_17535.strict_descent_of_isGaussNewtonStep`: nonlinear least-squares
  objective, normal-equation characterization, and strict descent of nonzero Gauss–Newton steps.

## Source correspondence

- Section 5.3 (inverse scattering subsection): `sineModeSet`, `sineBasisFn`,
  `discreteSineTransform`, `singleGaussianPotential`, `multiGaussianPotential`,
  `inverseScatteringObjective`, `IsGaussNewtonStep`, `strict_descent_of_isGaussNewtonStep`.
- Appendix D (inverse scattering details): `sensorRingPt`, `IsOutgoingSommerfeld`,
  `IsIncomingSommerfeld`, `conj_isIncomingSommerfeld_iff`, `helmholtzExteriorUnique`,
  `hasFDerivAt_lippmannSchwingerResolvent`, `hasFDerivAt_forwardComposeSineTransform`,
  `HasRepairedDerivPDE`, `HasRepairedAdjointPDE`, `HasRepairedSensorAdjointPDE`,
  `hasRepairedForwardDerivPDE`, `hasRepairedDerivPDE_of_differentiable_family`,
  `frechet_sensor_eval_eq_repairedDeriv`, `repairedForwardDerivPDE_unique_at_sensors`,
  `repairedAdjoint_reciprocity_pairing`,
  `repairedSensorAdjoint_reciprocity_pairing_of_hasRepairedDerivPDE`,
  `repairedSensorAdjoint_discreteSine_unitSquare_pairing`.

## Formalization notes

In Appendix D, relative to the forward scattering equation
`Δu + k^2(1 + q)u = -k^2 q e^{ik⟨ŝ, x⟩}`, differentiating with respect to `q` in direction `v`
yields `-k^2 v(u_θ + e^{ik⟨ŝ, x⟩})` on the right-hand side of the linearized forward PDE (not
`+k^2`), and `-k^2 f` on the right-hand side of the adjoint PDE (not `+k^2 f`). This module
proves the repaired `-k^2` equations (`HasRepairedDerivPDE`, `HasRepairedAdjointPDE`,
`HasRepairedSensorAdjointPDE`) and provides `HasLiteralDerivPDE`, `HasLiteralAdjointPDE`, and
`HasLiteralSensorAdjointPDE` for explicit refutation.
-/

public section

namespace Papers.arxiv_2503_17535

open Filter InnerProductSpace MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Real RealInnerProductSpace Topology

/-! ### Forward/Adjoint PDE Predicates, Fundamental Solution, and Exterior Uniqueness -/

section ForwardAndAdjointPDE

/-- Incident plane wave `u_{inc}(x) = exp(i k ⟨ŝ, x⟩)` with wavenumber `k` and direction `ŝ`. -/
@[expose] noncomputable def planeWave (k : ℝ) (sHat x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪sHat, x⟫_ℝ : ℂ))

/-- Evaluation lemma for `planeWave`. -/
lemma planeWave_apply (k : ℝ) (sHat x : EuclideanSpace ℝ (Fin 2)) :
    planeWave k sHat x = Complex.exp (Complex.I * (k : ℂ) * (⟪sHat, x⟫_ℝ : ℂ)) := rfl

/-- Forward Helmholtz scattering PDE predicate: `u` is `C^2`, solves
`Δu + k^2(1 + q)u = -k^2 q e^{ik⟨ŝ, ·⟩}`, and satisfies the outgoing Sommerfeld condition. -/
@[expose] def IsForwardScatteredField (k : ℝ) (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (sHat : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧
  (∀ x, Elasticity.planarScalarLaplacian u x + (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * u x =
    -(k ^ 2 : ℂ) * (q x : ℂ) * planeWave k sHat x) ∧
  IsOutgoingSommerfeld k u

/-- Characterization of `IsForwardScatteredField`. -/
lemma isForwardScatteredField_iff (k : ℝ) (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (sHat : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsForwardScatteredField k q sHat u ↔
      ContDiff ℝ 2 u ∧
      (∀ x, Elasticity.planarScalarLaplacian u x + (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * u x =
        -(k ^ 2 : ℂ) * (q x : ℂ) * planeWave k sHat x) ∧
      IsOutgoingSommerfeld k u :=
  Iff.rfl

/-- Repaired linearized forward derivative PDE predicate: `w` is `C^2`, solves
`Δw + k^2(1 + q₀)w = -k^2 v (u₀ + u_{inc})`, and satisfies the outgoing Sommerfeld condition. -/
@[expose] def HasRepairedDerivPDE (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v u₀ uInc w : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 w ∧
  (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
    -(k ^ 2 : ℂ) * v x * (u₀ x + uInc x)) ∧
  IsOutgoingSommerfeld k w

/-- Characterization of `HasRepairedDerivPDE`. -/
lemma hasRepairedDerivPDE_iff (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v u₀ uInc w : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasRepairedDerivPDE k q₀ v u₀ uInc w ↔
      ContDiff ℝ 2 w ∧
      (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
        -(k ^ 2 : ℂ) * v x * (u₀ x + uInc x)) ∧
      IsOutgoingSommerfeld k w :=
  Iff.rfl

/-- Literal (sign-erroneous) forward derivative PDE predicate with `+k^2` on the right-hand side:
`Δw + k^2(1 + q₀)w = +k^2 v (u₀ + u_{inc})` with outgoing Sommerfeld radiation. -/
@[expose] def HasLiteralDerivPDE (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v u₀ uInc w : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 w ∧
  (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
    (k ^ 2 : ℂ) * v x * (u₀ x + uInc x)) ∧
  IsOutgoingSommerfeld k w

/-- Characterization of `HasLiteralDerivPDE`. -/
lemma hasLiteralDerivPDE_iff (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v u₀ uInc w : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasLiteralDerivPDE k q₀ v u₀ uInc w ↔
      ContDiff ℝ 2 w ∧
      (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
        (k ^ 2 : ℂ) * v x * (u₀ x + uInc x)) ∧
      IsOutgoingSommerfeld k w :=
  Iff.rfl

/-- Repaired adjoint Helmholtz PDE predicate: `w` is `C^2`, solves
`Δw + k^2(1 + q₀)w = -k^2 f`, and satisfies the incoming Sommerfeld radiation condition. -/
@[expose] def HasRepairedAdjointPDE (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f w : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 w ∧
  (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
    -(k ^ 2 : ℂ) * f x) ∧
  IsIncomingSommerfeld k w

/-- Characterization of `HasRepairedAdjointPDE`. -/
lemma hasRepairedAdjointPDE_iff (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f w : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasRepairedAdjointPDE k q₀ f w ↔
      ContDiff ℝ 2 w ∧
      (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
        -(k ^ 2 : ℂ) * f x) ∧
      IsIncomingSommerfeld k w :=
  Iff.rfl

/-- Literal (sign-erroneous) adjoint Helmholtz PDE predicate with `+k^2 f` on the right-hand side:
`Δw + k^2(1 + q₀)w = +k^2 f` with incoming Sommerfeld radiation. -/
@[expose] def HasLiteralAdjointPDE (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f w : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 w ∧
  (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
    (k ^ 2 : ℂ) * f x) ∧
  IsIncomingSommerfeld k w

/-- Characterization of `HasLiteralAdjointPDE`. -/
lemma hasLiteralAdjointPDE_iff (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f w : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasLiteralAdjointPDE k q₀ f w ↔
      ContDiff ℝ 2 w ∧
      (∀ x, Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w x =
        (k ^ 2 : ℂ) * f x) ∧
      IsIncomingSommerfeld k w :=
  Iff.rfl

/-- **2D Exterior Forward Scattering Uniqueness**: for `0 < k` and `supp q ⊆ {x | ‖x‖ ≤ √2}`,
any two `C^2` outgoing Sommerfeld solutions `u₁, u₂` of `Δu + k^2(1 + q)u = -k^2 q e^{ik⟨ŝ, ·⟩}`
agree identically on `{x | √2 < ‖x‖}`, and hence at all 100 sensor points `sensorRingPt j`. -/
theorem helmholtzExteriorUnique {k : ℝ} {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {sHat : EuclideanSpace ℝ (Fin 2)} {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hsupp : Function.support q ⊆ {x | ‖x‖ ≤ Real.sqrt 2})
    (hu₁ : IsForwardScatteredField k q sHat u₁) (hu₂ : IsForwardScatteredField k q sHat u₂) :
    (∀ x : EuclideanSpace ℝ (Fin 2), Real.sqrt 2 < ‖x‖ → u₁ x = u₂ x) ∧
      (∀ j : Fin 100, u₁ (sensorRingPt j) = u₂ (sensorRingPt j)) := by
  let v : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ u₁ x - u₂ x
  have hv_cd : ContDiff ℝ 2 v := hu₁.1.sub hu₂.1
  have hv_pde : ∀ x, Elasticity.planarScalarLaplacian v x +
      (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * v x = 0 := by
    intro x
    rw [planarScalarLaplacian_sub hu₁.1 hu₂.1]
    linear_combination hu₁.2.1 x - hu₂.2.1 x
  have hv_rad : IsOutgoingSommerfeld k v := isOutgoingSommerfeld_sub hu₁.1 hu₂.1 hu₁.2.2 hu₂.2.2
  have hv_zero := (exterior_homogeneous_helmholtz_eq_zero hk (Real.sqrt_nonneg 2)
    hsupp hv_cd hv_pde hv_rad).2
  have hext : ∀ x : EuclideanSpace ℝ (Fin 2), Real.sqrt 2 < ‖x‖ → u₁ x = u₂ x :=
    fun x hx ↦ sub_eq_zero.mp (hv_zero x hx)
  exact ⟨hext, fun j ↦ hext (sensorRingPt j) (sqrt_two_lt_norm_sensorRingPt j)⟩

end ForwardAndAdjointPDE

/-! ### Banach-Space Lippmann–Schwinger Fréchet Derivative and Chain Rule -/

section LippmannSchwinger

/-- Lippmann–Schwinger scattered field map
`U(q) = (I - 𝒢 M(q))⁻¹ (𝒢 (M(q) u_{inc}))` on a complex Banach space `E`. -/
noncomputable def lippmannSchwingerField {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) (q : Q) : E :=
  Ring.inverse (1 - 𝒢.comp (M q)) (𝒢 (M q uInc))

/-- Evaluation lemma for `lippmannSchwingerField`. -/
lemma lippmannSchwingerField_apply {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) (q : Q) :
    lippmannSchwingerField 𝒢 M uInc q = Ring.inverse (1 - 𝒢.comp (M q)) (𝒢 (M q uInc)) := by
  rfl

/-- Continuous `ℂ`-linear Fréchet derivative operator
`DU(q₀)(v) = (I - 𝒢 M(q₀))⁻¹ (𝒢 (M(v) (U(q₀) + u_{inc})))` of `lippmannSchwingerField`. -/
noncomputable def lippmannSchwingerDerivCLM {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) (q₀ : Q) : Q →L[ℂ] E :=
  (Ring.inverse (1 - 𝒢.comp (M q₀))).comp
    (𝒢.comp ((ContinuousLinearMap.apply ℂ E (lippmannSchwingerField 𝒢 M uInc q₀ + uInc)).comp M))

/-- Evaluation lemma for `lippmannSchwingerDerivCLM`. -/
lemma lippmannSchwingerDerivCLM_apply {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) (q₀ v : Q) :
    lippmannSchwingerDerivCLM 𝒢 M uInc q₀ v =
      Ring.inverse (1 - 𝒢.comp (M q₀)) (𝒢 (M v (lippmannSchwingerField 𝒢 M uInc q₀ + uInc))) := by
  rfl

/-- Resolvent equation satisfied by `u₀ = lippmannSchwingerField 𝒢 M uInc q₀` when
`1 - 𝒢.comp (M q₀)` is a unit: `u₀ - 𝒢 (M q₀ u₀) = 𝒢 (M q₀ uInc)`. -/
lemma lippmannSchwingerField_resolvent_eq {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) {q₀ : Q}
    (hunit : IsUnit (1 - 𝒢.comp (M q₀))) :
    lippmannSchwingerField 𝒢 M uInc q₀ - 𝒢 (M q₀ (lippmannSchwingerField 𝒢 M uInc q₀)) =
      𝒢 (M q₀ uInc) := by
  obtain ⟨u, hu⟩ := hunit
  have hinv : Ring.inverse (1 - 𝒢.comp (M q₀)) = (↑u⁻¹ : E →L[ℂ] E) := by
    rw [← hu, Ring.inverse_unit]
  rw [lippmannSchwingerField_apply, hinv]
  have hmul : (1 - 𝒢.comp (M q₀)).comp (↑u⁻¹ : E →L[ℂ] E) = 1 := by
    rw [← hu]; exact Units.mul_inv u
  simpa using DFunLike.congr_fun hmul (𝒢 (M q₀ uInc))

/-- Resolvent equation satisfied by `w = lippmannSchwingerDerivCLM 𝒢 M uInc q₀ v` when
`1 - 𝒢.comp (M q₀)` is a unit: `w - 𝒢 (M q₀ w) = 𝒢 (M v (u₀ + uInc))`. -/
lemma lippmannSchwingerDeriv_resolvent_eq {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) {q₀ : Q} (v : Q)
    (hunit : IsUnit (1 - 𝒢.comp (M q₀))) :
    lippmannSchwingerDerivCLM 𝒢 M uInc q₀ v -
        𝒢 (M q₀ (lippmannSchwingerDerivCLM 𝒢 M uInc q₀ v)) =
      𝒢 (M v (lippmannSchwingerField 𝒢 M uInc q₀ + uInc)) := by
  obtain ⟨u, hu⟩ := hunit
  have hinv : Ring.inverse (1 - 𝒢.comp (M q₀)) = (↑u⁻¹ : E →L[ℂ] E) := by
    rw [← hu, Ring.inverse_unit]
  rw [lippmannSchwingerDerivCLM_apply, hinv]
  have hmul : (1 - 𝒢.comp (M q₀)).comp (↑u⁻¹ : E →L[ℂ] E) = 1 := by
    rw [← hu]; exact Units.mul_inv u
  simpa using DFunLike.congr_fun hmul (𝒢 (M v (lippmannSchwingerField 𝒢 M uInc q₀ + uInc)))

/-- **Banach-Space Lippmann–Schwinger Fréchet Derivative Theorem**:
For any complex Banach space `E`, bounded resolvent `𝒢 : E →L[ℂ] E`, bounded bilinear potential
action `M : Q →L[ℂ] (E →L[ℂ] E)`, and incident field `uInc : E`, whenever
`IsUnit (1 - 𝒢.comp (M q₀))`, the Lippmann–Schwinger map
`U q = Ring.inverse (1 - 𝒢.comp (M q)) (𝒢 (M q uInc))` is Fréchet differentiable at `q₀` with
derivative `DU q₀ v = Ring.inverse (1 - 𝒢.comp (M q₀)) (𝒢 (M v (U q₀ + uInc)))`. -/
theorem hasFDerivAt_lippmannSchwingerResolvent {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) {q₀ : Q}
    (hunit : IsUnit (1 - 𝒢.comp (M q₀))) :
    HasFDerivAt (lippmannSchwingerField 𝒢 M uInc)
      (lippmannSchwingerDerivCLM 𝒢 M uInc q₀) q₀ := by
  obtain ⟨u, hu⟩ := hunit
  have hinv_u : Ring.inverse (1 - 𝒢.comp (M q₀)) = (↑u⁻¹ : E →L[ℂ] E) := by
    rw [← hu, Ring.inverse_unit]
  let L : Q →L[ℂ] (E →L[ℂ] E) := (ContinuousLinearMap.compL ℂ E E E 𝒢).comp M
  have hA : HasFDerivAt (fun q : Q ↦ 1 - 𝒢.comp (M q)) (-L) q₀ :=
    L.hasFDerivAt.const_sub (1 : E →L[ℂ] E)
  have hinv_d : HasFDerivAt (Ring.inverse : (E →L[ℂ] E) → E →L[ℂ] E)
      (-ContinuousLinearMap.mulLeftRight ℂ (E →L[ℂ] E) (↑u⁻¹ : E →L[ℂ] E) (↑u⁻¹ : E →L[ℂ] E))
      (1 - 𝒢.comp (M q₀)) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have hR : HasFDerivAt (fun q : Q ↦ Ring.inverse (1 - 𝒢.comp (M q)))
      ((-ContinuousLinearMap.mulLeftRight ℂ (E →L[ℂ] E) (↑u⁻¹ : E →L[ℂ] E) (↑u⁻¹ : E →L[ℂ] E)).comp
        (-L)) q₀ :=
    HasFDerivAt.comp (f := fun q : Q ↦ 1 - 𝒢.comp (M q)) q₀ hinv_d hA
  let b : Q →L[ℂ] E := 𝒢.comp ((ContinuousLinearMap.apply ℂ E uInc).comp M)
  refine (hR.clm_apply b.hasFDerivAt).congr_fderiv ?_
  ext v
  rw [add_apply, ContinuousLinearMap.comp_apply, lippmannSchwingerDerivCLM_apply,
    lippmannSchwingerField_apply, hinv_u]
  have hb1 : (↑u⁻¹ : E →L[ℂ] E) (b v) = (↑u⁻¹ : E →L[ℂ] E) (𝒢 (M v uInc)) := rfl
  have hb2 : (((-ContinuousLinearMap.mulLeftRight ℂ (E →L[ℂ] E) (↑u⁻¹ : E →L[ℂ] E)
      (↑u⁻¹ : E →L[ℂ] E)).comp (-L)).flip (b q₀)) v =
      (↑u⁻¹ : E →L[ℂ] E) (𝒢 (M v ((↑u⁻¹ : E →L[ℂ] E) (𝒢 (M q₀ uInc))))) := by
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.apply_apply,
      neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      mul_neg, neg_mul, neg_neg, mul_apply_eq_comp, L, b]
  rw [hb1, hb2, ← map_add, ← map_add, ← map_add, add_comm uInc]

/-- Chain rule composing the Lippmann–Schwinger resolvent map `lippmannSchwingerField 𝒢 M uInc`
with a continuous `ℝ`-linear basis transform `B : (sineModeSet γ → ℝ) →L[ℝ] Q` and a continuous
`ℂ`-linear observation operator `S : E →L[ℂ] F`. -/
theorem hasFDerivAt_forwardComposeSineTransform {E Q F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (𝒢 : E →L[ℂ] E) (M : Q →L[ℂ] (E →L[ℂ] E)) (uInc : E) (S : E →L[ℂ] F)
    (γ : ℝ) (B : (sineModeSet γ → ℝ) →L[ℝ] Q) {θ₀ : sineModeSet γ → ℝ}
    (hunit : IsUnit (1 - 𝒢.comp (M (B θ₀)))) :
    HasFDerivAt (fun θ ↦ S (lippmannSchwingerField 𝒢 M uInc (B θ)))
      ((S.restrictScalars ℝ).comp
        (((lippmannSchwingerDerivCLM 𝒢 M uInc (B θ₀)).restrictScalars ℝ).comp B)) θ₀ := by
  have hU := (hasFDerivAt_lippmannSchwingerResolvent 𝒢 M uInc hunit).restrictScalars ℝ
  exact (S.restrictScalars ℝ).hasFDerivAt.comp θ₀ (hU.comp θ₀ B.hasFDerivAt)

/-- Pointwise multiplication of complex bounded continuous functions as a bounded `ℂ`-bilinear
operator `(EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] ((EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ]
(EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))`. -/
noncomputable def bcfMulPotentialCLM :
    (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ]
      ((EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)) :=
  ContinuousLinearMap.mul ℂ (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)

/-- Pointwise evaluation of `bcfMulPotentialCLM q u x`. -/
@[simp, grind =] lemma bcfMulPotentialCLM_apply
    (q u : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    bcfMulPotentialCLM q u x = q x * u x := by rfl

/-- Sensor-ring evaluation operator on bounded continuous fields `EuclideanSpace ℝ (Fin 2) →ᵇ ℂ`
valued in `EuclideanSpace ℂ (Fin 100)`. -/
noncomputable def sensorRingEvalCLM :
    (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 100) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 100 ↦ ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 100 ↦
      BoundedContinuousFunction.evalCLM ℂ (sensorRingPt j))

/-- Coordinate evaluation of `sensorRingEvalCLM u j`. -/
@[simp, grind =] lemma sensorRingEvalCLM_apply
    (u : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) (j : Fin 100) :
    sensorRingEvalCLM u j = u (sensorRingPt j) := by rfl

end LippmannSchwinger

/-! ### Repaired Forward Derivative PDE, Adjoint Reciprocity, and Literal Refutations -/

section RepairedPDEAndAdjoint

/-- **Repaired Forward Derivative PDE Characterization** (on compactly supported source submodule):
In `E = EuclideanSpace ℝ (Fin 2) →ᵇ ℂ` with pointwise potential action `bcfMulPotentialCLM`, let `S`
be a `ℂ`-submodule of bounded continuous sources on which `𝒢 : E →L[ℂ] E` acts as an outgoing
Helmholtz resolvent right-inverse (`Δ(𝒢 f) + k^2 (𝒢 f) = -k^2 f`). Whenever
`1 - 𝒢 ∘ M(q₀)` is a unit, `q₀` is real-valued, and the linearized source
`M(q₀)(w) + M(v)(u₀ + uInc)` lies in `S`,
`w = lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM uInc q₀ v` solves the repaired forward
derivative PDE `(Δ + k^2(1 + q₀)) w = -k^2 v (u₀ + uInc)` with outgoing Sommerfeld radiation. -/
theorem hasRepairedForwardDerivPDE {k : ℝ}
    (S : Submodule ℂ (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))
    (𝒢 : (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin 2) →ᵇ ℂ))
    (h𝒢_cd : ∀ f ∈ S, ContDiff ℝ 2 (𝒢 f))
    (h𝒢_rad : ∀ f ∈ S, IsOutgoingSommerfeld k (𝒢 f))
    (h𝒢_pde : ∀ f ∈ S, ∀ x, Elasticity.planarScalarLaplacian (𝒢 f) x + (k ^ 2 : ℂ) * (𝒢 f) x =
      -(k ^ 2 : ℂ) * f x)
    (uInc : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q₀BCF : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ}
    (hq₀ : ∀ x, q₀BCF x = (q₀ x : ℂ))
    (hunit : IsUnit (1 - 𝒢.comp (bcfMulPotentialCLM q₀BCF)))
    (v : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ)
    (hmem : bcfMulPotentialCLM q₀BCF
        (lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM uInc q₀BCF v) +
      bcfMulPotentialCLM v
        (lippmannSchwingerField 𝒢 bcfMulPotentialCLM uInc q₀BCF + uInc) ∈ S) :
    HasRepairedDerivPDE k q₀ v
      ⇑(lippmannSchwingerField 𝒢 bcfMulPotentialCLM uInc q₀BCF)
      uInc
      ⇑(lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM uInc q₀BCF v) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ :=
    lippmannSchwingerField 𝒢 bcfMulPotentialCLM uInc q₀BCF
  let w : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ :=
    lippmannSchwingerDerivCLM 𝒢 bcfMulPotentialCLM uInc q₀BCF v
  have hres := lippmannSchwingerDeriv_resolvent_eq 𝒢 bcfMulPotentialCLM uInc v hunit
  have hw_eq : w = 𝒢 (bcfMulPotentialCLM q₀BCF w + bcfMulPotentialCLM v (u₀ + uInc)) := by
    rw [map_add]
    exact eq_add_of_sub_eq' hres
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ 2 ⇑w; rw [hw_eq]; exact h𝒢_cd _ hmem
  · intro x
    have hpde := h𝒢_pde _ hmem x
    rw [← hw_eq] at hpde
    simp only [FunLike.coe_add, Pi.add_apply, bcfMulPotentialCLM_apply,
      hq₀ x] at hpde
    linear_combination hpde
  · change IsOutgoingSommerfeld k ⇑w; rw [hw_eq]; exact h𝒢_rad _ hmem

/-- **Direct Differentiable-Family Forward Derivative PDE (`thm:derivative`, repaired `-k^2` RHS)**:
Suppose `uFamily t` solves the forward scattering PDE `(Δ + k^2(1 + q₀ + t v)) u_t = -k^2(q₀ + t v)
u_{inc}` for `t` near `0`, and its `t = 0` derivative `w` is `C^2`, outgoing Sommerfeld, and
commutes with `planarScalarLaplacian`. Then `w` solves `HasRepairedDerivPDE k q₀ v (uFamily 0)
(planeWave k sHat) w`. -/
theorem hasRepairedDerivPDE_of_differentiable_family {k : ℝ}
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {sHat : EuclideanSpace ℝ (Fin 2)}
    (uFamily : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (h_pde : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
      Elasticity.planarScalarLaplacian (uFamily t) x +
        (k ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (t : ℂ) * v x)) * uFamily t x =
      -(k ^ 2 : ℂ) * ((q₀ x : ℂ) + (t : ℂ) * v x) * planeWave k sHat x)
    (hw_cd : ContDiff ℝ 2 w)
    (hw_rad : IsOutgoingSommerfeld k w)
    (hu_deriv : ∀ x, HasDerivAt (fun t : ℝ ↦ uFamily t x) (w x) 0)
    (hlap_deriv : ∀ x, HasDerivAt (fun t : ℝ ↦ Elasticity.planarScalarLaplacian (uFamily t) x)
      (Elasticity.planarScalarLaplacian w x) 0) :
    HasRepairedDerivPDE k q₀ v (uFamily 0) (planeWave k sHat) w := by
  refine ⟨hw_cd, fun x ↦ ?_, hw_rad⟩
  let lhs : ℝ → ℂ := fun t ↦
    Elasticity.planarScalarLaplacian (uFamily t) x +
      (k ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (t : ℂ) * v x)) * uFamily t x
  let rhs : ℝ → ℂ := fun t ↦
    -(k ^ 2 : ℂ) * ((q₀ x : ℂ) + (t : ℂ) * v x) * planeWave k sHat x
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
    Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  have hpot : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + ((q₀ x : ℂ) + (t : ℂ) * v x)) (v x) 0 := by
    have htv := hofReal.mul_const (v x)
    simpa using ((htv.const_add (q₀ x : ℂ)).const_add (1 : ℂ))
  have hlhs_d : HasDerivAt lhs
      (Elasticity.planarScalarLaplacian w x +
        ((k ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (0 : ℝ) * v x)) * w x +
          (k ^ 2 : ℂ) * v x * uFamily 0 x)) 0 := by
    have hmul : HasDerivAt
        (fun t : ℝ ↦ ((k ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (t : ℂ) * v x))) * uFamily t x)
        (((k ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (0 : ℝ) * v x))) * w x +
          ((k ^ 2 : ℂ) * v x) * uFamily 0 x) 0 := by
      have hk_mul := hpot.const_mul (k ^ 2 : ℂ)
      exact (hk_mul.mul (hu_deriv x)).congr_deriv (by ring)
    exact (hlap_deriv x).add hmul
  have hrhs_d : HasDerivAt rhs (-(k ^ 2 : ℂ) * v x * planeWave k sHat x) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (q₀ x : ℂ) + (t : ℂ) * v x) (v x) 0 := by
      simpa using (hofReal.mul_const (v x)).const_add (q₀ x : ℂ)
    have h1 := (hlin.const_mul (-(k ^ 2 : ℂ))).mul_const (planeWave k sHat x)
    simpa [rhs] using h1
  have hev : rhs =ᶠ[𝓝 (0 : ℝ)] lhs := by
    filter_upwards [h_pde] with t ht
    exact (ht x).symm
  have hd_eq :
      Elasticity.planarScalarLaplacian w x +
        ((k ^ 2 : ℂ) * (1 + ((q₀ x : ℂ) + (0 : ℝ) * v x)) * w x +
          (k ^ 2 : ℂ) * v x * uFamily 0 x) =
      -(k ^ 2 : ℂ) * v x * planeWave k sHat x :=
    (hlhs_d.congr_of_eventuallyEq hev).unique hrhs_d
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hd_eq
  linear_combination hd_eq

/-- Sensor evaluation of the Fréchet derivative of a differentiable forward scattering family
`F : ℝ → EuclideanSpace ℂ (Fin 100)` with `F t j = uFamily t (sensorRingPt j)` near `t = 0`:
`(J_ℱ[q₀] v)_j = dF j = w (sensorRingPt j)` (`thm:derivative`). -/
theorem frechet_sensor_eval_eq_repairedDeriv
    (uFamily : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (F : ℝ → EuclideanSpace ℂ (Fin 100))
    (dF : EuclideanSpace ℂ (Fin 100))
    (h_eval : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : Fin 100, F t j = uFamily t (sensorRingPt j))
    (hF_deriv : HasDerivAt F dF 0)
    (hu_deriv : ∀ x, HasDerivAt (fun t : ℝ ↦ uFamily t x) (w x) 0) :
    ∀ j : Fin 100, dF j = w (sensorRingPt j) := by
  intro j
  let proj : EuclideanSpace ℂ (Fin 100) →L[ℝ] ℂ :=
    (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 100 ↦ ℂ) j).restrictScalars ℝ
  have hFj : HasDerivAt (fun t : ℝ ↦ F t j) (dF j) 0 :=
    proj.hasFDerivAt.comp_hasDerivAt 0 hF_deriv
  have hev : (fun t : ℝ ↦ uFamily t (sensorRingPt j)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ F t j := by
    filter_upwards [h_eval] with t ht
    exact (ht j).symm
  exact (hFj.congr_of_eventuallyEq hev).unique (hu_deriv (sensorRingPt j))

/-- Uniqueness of solutions to `HasRepairedDerivPDE` on the exterior `{x | √2 < ‖x‖}` and at all
100 sensor points `sensorRingPt j` when `0 < k` and `supp q₀ ⊆ {x | ‖x‖ ≤ √2}`. -/
theorem repairedForwardDerivPDE_unique_at_sensors {k : ℝ}
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {v u₀ uInc w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hsupp_q : Function.support q₀ ⊆ {x | ‖x‖ ≤ Real.sqrt 2})
    (hw₁ : HasRepairedDerivPDE k q₀ v u₀ uInc w₁)
    (hw₂ : HasRepairedDerivPDE k q₀ v u₀ uInc w₂) :
    (∀ x : EuclideanSpace ℝ (Fin 2), Real.sqrt 2 < ‖x‖ → w₁ x = w₂ x) ∧
      (∀ j : Fin 100, w₁ (sensorRingPt j) = w₂ (sensorRingPt j)) := by
  let d : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ w₁ x - w₂ x
  have hd_cd : ContDiff ℝ 2 d := hw₁.1.sub hw₂.1
  have hd_pde : ∀ x, Elasticity.planarScalarLaplacian d x +
      (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * d x = 0 := by
    intro x
    rw [planarScalarLaplacian_sub hw₁.1 hw₂.1]
    linear_combination hw₁.2.1 x - hw₂.2.1 x
  have hd_rad : IsOutgoingSommerfeld k d := isOutgoingSommerfeld_sub hw₁.1 hw₂.1 hw₁.2.2 hw₂.2.2
  have hd_zero := (exterior_homogeneous_helmholtz_eq_zero hk (Real.sqrt_nonneg 2)
    hsupp_q hd_cd hd_pde hd_rad).2
  have hext : ∀ x : EuclideanSpace ℝ (Fin 2), Real.sqrt 2 < ‖x‖ → w₁ x = w₂ x :=
    fun x hx ↦ sub_eq_zero.mp (hd_zero x hx)
  exact ⟨hext, fun j ↦ hext (sensorRingPt j) (sqrt_two_lt_norm_sensorRingPt j)⟩

private lemma setIntegral_closedBall_eq_of_support {R₀ R : ℝ} (hR : R₀ ≤ R)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀ → φ x = 0) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, φ x =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀, φ x := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  congr 1
  ext x
  by_cases h1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R <;>
    by_cases h2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; exact h0 x h2
  · exact absurd (Metric.closedBall_subset_closedBall hR h2) h1
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- **Green Reciprocity Adjoint Pairing**:
Let `0 < k`, `0 ≤ R₀`, suppose `q, v, f` are supported in `Metric.closedBall 0 R₀`, and assume
`q` is integrable on `Metric.closedBall 0 R₀`. If `w_fwd` solves the repaired forward derivative
PDE `(Δ + k^2(1 + q)) w_fwd = -k^2 v (u₀ + uInc)` with outgoing radiation and `w_adj` solves the
repaired adjoint PDE `(Δ + k^2(1 + q)) w_adj = -k^2 f` with incoming radiation, then:
1. The Green boundary pairing on `∂B_R` vanishes as `R → ∞`;
2. The exact Hermitian reciprocity pairing
   `∫ x, w_fwd x * star (f x) = ∫ x, v x * star (w_adj x * star (u₀ x + uInc x))`
   holds on `Metric.closedBall 0 R` (for all `R ≥ R₀`) and on all of `ℝ^2`. -/
theorem repairedAdjoint_reciprocity_pairing {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc f w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hsupp_f : Function.support f ⊆ Metric.closedBall 0 R₀)
    (hq_int : IntegrableOn q (Metric.closedBall 0 R₀))
    (hfwd : HasRepairedDerivPDE k q v u₀ uInc w_fwd)
    (hadj : HasRepairedAdjointPDE k q f w_adj) :
    Tendsto (fun R : ℝ ↦ ∫ θ in -π..π, (R : ℂ) *
      (star (w_adj (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar w_fwd (Elasticity.polarPt R θ) -
      w_fwd (Elasticity.polarPt R θ) *
        Elasticity.radialDerivScalar (fun y ↦ star (w_adj y)) (Elasticity.polarPt R θ)))
      atTop (𝓝 0) ∧
    (∀ R : ℝ, R₀ ≤ R →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, w_fwd x * star (f x) =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        v x * star (w_adj x * star (u₀ x + uInc x))) ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), w_fwd x * star (f x) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x))) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ star (w_adj x)
  have hg_cd : ContDiff ℝ 2 g := Complex.conjCLE.contDiff.comp hadj.1
  have hg_rad : IsOutgoingSommerfeld k g := (conj_isIncomingSommerfeld_iff k w_adj).mpr hadj.2.2
  have hhelm_fwd : ∀ x, R₀ < ‖x‖ →
      Elasticity.planarScalarLaplacian w_fwd x + (k ^ 2 : ℂ) * w_fwd x = 0 := by
    intro x hx
    have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.not_ge
    have hq0 : q x = 0 := by_contra fun h ↦ hnot (hsupp_q (Function.mem_support.mpr h))
    have hv0 : v x = 0 := by_contra fun h ↦ hnot (hsupp_v (Function.mem_support.mpr h))
    have h1 := hfwd.2.1 x
    rw [hq0, hv0] at h1
    simpa using h1
  have hhelm_g : ∀ x, R₀ < ‖x‖ →
      Elasticity.planarScalarLaplacian g x + (k ^ 2 : ℂ) * g x = 0 := by
    intro x hx
    have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.not_ge
    have hq0 : q x = 0 := by_contra fun h ↦ hnot (hsupp_q (Function.mem_support.mpr h))
    have hf0 : f x = 0 := by_contra fun h ↦ hnot (hsupp_f (Function.mem_support.mpr h))
    have h1 := congrArg star (hadj.2.1 x)
    rw [star_add, ← planarScalarLaplacian_star, hq0, hf0] at h1
    simpa [g] using h1
  have hbnd_tend := boundary_green_pairing_tendsto_zero hk hR₀ hfwd.1 hg_cd hhelm_fwd hhelm_g
    hfwd.2.2 hg_rad
  have hid_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
      (k ^ 2 : ℂ) * (w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x))) =
      g x * Elasticity.planarScalarLaplacian w_fwd x -
        w_fwd x * Elasticity.planarScalarLaplacian g x := by
    intro x
    have h1 := hfwd.2.1 x
    have h2 := congrArg star (hadj.2.1 x)
    rw [star_add, ← planarScalarLaplacian_star] at h2
    have hconj : star (w_adj x * star (u₀ x + uInc x)) = star (w_adj x) * (u₀ x + uInc x) := by
      simp [mul_comm]
    rw [hconj]
    dsimp only [g]
    simp only [Complex.star_def, map_add, map_mul, map_one, map_neg, map_pow,
      Complex.conj_ofReal] at h1 h2 ⊢
    linear_combination w_fwd x * h2 - starRingEnd ℂ (w_adj x) * h1
  have hvol_eq : ∀ R : ℝ, R₀ ≤ R →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, w_fwd x * star (f x) =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        v x * star (w_adj x * star (u₀ x + uInc x)) := by
    intro R hR
    have hdiff_const : ∀ R' : ℝ, R₀ ≤ R' →
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R',
          (w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x))) =
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀,
          (w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x))) := by
      intro R' hR'
      refine setIntegral_closedBall_eq_of_support hR' fun x hx ↦ ?_
      have hf0 : f x = 0 := by_contra fun h ↦ hx (hsupp_f (Function.mem_support.mpr h))
      have hv0 : v x = 0 := by_contra fun h ↦ hx (hsupp_v (Function.mem_support.mpr h))
      simp [hf0, hv0]
    have hconst_tend : Tendsto (fun R' : ℝ ↦ (k ^ 2 : ℂ) *
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀,
          (w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x))))
        atTop (𝓝 0) := by
      refine hbnd_tend.congr' ?_
      filter_upwards [eventually_ge_atTop R₀] with R' hR'
      have hgreen := planarGreenSecondIdentityClosedBall (f := w_fwd) (g := g)
        (le_trans hR₀ hR') hfwd.1 hg_cd
      rw [← hgreen, ← hdiff_const R' hR', ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ (hid_pt x).symm
    have hk2_ne : (k ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
    have hzero_int : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        (w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x))) = 0 :=
      (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst_tend)).resolve_left hk2_ne
    have hLHS := setIntegral_closedBall_eq_of_support hR (φ := fun x ↦ w_fwd x * star (f x))
      fun x hx ↦ by
        have hf0 : f x = 0 := by_contra fun h ↦ hx (hsupp_f (Function.mem_support.mpr h))
        simp [hf0]
    have hRHS := setIntegral_closedBall_eq_of_support hR
      (φ := fun x ↦ v x * star (w_adj x * star (u₀ x + uInc x)))
      fun x hx ↦ by
        have hv0 : v x = 0 := by_contra fun h ↦ hx (hsupp_v (Function.mem_support.mpr h))
        simp [hv0]
    have hAB_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x))) =
        fun x ↦ (k ^ 2 : ℂ)⁻¹ * (g x * Elasticity.planarScalarLaplacian w_fwd x -
          w_fwd x * Elasticity.planarScalarLaplacian g x) := by
      ext x
      rw [← hid_pt x, inv_mul_cancel_left₀ hk2_ne]
    have hAB_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x))) := by
      rw [hAB_eq]
      exact continuous_const.mul
        ((hg_cd.continuous.mul (continuous_planarScalarLaplacian hfwd.1)).sub
          (hfwd.1.continuous.mul (continuous_planarScalarLaplacian hg_cd)))
    have hAB_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        w_fwd x * star (f x) - v x * star (w_adj x * star (u₀ x + uInc x)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
      hAB_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)
    have hf_eq : f = fun x ↦ -(k ^ 2 : ℂ)⁻¹ *
        (Elasticity.planarScalarLaplacian w_adj x + (k ^ 2 : ℂ) * w_adj x +
          (k ^ 2 : ℂ) * (q x : ℂ) * w_adj x) := by
      ext x
      have hsum : Elasticity.planarScalarLaplacian w_adj x + (k ^ 2 : ℂ) * w_adj x +
          (k ^ 2 : ℂ) * (q x : ℂ) * w_adj x = -(k ^ 2 : ℂ) * f x := by
        linear_combination hadj.2.1 x
      rw [hsum]
      rw [show -(k ^ 2 : ℂ)⁻¹ * (-(k ^ 2 : ℂ) * f x) =
          (k ^ 2 : ℂ)⁻¹ * ((k ^ 2 : ℂ) * f x) by ring, inv_mul_cancel_left₀ hk2_ne]
    have hlap_cont : Continuous (fun x ↦
        Elasticity.planarScalarLaplacian w_adj x + (k ^ 2 : ℂ) * w_adj x) :=
      (continuous_planarScalarLaplacian hadj.1).add (continuous_const.mul hadj.1.continuous)
    have hlap_int : IntegrableOn (fun x ↦
        Elasticity.planarScalarLaplacian w_adj x + (k ^ 2 : ℂ) * w_adj x)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
      hlap_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)
    have hq_c_int : IntegrableOn (fun x ↦ (q x : ℂ))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
      Complex.ofRealCLM.integrable_comp hq_int
    have hqw_int : IntegrableOn (fun x ↦ (k ^ 2 : ℂ) * (q x : ℂ) * w_adj x)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
      IntegrableOn.mul_continuousOn (hq_c_int.const_mul (k ^ 2 : ℂ))
        hadj.1.continuous.continuousOn (isCompact_closedBall 0 R₀)
    have hf_int : IntegrableOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) := by
      rw [hf_eq]
      exact (hlap_int.add hqw_int).const_mul (-(k ^ 2 : ℂ)⁻¹)
    have hstar_f_int : IntegrableOn (fun x ↦ star (f x))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hf_int
    have hA : IntegrableOn (fun x ↦ w_fwd x * star (f x))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
      IntegrableOn.continuousOn_mul hfwd.1.continuous.continuousOn hstar_f_int
        (isCompact_closedBall 0 R₀)
    have hB : IntegrableOn (fun x ↦ v x * star (w_adj x * star (u₀ x + uInc x)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
      (hA.sub hAB_int).congr_fun (fun x _ ↦ sub_sub_cancel _ _) measurableSet_closedBall
    rw [hLHS, hRHS]
    rw [integral_sub hA hB, sub_eq_zero] at hzero_int
    exact hzero_int
  have hfull : ∫ x : EuclideanSpace ℝ (Fin 2), w_fwd x * star (f x) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) := by
    have h1 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀, w_fwd x * star (f x) =
        ∫ x : EuclideanSpace ℝ (Fin 2), w_fwd x * star (f x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hf0 : f x = 0 := by_contra fun h ↦ hx (hsupp_f (Function.mem_support.mpr h))
        simp [hf0]
    have h2 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        v x * star (w_adj x * star (u₀ x + uInc x)) =
        ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hv0 : v x = 0 := by_contra fun h ↦ hx (hsupp_v (Function.mem_support.mpr h))
        simp [hv0]
    rw [← h1, ← h2]
    exact hvol_eq R₀ le_rfl
  exact ⟨hbnd_tend, hvol_eq, hfull⟩

/-- Convenience wrapper for `repairedAdjoint_reciprocity_pairing` when `q` is globally
continuous. -/
theorem repairedAdjoint_reciprocity_pairing_of_continuous {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc f w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hsupp_f : Function.support f ⊆ Metric.closedBall 0 R₀)
    (hq_cont : Continuous q)
    (hfwd : HasRepairedDerivPDE k q v u₀ uInc w_fwd)
    (hadj : HasRepairedAdjointPDE k q f w_adj) :
    Tendsto (fun R : ℝ ↦ ∫ θ in -π..π, (R : ℂ) *
      (star (w_adj (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar w_fwd (Elasticity.polarPt R θ) -
      w_fwd (Elasticity.polarPt R θ) *
        Elasticity.radialDerivScalar (fun y ↦ star (w_adj y)) (Elasticity.polarPt R θ)))
      atTop (𝓝 0) ∧
    (∀ R : ℝ, R₀ ≤ R →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, w_fwd x * star (f x) =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        v x * star (w_adj x * star (u₀ x + uInc x))) ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), w_fwd x * star (f x) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x))) :=
  repairedAdjoint_reciprocity_pairing hk hR₀ hsupp_q hsupp_v hsupp_f
    (hq_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)) hfwd hadj

/-- Refutation of the literal `+k^2` forward derivative PDE: for `k ≠ 0`, any solution `w` to the
repaired PDE `HasRepairedDerivPDE k q₀ v u₀ uInc w` cannot simultaneously solve
`HasLiteralDerivPDE k q₀ v u₀ uInc w` whenever the source `v (u₀ + uInc)` is somewhere nonzero. -/
theorem not_hasLiteralDerivPDE_of_hasRepairedDerivPDE {k : ℝ} (hk : k ≠ 0)
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {v u₀ uInc w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hrep : HasRepairedDerivPDE k q₀ v u₀ uInc w)
    (hne : ∃ x, v x * (u₀ x + uInc x) ≠ 0) :
    ¬ HasLiteralDerivPDE k q₀ v u₀ uInc w := by
  intro hlit
  obtain ⟨x, hx⟩ := hne
  have h1 := hrep.2.1 x
  have h2 := hlit.2.1 x
  have hsum : (2 : ℂ) * (k : ℂ) ^ 2 * (v x * (u₀ x + uInc x)) = 0 := by
    linear_combination h1 - h2
  have hk2 : (2 : ℂ) * (k : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk))
  exact hx ((mul_eq_zero.mp hsum).resolve_left hk2)

/-- Refutation of the literal `+k^2` adjoint PDE: for `k ≠ 0`, any solution `w` to the repaired
adjoint PDE `HasRepairedAdjointPDE k q₀ f w` cannot simultaneously solve
`HasLiteralAdjointPDE k q₀ f w` whenever `f` is somewhere nonzero. -/
theorem not_hasLiteralAdjointPDE_of_hasRepairedAdjointPDE {k : ℝ} (hk : k ≠ 0)
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {f w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hrep : HasRepairedAdjointPDE k q₀ f w) (hne : ∃ x, f x ≠ 0) :
    ¬ HasLiteralAdjointPDE k q₀ f w := by
  intro hlit
  obtain ⟨x, hx⟩ := hne
  have h1 := hrep.2.1 x
  have h2 := hlit.2.1 x
  have hsum : (2 : ℂ) * (k : ℂ) ^ 2 * f x = 0 := by
    linear_combination h1 - h2
  have hk2 : (2 : ℂ) * (k : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk))
  exact hx ((mul_eq_zero.mp hsum).resolve_left hk2)

/-- Sign-negation discrepancy at the 100 sensor points between any solution `w_lit` of the literal
`+k^2` forward derivative PDE and any solution `w_rep` of the repaired `-k^2` forward derivative
PDE (`0 < k`, `supp q₀ ⊆ {x | ‖x‖ ≤ √2}`): `w_lit (sensorRingPt j) = -w_rep (sensorRingPt j)`. -/
theorem literalDerivPDE_eq_neg_repairedDerivPDE_at_sensors {k : ℝ}
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc w_rep w_lit : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hsupp_q : Function.support q₀ ⊆ {x | ‖x‖ ≤ Real.sqrt 2})
    (hrep : HasRepairedDerivPDE k q₀ v u₀ uInc w_rep)
    (hlit : HasLiteralDerivPDE k q₀ v u₀ uInc w_lit) :
    (∀ x : EuclideanSpace ℝ (Fin 2), Real.sqrt 2 < ‖x‖ → w_lit x = -w_rep x) ∧
      (∀ j : Fin 100, w_lit (sensorRingPt j) = -w_rep (sensorRingPt j)) := by
  have hneg : HasRepairedDerivPDE k q₀ v u₀ uInc (fun x ↦ -w_lit x) := by
    refine ⟨hlit.1.neg, fun x ↦ ?_, ?_⟩
    · have hp : Elasticity.planarScalarLaplacian (fun y ↦ -w_lit y) x =
          -Elasticity.planarScalarLaplacian w_lit x := by
        rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def]
        have hp0 : Elasticity.planarPartial 0 (fun y ↦ -w_lit y) =
            fun y ↦ -Elasticity.planarPartial 0 w_lit y :=
          funext fun y ↦ Elasticity.planarPartial_neg 0 w_lit y
        have hp1 : Elasticity.planarPartial 1 (fun y ↦ -w_lit y) =
            fun y ↦ -Elasticity.planarPartial 1 w_lit y :=
          funext fun y ↦ Elasticity.planarPartial_neg 1 w_lit y
        rw [hp0, hp1, Elasticity.planarPartial_neg, Elasticity.planarPartial_neg]
        ring
      rw [hp]
      linear_combination -(hlit.2.1 x)
    · rw [isOutgoingSommerfeld_def]
      refine hlit.2.2.congr' (Eventually.of_forall fun x ↦ ?_)
      congr 1
      have hdr : Elasticity.radialDerivScalar (fun y ↦ -w_lit y) x =
          -Elasticity.radialDerivScalar w_lit x := by
        by_cases hx : x = 0
        · subst hx; simp
        · rw [Elasticity.radialDerivScalar_of_ne_zero _ hx,
            Elasticity.radialDerivScalar_of_ne_zero _ hx]
          change (fderiv ℝ (-w_lit) x) (‖x‖⁻¹ • x) = -(fderiv ℝ w_lit x) (‖x‖⁻¹ • x)
          rw [fderiv_neg]; rfl
      rw [hdr, ← norm_neg]
      congr 1
      ring
  obtain ⟨hext, hsens⟩ := repairedForwardDerivPDE_unique_at_sensors hk hsupp_q hneg hrep
  exact ⟨fun x hx ↦ neg_eq_iff_eq_neg.mp (hext x hx),
    fun j ↦ neg_eq_iff_eq_neg.mp (hsens j)⟩

/-- Computational square domain `Ω = [-1, 1]^2 ⊆ ℝ^2` used in the 2D inverse scattering
experiments. -/
def unitSquareDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}

/-- Membership characterization of `unitSquareDomain2D`. -/
lemma mem_unitSquareDomain2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareDomain2D ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := Iff.rfl

/-- `[-1, 1]^2` is contained in the closed Euclidean disk `Metric.closedBall 0 (√2)`. -/
theorem unitSquareDomain2D_subset_closedBall_sqrt_two :
    unitSquareDomain2D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact mem_closedBall_sqrt_two_of_unitSquare hx.1 hx.2

/-- Strict radius separation `√2 < 5` between `[-1, 1]^2` and the sensor ring of radius `5`. -/
theorem sqrt_two_lt_five : Real.sqrt 2 < 5 := by
  have hsq : Real.sqrt 2 ^ 2 < (5 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- `unitSquareDomain2D = [-1, 1]^2` is compact. -/
theorem isCompact_unitSquareDomain2D : IsCompact unitSquareDomain2D := by
  have hclosed : IsClosed unitSquareDomain2D := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| :=
      continuous_abs.comp p0.continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| :=
      continuous_abs.comp p1.continuous
    exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2)).of_isClosed_subset
    hclosed unitSquareDomain2D_subset_closedBall_sqrt_two

/-- `unitSquareDomain2D = [-1, 1]^2` is measurable. -/
theorem measurableSet_unitSquareDomain2D : MeasurableSet unitSquareDomain2D :=
  isCompact_unitSquareDomain2D.measurableSet

/-- **Point-Source Sensor Adjoint Pairing for `HasRepairedDerivPDE`**:
connects `HasRepairedDerivPDE k q v u₀ uInc w_fwd` and `HasRepairedSensorAdjointPDE k q f w_adj`
directly to the sensor-ring Hermitian pairing
`∑ j, w_fwd (sensorRingPt j) * star (f j) = ∫ x, v x * star (w_adj x * star (u₀ x + uInc x))`. -/
theorem repairedSensorAdjoint_reciprocity_pairing_of_hasRepairedDerivPDE {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ} {f : Fin 100 → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hR₀_lt : R₀ < 5)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hq_int : IntegrableOn q (Metric.closedBall 0 R₀))
    (hv_int : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x)) (Metric.closedBall 0 R₀))
    (hfwd : HasRepairedDerivPDE k q v u₀ uInc w_fwd)
    (hadj : HasRepairedSensorAdjointPDE k q f w_adj) :
    ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) :=
  repairedSensorAdjoint_reciprocity_pairing hk hR₀ hR₀_lt hsupp_q hsupp_v
    hq_int hv_int hfwd.1 hfwd.2.1 hfwd.2.2 hadj

/-- **Point-Source Sensor Adjoint Pairing via `sensorRingEvalCLM`**:
for bounded continuous `w_fwdBCF`, expresses the sensor-ring pairing in terms of
`sensorRingEvalCLM w_fwdBCF`. -/
theorem repairedSensorAdjoint_reciprocity_pairing_sensorRingEvalCLM {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc w_adj : EuclideanSpace ℝ (Fin 2) → ℂ}
    (w_fwdBCF : EuclideanSpace ℝ (Fin 2) →ᵇ ℂ) {f : Fin 100 → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hR₀_lt : R₀ < 5)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hq_int : IntegrableOn q (Metric.closedBall 0 R₀))
    (hv_int : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x)) (Metric.closedBall 0 R₀))
    (hfwd : HasRepairedDerivPDE k q v u₀ uInc ⇑w_fwdBCF)
    (hadj : HasRepairedSensorAdjointPDE k q f w_adj) :
    ∑ j : Fin 100, sensorRingEvalCLM w_fwdBCF j * star (f j) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) := by
  simpa only [sensorRingEvalCLM_apply] using
    repairedSensorAdjoint_reciprocity_pairing_of_hasRepairedDerivPDE
      hk hR₀ hR₀_lt hsupp_q hsupp_v hq_int hv_int hfwd hadj

/-- **Sensor Adjoint Pairing for Bandlimited Sine Perturbations on `[-1, 1]^2` (`thm:adjoint`)**:
for `q` supported and integrable on `unitSquareDomain2D = [-1, 1]^2`, continuous total field
`u₀ + uInc`, and
`v(x) = unitSquareDomain2D.indicator (fun y ↦ (discreteSineTransform γ δ y : ℂ)) x`,
`∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j)` equals
`∫ x in unitSquareDomain2D, (discreteSineTransform γ δ x : ℂ) *
  star (w_adj x * star (u₀ x + uInc x))`. -/
theorem repairedSensorAdjoint_discreteSine_unitSquare_pairing {k γ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₀ uInc w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ}
    (δ : sineModeSet γ → ℝ) {f : Fin 100 → ℂ}
    (hk : 0 < k)
    (hsupp_q : Function.support q ⊆ unitSquareDomain2D)
    (hq_int : IntegrableOn q unitSquareDomain2D)
    (hu_cont : Continuous (fun x ↦ u₀ x + uInc x))
    (hfwd : HasRepairedDerivPDE k q
      (unitSquareDomain2D.indicator fun x ↦ (discreteSineTransform γ δ x : ℂ))
      u₀ uInc w_fwd)
    (hadj : HasRepairedSensorAdjointPDE k q f w_adj) :
    ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) =
      ∫ x in unitSquareDomain2D,
        (discreteSineTransform γ δ x : ℂ) * star (w_adj x * star (u₀ x + uInc x)) := by
  let v : EuclideanSpace ℝ (Fin 2) → ℂ :=
    unitSquareDomain2D.indicator fun x ↦ (discreteSineTransform γ δ x : ℂ)
  have hsub := unitSquareDomain2D_subset_closedBall_sqrt_two
  have hsupp_qB : Function.support q ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (Real.sqrt 2) := hsupp_q.trans hsub
  have hsupp_vB : Function.support v ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (Real.sqrt 2) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    have hx_sq : x ∉ unitSquareDomain2D := fun hxs ↦ hx_not (hsub hxs)
    exact hx (Set.indicator_of_notMem hx_sq _)
  have hq_intB : IntegrableOn q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2)) :=
    (hq_int.integrable_indicator measurableSet_unitSquareDomain2D).integrableOn.congr_fun
      (fun x _ ↦ by
        by_cases hx : x ∈ unitSquareDomain2D
        · simp [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          symm
          exact by_contra fun h ↦ hx (hsupp_q (Function.mem_support.mpr h)))
      measurableSet_closedBall
  have hv_int_sq : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x)) unitSquareDomain2D := by
    have hv_eq : EqOn (fun x ↦ v x * (u₀ x + uInc x))
        (fun x ↦ (discreteSineTransform γ δ x : ℂ) * (u₀ x + uInc x)) unitSquareDomain2D := by
      intro x hx
      simp [v, Set.indicator_of_mem hx]
    have hcont : Continuous fun x ↦ (discreteSineTransform γ δ x : ℂ) * (u₀ x + uInc x) :=
      (Complex.continuous_ofReal.comp (contDiff_discreteSineTransform γ δ).continuous).mul hu_cont
    exact (hcont.continuousOn.integrableOn_compact isCompact_unitSquareDomain2D).congr_fun
      hv_eq.symm measurableSet_unitSquareDomain2D
  have hv_intB : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2)) := by
    have hind : IntegrableOn
        (unitSquareDomain2D.indicator fun x ↦ v x * (u₀ x + uInc x))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2)) :=
      (hv_int_sq.integrable_indicator measurableSet_unitSquareDomain2D).integrableOn
    refine hind.congr_fun (fun x _ ↦ ?_) measurableSet_closedBall
    by_cases hx : x ∈ unitSquareDomain2D
    · simp [Set.indicator_of_mem hx]
    · simp [v, Set.indicator_of_notMem hx]
  have hpair := repairedSensorAdjoint_reciprocity_pairing_of_hasRepairedDerivPDE
    hk (Real.sqrt_nonneg 2) sqrt_two_lt_five hsupp_qB hsupp_vB hq_intB hv_intB hfwd hadj
  rw [hpair]
  have hfull : ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) =
      ∫ x in unitSquareDomain2D, v x * star (w_adj x * star (u₀ x + uInc x)) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp [v, Set.indicator_of_notMem hx]
  rw [hfull]
  refine setIntegral_congr_fun measurableSet_unitSquareDomain2D fun x hx ↦ ?_
  simp [v, Set.indicator_of_mem hx]

end RepairedPDEAndAdjoint

/-! ### Gauss–Newton Nonlinear Least-Squares Objective and Strict Descent -/

section GaussNewton

/-- Nonlinear least-squares inverse scattering objective
`Φ(θ) = ‖F(θ) - y*‖_2^2` over `θ : sineModeSet γ → ℝ`. -/
noncomputable def inverseScatteringObjective {γ : ℝ}
    (F : (sineModeSet γ → ℝ) → EuclideanSpace ℂ (Fin 100))
    (yStar : EuclideanSpace ℂ (Fin 100)) (θ : sineModeSet γ → ℝ) : ℝ :=
  ‖F θ - yStar‖ ^ 2

/-- Evaluation lemma for `inverseScatteringObjective`. -/
lemma inverseScatteringObjective_apply {γ : ℝ}
    (F : (sineModeSet γ → ℝ) → EuclideanSpace ℂ (Fin 100))
    (yStar : EuclideanSpace ℂ (Fin 100)) (θ : sineModeSet γ → ℝ) :
    inverseScatteringObjective F yStar θ = ‖F θ - yStar‖ ^ 2 := by rfl

/-- Normal-equation predicate for a Gauss–Newton step `δ` at Jacobian `J` and residual
`r = F(θ_t) - y*`: `∀ η, Re ⟨J δ, J η⟩_ℂ = - Re ⟨r, J η⟩_ℂ`. -/
@[expose] def IsGaussNewtonStep {γ : ℝ}
    (J : (sineModeSet γ → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100))
    (r : EuclideanSpace ℂ (Fin 100)) (δ : sineModeSet γ → ℝ) : Prop :=
  ∀ η : sineModeSet γ → ℝ, (⟪J δ, J η⟫_ℂ).re = -(⟪r, J η⟫_ℂ).re

/-- Characterization of `IsGaussNewtonStep`. -/
lemma isGaussNewtonStep_iff {γ : ℝ}
    (J : (sineModeSet γ → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100))
    (r : EuclideanSpace ℂ (Fin 100)) (δ : sineModeSet γ → ℝ) :
    IsGaussNewtonStep J r δ ↔
      ∀ η : sineModeSet γ → ℝ, (⟪J δ, J η⟫_ℂ).re = -(⟪r, J η⟫_ℂ).re :=
  Iff.rfl

private lemma norm_sq_add_complex_euclidean (u v : EuclideanSpace ℂ (Fin 100)) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply]
  simp only [PiLp.add_apply, Complex.add_re, Complex.add_im, Complex.re_sum, RCLike.inner_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Variational equivalence: `δ` solves the Gauss–Newton normal equations `IsGaussNewtonStep J r δ`
if and only if `δ` is a global minimizer of `d ↦ ‖r + J d‖^2`. -/
theorem isGaussNewtonStep_iff_isMinOn {γ : ℝ}
    (J : (sineModeSet γ → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100))
    (r : EuclideanSpace ℂ (Fin 100)) (δ : sineModeSet γ → ℝ) :
    IsGaussNewtonStep J r δ ↔ IsMinOn (fun d ↦ ‖r + J d‖ ^ 2) Set.univ δ := by
  constructor
  · intro hgn d _
    change ‖r + J δ‖ ^ 2 ≤ ‖r + J d‖ ^ 2
    have hd : d = δ + (d - δ) := (add_sub_cancel δ d).symm
    conv_rhs => rw [hd, map_add, ← add_assoc, norm_sq_add_complex_euclidean]
    have horth : (⟪r + J δ, J (d - δ)⟫_ℂ).re = 0 := by
      rw [inner_add_left, Complex.add_re, hgn (d - δ), add_neg_cancel]
    rw [horth, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro hmin η
    have hnonneg : ∀ t : ℝ, 0 ≤ 2 * t * (⟪r + J δ, J η⟫_ℂ).re + t ^ 2 * ‖J η‖ ^ 2 := by
      intro t
      have hle : ‖r + J δ‖ ^ 2 ≤ ‖r + J (δ + t • η)‖ ^ 2 := hmin (Set.mem_univ (δ + t • η))
      conv_rhs at hle => rw [map_add, map_smul, ← add_assoc, norm_sq_add_complex_euclidean]
      have hre : (⟪r + J δ, t • J η⟫_ℂ).re = t * (⟪r + J δ, J η⟫_ℂ).re := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        simp only [PiLp.smul_apply, Complex.real_smul, RCLike.inner_apply, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hre, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
      linarith
    let a : ℝ := (⟪r + J δ, J η⟫_ℂ).re
    have ha0 : a = 0 := by
      by_contra ha
      let t : ℝ := -a / (‖J η‖ ^ 2 + 1)
      have ht := hnonneg t
      have hden : 0 < ‖J η‖ ^ 2 + 1 := by positivity
      have hquad : 2 * t * a + t ^ 2 * ‖J η‖ ^ 2 =
          -(a ^ 2 * (‖J η‖ ^ 2 + 2)) / (‖J η‖ ^ 2 + 1) ^ 2 := by
        dsimp only [t]; field_simp [hden.ne']; ring
      rw [hquad] at ht
      have hnum : 0 < a ^ 2 * (‖J η‖ ^ 2 + 2) := mul_pos (sq_pos_of_ne_zero ha) (by positivity)
      have hneg : -(a ^ 2 * (‖J η‖ ^ 2 + 2)) / (‖J η‖ ^ 2 + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (sq_pos_of_pos hden)
      linarith
    have hsplit : (⟪r + J δ, J η⟫_ℂ).re = (⟪r, J η⟫_ℂ).re + (⟪J δ, J η⟫_ℂ).re := by
      rw [inner_add_left, Complex.add_re]
    linarith

/-- Directional derivative of `inverseScatteringObjective F yStar` along a Gauss–Newton step `δ`:
`(d/dt)|_{t=0} ‖F(θ + t δ) - y*‖^2 = -2 ‖J δ‖^2`. -/
theorem hasDerivAt_inverseScatteringObjective_of_isGaussNewtonStep {γ : ℝ}
    {F : (sineModeSet γ → ℝ) → EuclideanSpace ℂ (Fin 100)}
    {J : (sineModeSet γ → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100)}
    {yStar : EuclideanSpace ℂ (Fin 100)} {θ δ : sineModeSet γ → ℝ}
    (hF : HasFDerivAt F J θ) (hgn : IsGaussNewtonStep J (F θ - yStar) δ) :
    HasDerivAt (fun t : ℝ ↦ inverseScatteringObjective F yStar (θ + t • δ))
      (-2 * ‖J δ‖ ^ 2) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • δ) δ 0 := by
    simpa only [zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const δ).const_add θ
  have hF0 : HasFDerivAt F J (θ + (0 : ℝ) • δ) := by
    simpa only [zero_smul, add_zero] using hF
  have hres : HasDerivAt (fun t : ℝ ↦ F (θ + t • δ) - yStar) (J δ) 0 :=
    (hF0.comp_hasDerivAt 0 hline).sub_const yStar
  have hsq : HasDerivAt (fun t : ℝ ↦ ‖F (θ + t • δ) - yStar‖ ^ 2)
      (2 * ⟪F θ - yStar, J δ⟫_ℝ) 0 := by
    have hfd : HasDerivAt (fun t : ℝ ↦ ‖F (θ + t • δ) - yStar‖ ^ 2)
        (2 • ⟪F θ - yStar, J δ⟫_ℝ) 0 := by
      simpa only [zero_smul, add_zero, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, innerSL_apply_apply] using (HasFDerivAt.norm_sq hres).hasDerivAt
    exact hfd.congr_deriv (by rw [two_nsmul, two_mul])
  refine hsq.congr_deriv ?_
  have hre : ⟪F θ - yStar, J δ⟫_ℝ = (⟪F θ - yStar, J δ⟫_ℂ).re := by
    simp only [PiLp.inner_apply, Complex.re_sum, RCLike.inner_apply]
    rfl
  have hself : (⟪J δ, J δ⟫_ℂ).re = ‖J δ‖ ^ 2 := by
    rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
    simp only [Complex.re_sum, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hre, ← neg_eq_iff_eq_neg.mpr (hgn δ), hself]
  ring

/-- **Strict Descent of Gauss–Newton Steps**:
Every Gauss–Newton step `δ` with `J δ ≠ 0` is a strict descent direction of
`inverseScatteringObjective F yStar` at `θ`. -/
theorem strict_descent_of_isGaussNewtonStep {γ : ℝ}
    {F : (sineModeSet γ → ℝ) → EuclideanSpace ℂ (Fin 100)}
    {J : (sineModeSet γ → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100)}
    {yStar : EuclideanSpace ℂ (Fin 100)} {θ δ : sineModeSet γ → ℝ}
    (hF : HasFDerivAt F J θ) (hgn : IsGaussNewtonStep J (F θ - yStar) δ)
    (hJδ : J δ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      inverseScatteringObjective F yStar (θ + t • δ) < inverseScatteringObjective F yStar θ := by
  have hd := hasDerivAt_inverseScatteringObjective_of_isGaussNewtonStep hF hgn
  have hneg : -2 * ‖J δ‖ ^ 2 < 0 := by
    have hpos : 0 < ‖J δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hJδ)
    linarith
  have htend := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (inverseScatteringObjective F yStar (θ + (0 + t) • δ) -
        inverseScatteringObjective F yStar (θ + (0 : ℝ) • δ)) < 0 :=
    htend (Iio_mem_nhds hneg)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hlt : t⁻¹ * (inverseScatteringObjective F yStar (θ + t • δ) -
      inverseScatteringObjective F yStar θ) < 0 := by
    have h := hsub ht
    rw [Set.mem_ofPred_eq] at h
    simpa only [zero_add, zero_smul, add_zero] using h
  have hdiff : inverseScatteringObjective F yStar (θ + t • δ) -
      inverseScatteringObjective F yStar θ < 0 := by
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ t⁻¹ * (inverseScatteringObjective F yStar (θ + t • δ) -
        inverseScatteringObjective F yStar θ) :=
      mul_nonneg (inv_nonneg.mpr ht.1.le) hge
    linarith
  linarith

/-- **Strict Descent for Full-Column-Rank Jacobian**:
When `J` is injective, every nonzero Gauss–Newton step `δ ≠ 0` is a strict descent direction of
`inverseScatteringObjective F yStar` at `θ`. -/
theorem strict_descent_of_isGaussNewtonStep_of_injective {γ : ℝ}
    {F : (sineModeSet γ → ℝ) → EuclideanSpace ℂ (Fin 100)}
    {J : (sineModeSet γ → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100)}
    {yStar : EuclideanSpace ℂ (Fin 100)} {θ δ : sineModeSet γ → ℝ}
    (hF : HasFDerivAt F J θ) (hgn : IsGaussNewtonStep J (F θ - yStar) δ)
    (hJ : Function.Injective J) (hδ : δ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      inverseScatteringObjective F yStar (θ + t • δ) < inverseScatteringObjective F yStar θ :=
  strict_descent_of_isGaussNewtonStep hF hgn fun h0 ↦ hδ (hJ (h0.trans (map_zero J).symm))

/-- **Strict Descent for Minimum-Norm Gauss–Newton Steps**:
Every nonzero minimum-norm Gauss–Newton step (`δ ⊥ ker J`, `δ ≠ 0`) is a strict descent direction
of `inverseScatteringObjective F yStar` at `θ`. -/
theorem strict_descent_of_minNormGaussNewtonStep {γ : ℝ}
    {F : (sineModeSet γ → ℝ) → EuclideanSpace ℂ (Fin 100)}
    {J : (sineModeSet γ → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 100)}
    {yStar : EuclideanSpace ℂ (Fin 100)} {θ δ : sineModeSet γ → ℝ}
    (hF : HasFDerivAt F J θ) (hgn : IsGaussNewtonStep J (F θ - yStar) δ)
    (horth : ∀ η : sineModeSet γ → ℝ, J η = 0 → ∑ p : sineModeSet γ, δ p * η p = 0)
    (hδ : δ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      inverseScatteringObjective F yStar (θ + t • δ) < inverseScatteringObjective F yStar θ := by
  refine strict_descent_of_isGaussNewtonStep hF hgn fun h0 ↦ hδ ?_
  have hsum : ∑ p : sineModeSet γ, δ p * δ p = 0 := horth δ h0
  ext p
  have hsq : δ p * δ p = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ mul_self_nonneg (δ q)) |>.mp hsum p
      (Finset.mem_univ p)
  exact mul_self_eq_zero.mp hsq

end GaussNewton

end Papers.arxiv_2503_17535
