/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Abdelrahman Abdelnaby, Ashok
   Kumar, Stefan Leue, Abdalla Swikir, Fares J. Abu-Dakka, "Stable Robot Motions on Manifolds:
   Learning Lyapunov-Constrained Neural Manifold ODEs", arXiv:2510.05707 (v1),
   https://arxiv.org/abs/2510.05707. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Core Definitions for Lyapunov-Constrained Neural Manifold ODEs

This module formalizes the foundational mathematical definitions from Boetius et al.,
`arXiv:2510.05707v1`, for stable neural ordinary differential equations on Riemannian manifolds
(sNMODE), under standard Lean axioms using canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

* `Papers.arxiv_2510_05707.lieDeriv`: the Lie derivative `\mathcal{L}_f F(x)` of a scalar
  function `F : M → ℝ` along a manifold vector field `f`, proved equal to the time derivative
  `(F ∘ ξ)'(t)` along integral curves of `f`.
* `Papers.arxiv_2510_05707.ambientTangentProj`: the orthogonal projection
  `\mathrm{projt}_x` from an ambient Euclidean inner product space `E_amb` onto the
  tangent space `\mathcal{T}_x \mathcal{M}` of an immersed manifold.
* `Papers.arxiv_2510_05707.IsEquilibriumPoint`,
  `Papers.arxiv_2510_05707.IsQuasiGloballyStableWith`,
  `Papers.arxiv_2510_05707.IsQuasiGloballyStable`,
  `Papers.arxiv_2510_05707.IsAlphaExpStable`: Definition 1 (quasi-global and
  `\alpha`-exponential stability on a Riemannian manifold).
* `Papers.arxiv_2510_05707.smoothedRelu`: the `C^1` smoothed ReLU `\sigma` used in the Lyapunov
  candidate, with nonnegativity, monotonicity, `1`-Lipschitzness, and global quadratic bound
  `\sigma(r) \le r^2 / 2`.
* `Papers.arxiv_2510_05707.baseVectorField`, `Papers.arxiv_2510_05707.featureLift`,
  `Papers.arxiv_2510_05707.lyapunovCandidate`, `Papers.arxiv_2510_05707.stableVectorField`:
  the sNMODE base vector field `g`, invertible feature map `F(x) = [H(x), x]^\top`, Lyapunov
  candidate `V`, and Lyapunov-projected stable vector field `f`.

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Section 3.1: `lieDeriv`,
    `ambientTangentProj`, `hasDerivAt_comp_of_isMIntegralCurveAt`.
  * Section 3.2: `IsEquilibriumPoint`, `IsQuasiGloballyStableWith`,
    `IsQuasiGloballyStable`, `IsAlphaExpStable`.
  * Section 4.1: `baseVectorField`, `smoothedRelu`, `featureLift`,
    `lyapunovCandidate`, `stableVectorField`.

## Formalization notes

* See `Papers/arxiv_2510_05707/README.md` (`## Formalization Notes`) for the exponential-rate,
  nonvanishing-gradient, and Lipschitz-convexity clarifications in Theorems 1 and 2
  (`thm:lyapunov-fn`, `thm:nmode-stable`); `smoothedRelu` implements the standard piecewise-`C^1`
  ReLU cited via Manek and Kolter (2019).
-/

public section

noncomputable section

open Bundle Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2510_05707

/-! ### 1. Lie Derivative on a Riemannian Manifold -/

section LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The Lie derivative `\mathcal{L}_f F(x) = \langle \nabla_x^\mathcal{M} F(x), f(x) \rangle_x`
of a scalar function `F : M → ℝ` with respect to a vector field `f` on `M`. -/
def lieDeriv (f : (x : M) → TangentSpace I x) (F : M → ℝ) (x : M) : ℝ :=
  inner ℝ (TauCeti.Manifold.mgradient I F x) (f x)

/-- Unfolding lemma for `lieDeriv`. -/
theorem lieDeriv_def (f : (x : M) → TangentSpace I x) (F : M → ℝ) (x : M) :
    lieDeriv I f F x = inner ℝ (TauCeti.Manifold.mgradient I F x) (f x) := by
  rw [lieDeriv]

/-- Evaluation of `lieDeriv` as an inner product with `mgradient`. -/
theorem lieDeriv_apply (f : (x : M) → TangentSpace I x) (F : M → ℝ) (x : M) :
    lieDeriv I f F x = inner ℝ (TauCeti.Manifold.mgradient I F x) (f x) := by
  rw [lieDeriv]

/-- `lieDeriv` agrees with the manifold differential `dF_x(f(x))`. -/
theorem lieDeriv_eq_mvfderiv (f : (x : M) → TangentSpace I x) (F : M → ℝ) (x : M) :
    lieDeriv I f F x = mvfderiv I F x (f x) := by
  rw [lieDeriv, TauCeti.Manifold.inner_mgradient (I := I) (f := F) (x := x) (f x)]

/-- The Lie derivative of a constant function vanishes. -/
@[simp]
theorem lieDeriv_const (f : (x : M) → TangentSpace I x) (c : ℝ) (x : M) :
    lieDeriv I f (fun _ ↦ c) x = 0 := by
  simp [lieDeriv_apply, TauCeti.Manifold.mgradient_const]

/-- The Lie derivative along the zero vector field vanishes. -/
@[simp]
theorem lieDeriv_zero_field (F : M → ℝ) (x : M) :
    lieDeriv I (fun _ : M ↦ (0 : TangentSpace I _)) F x = 0 := by
  simp [lieDeriv_apply]

/-- Linearity of the Lie derivative in the scalar function under addition. -/
theorem lieDeriv_add (f : (x : M) → TangentSpace I x) {F G : M → ℝ}
    (hF : MDifferentiable I 𝓘(ℝ) F) (hG : MDifferentiable I 𝓘(ℝ) G) (x : M) :
    lieDeriv I f (F + G) x = lieDeriv I f F x + lieDeriv I f G x := by
  simp [lieDeriv_apply, TauCeti.Manifold.mgradient_add hF hG, inner_add_left]

/-- Linearity of the Lie derivative in the scalar function under scalar multiplication. -/
theorem lieDeriv_smul (f : (x : M) → TangentSpace I x) (c : ℝ) (F : M → ℝ) (x : M) :
    lieDeriv I f (c • F) x = c * lieDeriv I f F x := by
  simp [lieDeriv_apply, TauCeti.Manifold.mgradient_smul, real_inner_smul_left]

/-- Along any integral curve `ξ` of `f` on `s`, the composition `F ∘ ξ` has within-`s` derivative
equal to `lieDeriv I f F (ξ t)` at every point where `F` is differentiable. -/
theorem hasDerivWithinAt_comp_of_isMIntegralCurveOn {f : (x : M) → TangentSpace I x}
    {F : M → ℝ} {ξ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hξ : IsMIntegralCurveOn ξ f s) (ht : t ∈ s)
    (hF : MDifferentiableAt I 𝓘(ℝ) F (ξ t)) :
    HasDerivWithinAt (F ∘ ξ) (lieDeriv I f F (ξ t)) s t := by
  rw [lieDeriv_eq_mvfderiv]
  exact TauCeti.Manifold.hasDerivWithinAt_comp_curve hF (hξ t ht)

/-- Along any local integral curve `ξ` of `f` near `t`, `F ∘ ξ` has derivative
`lieDeriv I f F (ξ t)` at `t` whenever `F` is differentiable at `ξ t`. -/
theorem hasDerivAt_comp_of_isMIntegralCurveAt {f : (x : M) → TangentSpace I x}
    {F : M → ℝ} {ξ : ℝ → M} {t : ℝ}
    (hξ : IsMIntegralCurveAt ξ f t)
    (hF : MDifferentiableAt I 𝓘(ℝ) F (ξ t)) :
    HasDerivAt (F ∘ ξ) (lieDeriv I f F (ξ t)) t := by
  rw [lieDeriv_eq_mvfderiv]
  exact TauCeti.Manifold.hasDerivAt_comp_curve hF hξ.hasMFDerivAt

end LieDerivative

/-! ### 2. Ambient Orthogonal Projection onto Tangent Spaces -/

section AmbientProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E_amb : Type*} [NormedAddCommGroup E_amb] [InnerProductSpace ℝ E_amb]

variable (I) in
/-- Orthogonal projection `\mathrm{projt}_x : E_{\mathrm{amb}} \to \mathcal{T}_x \mathcal{M}`
onto the tangent space of an immersed manifold `ι : M → E_amb`. -/
def ambientTangentProj (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (x : M) : E_amb →ₗ[ℝ] TangentSpace I x :=
  let T : TangentSpace I x →ₗ[ℝ] E_amb := (mvfderiv I ι x).toLinearMap
  let U : Submodule ℝ E_amb := LinearMap.range T
  let _ : FiniteDimensional ℝ U := LinearMap.finiteDimensional_range T
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  (LinearEquiv.ofInjective T (hι x)).symm.toLinearMap.comp U.orthogonalProjectionOnto.toLinearMap

/-- `ambientTangentProj` applied to the zero ambient vector is `0`. -/
@[simp]
theorem ambientTangentProj_zero {ι : M → E_amb}
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (x : M) :
    ambientTangentProj I ι hι x 0 = 0 :=
  (ambientTangentProj I ι hι x).map_zero

/-- `ambientTangentProj` preserves subtraction. -/
theorem ambientTangentProj_sub {ι : M → E_amb}
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (x : M) (u v : E_amb) :
    ambientTangentProj I ι hι x (u - v) =
      ambientTangentProj I ι hι x u - ambientTangentProj I ι hι x v :=
  (ambientTangentProj I ι hι x).map_sub u v

/-- Pushing `ambientTangentProj` back to `E_amb` via `mvfderiv I ι x` yields the Euclidean
orthogonal projection `starProjection` onto the range of `mvfderiv I ι x`. -/
theorem mvfderiv_ambientTangentProj {ι : M → E_amb}
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (x : M) (w : E_amb) :
    let U : Submodule ℝ E_amb := LinearMap.range (mvfderiv I ι x).toLinearMap
    let _ : FiniteDimensional ℝ U := LinearMap.finiteDimensional_range _
    let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
    mvfderiv I ι x (ambientTangentProj I ι hι x w) = U.starProjection w := by
  rw [ambientTangentProj]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
  let T : TangentSpace I x →ₗ[ℝ] E_amb := (mvfderiv I ι x).toLinearMap
  let U : Submodule ℝ E_amb := LinearMap.range T
  let _ : FiniteDimensional ℝ U := LinearMap.finiteDimensional_range T
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective T (hι x)).apply_symm_apply (U.orthogonalProjectionOnto w))

/-- For an isometric immersion, `ambientTangentProj` is adjoint to `mvfderiv`:
`\langle \mathrm{projt}_x(w), v \rangle_x = \langle w, d\iota_x(v) \rangle`. -/
theorem inner_ambientTangentProj [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : M → E_amb} (hiso : ∀ x (v : TangentSpace I x), ‖mvfderiv I ι x v‖ = ‖v‖)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (x : M) (w : E_amb)
    (v : TangentSpace I x) :
    inner ℝ (ambientTangentProj I ι hι x w) v = inner ℝ w (mvfderiv I ι x v) := by
  let dι : TangentSpace I x →ₗᵢ[ℝ] E_amb :=
    { toLinearMap := (mvfderiv I ι x).toLinearMap
      norm_map' := fun u ↦ hiso x u }
  have h_iso_inner : inner ℝ (ambientTangentProj I ι hι x w) v =
      inner ℝ (dι (ambientTangentProj I ι hι x w)) (dι v) :=
    (dι.inner_map_map _ _).symm
  rw [h_iso_inner]
  change inner ℝ (mvfderiv I ι x (ambientTangentProj I ι hι x w)) (mvfderiv I ι x v) =
    inner ℝ w (mvfderiv I ι x v)
  rw [mvfderiv_ambientTangentProj hι x w]
  let U : Submodule ℝ E_amb := LinearMap.range (mvfderiv I ι x).toLinearMap
  let _ : FiniteDimensional ℝ U := LinearMap.finiteDimensional_range _
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have hmem : mvfderiv I ι x v ∈ U := LinearMap.mem_range_self _ v
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hmem]

/-- `ambientTangentProj` is a left inverse to `mvfderiv I ι x`. -/
theorem ambientTangentProj_mvfderiv {ι : M → E_amb}
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (x : M) (v : TangentSpace I x) :
    ambientTangentProj I ι hι x (mvfderiv I ι x v) = v := by
  apply hι x
  rw [mvfderiv_ambientTangentProj]
  let U : Submodule ℝ E_amb := LinearMap.range (mvfderiv I ι x).toLinearMap
  let _ : FiniteDimensional ℝ U := LinearMap.finiteDimensional_range _
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ v)

end AmbientProjection

/-! ### 3. Definition 1: Equilibrium Points and Quasi-Global Stability -/

section StabilityDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

variable (I) in
/-- `x_e` is an equilibrium point of vector field `f` if `f(x_e) = 0`. -/
def IsEquilibriumPoint (f : (x : M) → TangentSpace I x) (x_e : M) : Prop :=
  f x_e = 0

/-- Unfolding equivalence for `IsEquilibriumPoint`. -/
@[simp]
theorem isEquilibriumPoint_iff {f : (x : M) → TangentSpace I x} {x_e : M} :
    IsEquilibriumPoint I f x_e ↔ f x_e = 0 := by
  rw [IsEquilibriumPoint]

variable (I) in
/-- Quantitative quasi-global stability certificate with exceptional finite set `E_set`, decay rate
`α ≥ 0`, and overshoot constant `β > 0`: `x_e` is an equilibrium point, and every forward integral
curve starting at `x₀ ∉ E_set` satisfies `dist (ξ t) x_e ≤ β * exp (-α * t) * dist x₀ x_e` for
all `t ≥ 0`. -/
def IsQuasiGloballyStableWith (f : (x : M) → TangentSpace I x) (x_e : M)
    (E_set : Set M) (α β : ℝ) : Prop :=
  IsEquilibriumPoint I f x_e ∧ E_set.Finite ∧ 0 ≤ α ∧ 0 < β ∧
    ∀ x₀ ∉ E_set, ∀ ξ : ℝ → M, ξ 0 = x₀ → IsMIntegralCurveOn ξ f (Ici 0) →
      ∀ t ≥ 0, dist (ξ t) x_e ≤ β * Real.exp (-α * t) * dist x₀ x_e

/-- Unfolding lemma for `IsQuasiGloballyStableWith`. -/
theorem isQuasiGloballyStableWith_def (f : (x : M) → TangentSpace I x) (x_e : M)
    (E_set : Set M) (α β : ℝ) :
    IsQuasiGloballyStableWith I f x_e E_set α β =
      (IsEquilibriumPoint I f x_e ∧ E_set.Finite ∧ 0 ≤ α ∧ 0 < β ∧
        ∀ x₀ ∉ E_set, ∀ ξ : ℝ → M, ξ 0 = x₀ → IsMIntegralCurveOn ξ f (Ici 0) →
          ∀ t ≥ 0, dist (ξ t) x_e ≤ β * Real.exp (-α * t) * dist x₀ x_e) := by
  rw [IsQuasiGloballyStableWith]

variable (I) in
/-- `x_e` is a (quasi-globally) stable equilibrium point of `f` if there exist a finite exceptional
set `E_set`, `α ≥ 0`, and `β > 0` witnessing `IsQuasiGloballyStableWith`. -/
def IsQuasiGloballyStable (f : (x : M) → TangentSpace I x) (x_e : M) : Prop :=
  ∃ E_set α β, IsQuasiGloballyStableWith I f x_e E_set α β

/-- Unfolding equivalence for `IsQuasiGloballyStable`. -/
@[simp]
theorem isQuasiGloballyStable_iff {f : (x : M) → TangentSpace I x} {x_e : M} :
    IsQuasiGloballyStable I f x_e ↔
      ∃ E_set α β, IsQuasiGloballyStableWith I f x_e E_set α β := by
  rw [IsQuasiGloballyStable]

variable (I) in
/-- `x_e` is `α`-exponentially stable (quasi-globally) if `0 < α` and there exist a finite
exceptional set `E_set` and overshoot `β > 0` witnessing `IsQuasiGloballyStableWith`. -/
def IsAlphaExpStable (f : (x : M) → TangentSpace I x) (x_e : M) (α : ℝ) : Prop :=
  0 < α ∧ ∃ E_set β, IsQuasiGloballyStableWith I f x_e E_set α β

/-- Unfolding equivalence for `IsAlphaExpStable`. -/
@[simp]
theorem isAlphaExpStable_iff {f : (x : M) → TangentSpace I x} {x_e : M} {α : ℝ} :
    IsAlphaExpStable I f x_e α ↔
      0 < α ∧ ∃ E_set β, IsQuasiGloballyStableWith I f x_e E_set α β := by
  rw [IsAlphaExpStable]

/-- `α`-exponential stability implies quasi-global stability. -/
theorem IsAlphaExpStable.isQuasiGloballyStable {f : (x : M) → TangentSpace I x} {x_e : M}
    {α : ℝ} (h : IsAlphaExpStable I f x_e α) :
    IsQuasiGloballyStable I f x_e := by
  rcases isAlphaExpStable_iff.mp h with ⟨_, E_set, β, hstab⟩
  exact isQuasiGloballyStable_iff.mpr ⟨E_set, α, β, hstab⟩

/-- Enlarging the finite exceptional set preserves `IsQuasiGloballyStableWith`. -/
theorem IsQuasiGloballyStableWith.mono_set {f : (x : M) → TangentSpace I x} {x_e : M}
    {E₁ E₂ : Set M} {α β : ℝ} (h : IsQuasiGloballyStableWith I f x_e E₁ α β)
    (hsub : E₁ ⊆ E₂) (hfin : E₂.Finite) :
    IsQuasiGloballyStableWith I f x_e E₂ α β := by
  rw [isQuasiGloballyStableWith_def] at h ⊢
  exact ⟨h.1, hfin, h.2.2.1, h.2.2.2.1, fun x₀ hx₀ ↦ h.2.2.2.2 x₀ (fun hx ↦ hx₀ (hsub hx))⟩

/-- Decreasing a nonnegative decay rate preserves `IsQuasiGloballyStableWith`. -/
theorem IsQuasiGloballyStableWith.mono_rate {f : (x : M) → TangentSpace I x} {x_e : M}
    {E_set : Set M} {α₁ α₂ β : ℝ} (h : IsQuasiGloballyStableWith I f x_e E_set α₁ β)
    (hα₂ : 0 ≤ α₂) (hle : α₂ ≤ α₁) :
    IsQuasiGloballyStableWith I f x_e E_set α₂ β := by
  rw [isQuasiGloballyStableWith_def] at h ⊢
  refine ⟨h.1, h.2.1, hα₂, h.2.2.2.1, fun x₀ hx₀ ξ h0 hξ t ht ↦ ?_⟩
  refine (h.2.2.2.2 x₀ hx₀ ξ h0 hξ t ht).trans ?_
  have h1 : Real.exp (-α₁ * t) ≤ Real.exp (-α₂ * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hβ : 0 ≤ β := h.2.2.2.1.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hβ) dist_nonneg

end StabilityDefinitions

/-! ### 4. Smoothed ReLU and sNMODE Architecture (Section 4.1) -/

section SmoothedRelu

/-- The piecewise-`C^1` smoothed ReLU activation `\sigma`:
`0` for `r ≤ 0`, `r^2 / 2` for `0 < r < 1`, and `r - 1/2` for `r ≥ 1`. -/
def smoothedRelu (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r < 1 then r ^ 2 / 2 else r - 1 / 2

/-- Unfolding lemma for `smoothedRelu`. -/
theorem smoothedRelu_def (r : ℝ) :
    smoothedRelu r = if r ≤ 0 then 0 else if r < 1 then r ^ 2 / 2 else r - 1 / 2 := by
  rw [smoothedRelu]

/-- `smoothedRelu r = 0` when `r ≤ 0`. -/
@[simp]
theorem smoothedRelu_of_nonpos {r : ℝ} (hr : r ≤ 0) : smoothedRelu r = 0 := by
  simp [smoothedRelu_def, hr]

/-- `smoothedRelu 0 = 0`. -/
theorem smoothedRelu_zero : smoothedRelu 0 = 0 :=
  smoothedRelu_of_nonpos le_rfl

/-- `smoothedRelu r = r ^ 2 / 2` on `(0, 1)`. -/
theorem smoothedRelu_of_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    smoothedRelu r = r ^ 2 / 2 := by
  simp [smoothedRelu_def, not_le.mpr hr0, hr1]

/-- `smoothedRelu r = r - 1 / 2` for `1 ≤ r`. -/
theorem smoothedRelu_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    smoothedRelu r = r - 1 / 2 := by
  have hr0 : ¬ r ≤ 0 := by linarith
  have hr1 : ¬ r < 1 := by linarith
  simp [smoothedRelu_def, hr0, hr1]

/-- `smoothedRelu` is everywhere nonnegative. -/
theorem smoothedRelu_nonneg (r : ℝ) : 0 ≤ smoothedRelu r := by
  by_cases h0 : r ≤ 0
  · simp [h0]
  · by_cases h1 : r < 1
    · rw [smoothedRelu_of_mem_Ioo (not_le.mp h0) h1]
      positivity
    · rw [smoothedRelu_of_one_le (not_lt.mp h1)]
      linarith [not_lt.mp h1]

/-- Global quadratic upper bound `\sigma(r) \le r^2 / 2` for all `r : ℝ`. -/
theorem smoothedRelu_le_half_sq (r : ℝ) : smoothedRelu r ≤ r ^ 2 / 2 := by
  by_cases h0 : r ≤ 0
  · rw [smoothedRelu_of_nonpos h0]
    positivity
  · by_cases h1 : r < 1
    · rw [smoothedRelu_of_mem_Ioo (not_le.mp h0) h1]
    · rw [smoothedRelu_of_one_le (not_lt.mp h1)]
      nlinarith

/-- Derivative of `smoothedRelu`: clamped linear ramp `max 0 (min 1 r)`. -/
def smoothedReluDeriv (r : ℝ) : ℝ :=
  max 0 (min 1 r)

/-- Unfolding lemma for `smoothedReluDeriv`. -/
theorem smoothedReluDeriv_def (r : ℝ) : smoothedReluDeriv r = max 0 (min 1 r) := by
  rw [smoothedReluDeriv]

/-- `smoothedReluDeriv` takes values in `[0, 1]`. -/
theorem smoothedReluDeriv_mem_Icc (r : ℝ) : smoothedReluDeriv r ∈ Icc 0 1 := by
  rw [smoothedReluDeriv_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_smoothedRelu_sub_taylor_le (r y : ℝ) :
    |smoothedRelu y - smoothedRelu r - (y - r) * smoothedReluDeriv r| ≤ (y - r) ^ 2 := by
  rcases le_or_gt r 0 with hr0 | hr0
  · have hsr : smoothedRelu r = 0 := smoothedRelu_of_nonpos hr0
    have hd : smoothedReluDeriv r = 0 := by
      rw [smoothedReluDeriv_def]
      exact max_eq_left ((min_le_right 1 r).trans hr0)
    rw [hsr, hd, mul_zero, sub_zero, sub_zero]
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [smoothedRelu_of_nonpos hy0, abs_zero]
      exact sq_nonneg _
    · rcases lt_or_ge y 1 with hy1 | hy1
      · rw [smoothedRelu_of_mem_Ioo hy0 hy1, abs_of_nonneg (by positivity)]
        nlinarith
      · rw [smoothedRelu_of_one_le hy1, abs_of_nonneg (by linarith)]
        nlinarith
  · rcases lt_or_ge r 1 with hr1 | hr1
    · have hsr : smoothedRelu r = r ^ 2 / 2 := smoothedRelu_of_mem_Ioo hr0 hr1
      have hd : smoothedReluDeriv r = r := by
        rw [smoothedReluDeriv_def, min_eq_right hr1.le, max_eq_right hr0.le]
      rw [hsr, hd]
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [smoothedRelu_of_nonpos hy0, abs_le]
        constructor <;> nlinarith
      · rcases lt_or_ge y 1 with hy1 | hy1
        · rw [smoothedRelu_of_mem_Ioo hy0 hy1, abs_le]
          constructor <;> nlinarith
        · rw [smoothedRelu_of_one_le hy1, abs_le]
          constructor <;> nlinarith
    · have hsr : smoothedRelu r = r - 1 / 2 := smoothedRelu_of_one_le hr1
      have hd : smoothedReluDeriv r = 1 := by
        rw [smoothedReluDeriv_def, min_eq_left hr1, max_eq_right zero_le_one]
      rw [hsr, hd, mul_one]
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [smoothedRelu_of_nonpos hy0, abs_le]
        constructor <;> nlinarith
      · rcases lt_or_ge y 1 with hy1 | hy1
        · rw [smoothedRelu_of_mem_Ioo hy0 hy1, abs_le]
          constructor <;> nlinarith
        · rw [smoothedRelu_of_one_le hy1, abs_le]
          constructor <;> nlinarith

/-- Explicit derivative of `smoothedRelu` everywhere on `ℝ`. -/
theorem hasDerivAt_smoothedRelu (r : ℝ) :
    HasDerivAt smoothedRelu (smoothedReluDeriv r) r := by
  rw [hasDerivAt_iff_tendsto]
  have hle : ∀ y : ℝ,
      ‖y - r‖⁻¹ * ‖smoothedRelu y - smoothedRelu r - (y - r) • smoothedReluDeriv r‖ ≤
        |y - r| := by
    intro y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    by_cases hy : y = r
    · subst hy
      simp
    · have hpos : 0 < |y - r| := abs_pos.mpr (sub_ne_zero.mpr hy)
      have hsq : |smoothedRelu y - smoothedRelu r - (y - r) * smoothedReluDeriv r| ≤
          |y - r| * |y - r| := by
        simpa only [← sq, sq_abs] using abs_smoothedRelu_sub_taylor_le r y
      calc |y - r|⁻¹ * |smoothedRelu y - smoothedRelu r - (y - r) * smoothedReluDeriv r|
          ≤ |y - r|⁻¹ * (|y - r| * |y - r|) :=
            mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hpos.le)
        _ = |y - r| := by field_simp [hpos.ne']
  have hnonneg : ∀ y : ℝ,
      0 ≤ ‖y - r‖⁻¹ * ‖smoothedRelu y - smoothedRelu r - (y - r) • smoothedReluDeriv r‖ :=
    fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  have htend : Filter.Tendsto (fun y : ℝ ↦ |y - r|) (𝓝 r) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ |y - r|) := by fun_prop
    simpa only [sub_self, abs_zero] using hcont.tendsto r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend hnonneg hle

/-- `smoothedRelu` is everywhere differentiable on `ℝ`. -/
theorem differentiable_smoothedRelu : Differentiable ℝ smoothedRelu :=
  fun r ↦ (hasDerivAt_smoothedRelu r).differentiableAt

/-- `smoothedReluDeriv` is continuous on `ℝ`. -/
theorem continuous_smoothedReluDeriv : Continuous smoothedReluDeriv := by
  have h : smoothedReluDeriv = fun r ↦ max 0 (min 1 r) := funext smoothedReluDeriv_def
  rw [h]
  fun_prop

/-- `smoothedRelu` is `C^1` on `ℝ`. -/
theorem contDiff_one_smoothedRelu : ContDiff ℝ 1 smoothedRelu := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_smoothedRelu, ?_⟩
  have h : deriv smoothedRelu = smoothedReluDeriv :=
    funext fun r ↦ (hasDerivAt_smoothedRelu r).deriv
  rw [h]
  exact continuous_smoothedReluDeriv

/-- `smoothedRelu` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_smoothedRelu : LipschitzWith 1 smoothedRelu := by
  apply lipschitzWith_of_nnNorm_deriv_le differentiable_smoothedRelu
  intro r
  rw [(hasDerivAt_smoothedRelu r).deriv]
  have hm := smoothedReluDeriv_mem_Icc r
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hm.1]
  simpa using hm.2

/-- `smoothedRelu` is monotone nondecreasing on `ℝ`. -/
theorem smoothedRelu_mono : Monotone smoothedRelu := by
  apply monotone_of_deriv_nonneg differentiable_smoothedRelu
  intro r
  rw [(hasDerivAt_smoothedRelu r).deriv]
  exact (smoothedReluDeriv_mem_Icc r).1

/-- `smoothedRelu` satisfies `|smoothedRelu r| ≤ |r|`. -/
theorem abs_smoothedRelu_le_abs (r : ℝ) : |smoothedRelu r| ≤ |r| := by
  have h := lipschitzWith_smoothedRelu.dist_le_mul r 0
  simpa [Real.dist_eq, smoothedRelu_zero] using h

end SmoothedRelu

/-! ### 5. sNMODE Architecture: Base Field, Lyapunov Candidate, Stable Field -/

section BaseField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E_amb : Type*} [NormedAddCommGroup E_amb] [InnerProductSpace ℝ E_amb]

variable (I) in
/-- The sNMODE base vector field:
`g(x) = \mathrm{projt}_x(h(\iota(x)) - h(\iota(x_e)))`. -/
def baseVectorField (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (x_e : M) (x : M) : TangentSpace I x :=
  ambientTangentProj I ι hι x (h (ι x) - h (ι x_e))

/-- Unfolding lemma for `baseVectorField`. -/
theorem baseVectorField_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (x_e : M) (x : M) :
    baseVectorField I ι hι h x_e x =
      ambientTangentProj I ι hι x (h (ι x) - h (ι x_e)) := by
  rw [baseVectorField]

/-- `x_e` is automatically an equilibrium point of `baseVectorField`: `g(x_e) = 0`. -/
@[simp]
theorem baseVectorField_self (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (x_e : M) :
    baseVectorField I ι hι h x_e x_e = 0 := by
  simp [baseVectorField_def]

end BaseField

section FeatureLift

variable {E_amb E_feat : Type*}

/-- The invertible feature map `F(x) = (H(x), x)` valued in the Euclidean `L^2` product
`WithLp 2 (E_feat × E_amb)`. -/
def featureLift (H_net : E_amb → E_feat) (x : E_amb) : WithLp 2 (E_feat × E_amb) :=
  WithLp.toLp 2 (H_net x, x)

/-- Unfolding lemma for `featureLift`. -/
theorem featureLift_def (H_net : E_amb → E_feat) (x : E_amb) :
    featureLift H_net x = WithLp.toLp 2 (H_net x, x) := by
  rw [featureLift]

/-- `featureLift` is always injective because its second component recovers `x`. -/
theorem injective_featureLift (H_net : E_amb → E_feat) :
    Function.Injective (featureLift H_net) := by
  intro x y hxy
  have hpair := congrArg WithLp.ofLp hxy
  rw [featureLift_def, featureLift_def] at hpair
  exact congrArg Prod.snd hpair

/-- If `H_net` is `L_H`-Lipschitz, then `featureLift H_net` is `√(L_H^2 + 1)`-Lipschitz. -/
theorem lipschitzWith_featureLift [SeminormedAddCommGroup E_amb] [SeminormedAddCommGroup E_feat]
    {H_net : E_amb → E_feat} {L_H : ℝ≥0} (hH : LipschitzWith L_H H_net) :
    LipschitzWith (Real.toNNReal (Real.sqrt ((L_H : ℝ) ^ 2 + 1))) (featureLift H_net) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h1 : dist (H_net x) (H_net y) ≤ (L_H : ℝ) * dist x y := hH.dist_le_mul x y
  have hprod : dist (featureLift H_net x) (featureLift H_net y) =
      Real.sqrt (dist (H_net x) (H_net y) ^ 2 + dist x y ^ 2) := by
    simp [featureLift_def, WithLp.prod_dist_eq_of_L2]
  rw [hprod, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsq : dist (H_net x) (H_net y) ^ 2 + dist x y ^ 2 ≤
      ((L_H : ℝ) ^ 2 + 1) * dist x y ^ 2 := by
    nlinarith [mul_self_le_mul_self dist_nonneg h1]
  calc Real.sqrt (dist (H_net x) (H_net y) ^ 2 + dist x y ^ 2)
      ≤ Real.sqrt (((L_H : ℝ) ^ 2 + 1) * dist x y ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((L_H : ℝ) ^ 2 + 1) * Real.sqrt (dist x y ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt ((L_H : ℝ) ^ 2 + 1) * dist x y := by
        rw [Real.sqrt_sq dist_nonneg]

end FeatureLift

section LyapunovCandidate

variable {M E_amb E' : Type*}

/-- The sNMODE candidate Lyapunov function:
`V(x) = \sigma(C(F(\iota(x))) - C(F(\iota(x_e)))) + \varepsilon d_\mathcal{M}(x, x_e)^2`. -/
def lyapunovCandidate [PseudoMetricSpace M] (ι : M → E_amb) (F : E_amb → E') (C : E' → ℝ)
    (ε : ℝ) (x_e x : M) : ℝ :=
  smoothedRelu (C (F (ι x)) - C (F (ι x_e))) + ε * dist x x_e ^ 2

/-- Unfolding lemma for `lyapunovCandidate`. -/
theorem lyapunovCandidate_def [PseudoMetricSpace M] (ι : M → E_amb) (F : E_amb → E')
    (C : E' → ℝ) (ε : ℝ) (x_e x : M) :
    lyapunovCandidate ι F C ε x_e x =
      smoothedRelu (C (F (ι x)) - C (F (ι x_e))) + ε * dist x x_e ^ 2 := by
  rw [lyapunovCandidate]

/-- `lyapunovCandidate` vanishes at the equilibrium point `x_e`. -/
@[simp]
theorem lyapunovCandidate_self [PseudoMetricSpace M] (ι : M → E_amb) (F : E_amb → E')
    (C : E' → ℝ) (ε : ℝ) (x_e : M) :
    lyapunovCandidate ι F C ε x_e x_e = 0 := by
  simp [lyapunovCandidate_def]

/-- `lyapunovCandidate` is everywhere nonnegative when `0 ≤ ε`. -/
theorem lyapunovCandidate_nonneg [PseudoMetricSpace M] (ι : M → E_amb) (F : E_amb → E')
    (C : E' → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x_e x : M) :
    0 ≤ lyapunovCandidate ι F C ε x_e x := by
  rw [lyapunovCandidate_def]
  have hs := smoothedRelu_nonneg (C (F (ι x)) - C (F (ι x_e)))
  positivity

/-- Lower quadratic bound `ε * d(x, x_e)^2 ≤ V(x)`. -/
theorem mul_dist_sq_le_lyapunovCandidate [PseudoMetricSpace M] (ι : M → E_amb) (F : E_amb → E')
    (C : E' → ℝ) (ε : ℝ) (x_e x : M) :
    ε * dist x x_e ^ 2 ≤ lyapunovCandidate ι F C ε x_e x := by
  rw [lyapunovCandidate_def]
  linarith [smoothedRelu_nonneg (C (F (ι x)) - C (F (ι x_e)))]

/-- Strict positivity of `lyapunovCandidate` away from `x_e` when `0 < ε` on a `MetricSpace`. -/
theorem lyapunovCandidate_pos {M' : Type*} [MetricSpace M']
    (ι : M' → E_amb) (F : E_amb → E') (C : E' → ℝ)
    {ε : ℝ} (hε : 0 < ε) {x_e x : M'} (hx : x ≠ x_e) :
    0 < lyapunovCandidate ι F C ε x_e x := by
  have hdist : 0 < dist x x_e := dist_pos.mpr hx
  have hlo := mul_dist_sq_le_lyapunovCandidate ι F C ε x_e x
  have hpos : 0 < ε * dist x x_e ^ 2 := by positivity
  linarith

/-- Upper quadratic bound `V(x) ≤ c₂ * d(x, x_e)^2` with
`c₂ = (1/2) * (L_C * L_F * L_ι)^2 + ε` whenever `F`, `C`, and `ι` are Lipschitz. -/
theorem lyapunovCandidate_le_mul_dist_sq [PseudoMetricSpace M] [PseudoMetricSpace E_amb]
    [PseudoMetricSpace E'] {ι : M → E_amb} {F : E_amb → E'} {C : E' → ℝ}
    {L_ι L_F L_C : ℝ≥0} (hι : LipschitzWith L_ι ι) (hF : LipschitzWith L_F F)
    (hC : LipschitzWith L_C C) (ε : ℝ) (x_e x : M) :
    lyapunovCandidate ι F C ε x_e x ≤
      ((1 / 2 : ℝ) * ((L_C : ℝ) * L_F * L_ι) ^ 2 + ε) * dist x x_e ^ 2 := by
  rw [lyapunovCandidate_def]
  have h1 : |C (F (ι x)) - C (F (ι x_e))| ≤ (L_C : ℝ) * L_F * L_ι * dist x x_e := by
    have hc := hC.dist_le_mul (F (ι x)) (F (ι x_e))
    have hf := hF.dist_le_mul (ι x) (ι x_e)
    have hi := hι.dist_le_mul x x_e
    rw [Real.dist_eq] at hc
    calc |C (F (ι x)) - C (F (ι x_e))|
        ≤ (L_C : ℝ) * dist (F (ι x)) (F (ι x_e)) := hc
      _ ≤ (L_C : ℝ) * ((L_F : ℝ) * dist (ι x) (ι x_e)) :=
          mul_le_mul_of_nonneg_left hf L_C.coe_nonneg
      _ ≤ (L_C : ℝ) * ((L_F : ℝ) * ((L_ι : ℝ) * dist x x_e)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi L_F.coe_nonneg) L_C.coe_nonneg
      _ = (L_C : ℝ) * L_F * L_ι * dist x x_e := by ring
  have hsig : smoothedRelu (C (F (ι x)) - C (F (ι x_e))) ≤
      (1 / 2 : ℝ) * ((L_C : ℝ) * L_F * L_ι) ^ 2 * dist x x_e ^ 2 := by
    calc smoothedRelu (C (F (ι x)) - C (F (ι x_e)))
        ≤ (C (F (ι x)) - C (F (ι x_e))) ^ 2 / 2 := smoothedRelu_le_half_sq _
      _ = |C (F (ι x)) - C (F (ι x_e))| ^ 2 / 2 := by rw [sq_abs]
      _ ≤ ((L_C : ℝ) * L_F * L_ι * dist x x_e) ^ 2 / 2 := by
          have hsq : |C (F (ι x)) - C (F (ι x_e))| ^ 2 ≤
              ((L_C : ℝ) * L_F * L_ι * dist x x_e) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          linarith
      _ = (1 / 2 : ℝ) * ((L_C : ℝ) * L_F * L_ι) ^ 2 * dist x x_e ^ 2 := by ring
  linarith

end LyapunovCandidate

section StableVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The Lyapunov-projected stable NMODE vector field:
`f(x) = g(x) - \nabla_x^\mathcal{M} V(x) \cdot \mathrm{ReLU}(\mathcal{L}_g V(x) + \alpha V(x))`
divided by `\|\nabla_x^\mathcal{M} V(x)\|_x^2` outside the singular locus `E_sing`, and `0` on
`E_sing`. Lean's division by zero (`_/0 = 0`) matches the `0 \cdot x / 0 = 0` convention
when `\nabla_x^\mathcal{M} V(x) = 0`. -/
def stableVectorField (g : (x : M) → TangentSpace I x) (V : M → ℝ) (α : ℝ)
    (E_sing : Set M) [DecidablePred (· ∈ E_sing)] (x : M) : TangentSpace I x :=
  if x ∈ E_sing then 0
  else g x -
    (max 0 (lieDeriv I g V x + α * V x) / ‖TauCeti.Manifold.mgradient I V x‖ ^ 2) •
      TauCeti.Manifold.mgradient I V x

/-- Unfolding lemma for `stableVectorField`. -/
theorem stableVectorField_def (g : (x : M) → TangentSpace I x) (V : M → ℝ) (α : ℝ)
    (E_sing : Set M) [DecidablePred (· ∈ E_sing)] (x : M) :
    stableVectorField I g V α E_sing x =
      if x ∈ E_sing then 0
      else g x -
        (max 0 (lieDeriv I g V x + α * V x) / ‖TauCeti.Manifold.mgradient I V x‖ ^ 2) •
          TauCeti.Manifold.mgradient I V x := by
  rw [stableVectorField]

/-- Evaluation of `stableVectorField` off the singular locus `E_sing`. -/
theorem stableVectorField_of_notMem {g : (x : M) → TangentSpace I x} {V : M → ℝ} {α : ℝ}
    {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x : M} (hx : x ∉ E_sing) :
    stableVectorField I g V α E_sing x =
      g x -
        (max 0 (lieDeriv I g V x + α * V x) / ‖TauCeti.Manifold.mgradient I V x‖ ^ 2) •
          TauCeti.Manifold.mgradient I V x := by
  simp [stableVectorField_def, hx]

/-- Evaluation of `stableVectorField` on the singular locus `E_sing`. -/
theorem stableVectorField_of_mem {g : (x : M) → TangentSpace I x} {V : M → ℝ} {α : ℝ}
    {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x : M} (hx : x ∈ E_sing) :
    stableVectorField I g V α E_sing x = 0 := by
  simp [stableVectorField_def, hx]

end StableVectorField

end Papers.arxiv_2510_05707
