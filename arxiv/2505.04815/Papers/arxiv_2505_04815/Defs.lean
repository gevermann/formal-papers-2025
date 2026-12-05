module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Duan, Yi Guo, Jack Yang, Ming Yin,
   "Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping",
   arXiv:2505.04815 (v1), https://arxiv.org/abs/2505.04815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousJet
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Core Definitions for Symmetric Dynamical Systems and Convergent Cross Mapping

Core mathematical definitions and equational APIs for the formalization of
"Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping"
(`arXiv:2505.04815v1`), developed under standard Lean axioms.

## Main declarations

* `IsAttractingSet`, `IsAttractor`: attracting sets and minimal attractors for real-time flows.
* `flowDiffMap`, `delayMap`, `discreteDelayMap`, `delayMap_eq_discreteDelayMap`: differential
  coordinate maps, continuous-time delay-coordinate maps, and discrete delay-coordinate maps.
* `iteratedLieDeriv_clm_eq_autonomousJet`, `observabilityMatrix`: nonlinear observability matrices
  and autonomous-jet / scalar-scaling bridges built on the canonical `Dynamics.lieDeriv`,
  `Dynamics.iteratedLieDeriv`, and `Dynamics.normalOutputCoord` carriers from
  `PaperLib.Optimization.FeedbackLinearization.Basic`.
* `IsLinearEquivariant`, `IsFlowEquivariant`, `HasParity`, `HasEvenParity`, `HasOddParity`,
  `rotPiLast`, `rotPiZ`, `inversionMap`, `IsInversionSymmetric`, `IsFundamentalDomain`:
  equivariance, parity, order-two rotations, spatial inversion, and two-fold fundamental domains.
* `companionVectorField`: canonical companion vector field on reconstructed shadow coordinates.
* `ccmUnnormWeight`, `ccmWeight`, `ccmEstimate`: locally weighted simplex weights and estimator
  for convergent cross mapping.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace Papers.arxiv_2505_04815

/-! ### 1. Attracting Sets and Attractors -/

section Attractors

variable {X : Type*} [MetricSpace X]

/-- A nonempty closed forward-invariant subset `A` of a metric space `X` that attracts every point
in some open neighborhood `U ⊇ A` under the real-time flow `ψ`. -/
def IsAttractingSet (ψ : Flow ℝ X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ IsForwardInvariant ψ A ∧
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
      ∀ x₀ ∈ U, Tendsto (fun t : ℝ ↦ Metric.infDist (ψ t x₀) A) atTop (𝓝 0)

theorem isAttractingSet_def (ψ : Flow ℝ X) (A : Set X) :
    IsAttractingSet ψ A ↔
      A.Nonempty ∧ IsClosed A ∧ IsForwardInvariant ψ A ∧
        ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
          ∀ x₀ ∈ U, Tendsto (fun t : ℝ ↦ Metric.infDist (ψ t x₀) A) atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem isAttractingSet_iff (ψ : Flow ℝ X) (A : Set X) :
    IsAttractingSet ψ A ↔
      A.Nonempty ∧ IsClosed A ∧ IsForwardInvariant ψ A ∧
        ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
          ∀ x₀ ∈ U, Tendsto (fun t : ℝ ↦ Metric.infDist (ψ t x₀) A) atTop (𝓝 0) :=
  Iff.rfl

theorem IsAttractingSet.nonempty {ψ : Flow ℝ X} {A : Set X} (h : IsAttractingSet ψ A) :
    A.Nonempty := h.1

theorem IsAttractingSet.isClosed {ψ : Flow ℝ X} {A : Set X} (h : IsAttractingSet ψ A) :
    IsClosed A := h.2.1

theorem IsAttractingSet.isForwardInvariant {ψ : Flow ℝ X} {A : Set X} (h : IsAttractingSet ψ A) :
    IsForwardInvariant ψ A := h.2.2.1

theorem IsAttractingSet.exists_basin {ψ : Flow ℝ X} {A : Set X} (h : IsAttractingSet ψ A) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
      ∀ x₀ ∈ U, Tendsto (fun t : ℝ ↦ Metric.infDist (ψ t x₀) A) atTop (𝓝 0) := h.2.2.2

/-- A minimal attracting set for the real-time flow `ψ`: an attracting set containing no proper
attracting subset. -/
def IsAttractor (ψ : Flow ℝ X) (A : Set X) : Prop :=
  IsAttractingSet ψ A ∧ ∀ B : Set X, B ⊆ A → IsAttractingSet ψ B → B = A

theorem isAttractor_def (ψ : Flow ℝ X) (A : Set X) :
    IsAttractor ψ A ↔
      IsAttractingSet ψ A ∧ ∀ B : Set X, B ⊆ A → IsAttractingSet ψ B → B = A :=
  Iff.rfl

@[simp]
theorem isAttractor_iff (ψ : Flow ℝ X) (A : Set X) :
    IsAttractor ψ A ↔
      IsAttractingSet ψ A ∧ ∀ B : Set X, B ⊆ A → IsAttractingSet ψ B → B = A :=
  Iff.rfl

theorem IsAttractor.isAttractingSet {ψ : Flow ℝ X} {A : Set X} (h : IsAttractor ψ A) :
    IsAttractingSet ψ A := h.1

theorem IsAttractor.nonempty {ψ : Flow ℝ X} {A : Set X} (h : IsAttractor ψ A) :
    A.Nonempty := h.1.nonempty

theorem IsAttractor.isClosed {ψ : Flow ℝ X} {A : Set X} (h : IsAttractor ψ A) :
    IsClosed A := h.1.isClosed

theorem IsAttractor.isForwardInvariant {ψ : Flow ℝ X} {A : Set X} (h : IsAttractor ψ A) :
    IsForwardInvariant ψ A := h.1.isForwardInvariant

theorem IsAttractor.exists_basin {ψ : Flow ℝ X} {A : Set X} (h : IsAttractor ψ A) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
      ∀ x₀ ∈ U, Tendsto (fun t : ℝ ↦ Metric.infDist (ψ t x₀) A) atTop (𝓝 0) := h.1.exists_basin

theorem IsAttractor.minimal {ψ : Flow ℝ X} {A : Set X} (h : IsAttractor ψ A)
    {B : Set X} (hBA : B ⊆ A) (hB : IsAttractingSet ψ B) : B = A := h.2 B hBA hB

end Attractors

/-! ### 2. Differential and Delay-Coordinate Mappings -/

section CoordinateMaps

/-- The `m`-dimensional differential coordinate map of a real-time flow `ψ` and scalar
observable `h`, sending `x` to `(h(x), d/dt|_0 h(ψ_t(x)), ..., d^{m-1}/dt^{m-1}|_0 h(ψ_t(x)))`. -/
noncomputable def flowDiffMap {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (m : ℕ) (x : X) : Fin m → ℝ :=
  fun k ↦ iteratedDeriv k.1 (fun t ↦ h (ψ t x)) 0

theorem flowDiffMap_def {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (m : ℕ) :
    flowDiffMap ψ h m = fun x k ↦ iteratedDeriv k.1 (fun t ↦ h (ψ t x)) 0 := (rfl)

@[simp]
theorem flowDiffMap_apply {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (m : ℕ) (x : X) (k : Fin m) :
    flowDiffMap ψ h m x k = iteratedDeriv k.1 (fun t ↦ h (ψ t x)) 0 := (rfl)

theorem flowDiffMap_zero_coord {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) {m : ℕ} (hm : 0 < m) (x : X) :
    flowDiffMap ψ h m x ⟨0, hm⟩ = h x := by
  simp [iteratedDeriv_zero, Flow.map_zero_apply]

/-- The `m`-dimensional delay-coordinate map of a real-time flow `ψ`, observable `h`, and lag `τ`,
sending `x` to `(h(x), h(ψ_{-τ}(x)), ..., h(ψ_{-(m-1)τ}(x)))`. -/
def delayMap {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (τ : ℝ) (m : ℕ) (x : X) : Fin m → ℝ :=
  fun k ↦ h (ψ (-(k.1 : ℝ) * τ) x)

theorem delayMap_def {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (τ : ℝ) (m : ℕ) :
    delayMap ψ h τ m = fun x k ↦ h (ψ (-(k.1 : ℝ) * τ) x) := (rfl)

@[simp]
theorem delayMap_apply {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (τ : ℝ) (m : ℕ) (x : X) (k : Fin m) :
    delayMap ψ h τ m x k = h (ψ (-(k.1 : ℝ) * τ) x) := (rfl)

theorem delayMap_zero_coord {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (τ : ℝ) {m : ℕ} (hm : 0 < m) (x : X) :
    delayMap ψ h τ m x ⟨0, hm⟩ = h x := by
  simp [Flow.map_zero_apply]

theorem continuous_delayMap {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) {h : X → ℝ} (hh : Continuous h) (τ : ℝ) (m : ℕ) :
    Continuous (delayMap ψ h τ m) := by
  rw [delayMap_def]
  exact continuous_pi fun k ↦ hh.comp (ψ.continuous_toFun _)

/-- The `m`-dimensional discrete delay-coordinate map of an invertible evolution map `ξ` and
observable `h`, sending `x` to `(h(x), h(ξ⁻¹(x)), ..., h(ξ^{-(m-1)}(x)))`. -/
def discreteDelayMap {X : Type*} (ξ : X ≃ X) (h : X → ℝ) (m : ℕ) (x : X) : Fin m → ℝ :=
  fun k ↦ h ((ξ.symm)^[k.1] x)

theorem discreteDelayMap_def {X : Type*} (ξ : X ≃ X) (h : X → ℝ) (m : ℕ) :
    discreteDelayMap ξ h m = fun x k ↦ h ((ξ.symm)^[k.1] x) := (rfl)

@[simp]
theorem discreteDelayMap_apply {X : Type*} (ξ : X ≃ X) (h : X → ℝ) (m : ℕ) (x : X) (k : Fin m) :
    discreteDelayMap ξ h m x k = h ((ξ.symm)^[k.1] x) := (rfl)

private theorem toHomeomorph_symm_iterate {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (τ : ℝ) (n : ℕ) (x : X) :
    ((ψ.toHomeomorph τ).toEquiv.symm)^[n] x = ψ (-(n : ℝ) * τ) x := by
  induction n with
  | zero => simp [Flow.map_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change ψ (-τ) (ψ (-(n : ℝ) * τ) x) = ψ (-((n + 1 : ℕ) : ℝ) * τ) x
    rw [← ψ.map_add]
    congr 1
    push_cast
    ring

theorem delayMap_eq_discreteDelayMap {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (τ : ℝ) (m : ℕ) :
    delayMap ψ h τ m = discreteDelayMap (ψ.toHomeomorph τ).toEquiv h m := by
  funext x k
  rw [delayMap_apply, discreteDelayMap_apply, toHomeomorph_symm_iterate]

end CoordinateMaps

/-! ### 3. Iterated Lie Derivative Bridges and Observability Matrix -/

section LieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedLieDeriv_smul (v : E → E) (c : ℝ) (h : E → ℝ) (k : ℕ) (x : E) :
    Dynamics.iteratedLieDeriv v k (fun y ↦ c * h y) x = c * Dynamics.iteratedLieDeriv v k h x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.iteratedLieDeriv_succ, Dynamics.iteratedLieDeriv_succ]
    have hfun : Dynamics.iteratedLieDeriv v k (fun y ↦ c * h y) =
        fun y ↦ c * Dynamics.iteratedLieDeriv v k h y := funext ih
    rw [hfun, Dynamics.lieDeriv_fun_const_mul]

private lemma iteratedLieDeriv_neg (v : E → E) (h : E → ℝ) (k : ℕ) (x : E) :
    Dynamics.iteratedLieDeriv v k (fun y ↦ -h y) x = -Dynamics.iteratedLieDeriv v k h x := by
  simpa only [neg_one_mul] using iteratedLieDeriv_smul v (-1) h k x

theorem iteratedLieDeriv_clm_eq_autonomousJet {v : E → E} {k : ℕ}
    (hv : ∀ j < k, Differentiable ℝ (ODE.autonomousJet v j)) (L : E →L[ℝ] ℝ) (x : E) :
    Dynamics.iteratedLieDeriv v k (fun y ↦ L y) x = L (ODE.autonomousJet v k x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : Dynamics.iteratedLieDeriv v k (fun y ↦ L y) =
        fun y ↦ L (ODE.autonomousJet v k y) :=
      funext fun y ↦ ih (fun j hj ↦ hv j (Nat.lt_succ_of_lt hj)) y
    rw [Dynamics.iteratedLieDeriv_succ, hfun, Dynamics.lieDeriv_def]
    have hcomp : HasFDerivAt (fun y ↦ L (ODE.autonomousJet v k y))
        (L.comp (fderiv ℝ (ODE.autonomousJet v k) x)) x :=
      L.hasFDerivAt.comp x (hv k (Nat.lt_succ_self k) x).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ODE.autonomousJet_succ]

theorem normalOutputCoord_smul (v : E → E) (c : ℝ) (h : E → ℝ) (m : ℕ) (x : E) :
    Dynamics.normalOutputCoord v (fun y ↦ c * h y) m x =
      c • Dynamics.normalOutputCoord v h m x := by
  ext k
  rw [Dynamics.normalOutputCoord_def, Pi.smul_apply, smul_eq_mul,
    Dynamics.normalOutputCoord_def, iteratedLieDeriv_smul]

theorem normalOutputCoord_neg (v : E → E) (h : E → ℝ) (m : ℕ) (x : E) :
    Dynamics.normalOutputCoord v (fun y ↦ -h y) m x = -Dynamics.normalOutputCoord v h m x := by
  ext k
  rw [Dynamics.normalOutputCoord_def, Pi.neg_apply,
    Dynamics.normalOutputCoord_def, iteratedLieDeriv_neg]

/-- The `m × m` observability matrix of a vector field `v` and scalar observable `h` at `x`,
whose `(i, j)`-th entry is the `j`-th partial derivative of `L_v^i h` at `x`. -/
noncomputable def observabilityMatrix {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (Dynamics.iteratedLieDeriv v i.1 h) x (Pi.single j 1)

theorem observabilityMatrix_def {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    observabilityMatrix v h x =
      Matrix.of fun i j ↦ fderiv ℝ (Dynamics.iteratedLieDeriv v i.1 h) x (Pi.single j 1) := (rfl)

@[simp]
theorem observabilityMatrix_apply {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i j : Fin m) :
    observabilityMatrix v h x i j =
      fderiv ℝ (Dynamics.iteratedLieDeriv v i.1 h) x (Pi.single j 1) := (rfl)

theorem observabilityMatrix_eq_coordDeriv {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i j : Fin m) :
    observabilityMatrix v h x i j =
      MultiIndex.coordDeriv ℝ j (Dynamics.iteratedLieDeriv v i.1 h) x := by
  rw [observabilityMatrix_apply, MultiIndex.coordDeriv_apply]

theorem observabilityMatrix_mulVec {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (x w : Fin m → ℝ) (i : Fin m) :
    (observabilityMatrix v h x).mulVec w i =
      fderiv ℝ (Dynamics.iteratedLieDeriv v i.1 h) x w := by
  rw [Matrix.mulVec, dotProduct, ODE.fderiv_apply_eq_sum_coordDeriv_real]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [observabilityMatrix_eq_coordDeriv]

end LieDeriv

/-! ### 4. Equivariance, Parity, Cyclic Symmetries, Inversion, and Fundamental Domains -/

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector field `v` on `E` is linearly equivariant under a continuous linear equivalence `L`
when `L (v x) = v (L x)` for every `x`. -/
def IsLinearEquivariant (L : E ≃L[ℝ] E) (v : E → E) : Prop :=
  ∀ x, L (v x) = v (L x)

theorem isLinearEquivariant_def (L : E ≃L[ℝ] E) (v : E → E) :
    IsLinearEquivariant L v ↔ ∀ x, L (v x) = v (L x) := Iff.rfl

@[simp]
theorem isLinearEquivariant_iff (L : E ≃L[ℝ] E) (v : E → E) :
    IsLinearEquivariant L v ↔ ∀ x, L (v x) = v (L x) := Iff.rfl

theorem IsLinearEquivariant.id (v : E → E) :
    IsLinearEquivariant (ContinuousLinearEquiv.refl ℝ E) v := fun _ ↦ rfl

theorem IsLinearEquivariant.comp {L₁ L₂ : E ≃L[ℝ] E} {v : E → E}
    (h₁ : IsLinearEquivariant L₁ v) (h₂ : IsLinearEquivariant L₂ v) :
    IsLinearEquivariant (L₂.trans L₁) v := fun x ↦ by
  simp only [ContinuousLinearEquiv.trans_apply, h₂ x, h₁ (L₂ x)]

theorem IsLinearEquivariant.symm {L : E ≃L[ℝ] E} {v : E → E}
    (h : IsLinearEquivariant L v) : IsLinearEquivariant L.symm v := fun x ↦ by
  apply L.injective
  simp [h (L.symm x)]

/-- A real-time flow `ψ` is equivariant under a transformation `g` when `g` commutes with `ψ t`
for every time `t : ℝ`. -/
def IsFlowEquivariant {X : Type*} [TopologicalSpace X] (g : X → X) (ψ : Flow ℝ X) : Prop :=
  ∀ t x, g (ψ t x) = ψ t (g x)

theorem isFlowEquivariant_def {X : Type*} [TopologicalSpace X] (g : X → X) (ψ : Flow ℝ X) :
    IsFlowEquivariant g ψ ↔ ∀ t x, g (ψ t x) = ψ t (g x) := Iff.rfl

@[simp]
theorem isFlowEquivariant_iff {X : Type*} [TopologicalSpace X] (g : X → X) (ψ : Flow ℝ X) :
    IsFlowEquivariant g ψ ↔ ∀ t x, g (ψ t x) = ψ t (g x) := Iff.rfl

theorem IsFlowEquivariant.id {X : Type*} [TopologicalSpace X] (ψ : Flow ℝ X) :
    IsFlowEquivariant (fun x : X ↦ x) ψ := fun _ _ ↦ rfl

theorem IsFlowEquivariant.comp {X : Type*} [TopologicalSpace X] {g₁ g₂ : X → X} {ψ : Flow ℝ X}
    (h₁ : IsFlowEquivariant g₁ ψ) (h₂ : IsFlowEquivariant g₂ ψ) :
    IsFlowEquivariant (g₁ ∘ g₂) ψ := fun t x ↦ by
  simp only [Function.comp_apply, h₂ t x, h₁ t (g₂ x)]

/-- A scalar observable `u` has parity `ε` under a transformation `g` when `u (g x) = ε * u x`
for every `x`. -/
def HasParity {X : Type*} (g : X → X) (ε : ℝ) (u : X → ℝ) : Prop :=
  ∀ x, u (g x) = ε * u x

theorem hasParity_def {X : Type*} (g : X → X) (ε : ℝ) (u : X → ℝ) :
    HasParity g ε u ↔ ∀ x, u (g x) = ε * u x := Iff.rfl

@[simp]
theorem hasParity_iff {X : Type*} (g : X → X) (ε : ℝ) (u : X → ℝ) :
    HasParity g ε u ↔ ∀ x, u (g x) = ε * u x := Iff.rfl

/-- A scalar observable `u` has even parity under `g` when it has parity `1`, i.e.,
`u (g x) = u x`. -/
def HasEvenParity {X : Type*} (g : X → X) (u : X → ℝ) : Prop :=
  HasParity g 1 u

theorem hasEvenParity_def {X : Type*} (g : X → X) (u : X → ℝ) :
    HasEvenParity g u ↔ HasParity g 1 u := Iff.rfl

@[simp]
theorem hasEvenParity_iff {X : Type*} (g : X → X) (u : X → ℝ) :
    HasEvenParity g u ↔ ∀ x, u (g x) = u x := by simp [hasEvenParity_def]

theorem hasEvenParity_iff_apply {X : Type*} (g : X → X) (u : X → ℝ) :
    HasEvenParity g u ↔ ∀ x, u (g x) = u x := hasEvenParity_iff g u

theorem HasEvenParity.hasParity {X : Type*} {g : X → X} {u : X → ℝ}
    (h : HasEvenParity g u) : HasParity g 1 u := h

/-- A scalar observable `u` has odd parity under `g` when it has parity `-1`, i.e.,
`u (g x) = -u x`. -/
def HasOddParity {X : Type*} (g : X → X) (u : X → ℝ) : Prop :=
  HasParity g (-1) u

theorem hasOddParity_def {X : Type*} (g : X → X) (u : X → ℝ) :
    HasOddParity g u ↔ HasParity g (-1) u := Iff.rfl

@[simp]
theorem hasOddParity_iff {X : Type*} (g : X → X) (u : X → ℝ) :
    HasOddParity g u ↔ ∀ x, u (g x) = -u x := by simp [hasOddParity_def]

theorem hasOddParity_iff_apply {X : Type*} (g : X → X) (u : X → ℝ) :
    HasOddParity g u ↔ ∀ x, u (g x) = -u x := hasOddParity_iff g u

theorem HasOddParity.hasParity {X : Type*} {g : X → X} {u : X → ℝ}
    (h : HasOddParity g u) : HasParity g (-1) u := h

/-- The order-two linear involution on `ℝ^{n+1}` that fixes the last coordinate and negates all
earlier coordinates, modeling the rotation `R_{x_{n+1}}(π)`. -/
def rotPiLast (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) where
  toFun x i := if i = Fin.last n then x i else -x i
  invFun x i := if i = Fin.last n then x i else -x i
  map_add' x y := by ext i; dsimp; split_ifs <;> ring
  map_smul' c x := by ext i; dsimp; split_ifs <;> ring
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases h : i = Fin.last n
    · simp only [h, ↓reduceIte]; exact continuous_apply _
    · simp only [h, ↓reduceIte]; exact (continuous_apply i).neg
  continuous_invFun := continuous_pi fun i ↦ by
    by_cases h : i = Fin.last n
    · simp only [h, ↓reduceIte]; exact continuous_apply _
    · simp only [h, ↓reduceIte]; exact (continuous_apply i).neg

theorem rotPiLast_def (n : ℕ) :
    (rotPiLast n : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) =
      fun x i ↦ if i = Fin.last n then x i else -x i := (rfl)

@[simp]
theorem rotPiLast_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    rotPiLast n x i = if i = Fin.last n then x i else -x i := (rfl)

theorem rotPiLast_apply_last (n : ℕ) (x : Fin (n + 1) → ℝ) :
    rotPiLast n x (Fin.last n) = x (Fin.last n) := by simp

theorem rotPiLast_apply_castSucc (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    rotPiLast n x i.castSucc = -x i.castSucc := by simp

@[simp]
theorem rotPiLast_involutive (n : ℕ) (x : Fin (n + 1) → ℝ) :
    rotPiLast n (rotPiLast n x) = x := by
  ext i; simp; split_ifs <;> simp

@[simp]
theorem rotPiLast_symm (n : ℕ) : (rotPiLast n).symm = rotPiLast n := by
  ext x i; rfl

theorem rotPiLast_eq_self_iff (n : ℕ) (x : Fin (n + 1) → ℝ) :
    rotPiLast n x = x ↔ ∀ i : Fin n, x i.castSucc = 0 := by
  constructor
  · intro h i
    have hi : -x i.castSucc = x i.castSucc := by
      have := congr_fun h i.castSucc
      simpa [rotPiLast_apply_castSucc] using this
    linarith
  · intro h
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact rotPiLast_apply_last n x
    · rw [rotPiLast_apply_castSucc, h i, neg_zero]

theorem rotPiLast_ne_self_iff (n : ℕ) (x : Fin (n + 1) → ℝ) :
    rotPiLast n x ≠ x ↔ ∃ i : Fin n, x i.castSucc ≠ 0 := by
  rw [ne_eq, rotPiLast_eq_self_iff]; push Not; rfl

/-- Three-dimensional rotation by `π` about the `z`-axis, sending `(x, y, z)` to `(-x, -y, z)`. -/
def rotPiZ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  rotPiLast 2

theorem rotPiZ_def : rotPiZ = rotPiLast 2 := (rfl)

@[simp]
theorem rotPiZ_apply (x : Fin 3 → ℝ) : rotPiZ x = ![-x 0, -x 1, x 2] := by
  ext i; fin_cases i <;> simp [rotPiZ_def]

theorem rotPiZ_involutive (x : Fin 3 → ℝ) : rotPiZ (rotPiZ x) = x :=
  rotPiLast_involutive 2 x

@[simp]
theorem rotPiZ_symm : rotPiZ.symm = rotPiZ := by
  rw [rotPiZ_def, rotPiLast_symm]

/-- Spatial inversion `P(x) = -x` on `ℝ^n` as a continuous linear equivalence. -/
def inversionMap (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) where
  toFun x := -x
  invFun x := -x
  map_add' x y := neg_add x y
  map_smul' c x := by ext i; simp
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

theorem inversionMap_def (n : ℕ) :
    (inversionMap n : (Fin n → ℝ) → (Fin n → ℝ)) = fun x ↦ -x := (rfl)

@[simp]
theorem inversionMap_apply (n : ℕ) (x : Fin n → ℝ) :
    inversionMap n x = -x := (rfl)

theorem inversionMap_involutive (n : ℕ) (x : Fin n → ℝ) :
    inversionMap n (inversionMap n x) = x := neg_neg x

@[simp]
theorem inversionMap_symm (n : ℕ) : (inversionMap n).symm = inversionMap n := by
  ext x i; rfl

/-- A subset `S ⊆ ℝ^n` is inversion-symmetric when `P(S) = S` under spatial inversion `P`. -/
def IsInversionSymmetric {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  inversionMap n '' S = S

theorem isInversionSymmetric_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsInversionSymmetric S ↔ inversionMap n '' S = S := Iff.rfl

@[simp]
theorem isInversionSymmetric_iff {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsInversionSymmetric S ↔ ∀ x, x ∈ S ↔ -x ∈ S := by
  rw [isInversionSymmetric_def]
  constructor
  · intro hS x
    constructor
    · intro hx; rw [← hS]; exact ⟨x, hx, rfl⟩
    · intro hnx
      have hx : x ∈ inversionMap n '' S := ⟨-x, hnx, by simp⟩
      rwa [hS] at hx
  · intro hS
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hS x).mp hx
    · intro hy; exact ⟨-y, (hS y).mp hy, by simp⟩

/-- A two-fold fundamental domain `D` of a subset `S` under a symmetry transformation `g`:
`D` and `g '' D` are disjoint subsets of `S` whose union equals `S`. -/
def IsFundamentalDomain {X : Type*} (g : X → X) (S D : Set X) : Prop :=
  D ⊆ S ∧ g '' D ⊆ S ∧ Disjoint D (g '' D) ∧ D ∪ g '' D = S

theorem isFundamentalDomain_def {X : Type*} (g : X → X) (S D : Set X) :
    IsFundamentalDomain g S D ↔ D ⊆ S ∧ g '' D ⊆ S ∧ Disjoint D (g '' D) ∧ D ∪ g '' D = S :=
  Iff.rfl

@[simp]
theorem isFundamentalDomain_iff {X : Type*} (g : X → X) (S D : Set X) :
    IsFundamentalDomain g S D ↔ D ⊆ S ∧ g '' D ⊆ S ∧ Disjoint D (g '' D) ∧ D ∪ g '' D = S :=
  Iff.rfl

theorem IsFundamentalDomain.subset {X : Type*} {g : X → X} {S D : Set X}
    (h : IsFundamentalDomain g S D) : D ⊆ S := h.1

theorem IsFundamentalDomain.image_subset {X : Type*} {g : X → X} {S D : Set X}
    (h : IsFundamentalDomain g S D) : g '' D ⊆ S := h.2.1

theorem IsFundamentalDomain.disjoint {X : Type*} {g : X → X} {S D : Set X}
    (h : IsFundamentalDomain g S D) : Disjoint D (g '' D) := h.2.2.1

theorem IsFundamentalDomain.union_eq {X : Type*} {g : X → X} {S D : Set X}
    (h : IsFundamentalDomain g S D) : D ∪ g '' D = S := h.2.2.2

theorem IsFundamentalDomain.mem_or_mem {X : Type*} {g : X → X} {S D : Set X}
    (h : IsFundamentalDomain g S D) {x : X} (hx : x ∈ S) : x ∈ D ∨ x ∈ g '' D := by
  rw [← h.union_eq] at hx; exact hx

theorem IsFundamentalDomain.not_mem_image_of_mem {X : Type*} {g : X → X} {S D : Set X}
    (h : IsFundamentalDomain g S D) {x : X} (hx : x ∈ D) : x ∉ g '' D :=
  Set.disjoint_left.mp h.disjoint hx

theorem IsFundamentalDomain.image_isFundamentalDomain {X : Type*} {g : X → X} {S D : Set X}
    (hg : Function.Involutive g) (h : IsFundamentalDomain g S D) :
    IsFundamentalDomain g S (g '' D) := by
  have himg : g '' (g '' D) = D := by
    rw [← Set.image_comp, hg.comp_self, Set.image_id]
  refine ⟨h.image_subset, ?_, ?_, ?_⟩
  · rw [himg]; exact h.subset
  · rw [himg]; exact h.disjoint.symm
  · rw [himg, Set.union_comm, h.union_eq]

end Symmetry

/-! ### 5. Canonical Companion Vector Field -/

section Companion

/-- The canonical companion vector field on `ℝ^{n+1}` associated with a scalar top-order term `f`:
its first `n` components shift coordinates upward (`u_i' = u_{i+1}`) and its last component is
`f(u)`. -/
def companionVectorField {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (u : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ if h : i.1 < n then u ⟨i.1 + 1, Nat.succ_lt_succ h⟩ else f u

theorem companionVectorField_def {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) :
    companionVectorField f =
      fun u i ↦ if h : i.1 < n then u ⟨i.1 + 1, Nat.succ_lt_succ h⟩ else f u := (rfl)

theorem companionVectorField_apply {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    companionVectorField f u i =
      if h : i.1 < n then u ⟨i.1 + 1, Nat.succ_lt_succ h⟩ else f u := (rfl)

@[simp]
theorem companionVectorField_castSucc {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (u : Fin (n + 1) → ℝ) (i : Fin n) :
    companionVectorField f u i.castSucc = u i.succ := by
  simp only [companionVectorField_apply, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rfl

@[simp]
theorem companionVectorField_last {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (u : Fin (n + 1) → ℝ) :
    companionVectorField f u (Fin.last n) = f u := by
  simp only [companionVectorField_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]

end Companion

/-! ### 6. Convergent Cross Mapping Weights and Estimator -/

section CCM

/-- Unnormalized exponential weight `u_i = exp(-d(y, y_i) / d(y, y_1))` used in convergent cross
mapping locally weighted regression. -/
noncomputable def ccmUnnormWeight {d : ℕ} (y y₁ yᵢ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(dist y yᵢ) / dist y y₁)

theorem ccmUnnormWeight_def {d : ℕ} (y y₁ yᵢ : EuclideanSpace ℝ (Fin d)) :
    ccmUnnormWeight y y₁ yᵢ = Real.exp (-(dist y yᵢ) / dist y y₁) := (rfl)

theorem ccmUnnormWeight_pos {d : ℕ} (y y₁ yᵢ : EuclideanSpace ℝ (Fin d)) :
    0 < ccmUnnormWeight y y₁ yᵢ := Real.exp_pos _

theorem ccmUnnormWeight_le_one {d : ℕ} (y y₁ yᵢ : EuclideanSpace ℝ (Fin d)) :
    ccmUnnormWeight y y₁ yᵢ ≤ 1 := by
  rw [ccmUnnormWeight_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dist_nonneg) dist_nonneg

theorem ccmUnnormWeight_self_first {d : ℕ} {y y₁ : EuclideanSpace ℝ (Fin d)} (hy : y ≠ y₁) :
    ccmUnnormWeight y y₁ y₁ = Real.exp (-1) := by
  rw [ccmUnnormWeight_def, neg_div, div_self (dist_ne_zero.mpr hy)]

/-- Normalized simplex weight `w_i = u_i / ∑_j u_j` for the `i`-th nearest neighbor in convergent
cross mapping. -/
noncomputable def ccmWeight {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) : ℝ :=
  ccmUnnormWeight y (nbrs 0) (nbrs i) / ∑ j : Fin (m + 1), ccmUnnormWeight y (nbrs 0) (nbrs j)

theorem ccmWeight_def {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) :
    ccmWeight y nbrs i =
      ccmUnnormWeight y (nbrs 0) (nbrs i) /
        ∑ j : Fin (m + 1), ccmUnnormWeight y (nbrs 0) (nbrs j) := (rfl)

theorem sum_ccmUnnormWeight_pos {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    0 < ∑ j : Fin (m + 1), ccmUnnormWeight y (nbrs 0) (nbrs j) :=
  Finset.sum_pos (fun j _ ↦ ccmUnnormWeight_pos y (nbrs 0) (nbrs j)) Finset.univ_nonempty

theorem ccmWeight_pos {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) :
    0 < ccmWeight y nbrs i :=
  div_pos (ccmUnnormWeight_pos y (nbrs 0) (nbrs i)) (sum_ccmUnnormWeight_pos y nbrs)

theorem ccmWeight_nonneg {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) :
    0 ≤ ccmWeight y nbrs i := (ccmWeight_pos y nbrs i).le

theorem ccmWeight_le_one {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) :
    ccmWeight y nbrs i ≤ 1 := by
  rw [ccmWeight_def, div_le_one (sum_ccmUnnormWeight_pos y nbrs)]
  exact Finset.single_le_sum (fun j _ ↦ (ccmUnnormWeight_pos y (nbrs 0) (nbrs j)).le)
    (Finset.mem_univ i)

theorem sum_ccmWeight_eq_one {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (m + 1), ccmWeight y nbrs i = 1 := by
  simp_rw [ccmWeight_def]
  rw [← Finset.sum_div, div_self (sum_ccmUnnormWeight_pos y nbrs).ne']

/-- Locally weighted convergent cross mapping estimator `∑_i w_i x_{t_i}` predicting a scalar
signal from `m + 1` shadow-manifold neighbors. -/
noncomputable def ccmEstimate {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (xVals : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), ccmWeight y nbrs i * xVals i

theorem ccmEstimate_def {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (xVals : Fin (m + 1) → ℝ) :
    ccmEstimate y nbrs xVals = ∑ i : Fin (m + 1), ccmWeight y nbrs i * xVals i := (rfl)

theorem ccmEstimate_const {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ccmEstimate y nbrs (fun _ ↦ c) = c := by
  rw [ccmEstimate_def, ← Finset.sum_mul, sum_ccmWeight_eq_one, one_mul]

theorem ccmEstimate_add {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (x₁ x₂ : Fin (m + 1) → ℝ) :
    ccmEstimate y nbrs (fun i ↦ x₁ i + x₂ i) = ccmEstimate y nbrs x₁ + ccmEstimate y nbrs x₂ := by
  simp_rw [ccmEstimate_def, mul_add, Finset.sum_add_distrib]

theorem ccmEstimate_smul {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ) (xVals : Fin (m + 1) → ℝ) :
    ccmEstimate y nbrs (fun i ↦ c * xVals i) = c * ccmEstimate y nbrs xVals := by
  rw [ccmEstimate_def, ccmEstimate_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem abs_ccmEstimate_sub_le {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (nbrs : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (xVals : Fin (m + 1) → ℝ) {c ε : ℝ}
    (h : ∀ i, |xVals i - c| ≤ ε) :
    |ccmEstimate y nbrs xVals - c| ≤ ε := by
  have hsub : ccmEstimate y nbrs xVals - c =
      ∑ i : Fin (m + 1), ccmWeight y nbrs i * (xVals i - c) := by
    calc
      ccmEstimate y nbrs xVals - c
          = (∑ i : Fin (m + 1), ccmWeight y nbrs i * xVals i) -
              (∑ i : Fin (m + 1), ccmWeight y nbrs i) * c := by
            rw [ccmEstimate_def, sum_ccmWeight_eq_one, one_mul]
      _ = ∑ i : Fin (m + 1), ccmWeight y nbrs i * (xVals i - c) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub]
  calc
    |∑ i : Fin (m + 1), ccmWeight y nbrs i * (xVals i - c)|
        ≤ ∑ i : Fin (m + 1), |ccmWeight y nbrs i * (xVals i - c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (m + 1), ccmWeight y nbrs i * |xVals i - c| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (ccmWeight_nonneg y nbrs i)]
    _ ≤ ∑ i : Fin (m + 1), ccmWeight y nbrs i * ε :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (ccmWeight_nonneg y nbrs i)
    _ = ε := by rw [← Finset.sum_mul, sum_ccmWeight_eq_one, one_mul]

end CCM

end Papers.arxiv_2505_04815
