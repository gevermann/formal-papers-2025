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

public import Papers.arxiv_2505_04815.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry Preservation, Companion Vector Fields, and Cross's Theorem

Formalization of parity preservation under flows, delay maps, and iterated Lie derivatives,
canonical companion form of shadow-manifold vector fields, and Cross's two-fold symmetry bound
for nonlinear differential reconstructions under standard Lean axioms.

## Main declarations

* `hasEvenParity_rotPiLast_last`, `hasOddParity_rotPiLast_castSucc`,
  `hasOddParity_rotPiZ_x`, `hasOddParity_rotPiZ_y`, `hasEvenParity_rotPiZ_z`:
  coordinate projection parities under order-two axial rotations.
* `iteratedDeriv_comp_flow_of_parity`, `flowDiffMap_apply_of_parity`,
  `delayMap_apply_of_parity`, `not_injOn_flowDiffMap_of_evenParity`,
  `not_injOn_delayMap_of_evenParity`, `isInversionSymmetric_image_flowDiffMap_of_oddParity`,
  `isInversionSymmetric_image_delayMap_of_oddParity`: parity propagation along equivariant flows,
  non-injectivity for even observables, and inversion symmetry for odd observables.
* `lieDeriv_comp_linearEquiv`, `iteratedLieDeriv_comp_linearEquiv`,
  `normalOutputCoord_apply_of_parity`, `not_injOn_normalOutputCoord_of_evenParity`,
  `isInversionSymmetric_image_normalOutputCoord_of_oddParity`: corresponding results for iterated
  Lie derivatives along linearly equivariant vector fields.
* `hasDerivAt_flowDiffMap_castSucc`, `hasDerivAt_flowDiffMap_eq_companionVectorField`,
  `fderiv_normalOutputCoord_apply_eq_companionVectorField`: canonical companion form of
  shadow-manifold vector fields.
* `cross_linearEquivariant_eq_smul_one`, `cross_finiteOrder_eq_one_or_neg_one`,
  `cross_theorem_subgroup_classification`, `cross_continuousLinearEquiv_finiteOrder`,
  `cross_sharpness_linear_fourFold`: Cross's theorem showing that a nonlinear companion vector
  field admits at most two-fold inversion symmetry, together with a linear four-fold sharpness
  counterexample.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace Papers.arxiv_2505_04815

/-! ### 1. Coordinate Projection Parities under Axial Half-Turns -/

section RotPiParity

/-- The last coordinate projection has even parity under the axial half-turn `rotPiLast n`. -/
theorem hasEvenParity_rotPiLast_last (n : ℕ) :
    HasEvenParity (rotPiLast n) (fun x ↦ x (Fin.last n)) := by
  rw [hasEvenParity_iff]
  intro x
  exact rotPiLast_apply_last n x

/-- Every non-last coordinate projection has odd parity under the axial half-turn `rotPiLast n`. -/
theorem hasOddParity_rotPiLast_castSucc (n : ℕ) (i : Fin n) :
    HasOddParity (rotPiLast n) (fun x ↦ x i.castSucc) := by
  rw [hasOddParity_iff]
  intro x
  exact rotPiLast_apply_castSucc n x i

/-- If a set `A` is closed under `rotPiLast n`, then `rotPiLast n` maps every member of `A` into
`A`. -/
theorem rotPiLast_mapsTo_of_mem {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : rotPiLast n '' A ⊆ A) {x : Fin (n + 1) → ℝ} (hx : x ∈ A) :
    rotPiLast n x ∈ A :=
  hA ⟨x, hx, rfl⟩

/-- A subset of `ℝ^{n+1}` closed under the involution `rotPiLast n` is invariant under it. -/
theorem rotPiLast_image_eq_of_subset {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : rotPiLast n '' A ⊆ A) :
    rotPiLast n '' A = A := by
  refine Subset.antisymm hA fun x hx ↦ ?_
  exact ⟨rotPiLast n x, rotPiLast_mapsTo_of_mem hA hx, rotPiLast_involutive n x⟩

/-- The first (`x`) coordinate projection has odd parity under `rotPiZ`. -/
theorem hasOddParity_rotPiZ_x : HasOddParity rotPiZ (fun x ↦ x 0) := by
  rw [rotPiZ_def]
  exact hasOddParity_rotPiLast_castSucc 2 0

/-- The second (`y`) coordinate projection has odd parity under `rotPiZ`. -/
theorem hasOddParity_rotPiZ_y : HasOddParity rotPiZ (fun x ↦ x 1) := by
  rw [rotPiZ_def]
  exact hasOddParity_rotPiLast_castSucc 2 1

/-- The third (`z`) coordinate projection has even parity under `rotPiZ`. -/
theorem hasEvenParity_rotPiZ_z : HasEvenParity rotPiZ (fun x ↦ x 2) := by
  rw [rotPiZ_def]
  exact hasEvenParity_rotPiLast_last 2

end RotPiParity

/-! ### 2. Parity Preservation under Flows, Differential Maps, and Delay Maps -/

section FlowParity

variable {X : Type*} [TopologicalSpace X]

/-- All time derivatives of an observable with parity `ε` along an equivariant flow inherit the
same parity `ε`. -/
theorem iteratedDeriv_comp_flow_of_parity {g : X → X} {ψ : Flow ℝ X} {ε : ℝ} {u : X → ℝ}
    (hg : IsFlowEquivariant g ψ) (hu : HasParity g ε u) (k : ℕ) (x : X) (t : ℝ) :
    iteratedDeriv k (fun s ↦ u (ψ s (g x))) t = ε * iteratedDeriv k (fun s ↦ u (ψ s x)) t := by
  have hfun : (fun s ↦ u (ψ s (g x))) = ε • (fun s ↦ u (ψ s x)) := by
    funext s
    rw [Pi.smul_apply, smul_eq_mul, ← (isFlowEquivariant_iff g ψ).mp hg s x,
      (hasParity_iff g ε u).mp hu]
  rw [hfun, iteratedDeriv_const_smul_field, smul_eq_mul]

/-- The differential coordinate map of a parity-`ε` observable along an equivariant flow scales
by `ε` under the symmetry transformation. -/
theorem flowDiffMap_apply_of_parity {g : X → X} {ψ : Flow ℝ X} {ε : ℝ} {u : X → ℝ}
    (hg : IsFlowEquivariant g ψ) (hu : HasParity g ε u) (m : ℕ) (x : X) :
    flowDiffMap ψ u m (g x) = ε • flowDiffMap ψ u m x := by
  ext k
  rw [flowDiffMap_apply, Pi.smul_apply, smul_eq_mul, flowDiffMap_apply]
  exact iteratedDeriv_comp_flow_of_parity hg hu k.1 x 0

/-- The continuous-time delay-coordinate map of a parity-`ε` observable along an equivariant flow
scales by `ε` under the symmetry transformation. -/
theorem delayMap_apply_of_parity {g : X → X} {ψ : Flow ℝ X} {ε : ℝ} {u : X → ℝ}
    (hg : IsFlowEquivariant g ψ) (hu : HasParity g ε u) (τ : ℝ) (m : ℕ) (x : X) :
    delayMap ψ u τ m (g x) = ε • delayMap ψ u τ m x := by
  ext k
  rw [delayMap_apply, Pi.smul_apply, smul_eq_mul, delayMap_apply,
    ← (isFlowEquivariant_iff g ψ).mp hg, (hasParity_iff g ε u).mp hu]

/-- An even-parity observable along an equivariant flow cannot yield an injective differential
coordinate map on any symmetry-closed subset containing a non-fixed point. -/
theorem not_injOn_flowDiffMap_of_evenParity {g : X → X} {ψ : Flow ℝ X} {u : X → ℝ}
    {A : Set X} (hg : IsFlowEquivariant g ψ) (hu : HasEvenParity g u)
    (hA : g '' A ⊆ A) (hfix : ∃ x ∈ A, g x ≠ x) (m : ℕ) :
    ¬ Set.InjOn (flowDiffMap ψ u m) A := by
  intro hinj
  rcases hfix with ⟨x, hxA, hgx⟩
  have hgxA : g x ∈ A := hA ⟨x, hxA, rfl⟩
  have heq : flowDiffMap ψ u m (g x) = flowDiffMap ψ u m x := by
    rw [flowDiffMap_apply_of_parity hg hu.hasParity m x, one_smul]
  exact hgx (hinj hgxA hxA heq)

/-- An even-parity observable along an equivariant flow cannot yield an injective delay-coordinate
map on any symmetry-closed subset containing a non-fixed point. -/
theorem not_injOn_delayMap_of_evenParity {g : X → X} {ψ : Flow ℝ X} {u : X → ℝ}
    {A : Set X} (hg : IsFlowEquivariant g ψ) (hu : HasEvenParity g u)
    (hA : g '' A ⊆ A) (hfix : ∃ x ∈ A, g x ≠ x) (τ : ℝ) (m : ℕ) :
    ¬ Set.InjOn (delayMap ψ u τ m) A := by
  intro hinj
  rcases hfix with ⟨x, hxA, hgx⟩
  have hgxA : g x ∈ A := hA ⟨x, hxA, rfl⟩
  have heq : delayMap ψ u τ m (g x) = delayMap ψ u τ m x := by
    rw [delayMap_apply_of_parity hg hu.hasParity τ m x, one_smul]
  exact hgx (hinj hgxA hxA heq)

/-- The differential-coordinate shadow image of a `g`-invariant set under an odd-parity observable
is inversion-symmetric. -/
theorem isInversionSymmetric_image_flowDiffMap_of_oddParity {g : X → X} {ψ : Flow ℝ X}
    {u : X → ℝ} {A : Set X} (hg : IsFlowEquivariant g ψ) (hu : HasOddParity g u)
    (hA : g '' A = A) (m : ℕ) :
    IsInversionSymmetric (flowDiffMap ψ u m '' A) := by
  rw [isInversionSymmetric_iff]
  intro y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨g x, ?_, ?_⟩
    · rw [← hA]; exact ⟨x, hxA, rfl⟩
    · rw [flowDiffMap_apply_of_parity hg hu.hasParity m x, neg_one_smul]
  · rintro ⟨x, hxA, hfx⟩
    refine ⟨g x, ?_, ?_⟩
    · rw [← hA]; exact ⟨x, hxA, rfl⟩
    · rw [flowDiffMap_apply_of_parity hg hu.hasParity m x, neg_one_smul, hfx, neg_neg]

/-- The delay-coordinate shadow image of a `g`-invariant set under an odd-parity observable is
inversion-symmetric. -/
theorem isInversionSymmetric_image_delayMap_of_oddParity {g : X → X} {ψ : Flow ℝ X}
    {u : X → ℝ} {A : Set X} (hg : IsFlowEquivariant g ψ) (hu : HasOddParity g u)
    (hA : g '' A = A) (τ : ℝ) (m : ℕ) :
    IsInversionSymmetric (delayMap ψ u τ m '' A) := by
  rw [isInversionSymmetric_iff]
  intro y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨g x, ?_, ?_⟩
    · rw [← hA]; exact ⟨x, hxA, rfl⟩
    · rw [delayMap_apply_of_parity hg hu.hasParity τ m x, neg_one_smul]
  · rintro ⟨x, hxA, hfx⟩
    refine ⟨g x, ?_, ?_⟩
    · rw [← hA]; exact ⟨x, hxA, rfl⟩
    · rw [delayMap_apply_of_parity hg hu.hasParity τ m x, neg_one_smul, hfx, neg_neg]

end FlowParity

/-! ### 3. Parity Preservation for Iterated Lie Derivatives -/

section LieParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lie derivative of a parity-`ε` observable along a linearly equivariant vector field
preserves parity at every point where the observable is differentiable at `L x`. -/
theorem lieDeriv_comp_linearEquiv {L : E ≃L[ℝ] E} {v : E → E} {ε : ℝ} {u : E → ℝ} {x : E}
    (hv : IsLinearEquivariant L v) (hu : HasParity L ε u)
    (hdiff : DifferentiableAt ℝ u (L x)) :
    Dynamics.lieDeriv v u (L x) = ε * Dynamics.lieDeriv v u x := by
  have hcomp : HasFDerivAt (fun y ↦ u (L y))
      ((fderiv ℝ u (L x)).comp L.toContinuousLinearMap) x :=
    hdiff.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt
  have hfun : (fun y ↦ u (L y)) = ε • u := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, (hasParity_iff L ε u).mp hu y]
  have hfderiv : (fderiv ℝ u (L x)).comp L.toContinuousLinearMap = ε • fderiv ℝ u x := by
    rw [← hcomp.fderiv, hfun, fderiv_const_smul_field, Pi.smul_apply]
  have happly := DFunLike.congr_fun hfderiv (v x)
  rw [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at happly
  change fderiv ℝ u (L x) (L (v x)) = ε * fderiv ℝ u x (v x) at happly
  rw [Dynamics.lieDeriv_def, Dynamics.lieDeriv_def, ← (isLinearEquivariant_iff L v).mp hv x]
  exact happly

/-- Every iterated Lie derivative of a parity-`ε` observable along a linearly equivariant vector
field preserves parity `ε` whenever all lower-order Lie derivatives are differentiable. -/
theorem iteratedLieDeriv_comp_linearEquiv {L : E ≃L[ℝ] E} {v : E → E} {ε : ℝ} {u : E → ℝ}
    (hv : IsLinearEquivariant L v) (hu : HasParity L ε u) {k : ℕ}
    (hdiff : ∀ j < k, Differentiable ℝ (Dynamics.iteratedLieDeriv v j u)) (x : E) :
    Dynamics.iteratedLieDeriv v k u (L x) = ε * Dynamics.iteratedLieDeriv v k u x := by
  induction k generalizing x with
  | zero =>
    rw [Dynamics.iteratedLieDeriv_zero]
    exact (hasParity_iff L ε u).mp hu x
  | succ k ih =>
    have hpar : HasParity L ε (Dynamics.iteratedLieDeriv v k u) := by
      rw [hasParity_iff]
      intro y
      exact ih (fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj)) y
    rw [Dynamics.iteratedLieDeriv_succ]
    exact lieDeriv_comp_linearEquiv hv hpar (hdiff k (Nat.lt_succ_self k) (L x))

/-- The Lie-derivative differential map of a parity-`ε` observable along a linearly equivariant
vector field scales by `ε` under the linear symmetry `L`. -/
theorem normalOutputCoord_apply_of_parity {L : E ≃L[ℝ] E} {v : E → E} {ε : ℝ} {u : E → ℝ}
    (hv : IsLinearEquivariant L v) (hu : HasParity L ε u) {m : ℕ}
    (hdiff : ∀ j, j + 1 < m → Differentiable ℝ (Dynamics.iteratedLieDeriv v j u)) (x : E) :
    Dynamics.normalOutputCoord v u m (L x) = ε • Dynamics.normalOutputCoord v u m x := by
  ext k
  rw [Dynamics.normalOutputCoord_def, Pi.smul_apply, smul_eq_mul, Dynamics.normalOutputCoord_def]
  refine iteratedLieDeriv_comp_linearEquiv hv hu (fun j hj ↦ hdiff j ?_) x
  exact lt_of_le_of_lt (Nat.succ_le_of_lt hj) k.isLt

/-- An even-parity observable along a linearly equivariant vector field cannot yield an injective
Lie-derivative differential map on any symmetry-closed subset containing a non-fixed point. -/
theorem not_injOn_normalOutputCoord_of_evenParity {L : E ≃L[ℝ] E} {v : E → E} {u : E → ℝ}
    {A : Set E} (hv : IsLinearEquivariant L v) (hu : HasEvenParity L u) {m : ℕ}
    (hdiff : ∀ j, j + 1 < m → Differentiable ℝ (Dynamics.iteratedLieDeriv v j u))
    (hA : L '' A ⊆ A) (hfix : ∃ x ∈ A, L x ≠ x) :
    ¬ Set.InjOn (Dynamics.normalOutputCoord v u m) A := by
  intro hinj
  rcases hfix with ⟨x, hxA, hLx⟩
  have hLxA : L x ∈ A := hA ⟨x, hxA, rfl⟩
  have heq : Dynamics.normalOutputCoord v u m (L x) = Dynamics.normalOutputCoord v u m x := by
    rw [normalOutputCoord_apply_of_parity hv hu.hasParity hdiff x, one_smul]
  exact hLx (hinj hLxA hxA heq)

/-- The Lie-derivative shadow image of an `L`-invariant set under an odd-parity observable is
inversion-symmetric. -/
theorem isInversionSymmetric_image_normalOutputCoord_of_oddParity {L : E ≃L[ℝ] E} {v : E → E}
    {u : E → ℝ} {A : Set E} (hv : IsLinearEquivariant L v) (hu : HasOddParity L u) {m : ℕ}
    (hdiff : ∀ j, j + 1 < m → Differentiable ℝ (Dynamics.iteratedLieDeriv v j u))
    (hA : L '' A = A) :
    IsInversionSymmetric (Dynamics.normalOutputCoord v u m '' A) := by
  rw [isInversionSymmetric_iff]
  intro y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨L x, ?_, ?_⟩
    · rw [← hA]; exact ⟨x, hxA, rfl⟩
    · rw [normalOutputCoord_apply_of_parity hv hu.hasParity hdiff x, neg_one_smul]
  · rintro ⟨x, hxA, hfx⟩
    refine ⟨L x, ?_, ?_⟩
    · rw [← hA]; exact ⟨x, hxA, rfl⟩
    · rw [normalOutputCoord_apply_of_parity hv hu.hasParity hdiff x, neg_one_smul, hfx, neg_neg]

end LieParity

/-! ### 4. Canonical Companion Form of Shadow-Manifold Vector Fields -/

section CompanionForm

/-- Evaluating `flowDiffMap` along a flow trajectory shifts time derivatives from `0` to `t`. -/
theorem flowDiffMap_apply_flow {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (u : X → ℝ) (m : ℕ) (x : X) (t : ℝ) (k : Fin m) :
    flowDiffMap ψ u m (ψ t x) k = iteratedDeriv k.1 (fun s ↦ u (ψ s x)) t := by
  rw [flowDiffMap_apply]
  let g : ℝ → ℝ := fun s ↦ u (ψ s x)
  have hfun : (fun s ↦ u (ψ s (ψ t x))) = fun s ↦ g (s + t) := by
    funext s
    simp only [g, ψ.map_add]
  rw [hfun, iteratedDeriv_comp_add_const]
  simp only [zero_add, g]

/-- Along a sufficiently smooth flow trajectory, each non-last component of the differential
coordinate map differentiates to the next component. -/
theorem hasDerivAt_flowDiffMap_castSucc {X : Type*} [TopologicalSpace X]
    {ψ : Flow ℝ X} {u : X → ℝ} {n : ℕ} {x : X}
    (hsmooth : ContDiff ℝ (n + 1 : ℕ) (fun s ↦ u (ψ s x))) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ flowDiffMap ψ u (n + 1) (ψ s x) i.castSucc)
      (flowDiffMap ψ u (n + 1) (ψ t x) i.succ) t := by
  have hfun : (fun s ↦ flowDiffMap ψ u (n + 1) (ψ s x) i.castSucc) =
      iteratedDeriv i.1 (fun r ↦ u (ψ r x)) := by
    funext s
    exact flowDiffMap_apply_flow ψ u (n + 1) x s i.castSucc
  rw [hfun, flowDiffMap_apply_flow]
  have hdiff : DifferentiableAt ℝ (iteratedDeriv i.1 (fun r ↦ u (ψ r x))) t :=
    (hsmooth.differentiable_iteratedDeriv i.1 (by
      exact_mod_cast Nat.lt_succ_of_lt i.isLt)) t
  simpa [iteratedDeriv_succ] using hdiff.hasDerivAt

/-- Along a sufficiently smooth flow trajectory satisfying the top-order relation
`d^{n+1}/dt^{n+1} u(ψ_t(x)) = f(F(ψ_t(x)))`, the velocity of the differential coordinate curve
equals `companionVectorField f`. -/
theorem hasDerivAt_flowDiffMap_eq_companionVectorField {X : Type*} [TopologicalSpace X]
    {ψ : Flow ℝ X} {u : X → ℝ} {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} {x : X} {t : ℝ}
    (hsmooth : ContDiff ℝ (n + 1 : ℕ) (fun s ↦ u (ψ s x)))
    (hlast : iteratedDeriv (n + 1) (fun s ↦ u (ψ s x)) t =
      f (flowDiffMap ψ u (n + 1) (ψ t x))) :
    HasDerivAt (fun s ↦ flowDiffMap ψ u (n + 1) (ψ s x))
      (companionVectorField f (flowDiffMap ψ u (n + 1) (ψ t x))) t := by
  have hcoord : ∀ k : Fin (n + 1),
      HasDerivAt (fun s ↦ flowDiffMap ψ u (n + 1) (ψ s x) k)
        (companionVectorField f (flowDiffMap ψ u (n + 1) (ψ t x)) k) t := by
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [companionVectorField_last]
      have hfun : (fun s ↦ flowDiffMap ψ u (n + 1) (ψ s x) (Fin.last n)) =
          iteratedDeriv n (fun r ↦ u (ψ r x)) := by
        funext s
        exact flowDiffMap_apply_flow ψ u (n + 1) x s (Fin.last n)
      rw [hfun, ← hlast]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv n (fun r ↦ u (ψ r x))) t :=
        (hsmooth.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) t
      simpa [iteratedDeriv_succ] using hdiff.hasDerivAt
    · rw [companionVectorField_castSucc]
      exact hasDerivAt_flowDiffMap_castSucc hsmooth i t
  have hfd : HasFDerivAt (fun s ↦ flowDiffMap ψ u (n + 1) (ψ s x))
      (ContinuousLinearMap.pi fun k : Fin (n + 1) ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (companionVectorField f (flowDiffMap ψ u (n + 1) (ψ t x)) k)) t :=
    hasFDerivAt_pi.mpr fun k ↦ (hcoord k).hasFDerivAt
  have heq : (ContinuousLinearMap.pi fun k : Fin (n + 1) ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (companionVectorField f (flowDiffMap ψ u (n + 1) (ψ t x)) k)) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (companionVectorField f (flowDiffMap ψ u (n + 1) (ψ t x))) := by
    ext k
    simp
  rw [heq] at hfd
  exact hfd

/-- Pushing a vector field `v` forward by the Lie-derivative differential map
`Dynamics.normalOutputCoord v h` produces `companionVectorField f` whenever the `(n + 1)`-th Lie
derivative factors through `f`. -/
theorem fderiv_normalOutputCoord_apply_eq_companionVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {v : E → E} {h : E → ℝ} {f : (Fin (n + 1) → ℝ) → ℝ} {x : E}
    (hdiff : ∀ k : Fin (n + 1), DifferentiableAt ℝ (Dynamics.iteratedLieDeriv v k.1 h) x)
    (hlast : Dynamics.iteratedLieDeriv v (n + 1) h x =
      f (Dynamics.normalOutputCoord v h (n + 1) x)) :
    fderiv ℝ (Dynamics.normalOutputCoord v h (n + 1)) x (v x) =
      companionVectorField f (Dynamics.normalOutputCoord v h (n + 1) x) := by
  have hfd : HasFDerivAt (Dynamics.normalOutputCoord v h (n + 1))
      (ContinuousLinearMap.pi fun k : Fin (n + 1) ↦
        fderiv ℝ (Dynamics.iteratedLieDeriv v k.1 h) x) x := by
    rw [hasFDerivAt_pi]
    intro k
    have hfun : (fun y ↦ Dynamics.normalOutputCoord v h (n + 1) y k) =
        Dynamics.iteratedLieDeriv v k.1 h := by
      funext y; exact Dynamics.normalOutputCoord_def v h (n + 1) y k
    rw [hfun]
    exact (hdiff k).hasFDerivAt
  ext k
  rw [hfd.fderiv, ContinuousLinearMap.pi_apply]
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [companionVectorField_last, Fin.val_last, ← hlast,
      Dynamics.iteratedLieDeriv_succ, Dynamics.lieDeriv_def]
  · rw [companionVectorField_castSucc, Dynamics.normalOutputCoord_def, Fin.val_succ,
      Fin.val_castSucc, Dynamics.iteratedLieDeriv_succ, Dynamics.lieDeriv_def]

end CompanionForm

/-! ### 5. Cross's Symmetry Bound and Linear Sharpness Counterexample -/

section CrossTheorem

/-- A real linear functional vanishing on a nonempty open subset of `ℝ^m` is identically zero. -/
theorem linearMap_eq_zero_of_eqOn_open {m : ℕ} {U : Set (Fin m → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) {L : (Fin m → ℝ) →ₗ[ℝ] ℝ}
    (hL : Set.EqOn L 0 U) :
    L = 0 := by
  rcases hUne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp hUopen x₀ hx₀ with ⟨r, hr, hball⟩
  apply LinearMap.ext
  intro v
  rw [LinearMap.zero_apply]
  set t : ℝ := r / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have ht : 0 < t := div_pos hr hden
  have hmem : x₀ + t • v ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hvlt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    have hmul : t * ‖v‖ < t * (2 * (‖v‖ + 1)) := mul_lt_mul_of_pos_left hvlt ht
    have hsimp : t * (2 * (‖v‖ + 1)) = r := div_mul_cancel₀ r hden.ne'
    linarith
  have h0 : L x₀ = 0 := hL hx₀
  have h1 : L (x₀ + t • v) = 0 := hL hmem
  rw [map_add, map_smul, smul_eq_mul, h0, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left ht.ne'

private theorem matrix_eq_smul_one_of_shift {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcol : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0)
    (hzero : ∀ i : Fin n, A i.succ 0 = 0)
    (hshift : ∀ i k : Fin n, A i.succ k.succ = A i.castSucc k.castSucc) :
    A = A 0 0 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  have hdiag : ∀ (m : ℕ) (hm : m < n + 1), A ⟨m, hm⟩ ⟨m, hm⟩ = A 0 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have hmn : m < n := Nat.lt_of_succ_lt_succ hm
      simpa using (hshift ⟨m, hmn⟩ ⟨m, hmn⟩).trans (ih (Nat.lt_succ_of_lt hmn))
  have hlower : ∀ (j : ℕ) (hj : j < n + 1) (i : Fin (n + 1)), j < i.1 → A i ⟨j, hj⟩ = 0 := by
    intro j; induction j with
    | zero =>
      intro _ i hi
      obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (show (0 : Fin (n + 1)) < i from hi))
      exact hzero i'
    | succ j ih =>
      intro hj i hi; have hjn : j < n := Nat.lt_of_succ_lt_succ hj
      obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (Nat.lt_trans (Nat.succ_pos j) hi))
      simpa using (hshift i' ⟨j, hjn⟩).trans
        (ih (Nat.lt_succ_of_lt hjn) i'.castSucc (Nat.lt_of_succ_lt_succ hi))
  have hupper : ∀ (d : ℕ) (j : Fin (n + 1)), n - j.1 = d → ∀ i : Fin (n + 1), i.1 < j.1 →
      A i j = 0 := by
    intro d; induction d with
    | zero =>
      intro j hj i hi
      have hjlast : j = Fin.last n := by ext; rw [Fin.val_last]; have := j.isLt; omega
      subst hjlast; have hin : i.1 < n := by simpa [Fin.val_last] using hi
      have hi' : i = (⟨i.1, hin⟩ : Fin n).castSucc := by ext; rfl
      rw [hi']; exact hcol ⟨i.1, hin⟩
    | succ d ih =>
      intro j hj i hi; have hjn : j.1 < n := by omega
      have hin : i.1 < n := lt_trans hi hjn
      have hsub : n - (⟨j.1, hjn⟩ : Fin n).succ.1 = d := by simp only [Fin.val_succ]; omega
      have hnext :=
        ih (⟨j.1, hjn⟩ : Fin n).succ hsub (⟨i.1, hin⟩ : Fin n).succ (Nat.succ_lt_succ hi)
      simpa using (hshift ⟨i.1, hin⟩ ⟨j.1, hjn⟩).symm.trans hnext
  ext i j; rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_lt hlt)), mul_zero]
    exact hupper (n - j.1) j rfl i hlt
  · have hij : i = j := Fin.ext heq; subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    exact hdiag i.1 i.isLt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_gt hgt)), mul_zero]
    exact hlower j.1 j.isLt i hgt

private theorem real_eq_one_or_neg_one_of_pow_eq_one {c : ℝ} {k : ℕ}
    (hk : 0 < k) (hc : c ^ k = 1) : c = 1 ∨ c = -1 := by
  have habs : |c| ^ k = 1 := by rw [← abs_pow, hc, abs_one]
  have habs_eq : |c| = 1 := by
    rcases lt_trichotomy |c| 1 with hlt | heq | hgt
    · exact absurd habs (pow_lt_one₀ (abs_nonneg c) hlt hk.ne').ne
    · exact heq
    · exact absurd habs (one_lt_pow₀ hgt hk.ne').ne'
  exact (abs_eq zero_le_one).mp habs_eq

/-- Any matrix preserving a companion vector field whose top-order term is nonlinear on a nonempty
open set `U` must be a scalar multiple of the identity matrix. -/
theorem cross_linearEquivariant_eq_smul_one {n : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hfnl : ¬ ∃ L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, Set.EqOn f L U)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ u ∈ U, A.mulVec (companionVectorField f u) = companionVectorField f (A.mulVec u)) :
    ∃ c : ℝ, A = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  let rowLin : Fin n → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun u ↦ (A.mulVec u) i.succ - ∑ k : Fin n, A i.castSucc k.castSucc * u k.succ
      map_add' := fun u w ↦ by
        simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c u ↦ by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ k : Fin n, A i.castSucc k.castSucc * (c * u k.succ) =
            c * ∑ k : Fin n, A i.castSucc k.castSucc * u k.succ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum]; ring }
  have hrow : ∀ i : Fin n, ∀ u ∈ U, A i.castSucc (Fin.last n) * f u = rowLin i u := by
    intro i u hu
    have hi := congr_fun (hA u hu) i.castSucc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, companionVectorField_last,
      companionVectorField_castSucc] at hi
    have hsum : ∑ k : Fin n, A i.castSucc k.castSucc * companionVectorField f u k.castSucc =
        ∑ k : Fin n, A i.castSucc k.castSucc * u k.succ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [companionVectorField_castSucc]
    rw [hsum] at hi
    change A i.castSucc (Fin.last n) * f u =
      (A.mulVec u) i.succ - ∑ k : Fin n, A i.castSucc k.castSucc * u k.succ
    linarith
  have hcol : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0 := by
    intro i; by_contra hne
    refine hfnl ⟨(A i.castSucc (Fin.last n))⁻¹ • rowLin i, fun u hu ↦ ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← hrow i u hu, inv_mul_cancel_left₀ hne]
  have hlin_zero : ∀ i : Fin n, rowLin i = 0 := fun i ↦
    linearMap_eq_zero_of_eqOn_open hUopen hUne fun u hu ↦ by
      have hru := hrow i u hu; rw [hcol i, zero_mul] at hru; exact hru.symm
  have hzero : ∀ i : Fin n, A i.succ 0 = 0 := by
    intro i; let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
    have h0 := LinearMap.congr_fun (hlin_zero i) e0
    have hsum0 : ∑ k : Fin n, A i.castSucc k.castSucc * e0 k.succ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have he : e0 k.succ = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) ↦ ℝ) (Fin.succ_ne_zero k) (1 : ℝ)
        rw [he, mul_zero]
    have hmv : (A.mulVec e0) i.succ = A i.succ 0 := by simp [e0, Matrix.mulVec_single]
    change (A.mulVec e0) i.succ - ∑ k : Fin n, A i.castSucc k.castSucc * e0 k.succ = 0 at h0
    rw [hmv, hsum0, sub_zero] at h0; exact h0
  have hshift : ∀ i k : Fin n, A i.succ k.succ = A i.castSucc k.castSucc := by
    intro i k; let ek : Fin (n + 1) → ℝ := Pi.single k.succ (1 : ℝ)
    have hk := LinearMap.congr_fun (hlin_zero i) ek
    have hsumk : ∑ j : Fin n, A i.castSucc j.castSucc * ek j.succ = A i.castSucc k.castSucc := by
      rw [Finset.sum_eq_single k]
      · have he : ek k.succ = 1 :=
          Pi.single_eq_same (M := fun _ : Fin (n + 1) ↦ ℝ) k.succ (1 : ℝ)
        rw [he, mul_one]
      · intro j _ hjk
        have he : ek j.succ = 0 := Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) ↦ ℝ)
          (fun h ↦ hjk (Fin.succ_injective _ h)) (1 : ℝ)
        rw [he, mul_zero]
      · exact fun hkmem ↦ absurd (Finset.mem_univ k) hkmem
    have hmv : (A.mulVec ek) i.succ = A i.succ k.succ := by simp [ek, Matrix.mulVec_single]
    change (A.mulVec ek) i.succ - ∑ j : Fin n, A i.castSucc j.castSucc * ek j.succ = 0 at hk
    rw [hmv, hsumk] at hk; linarith
  exact ⟨A 0 0, matrix_eq_smul_one_of_shift hcol hzero hshift⟩

/-- Any finite-order matrix preserving a nonlinear companion vector field on a nonempty open set
must be either the identity matrix `1` or the spatial inversion matrix `-1`. -/
theorem cross_finiteOrder_eq_one_or_neg_one {n : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hfnl : ¬ ∃ L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, Set.EqOn f L U)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ u ∈ U, A.mulVec (companionVectorField f u) = companionVectorField f (A.mulVec u))
    (hfin : ∃ k : ℕ, 0 < k ∧ A ^ k = 1) :
    A = 1 ∨ A = -1 := by
  rcases cross_linearEquivariant_eq_smul_one hUopen hUne hfnl hA with ⟨c, rfl⟩
  rcases hfin with ⟨k, hk, hpow⟩
  have hck : c ^ k = 1 := by
    have h00 := congr_fun (congr_fun hpow 0) 0
    rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact h00
  rcases real_eq_one_or_neg_one_of_pow_eq_one hk hck with rfl | rfl
  · left; exact one_smul ℝ _
  · right; exact neg_one_smul ℝ _

/-- Spatial inversion `-1` preserves `companionVectorField f` on `U` if and only if `f` is odd on
`U`. -/
theorem neg_one_equivariant_companionVectorField_iff {n : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    {f : (Fin (n + 1) → ℝ) → ℝ} :
    (∀ u ∈ U, (-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec (companionVectorField f u) =
      companionVectorField f ((-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec u)) ↔
    ∀ u ∈ U, f (-u) = -f u := by
  have hneg : ∀ v : Fin (n + 1) → ℝ,
      (-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec v = -v := fun v ↦ by
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  constructor
  · intro h u hu
    have hlast := congr_fun (h u hu) (Fin.last n)
    rw [hneg, hneg, Pi.neg_apply, companionVectorField_last, companionVectorField_last] at hlast
    exact hlast.symm
  · intro h u hu; ext k; rw [hneg, hneg, Pi.neg_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [companionVectorField_last, companionVectorField_last, h u hu]
    · rw [companionVectorField_castSucc, companionVectorField_castSucc, Pi.neg_apply]

/-- Cross's theorem classifying torsion linear symmetry groups of nonlinear differential
reconstructions: every finite-order symmetry is `1` or `-1`, the group has cardinality at most
`2`, and it is either trivial or the two-fold inversion group generated by `-1` (in which case
`f` is necessarily odd on `U`). -/
theorem cross_theorem_subgroup_classification {n : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hfnl : ¬ ∃ L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, Set.EqOn f L U)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ))
    (hfin : ∀ g ∈ G, IsOfFinOrder g)
    (hG : ∀ g ∈ G, ∀ u ∈ U,
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec (companionVectorField f u) =
        companionVectorField f ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec u)) :
    (∀ g ∈ G, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 ∨
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = -1) ∧
    Nat.card G ≤ 2 ∧
    ((∀ g ∈ G, g = 1) ∨
      (G = Subgroup.closure {(-1 : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)} ∧
        ∀ u ∈ U, f (-u) = -f u)) := by
  have hmat : ∀ g ∈ G, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 ∨
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = -1 := by
    intro g hg
    rcases isOfFinOrder_iff_pow_eq_one.mp (hfin g hg) with ⟨k, hk, hgk⟩
    refine cross_finiteOrder_eq_one_or_neg_one hUopen hUne hfnl (hG g hg) ⟨k, hk, ?_⟩
    have hval := congr_arg Units.val hgk
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval; exact hval
  have hunit : ∀ g ∈ G, g = 1 ∨ g = -1 := fun g hg ↦
    (hmat g hg).imp Units.ext Units.ext
  have hneg_ne_one : (-1 : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) ≠ 1 := by
    intro h
    have hm : (-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := congr_arg Units.val h
    have h00 : (-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 := congr_fun (congr_fun hm 0) 0
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00; linarith
  have hcard : Nat.card G ≤ 2 := by
    classical
    have hinj : Function.Injective (fun g : G ↦ decide (g.1 = 1)) := by
      intro g₁ g₂ hdec; dsimp only at hdec; apply Subtype.ext
      rcases hunit g₁.1 g₁.2 with h1 | h1 <;> rcases hunit g₂.1 g₂.2 with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2, decide_eq_true_eq.mpr rfl, decide_eq_false hneg_ne_one] at hdec
        exact Bool.noConfusion hdec
      · rw [h1, h2, decide_eq_true_eq.mpr rfl, decide_eq_false hneg_ne_one] at hdec
        exact Bool.noConfusion hdec
      · rw [h1, h2]
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ hinj
  have hclass : (∀ g ∈ G, g = 1) ∨
      (G = Subgroup.closure {(-1 : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)} ∧
        ∀ u ∈ U, f (-u) = -f u) := by
    by_cases hneg : (-1 : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) ∈ G
    · right
      refine ⟨le_antisymm ?_ ((Subgroup.closure_le G).mpr (Set.singleton_subset_iff.mpr hneg)), ?_⟩
      · intro g hg
        rcases hunit g hg with rfl | rfl
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (Set.mem_singleton (-1))
      · exact neg_one_equivariant_companionVectorField_iff.mp (hG (-1) hneg)
    · left; intro g hg; exact (hunit g hg).resolve_right fun h ↦ hneg (h ▸ hg)
  exact ⟨hmat, hcard, hclass⟩

/-- Corollary of Cross's theorem for a finite subgroup of `GL(n + 1, ℝ)` preserving a nonlinear
companion vector field on a nonempty open set. -/
theorem cross_theorem_finite_subgroup_classification {n : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hfnl : ¬ ∃ L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, Set.EqOn f L U)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)) [Finite G]
    (hG : ∀ g ∈ G, ∀ u ∈ U,
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec (companionVectorField f u) =
        companionVectorField f ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec u)) :
    (∀ g ∈ G, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 ∨
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = -1) ∧
    Nat.card G ≤ 2 ∧
    ((∀ g ∈ G, g = 1) ∨
      (G = Subgroup.closure {(-1 : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)} ∧
        ∀ u ∈ U, f (-u) = -f u)) := by
  refine cross_theorem_subgroup_classification hUopen hUne hfnl G ?_ hG
  intro g hg
  rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g, hg⟩ : G)) with ⟨k, hk, hpow⟩
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
  simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congr_arg Subtype.val hpow

/-- Global `ContinuousLinearEquiv` formulation of Cross's theorem: any finite-order linear
equivariance of a globally nonlinear companion vector field is either the identity or spatial
inversion `inversionMap (n + 1)`. -/
theorem cross_continuousLinearEquiv_finiteOrder {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hfnl : ¬ ∃ L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, ∀ u, f u = L u)
    {L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)}
    (hL : IsLinearEquivariant L (companionVectorField f))
    (hfin : ∃ k : ℕ, 0 < k ∧ (L : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))^[k] = id) :
    L = ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ) ∨ L = inversionMap (n + 1) := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := LinearMap.toMatrix' L.toLinearMap
  have hmul : ∀ u, A.mulVec u = L u := fun u ↦ by simp [A]
  have hfnl' : ¬ ∃ M : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, Set.EqOn f M Set.univ := fun ⟨M, hM⟩ ↦
    hfnl ⟨M, fun u ↦ hM (Set.mem_univ u)⟩
  have hA : ∀ u ∈ (Set.univ : Set (Fin (n + 1) → ℝ)),
      A.mulVec (companionVectorField f u) = companionVectorField f (A.mulVec u) := fun u _ ↦ by
    rw [hmul, hmul]; exact (isLinearEquivariant_iff L (companionVectorField f)).mp hL u
  have hpow : ∃ k : ℕ, 0 < k ∧ A ^ k = 1 := by
    rcases hfin with ⟨k, hk, hiter⟩
    refine ⟨k, hk, ?_⟩
    have hpow_mul : ∀ m u,
        (A ^ m).mulVec u = (L : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))^[m] u := by
      intro m; induction m with
      | zero => intro u; simp
      | succ m ih =>
        intro u; rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hmul, Function.iterate_succ_apply']
    apply Matrix.ext_of_mulVec_single
    intro j; rw [hpow_mul k, hiter, id_eq, Matrix.one_mulVec]
  rcases cross_finiteOrder_eq_one_or_neg_one isOpen_univ Set.univ_nonempty hfnl' hA hpow with
    h1 | hneg
  · left; ext u; rw [← hmul, h1, Matrix.one_mulVec, ContinuousLinearEquiv.refl_apply]
  · right; ext u; rw [← hmul, hneg, Matrix.neg_mulVec, Matrix.one_mulVec, inversionMap_apply]

/-- Sharpness counterexample for Cross's theorem: when the top-order term `f u = -u 0` is linear
on `ℝ²` (harmonic oscillator), the quarter-turn rotation matrix `R` of order `4` preserves the
companion vector field, demonstrating that nonlinearity is essential. -/
theorem cross_sharpness_linear_fourFold :
    let f : (Fin 2 → ℝ) → ℝ := fun u ↦ -u 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    R ^ 4 = 1 ∧ R ^ 2 = -1 ∧ R ≠ 1 ∧ R ≠ -1 ∧
      ∀ u : Fin 2 → ℝ,
        R.mulVec (companionVectorField f u) = companionVectorField f (R.mulVec u) := by
  intro f R
  have hR2 : R ^ 2 = -1 := by
    rw [sq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hR4 : R ^ 4 = 1 := by
    have : R ^ 4 = (R ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this, hR2, neg_one_sq]
  have hne1 : R ≠ 1 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [R] at h00
  have hneneg1 : R ≠ -1 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [R] at h00
  refine ⟨hR4, hR2, hne1, hneneg1, fun u ↦ ?_⟩
  ext i; fin_cases i
  · change R.mulVec (companionVectorField f u) (0 : Fin 1).castSucc =
      companionVectorField f (R.mulVec u) (0 : Fin 1).castSucc
    rw [companionVectorField_castSucc]
    simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two, companionVectorField_apply, f]
  · change R.mulVec (companionVectorField f u) (Fin.last 1) =
      companionVectorField f (R.mulVec u) (Fin.last 1)
    rw [companionVectorField_last]
    simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two, companionVectorField_apply, f]

end CrossTheorem

end Papers.arxiv_2505_04815
