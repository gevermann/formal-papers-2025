module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Linear Control Systems and Observability

This module formalizes the classical Euclidean linear control and observability background from
Section 1 of Victor Ayala, Thiago Matheus Cavalheiro, and Alexandre José Santana,
*"Observability on the classes of non-nilpotent solvable three-dimensional Lie groups"*
(`arXiv:2503.19899v1`):

1. **Continuous-time Euclidean linear control trajectories**: the variation-of-constants state
   trajectory `euclideanControlTrajectory` for $\dot{x}(t) = A x(t) + B u(t)$ with initial
   condition $x(0) = x_0$, the factored propagator identity
   `euclideanControlTrajectory_eq_exp_mulVec`
   $$\phi^u_t(x_0) = e^{t A}\!\left(x_0 + \int_0^t e^{-\tau A} B u(\tau)\,d\tau\right)$$
   for locally/interval-integrable controls, and the Cauchy-problem differential equation
   `hasDerivAt_euclideanControlTrajectory` for continuous controls.
2. **State indistinguishability and output equivalence**: the binary relation
   `LinearIndistinguishable` characterized by $(C e^{t A})(x_1 - x_0) = 0$ for all $t \ge 0$,
   its reflexivity, symmetry, transitivity, and equivalence with identical system outputs
   $C \phi^u_t(x_0) = C \phi^u_t(x_1)$ across all interval-integrable controls $u$ and times
   $t \ge 0$ (`linearIndistinguishable_iff_forall_output_eq`).
3. **Equivalence classes and the origin indistinguishability subspace**: the equivalence structure
   `equivalence_linearIndistinguishable`, the origin indistinguishability submodule
   `indistinguishableOriginSubmodule`, its continuous-time kernel-intersection formula
   `coe_indistinguishableOriginSubmodule_eq_iInter`, its exact identification with the
   algebraic Kalman unobservable submodule
   `indistinguishableOriginSubmodule_eq_unobservableSubmodule`, its Cayley–Hamilton
   finite-horizon truncation `indistinguishableOriginSubmodule_eq_iInf_ker_fin`, and the
   coset decomposition `indistinguishableClass_eq_image_add` ($I(x) = x + I(0)$).
4. **Kalman observability criteria and `Fin 2` separation witnesses**: Euclidean observability
   `IsEuclideanObservable`, injectivity on indistinguishable pairs
   `isEuclideanObservable_iff_forall_eq`, equivalence with `Matrix.IsObservable`
   (`isEuclideanObservable_iff_isObservable`), the full-rank Kalman observability matrix
   characterization `isEuclideanObservable_iff_observabilityMatrix_rank`, and concrete
   positive and negative `Fin 2` witnesses `exists_isEuclideanObservable_and_not_fin_two`.

## Main declarations

- `euclideanControlTrajectory`, `euclideanControlTrajectory_def`,
  `euclideanControlTrajectory_zero`, `euclideanControlTrajectory_zero_control`,
  `euclideanControlTrajectory_eq_exp_mulVec`,
  `hasDerivAt_euclideanControlTrajectory`.
- `LinearIndistinguishable`, `linearIndistinguishable_def`,
  `linearIndistinguishable_iff`, `LinearIndistinguishable.refl`,
  `LinearIndistinguishable.symm`, `LinearIndistinguishable.trans`,
  `linearIndistinguishable_iff_forall_output_eq`.
- `equivalence_linearIndistinguishable`, `indistinguishableOriginSubmodule`,
  `indistinguishableOriginSubmodule_def`,
  `mem_indistinguishableOriginSubmodule_iff`,
  `linearIndistinguishable_iff_sub_mem`,
  `coe_indistinguishableOriginSubmodule_eq_iInter`,
  `indistinguishableOriginSubmodule_eq_unobservableSubmodule`,
  `indistinguishableOriginSubmodule_eq_iInf_ker_fin`,
  `indistinguishableClass_eq_image_add`.
- `IsEuclideanObservable`, `isEuclideanObservable_def`,
  `isEuclideanObservable_iff`, `isEuclideanObservable_iff_forall_eq`,
  `isEuclideanObservable_iff_isObservable`,
  `isEuclideanObservable_iff_observabilityMatrix_rank`.
- `exists_isEuclideanObservable_and_not_fin_two`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.19899v1`), Section 1
(lines 93–168):
- Lines 97–110 and equation `(2)` (line 164): linear control system $\Sigma_{\mathbb{R}^n}$,
  factored solution formula $\phi^u_t(x_0) = e^{t A}(x_0 + \int_0^t e^{-\tau A} B u(\tau)\,d\tau)$,
  and Cauchy problem $\dot{x} = A x + B u$, $x(0) = x_0$ — formalized in
  `euclideanControlTrajectory`, `euclideanControlTrajectory_zero`,
  `euclideanControlTrajectory_eq_exp_mulVec`, and
  `hasDerivAt_euclideanControlTrajectory`.
- Definition 1.1 (lines 114–117): indistinguishability $x_0\,I\,x_1$ via
  $x_1 - x_0 \in \ker(C e^{t A})$ for all $t \ge 0$ — formalized in
  `LinearIndistinguishable`.
- Remark 1.2 (lines 119–121): output equality across admissible controls — formalized in
  `linearIndistinguishable_iff_forall_output_eq`.
- Proposition 1.3 (lines 122–133): equivalence relation structure, origin class $I(0)$ (formalized
  both as the continuous-time intersection $\bigcap_{t \ge 0} \ker(C e^{t A})$ in
  `coe_indistinguishableOriginSubmodule_eq_iInter` and as the Cayley–Hamilton finite
  intersection $\bigcap_{k=0}^{n-1} \ker(C A^k)$ in
  `indistinguishableOriginSubmodule_eq_iInf_ker_fin`, resolving the typographical hybrid
  $\bigcap_{t \ge 0}^{n-1} \ker(C e^{t A})$ on line 128), and affine coset formula
  $I(x) = x + I(0)$ in `indistinguishableClass_eq_image_add`.
- Lines 134–144: observability via triviality of $I(0)$ and full rank of the Kalman observability
  matrix $\mathcal{O}$ — formalized in `IsEuclideanObservable`,
  `isEuclideanObservable_iff_forall_eq`, `isEuclideanObservable_iff_isObservable`,
  and `isEuclideanObservable_iff_observabilityMatrix_rank`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19899

open Matrix MeasureTheory

/-! ### 1. Continuous-time Euclidean linear control trajectories -/

section Trajectory
variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_add_mul_local (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_sub_mul_local (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s - t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp ((-t) • A) := by
  rw [sub_eq_add_neg, exp_smul_add_mul_local]

private lemma exp_smul_mul_exp_neg_smul_local (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_smul_add_mul_local, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma continuous_exp_smul_local (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

omit [DecidableEq n] in
private lemma continuous_mulVec_of_continuous {α : Type*} [TopologicalSpace α]
    {M : α → Matrix n n ℝ} {v : α → n → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous fun a ↦ M a *ᵥ v a := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun a ↦ ∑ j : n, M a i j * v a j
  fun_prop

private lemma intervalIntegrable_exp_neg_mulVec_local (A : Matrix n n ℝ) {f : ℝ → n → ℝ}
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ f τ) volume a b := by
  have heq : (fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ f τ) =
      ∑ i : n, ∑ j : n,
        fun τ ↦ (NormedSpace.exp ((-τ) • A) i j) • Pi.single i (f τ j) := by
    ext τ i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun τ ↦ NormedSpace.exp ((-τ) • A) i j) (Set.uIcc a b) :=
    ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i))
      |>.comp ((continuous_exp_smul_local A).comp continuous_neg) |>.continuousOn
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hfij : IntervalIntegrable (fun τ ↦ Pi.single (M := fun _ : n ↦ ℝ) i (f τ j)) volume a b :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hfij.continuousOn_smul hMij

/-- State trajectory of the continuous-time Euclidean linear control system
$\dot{x}(t) = A x(t) + B u(t)$ starting at $x(0) = x_0$ under control input $u$. -/
noncomputable def euclideanControlTrajectory [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  Matrix.linearVariationOfConstants A (fun τ ↦ B *ᵥ u τ) 0 x₀ t

/-- Defining variation-of-constants expression for `Matrix.euclideanControlTrajectory`. -/
theorem euclideanControlTrajectory_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    euclideanControlTrajectory A B x₀ u t =
      Matrix.linearVariationOfConstants A (fun τ ↦ B *ᵥ u τ) 0 x₀ t := by rfl

/-- At initial time $t = 0$, `Matrix.euclideanControlTrajectory` returns the initial state
$x_0$. -/
@[simp, grind =]
theorem euclideanControlTrajectory_zero [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℝ → m → ℝ) :
    euclideanControlTrajectory A B x₀ u 0 = x₀ := by
  rw [euclideanControlTrajectory_def, linearVariationOfConstants_self]

/-- Under identically zero control $u = 0$, `Matrix.euclideanControlTrajectory` reduces to the
homogeneous matrix-exponential flow $e^{t A} x_0$. -/
@[simp, grind =]
theorem euclideanControlTrajectory_zero_control [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (t : ℝ) :
    euclideanControlTrajectory A B x₀ 0 t = NormedSpace.exp (t • A) *ᵥ x₀ := by
  have h0 : (fun τ : ℝ ↦ B *ᵥ (0 : ℝ → m → ℝ) τ) = 0 := by
    ext τ i
    simp
  rw [euclideanControlTrajectory_def, h0, linearVariationOfConstants_zero_forcing, sub_zero]

/-- Factored propagator formula for the Euclidean linear control trajectory: whenever the control
$u$ is interval integrable on $0..t$,
$\phi^u_t(x_0) = e^{t A}\bigl(x_0 + \int_0^t e^{-\tau A} B u(\tau)\,d\tau\bigr)$. -/
theorem euclideanControlTrajectory_eq_exp_mulVec [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) {u : ℝ → m → ℝ} {t : ℝ} (hu : IntervalIntegrable u volume 0 t) :
    euclideanControlTrajectory A B x₀ u t =
      NormedSpace.exp (t • A) *ᵥ
        (x₀ + ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ u τ)) := by
  let LB : (m → ℝ) →L[ℝ] (n → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hf : IntervalIntegrable (fun τ ↦ B *ᵥ u τ) volume 0 t :=
    ⟨LB.integrable_comp hu.1, LB.integrable_comp hu.2⟩
  have hg : IntervalIntegrable
      (fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ u τ)) volume 0 t :=
    intervalIntegrable_exp_neg_mulVec_local A hf
  have hcomm :
      (∫ τ in (0 : ℝ)..t,
        NormedSpace.exp (t • A) *ᵥ (NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ u τ))) =
        NormedSpace.exp (t • A) *ᵥ
          ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ u τ) :=
    (NormedSpace.exp (t • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hg
  rw [euclideanControlTrajectory_def, linearVariationOfConstants_def, sub_zero, mulVec_add,
    ← hcomm]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [exp_smul_sub_mul_local, ← mulVec_mulVec]

/-- Cauchy-problem differential equation for `Matrix.euclideanControlTrajectory`: when the control
$u$ is continuous, the trajectory $x(t) = \phi^u_t(x_0)$ satisfies $\dot{x}(t) = A x(t) + B u(t)$
at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_euclideanControlTrajectory [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) {u : ℝ → m → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (euclideanControlTrajectory A B x₀ u)
      (A *ᵥ euclideanControlTrajectory A B x₀ u t + B *ᵥ u t) t := by
  let g : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ u τ)
  let F : ℝ → n → ℝ := fun s ↦ x₀ + ∫ τ in (0 : ℝ)..s, g τ
  have hg_cont : Continuous g :=
    continuous_mulVec_of_continuous
      ((continuous_exp_smul_local A).comp continuous_neg)
      (B.mulVecLin.toContinuousLinearMap.continuous.comp hu)
  have htraj_eq : euclideanControlTrajectory A B x₀ u =
      fun s ↦ NormedSpace.exp (s • A) *ᵥ F s := by
    ext s i
    rw [euclideanControlTrajectory_eq_exp_mulVec A B x₀ (hu.intervalIntegrable 0 s)]
  have hInt_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume _) hg_cont.continuousAt
  have hprod : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ F s)
      ((A * NormedSpace.exp (t • A)) *ᵥ F t + NormedSpace.exp (t • A) *ᵥ g t) t := by
    rw [hasDerivAt_pi]
    intro i
    have hi : ∀ j : n,
        HasDerivAt (fun s ↦ NormedSpace.exp (s • A) i j * F s j)
          ((A * NormedSpace.exp (t • A)) i j * F t j +
            NormedSpace.exp (t • A) i j * g t j) t := by
      intro j
      have hEij : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
          ((A * NormedSpace.exp (t • A)) i j) t := by
        open scoped Matrix.Norms.L2Operator in
        let pMat : Matrix n n ℝ →ₗ[ℝ] ℝ :=
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact pMat.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_exp_smul_const' A t)
      let pVec : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j
      have hIntj : HasDerivAt (fun s : ℝ ↦ (∫ τ in (0 : ℝ)..s, g τ) j) (g t j) t :=
        pVec.hasFDerivAt.comp_hasDerivAt t hInt_deriv
      have hFj : HasDerivAt (fun s ↦ F s j) (g t j) t :=
        hIntj.const_add (x₀ j)
      exact hEij.mul hFj
    simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hi j
  rw [htraj_eq]
  refine hprod.congr_deriv ?_
  have hcancel : NormedSpace.exp (t • A) *ᵥ g t = B *ᵥ u t := by
    dsimp only [g]
    rw [mulVec_mulVec, exp_smul_mul_exp_neg_smul_local, one_mulVec]
  rw [← mulVec_mulVec, hcancel]

end Trajectory

/-! ### 2. Indistinguishability and output equality across controls -/

section Indistinguishability
variable {n m l : Type*} [Fintype n] [DecidableEq n]

/-- Two states $x_0, x_1 \in \mathbb{R}^n$ are indistinguishable under the linear dynamics $A$ and
observation matrix $C$ if $x_1 - x_0 \in \ker(C e^{t A})$ for all $t \ge 0$. -/
def LinearIndistinguishable (A : Matrix n n ℝ) (C : Matrix l n ℝ) (x₀ x₁ : n → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (C * NormedSpace.exp (t • A)) *ᵥ (x₁ - x₀) = 0

/-- Defining condition for `Matrix.LinearIndistinguishable`. -/
theorem linearIndistinguishable_def (A : Matrix n n ℝ) (C : Matrix l n ℝ) (x₀ x₁ : n → ℝ) :
    LinearIndistinguishable A C x₀ x₁ =
      (∀ t : ℝ, 0 ≤ t → (C * NormedSpace.exp (t • A)) *ᵥ (x₁ - x₀) = 0) := by rfl

/-- Characterization of `Matrix.LinearIndistinguishable` via $(C e^{t A})(x_1 - x_0) = 0$ for all
$t \ge 0$. -/
@[grind =]
theorem linearIndistinguishable_iff {A : Matrix n n ℝ} {C : Matrix l n ℝ} {x₀ x₁ : n → ℝ} :
    LinearIndistinguishable A C x₀ x₁ ↔
      ∀ t : ℝ, 0 ≤ t → (C * NormedSpace.exp (t • A)) *ᵥ (x₁ - x₀) = 0 := Iff.rfl

/-- Reflexivity of `Matrix.LinearIndistinguishable`. -/
@[refl]
theorem LinearIndistinguishable.refl (A : Matrix n n ℝ) (C : Matrix l n ℝ) (x : n → ℝ) :
    LinearIndistinguishable A C x x := by
  intro t _
  rw [sub_self, mulVec_zero]

/-- Symmetry of `Matrix.LinearIndistinguishable`. -/
@[symm]
theorem LinearIndistinguishable.symm {A : Matrix n n ℝ} {C : Matrix l n ℝ} {x₀ x₁ : n → ℝ}
    (h : LinearIndistinguishable A C x₀ x₁) :
    LinearIndistinguishable A C x₁ x₀ := by
  intro t ht
  rw [← neg_sub, mulVec_neg, h t ht, neg_zero]

/-- Transitivity of `Matrix.LinearIndistinguishable`. -/
theorem LinearIndistinguishable.trans {A : Matrix n n ℝ} {C : Matrix l n ℝ} {x₀ x₁ x₂ : n → ℝ}
    (h₀₁ : LinearIndistinguishable A C x₀ x₁) (h₁₂ : LinearIndistinguishable A C x₁ x₂) :
    LinearIndistinguishable A C x₀ x₂ := by
  intro t ht
  have hsplit : x₂ - x₀ = (x₂ - x₁) + (x₁ - x₀) := by abel
  rw [hsplit, mulVec_add, h₁₂ t ht, h₀₁ t ht, add_zero]

/-- Two initial states $x_0, x_1 \in \mathbb{R}^n$ are indistinguishable under $(A, C)$ if and only
if they produce identical outputs $C \phi^u_t(x_0) = C \phi^u_t(x_1)$ for every $t \ge 0$ and every
interval-integrable control $u$ on $0..t$. -/
theorem linearIndistinguishable_iff_forall_output_eq [Fintype m] {A : Matrix n n ℝ}
    (B : Matrix n m ℝ) {C : Matrix l n ℝ} {x₀ x₁ : n → ℝ} :
    LinearIndistinguishable A C x₀ x₁ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ → m → ℝ, IntervalIntegrable u volume 0 t →
        C *ᵥ euclideanControlTrajectory A B x₀ u t =
          C *ᵥ euclideanControlTrajectory A B x₁ u t := by
  constructor
  · intro h t ht u hu
    rw [euclideanControlTrajectory_eq_exp_mulVec A B x₀ hu,
      euclideanControlTrajectory_eq_exp_mulVec A B x₁ hu]
    set J : n → ℝ := ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ u τ)
    have hdiff :
        C *ᵥ (NormedSpace.exp (t • A) *ᵥ (x₁ + J)) -
          C *ᵥ (NormedSpace.exp (t • A) *ᵥ (x₀ + J)) =
          (C * NormedSpace.exp (t • A)) *ᵥ (x₁ - x₀) := by
      rw [← mulVec_sub, ← mulVec_sub, add_sub_add_right_eq_sub, mulVec_mulVec]
    exact (sub_eq_zero.mp (hdiff.trans (h t ht))).symm
  · intro hout t ht
    have h0 := hout t ht 0 intervalIntegrable_const
    rw [euclideanControlTrajectory_zero_control, euclideanControlTrajectory_zero_control,
      mulVec_mulVec, mulVec_mulVec] at h0
    rw [mulVec_sub, ← h0, sub_self]

end Indistinguishability

/-! ### 3. Equivalence classes and structure of the origin indistinguishability submodule -/

section EquivalenceClasses
variable {n l : Type*} [Fintype n] [DecidableEq n]

/-- Indistinguishability `Matrix.LinearIndistinguishable A C` is an equivalence relation on
$\mathbb{R}^n$. -/
theorem equivalence_linearIndistinguishable (A : Matrix n n ℝ) (C : Matrix l n ℝ) :
    Equivalence (LinearIndistinguishable A C) :=
  ⟨LinearIndistinguishable.refl A C, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The origin indistinguishability submodule $I(0) = \{x \in \mathbb{R}^n \mid 0\,I\,x\}$ of
states indistinguishable from $0$ under $(A, C)$. -/
def indistinguishableOriginSubmodule (A : Matrix n n ℝ) (C : Matrix l n ℝ) :
    Submodule ℝ (n → ℝ) where
  carrier := {x : n → ℝ | LinearIndistinguishable A C 0 x}
  zero_mem' := LinearIndistinguishable.refl A C 0
  add_mem' {x y} hx hy t ht := by
    have hx' := hx t ht
    have hy' := hy t ht
    rw [sub_zero] at hx' hy' ⊢
    rw [mulVec_add, hx', hy', add_zero]
  smul_mem' c {x} hx t ht := by
    have hx' := hx t ht
    rw [sub_zero] at hx' ⊢
    rw [mulVec_smul, hx', smul_zero]

/-- Underlying carrier set of `Matrix.indistinguishableOriginSubmodule`. -/
theorem indistinguishableOriginSubmodule_def (A : Matrix n n ℝ) (C : Matrix l n ℝ) :
    (indistinguishableOriginSubmodule A C : Set (n → ℝ)) =
      {x : n → ℝ | LinearIndistinguishable A C 0 x} := by rfl

/-- Membership characterization of `Matrix.indistinguishableOriginSubmodule`. -/
@[simp, grind =]
theorem mem_indistinguishableOriginSubmodule_iff {A : Matrix n n ℝ} {C : Matrix l n ℝ}
    {x : n → ℝ} :
    x ∈ indistinguishableOriginSubmodule A C ↔ LinearIndistinguishable A C 0 x := Iff.rfl

/-- Two states $x_0, x_1 \in \mathbb{R}^n$ are indistinguishable under $(A, C)$ if and only if
their difference $x_1 - x_0$ lies in `Matrix.indistinguishableOriginSubmodule A C`. -/
theorem linearIndistinguishable_iff_sub_mem {A : Matrix n n ℝ} {C : Matrix l n ℝ}
    {x₀ x₁ : n → ℝ} :
    LinearIndistinguishable A C x₀ x₁ ↔ x₁ - x₀ ∈ indistinguishableOriginSubmodule A C := by
  simp [linearIndistinguishable_iff]

/-- Continuous-time kernel-intersection formula for the origin indistinguishability class:
$I(0) = \bigcap_{t \ge 0} \ker(C e^{t A})$. -/
theorem coe_indistinguishableOriginSubmodule_eq_iInter (A : Matrix n n ℝ) (C : Matrix l n ℝ) :
    (indistinguishableOriginSubmodule A C : Set (n → ℝ)) =
      ⋂ t ≥ (0 : ℝ), (LinearMap.ker (C * NormedSpace.exp (t • A)).mulVecLin : Set (n → ℝ)) := by
  ext x
  simp [linearIndistinguishable_iff]

private lemma exp_smul_mulVec_mem_unobservableSubmodule {A : Matrix n n ℝ} {C : Matrix l n ℝ}
    {y : n → ℝ} (hy : y ∈ unobservableSubmodule A C) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ y ∈ unobservableSubmodule A C := by
  rw [mem_unobservableSubmodule_iff] at hy ⊢
  intro m
  ext i
  let φ : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ((C * A ^ m * M) *ᵥ y) i
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, add_mulVec]
      map_smul' := fun r M ↦ by simp [Matrix.mul_smul, smul_mulVec] }
  have hφ_cont : Continuous φ := by
    change Continuous fun M : Matrix n n ℝ ↦ ∑ r : n, (∑ s : n, (C * A ^ m) i s * M s r) * y r
    fun_prop
  have hclosed : IsClosed (LinearMap.ker φ : Set (Matrix n n ℝ)) :=
    isClosed_singleton.preimage hφ_cont
  have hmem : NormedSpace.exp (t • A) ∈ LinearMap.ker φ := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (t • A)]
    refine tsum_mem hclosed fun k ↦ ?_
    rw [smul_pow]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    change ((C * A ^ m * A ^ k) *ᵥ y) i = 0
    rw [Matrix.mul_assoc, ← pow_add, hy (m + k), Pi.zero_apply]
  change ((C * A ^ m) *ᵥ (NormedSpace.exp (t • A) *ᵥ y)) i = 0
  rw [mulVec_mulVec]
  exact hmem

private lemma mul_pow_mulVec_exp_smul_eq_zero_of_pos {A : Matrix n n ℝ} {C : Matrix l n ℝ}
    {x : n → ℝ} (hx : x ∈ indistinguishableOriginSubmodule A C) :
    ∀ (k : ℕ) {t : ℝ}, 0 < t → (C * A ^ k) *ᵥ (NormedSpace.exp (t • A) *ᵥ x) = 0 := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have hxt := hx t ht.le
    simpa [sub_zero, mulVec_mulVec] using hxt
  | succ k ih =>
    intro t ht
    ext i
    let L : (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ((C * A ^ k) *ᵥ v) i
        map_add' := fun v w ↦ by simp [mulVec_add]
        map_smul' := fun r v ↦ by simp [mulVec_smul] }
    have hd :
        HasDerivAt (fun s : ℝ ↦ ((C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ x)) i)
          (((C * A ^ (k + 1)) *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) i) t := by
      have hcomp :=
        L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_mulVec A x t)
      have heq : L ((A * NormedSpace.exp (t • A)) *ᵥ x) =
          ((C * A ^ (k + 1)) *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) i := by
        change ((C * A ^ k) *ᵥ ((A * NormedSpace.exp (t • A)) *ᵥ x)) i = _
        rw [mulVec_mulVec x (C * A ^ k) (A * NormedSpace.exp (t • A)),
          ← Matrix.mul_assoc (C * A ^ k) A (NormedSpace.exp (t • A)),
          Matrix.mul_assoc C (A ^ k) A, ← pow_succ,
          ← mulVec_mulVec x (C * A ^ (k + 1)) (NormedSpace.exp (t • A))]
      exact heq ▸ hcomp
    have hev :
        (fun s : ℝ ↦ ((C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ x)) i) =ᶠ[nhds t] 0 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ congrFun (ih hs) i
    have hd0 :
        HasDerivAt (fun s : ℝ ↦ ((C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ x)) i) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    exact hd.unique hd0

/-- The continuous-time origin indistinguishability submodule coincides with the algebraic Kalman
unobservable submodule $\bigcap_{k \in \mathbb{N}} \ker(C A^k)$. -/
theorem indistinguishableOriginSubmodule_eq_unobservableSubmodule (A : Matrix n n ℝ)
    (C : Matrix l n ℝ) :
    indistinguishableOriginSubmodule A C = Matrix.unobservableSubmodule A C := by
  ext x
  constructor
  · intro hx
    have hexp1 : NormedSpace.exp ((1 : ℝ) • A) *ᵥ x ∈ unobservableSubmodule A C :=
      mem_unobservableSubmodule_iff.mpr fun k ↦
        mul_pow_mulVec_exp_smul_eq_zero_of_pos hx k zero_lt_one
    have hback := exp_smul_mulVec_mem_unobservableSubmodule hexp1 (-1 : ℝ)
    rwa [mulVec_mulVec, ← exp_smul_add_mul_local, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
      one_mulVec] at hback
  · intro hx
    rw [mem_indistinguishableOriginSubmodule_iff, linearIndistinguishable_iff]
    intro t _
    have hmem := exp_smul_mulVec_mem_unobservableSubmodule hx t
    have h0 := (mem_unobservableSubmodule_iff.mp hmem) 0
    simpa [sub_zero, mulVec_mulVec] using h0

/-- Cayley–Hamilton finite-horizon kernel-intersection formula for the origin indistinguishability
submodule: $I(0) = \bigcap_{k = 0}^{|n| - 1} \ker(C A^k)$. -/
theorem indistinguishableOriginSubmodule_eq_iInf_ker_fin (A : Matrix n n ℝ) (C : Matrix l n ℝ) :
    indistinguishableOriginSubmodule A C =
      ⨅ k : Fin (Fintype.card n), LinearMap.ker (C * A ^ (k : ℕ)).mulVecLin := by
  rw [indistinguishableOriginSubmodule_eq_unobservableSubmodule, ← unobservableSubmoduleUpTo_card]
  ext x
  rw [mem_unobservableSubmoduleUpTo_iff, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩

/-- Coset structure of indistinguishability equivalence classes: the equivalence class
$I(x) = \{y \in \mathbb{R}^n \mid x\,I\,y\}$ equals the affine translate $x + I(0)$. -/
theorem indistinguishableClass_eq_image_add (A : Matrix n n ℝ) (C : Matrix l n ℝ) (x : n → ℝ) :
    {y : n → ℝ | LinearIndistinguishable A C x y} =
      (fun z ↦ x + z) '' (indistinguishableOriginSubmodule A C : Set (n → ℝ)) := by
  ext y
  change LinearIndistinguishable A C x y ↔ _
  rw [linearIndistinguishable_iff_sub_mem, Set.mem_image]
  simp only [SetLike.mem_coe]
  exact ⟨fun hy ↦ ⟨y - x, hy, add_sub_cancel x y⟩,
    fun ⟨z, hz, hxz⟩ ↦ hxz ▸ (add_sub_cancel_left x z).symm ▸ hz⟩

end EquivalenceClasses

/-! ### 4. Kalman observability criterion and concrete `Fin 2` witnesses -/

section Observability
variable {n l : Type*} [Fintype n] [DecidableEq n]

/-- A continuous-time Euclidean linear control system with drift $A$ and output map $C$ is
observable if the origin indistinguishability submodule $I(0)$ is trivial (`⊥`). -/
def IsEuclideanObservable (A : Matrix n n ℝ) (C : Matrix l n ℝ) : Prop :=
  indistinguishableOriginSubmodule A C = ⊥

/-- Defining proposition for `Matrix.IsEuclideanObservable`. -/
theorem isEuclideanObservable_def (A : Matrix n n ℝ) (C : Matrix l n ℝ) :
    IsEuclideanObservable A C = (indistinguishableOriginSubmodule A C = ⊥) := by rfl

/-- Characterization of `Matrix.IsEuclideanObservable` as triviality of
`Matrix.indistinguishableOriginSubmodule`. -/
@[simp, grind =]
theorem isEuclideanObservable_iff {A : Matrix n n ℝ} {C : Matrix l n ℝ} :
    IsEuclideanObservable A C ↔ indistinguishableOriginSubmodule A C = ⊥ := Iff.rfl

/-- State-distinguishability characterization of `Matrix.IsEuclideanObservable`: $(A, C)$ is
observable if and only if any two indistinguishable states are equal. -/
theorem isEuclideanObservable_iff_forall_eq {A : Matrix n n ℝ} {C : Matrix l n ℝ} :
    IsEuclideanObservable A C ↔
      ∀ x₀ x₁ : n → ℝ, LinearIndistinguishable A C x₀ x₁ → x₀ = x₁ := by
  rw [isEuclideanObservable_iff, Submodule.eq_bot_iff]
  constructor
  · intro hbot x₀ x₁ h₀₁
    exact (sub_eq_zero.mp (hbot (x₁ - x₀) (linearIndistinguishable_iff_sub_mem.mp h₀₁))).symm
  · intro hinj x hx
    exact (hinj 0 x (mem_indistinguishableOriginSubmodule_iff.mp hx)).symm

/-- Equivalence between continuous-time Euclidean observability `Matrix.IsEuclideanObservable` and
algebraic Kalman observability `Matrix.IsObservable`. -/
theorem isEuclideanObservable_iff_isObservable {A : Matrix n n ℝ} {C : Matrix l n ℝ} :
    IsEuclideanObservable A C ↔ Matrix.IsObservable A C := by
  rw [isEuclideanObservable_iff, isObservable_iff,
    indistinguishableOriginSubmodule_eq_unobservableSubmodule]

/-- Kalman observability rank criterion: $(A, C)$ is observable in the Euclidean continuous-time
sense if and only if the Kalman observability matrix `Matrix.observabilityMatrix A C` has full
column rank `Fintype.card n`. -/
theorem isEuclideanObservable_iff_observabilityMatrix_rank {A : Matrix n n ℝ} {C : Matrix l n ℝ} :
    IsEuclideanObservable A C ↔ (Matrix.observabilityMatrix A C).rank = Fintype.card n := by
  rw [isEuclideanObservable_iff_isObservable, isObservable_iff,
    unobservableSubmodule_eq_ker_observabilityMatrix, Matrix.rank]
  have hrn := (observabilityMatrix A C).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  constructor
  · intro hker
    rw [hker, finrank_bot, add_zero] at hrn
    exact hrn
  · intro hrank
    have hker0 : Module.finrank ℝ (LinearMap.ker (observabilityMatrix A C).mulVecLin) = 0 := by
      omega
    exact Submodule.finrank_eq_zero.mp hker0

/-- Concrete `Fin 2` witnesses exhibiting both an observable pair `(A, C)` with full Kalman
observability rank `2` and an unobservable pair `(A', C')` with nontrivial origin
indistinguishability submodule. -/
theorem exists_isEuclideanObservable_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      IsEuclideanObservable A C ∧ (observabilityMatrix A C).rank = 2) ∧
    (∃ (A' : Matrix (Fin 2) (Fin 2) ℝ) (C' : Matrix (Fin 1) (Fin 2) ℝ),
      ¬ IsEuclideanObservable A' C' ∧
        Nontrivial (indistinguishableOriginSubmodule A' C')) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hobs : IsEuclideanObservable A C := by
    rw [isEuclideanObservable_iff_isObservable, isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := congrFun (hv 0) 0
    have h1 := congrFun (hv 1) 0
    have hv0 : v 0 = 0 := by
      simpa [A, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hv1 : v 1 = 0 := by
      simpa [A, C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hrank : (observabilityMatrix A C).rank = 2 := by
    simpa using isEuclideanObservable_iff_observabilityMatrix_rank.mp hobs
  let A' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (i : ℝ) + 1 else 0
  let v : Fin 2 → ℝ := Pi.single 1 1
  have hv_mem : v ∈ indistinguishableOriginSubmodule A' C := by
    rw [indistinguishableOriginSubmodule_eq_iInf_ker_fin, Submodule.mem_iInf]
    intro k
    rw [LinearMap.mem_ker, mulVecLin_apply]
    have hk2 : (k : ℕ) < 2 := by simpa using k.isLt
    have hcases : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by omega
    rcases hcases with hk | hk
    · rw [hk]
      ext i
      fin_cases i
      simp [C, v, Matrix.mulVec, dotProduct]
    · rw [hk]
      ext i
      fin_cases i
      simp [A', C, v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [v] at h1
  have hnt : Nontrivial (indistinguishableOriginSubmodule A' C) :=
    ⟨⟨0, Submodule.zero_mem _⟩, ⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h).symm⟩
  have hnobs : ¬ IsEuclideanObservable A' C := by
    rw [isEuclideanObservable_iff]
    intro hbot
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  exact ⟨⟨A, C, hobs, hrank⟩, ⟨A', C, hnobs, hnt⟩⟩

end Observability

end Papers.arxiv_2503_19899
end
