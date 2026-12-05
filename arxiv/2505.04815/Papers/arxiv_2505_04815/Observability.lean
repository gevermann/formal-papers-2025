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

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2505_04815.Defs

import PaperLib.Optimization.Control.Controllability.Basic
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Observability of Linear and Nonlinear Dynamical Systems (Appendix A)

Formalization of Appendix A of "Causal Discovery in Symmetric Dynamic Systems with Convergent
Cross Mapping" (`arXiv:2505.04815v1`) under standard Lean axioms, covering:

* Lie derivatives along smooth ODE trajectories, higher time derivatives of scalar outputs, and
  the Jacobian identification between `Dynamics.normalOutputCoord` and `observabilityMatrix`.
* Reduction of the nonlinear observability matrix to the Kalman observability matrix for linear
  systems.
* Exact linear state observability iff full Kalman observability rank (for both autonomous and
  controlled linear systems).
* Nonlinear counterexamples showing that full rank of the observability matrix is neither
  necessary nor sufficient for global state observability (resolving the overbroad global
  "if and only if" wording of Appendix A Theorem 1), together with the repaired local
  Hermann-Krener observability theorem via the inverse function theorem.
* Concrete observability analyses of the Rössler system (`h = z` rank-deficient on `z = 0`,
  `h' = x + z` full rank at the origin) and the nine-dimensional Lorenz system (`h = x₉`
  rank-deficient at the origin and globally unobservable).

## Main declarations

* `hasDerivAt_iteratedLieDeriv_comp`, `iteratedDeriv_comp_eq_iteratedLieDeriv`,
  `normalOutputCoord_eq_of_eqOn_Icc`, `fderiv_normalOutputCoord_eq_observabilityMatrix`,
  `observabilityMatrix_linear_eq_kalman`: Lie-derivative trajectory calculus and Kalman reduction.
* `IsStateObservableOn`, `IsLinearControlledObservableOn`,
  `linear_autonomous_stateObservable_iff_observabilityRank`,
  `linear_controlled_stateObservable_iff_observabilityRank`,
  `linear_scalar_stateObservable_iff_observabilityRank`: linear state observability theorem.
* `nonlinear_observable_not_fullRank`, `nonlinear_fullRank_everywhere_not_globalObservable`,
  `nonlinear_localObservable_of_fullRank`: nonlinear observability counterexamples and repaired
  local observability theorem.
* `rosslerVec`, `rossler_obsZ_det_zero_on_plane`, `rossler_obsXZ_det_origin`,
  `rossler_obsXZ_rank_origin_canonical`: Rössler observability analysis.
* `lorenz9DVec`, `lorenz9D_obsX9_det_zero_origin`, `lorenz9D_obsX9_not_stateObservable`:
  nine-dimensional Lorenz observability deficiency and global unobservability from `x₉`.
-/

public section

open Filter Finset Function Set
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2505_04815

/-! ### 1. Lie Derivatives along Trajectories and the Kalman Bridge -/

section LieTrajectoryCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any differentiable trajectory `γ` of `v`, the time derivative of the `k`-th iterated
Lie derivative `L_v^k h (γ t)` equals the `(k + 1)`-th iterated Lie derivative
`L_v^{k + 1} h (γ t)`. -/
theorem hasDerivAt_iteratedLieDeriv_comp {v : E → E} {h : E → ℝ} {γ : ℝ → E} {k : ℕ} {t : ℝ}
    (hγ : HasDerivAt γ (v (γ t)) t)
    (hd : DifferentiableAt ℝ (Dynamics.iteratedLieDeriv v k h) (γ t)) :
    HasDerivAt (fun s ↦ Dynamics.iteratedLieDeriv v k h (γ s))
      (Dynamics.iteratedLieDeriv v (k + 1) h (γ t)) t := by
  simpa [Function.comp_def, Dynamics.iteratedLieDeriv_succ, Dynamics.lieDeriv_def] using
    hd.hasFDerivAt.comp_hasDerivAt t hγ

/-- On all of `ℝ`, the `k`-th time derivative of `h ∘ γ` along a global trajectory `γ` of `v`
equals the `k`-th iterated Lie derivative `L_v^k h (γ t)`. -/
theorem iteratedDeriv_comp_eq_iteratedLieDeriv {v : E → E} {h : E → ℝ} {γ : ℝ → E} {k : ℕ}
    (hγ : ∀ s, HasDerivAt γ (v (γ s)) s)
    (hd : ∀ j < k, Differentiable ℝ (Dynamics.iteratedLieDeriv v j h)) (t : ℝ) :
    iteratedDeriv k (fun s ↦ h (γ s)) t = Dynamics.iteratedLieDeriv v k h (γ t) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s ↦ h (γ s)) =
        fun s ↦ Dynamics.iteratedLieDeriv v k h (γ s) :=
      funext fun s ↦ ih (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)) s
    rw [hfun]
    exact (hasDerivAt_iteratedLieDeriv_comp (hγ t) (hd k (Nat.lt_succ_self k) (γ t))).deriv

private lemma eq_of_deriv_eq_on_Ioo {f g : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hf : ContinuousOn f (Set.Icc 0 tf)) (hg : ContinuousOn g (Set.Icc 0 tf))
    (hfg : Set.EqOn f g (Set.Ioo 0 tf)) : f 0 = g 0 := by
  have hcl : (0 : ℝ) ∈ closure (Set.Ioo 0 tf) := by
    rw [closure_Ioo htf.ne]; exact Set.left_mem_Icc.mpr htf.le
  have hsub : ContinuousWithinAt (fun t ↦ f t - g t) (Set.Ioo 0 tf) 0 :=
    ((hf 0 (Set.left_mem_Icc.mpr htf.le)).mono Set.Ioo_subset_Icc_self).sub
      ((hg 0 (Set.left_mem_Icc.mpr htf.le)).mono Set.Ioo_subset_Icc_self)
  have hzero : Tendsto (fun t ↦ f t - g t) (𝓝[Set.Ioo 0 tf] 0) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht; simp [hfg ht]
  have hne : (𝓝[Set.Ioo 0 tf] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub hzero)

/-- If two smooth trajectories of `v` produce identical scalar measurements on `[0, tf]` with
`0 < tf`, then all iterated Lie derivatives up to order `m - 1` agree at `t = 0`, i.e., their
Lie-derivative differential maps coincide at their initial states. -/
theorem normalOutputCoord_eq_of_eqOn_Icc {v : E → E} {h : E → ℝ} {γ₁ γ₂ : ℝ → E} {m : ℕ} {tf : ℝ}
    (htf : 0 < tf) (hγ₁ : ∀ s, HasDerivAt γ₁ (v (γ₁ s)) s) (hγ₂ : ∀ s, HasDerivAt γ₂ (v (γ₂ s)) s)
    (hd : ∀ j < m, Differentiable ℝ (Dynamics.iteratedLieDeriv v j h))
    (heq : ∀ t ∈ Set.Icc 0 tf, h (γ₁ t) = h (γ₂ t)) :
    Dynamics.normalOutputCoord v h m (γ₁ 0) = Dynamics.normalOutputCoord v h m (γ₂ 0) := by
  have hiter : ∀ k < m, ∀ t ∈ Set.Ioo 0 tf,
      iteratedDeriv k (fun s ↦ h (γ₁ s)) t = iteratedDeriv k (fun s ↦ h (γ₂ s)) t := by
    intro k hk
    induction k with
    | zero => intro t ht; simpa [iteratedDeriv_zero] using heq t (Set.Ioo_subset_Icc_self ht)
    | succ k ih =>
      intro t ht; rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hev : iteratedDeriv k (fun s ↦ h (γ₁ s)) =ᶠ[𝓝 t]
          iteratedDeriv k (fun s ↦ h (γ₂ s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact ih (Nat.lt_of_succ_lt hk) s hs
      exact hev.deriv_eq
  ext k; rw [Dynamics.normalOutputCoord_def, Dynamics.normalOutputCoord_def]
  have hf_cont : Continuous (fun s ↦ Dynamics.iteratedLieDeriv v k.1 h (γ₁ s)) :=
    (hd k.1 k.2).continuous.comp (continuous_iff_continuousAt.mpr fun s ↦ (hγ₁ s).continuousAt)
  have hg_cont : Continuous (fun s ↦ Dynamics.iteratedLieDeriv v k.1 h (γ₂ s)) :=
    (hd k.1 k.2).continuous.comp (continuous_iff_continuousAt.mpr fun s ↦ (hγ₂ s).continuousAt)
  refine eq_of_deriv_eq_on_Ioo htf hf_cont.continuousOn hg_cont.continuousOn ?_
  intro t ht; dsimp only
  rw [← iteratedDeriv_comp_eq_iteratedLieDeriv hγ₁ (fun j hj ↦ hd j (lt_trans hj k.2)) t,
      ← iteratedDeriv_comp_eq_iteratedLieDeriv hγ₂ (fun j hj ↦ hd j (lt_trans hj k.2)) t]
  exact hiter k.1 k.2 t ht

/-- When each `L_v^i h` (`i < m`) is differentiable at `x`, the Fréchet derivative of
`Dynamics.normalOutputCoord v h m` at `x` acts by left multiplication by
`observabilityMatrix v h x`. -/
theorem fderiv_normalOutputCoord_eq_observabilityMatrix {m : ℕ}
    {v : (Fin m → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (Dynamics.iteratedLieDeriv v i.1 h) x) (w : Fin m → ℝ) :
    fderiv ℝ (Dynamics.normalOutputCoord v h m) x w = (observabilityMatrix v h x).mulVec w := by
  have hpi : HasFDerivAt (Dynamics.normalOutputCoord v h m)
      (ContinuousLinearMap.pi fun i : Fin m ↦
        fderiv ℝ (Dynamics.iteratedLieDeriv v i.1 h) x) x := by
    rw [hasFDerivAt_pi]
    intro i
    have hfun : (fun y ↦ Dynamics.normalOutputCoord v h m y i) =
        Dynamics.iteratedLieDeriv v i.1 h := by
      funext y; exact Dynamics.normalOutputCoord_def v h m y i
    rw [hfun]
    exact (hd i).hasFDerivAt
  rw [hpi.fderiv]; ext i; rw [ContinuousLinearMap.pi_apply, observabilityMatrix_mulVec]

private lemma iteratedLieDeriv_linear_eq {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 1) (Fin m) ℝ) (k : ℕ) (x : Fin m → ℝ) :
    Dynamics.iteratedLieDeriv (fun y ↦ A *ᵥ y) k (fun y ↦ (C *ᵥ y) 0) x =
      ((C * A ^ k) *ᵥ x) 0 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.iteratedLieDeriv_succ, funext ih]
    let L : (Fin m → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp (C * A ^ k).mulVecLin.toContinuousLinearMap
    change Dynamics.lieDeriv (fun y ↦ A *ᵥ y) L x = ((C * A ^ (k + 1)) *ᵥ x) 0
    rw [Dynamics.lieDeriv_clm]
    change ((C * A ^ k) *ᵥ (A *ᵥ x)) 0 = ((C * A ^ (k + 1)) *ᵥ x) 0
    rw [Matrix.mulVec_mulVec, pow_succ, Matrix.mul_assoc]

/-- For a linear vector field `v(x) = A x` and scalar linear output `h(x) = (C x)₀`, the
nonlinear observability matrix `observabilityMatrix` agrees identically with the Kalman
observability matrix `Matrix.observabilityMatrix A C`. -/
theorem observabilityMatrix_linear_eq_kalman {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 1) (Fin m) ℝ)
    (x : Fin m → ℝ) (i j : Fin m) :
    observabilityMatrix (fun y ↦ A *ᵥ y) (fun y ↦ (C *ᵥ y) 0) x i j =
      Matrix.observabilityMatrix A C (i.cast (Fintype.card_fin m).symm, 0) j := by
  rw [observabilityMatrix_apply, Matrix.observabilityMatrix_apply,
    funext (iteratedLieDeriv_linear_eq A C i.1)]
  let L : (Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp (C * A ^ i.1).mulVecLin.toContinuousLinearMap
  change fderiv ℝ (fun y ↦ L y) x (Pi.single j 1) = (C * A ^ i.1) 0 j
  rw [L.hasFDerivAt.fderiv]
  change ((C * A ^ i.1) *ᵥ Pi.single j (1 : ℝ)) 0 = (C * A ^ i.1) 0 j
  simp [Matrix.mulVec_single]

end LieTrajectoryCalculus

/-! ### 2. Linear State Observability Theorem (Appendix A Theorem 1) -/

section LinearObservability

/-- A nonlinear autonomous system `x' = v(x)`, `s = h(x)` is *state observable* on `[0, tf]` if
the initial state `x(0)` is uniquely determined by the output `h(x(t))` over `t ∈ [0, tf]`. -/
def IsStateObservableOn {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (tf : ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ → Fin m → ℝ,
    (∀ t, HasDerivAt x₁ (v (x₁ t)) t) → (∀ t, HasDerivAt x₂ (v (x₂ t)) t) →
    (∀ t ∈ Set.Icc 0 tf, h (x₁ t) = h (x₂ t)) → x₁ 0 = x₂ 0

theorem isStateObservableOn_def {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (tf : ℝ) :
    IsStateObservableOn v h tf ↔
      ∀ x₁ x₂ : ℝ → Fin m → ℝ,
        (∀ t, HasDerivAt x₁ (v (x₁ t)) t) → (∀ t, HasDerivAt x₂ (v (x₂ t)) t) →
        (∀ t ∈ Set.Icc 0 tf, h (x₁ t) = h (x₂ t)) → x₁ 0 = x₂ 0 := Iff.rfl

@[simp]
theorem isStateObservableOn_iff {m : ℕ}
    (v : (Fin m → ℝ) → (Fin m → ℝ)) (h : (Fin m → ℝ) → ℝ) (tf : ℝ) :
    IsStateObservableOn v h tf ↔
      ∀ x₁ x₂ : ℝ → Fin m → ℝ,
        (∀ t, HasDerivAt x₁ (v (x₁ t)) t) → (∀ t, HasDerivAt x₂ (v (x₂ t)) t) →
        (∀ t ∈ Set.Icc 0 tf, h (x₁ t) = h (x₂ t)) → x₁ 0 = x₂ 0 := Iff.rfl

/-- A controlled linear system `x' = A x + B u`, `s = C x` is *state observable* on `[0, tf]`
for input `u` if the initial state `x(0)` is uniquely determined by `C x(t)` on `[0, tf]`. -/
def IsLinearControlledObservableOn {m p k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin k → ℝ) (tf : ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ → Fin m → ℝ,
    Matrix.IsControlledLinearTrajectory A B u x₁ →
    Matrix.IsControlledLinearTrajectory A B u x₂ →
    (∀ t ∈ Set.Icc 0 tf, C *ᵥ x₁ t = C *ᵥ x₂ t) → x₁ 0 = x₂ 0

theorem isLinearControlledObservableOn_def {m p k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin k → ℝ) (tf : ℝ) :
    IsLinearControlledObservableOn A B C u tf ↔
      ∀ x₁ x₂ : ℝ → Fin m → ℝ,
        Matrix.IsControlledLinearTrajectory A B u x₁ →
        Matrix.IsControlledLinearTrajectory A B u x₂ →
        (∀ t ∈ Set.Icc 0 tf, C *ᵥ x₁ t = C *ᵥ x₂ t) → x₁ 0 = x₂ 0 := Iff.rfl

@[simp]
theorem isLinearControlledObservableOn_iff {m p k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin k → ℝ) (tf : ℝ) :
    IsLinearControlledObservableOn A B C u tf ↔
      ∀ x₁ x₂ : ℝ → Fin m → ℝ,
        Matrix.IsControlledLinearTrajectory A B u x₁ →
        Matrix.IsControlledLinearTrajectory A B u x₂ →
        (∀ t ∈ Set.Icc 0 tf, C *ᵥ x₁ t = C *ᵥ x₂ t) → x₁ 0 = x₂ 0 := Iff.rfl

private lemma linear_homog_pow_mulVec_zero_of_Icc {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin p) (Fin m) ℝ}
    {z : ℝ → Fin m → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hz : ∀ t, HasDerivAt z (A *ᵥ z t) t) (hCz : ∀ t ∈ Set.Icc 0 tf, C *ᵥ z t = 0) :
    ∀ k : ℕ, (C * A ^ k) *ᵥ z 0 = 0 := by
  have hIoo : ∀ k : ℕ, ∀ t ∈ Set.Ioo 0 tf, (C * A ^ k) *ᵥ z t = 0 := by
    intro k; induction k with
    | zero => intro t ht; simpa [Matrix.mul_one] using hCz t (Set.Ioo_subset_Icc_self ht)
    | succ k ih =>
      intro t ht; ext r
      have hcoord : ∀ j, HasDerivAt (fun s ↦ z s j) ((A *ᵥ z t) j) t := hasDerivAt_pi.1 (hz t)
      have hderiv : HasDerivAt (fun s ↦ ((C * A ^ k) *ᵥ z s) r)
          (((C * A ^ k) *ᵥ (A *ᵥ z t)) r) t := by
        simpa only [Matrix.mulVec, dotProduct] using
          HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul ((C * A ^ k) r j)
      have hev : (fun s ↦ ((C * A ^ k) *ᵥ z s) r) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact congrFun (ih s hs) r
      have hzero : ((C * A ^ k) *ᵥ (A *ᵥ z t)) r = 0 :=
        hderiv.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
      simpa [pow_succ, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hzero
  intro k; ext r
  have hcont : Continuous (fun s ↦ ((C * A ^ k) *ᵥ z s) r) :=
    (continuous_apply r).comp ((C * A ^ k).mulVecLin.toContinuousLinearMap.continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hz s).continuousAt))
  exact eq_of_deriv_eq_on_Ioo htf hcont.continuousOn continuousOn_const
    fun t ht ↦ congrFun (hIoo k t ht) r

private lemma mulVec_exp_smul_eq_zero_of_mem_unobservable {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin p) (Fin m) ℝ}
    {v : Fin m → ℝ} (hv : v ∈ Matrix.unobservableSubmodule A C) (t : ℝ) :
    C *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = 0 := by
  open Matrix.Norms.L2Operator in
  have hv_all : ∀ k : ℕ, (C * A ^ k) *ᵥ v = 0 := Matrix.mem_unobservableSubmodule_iff.mp hv
  let F : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin p → ℝ) :=
    (LinearMap.mk₂ ℝ (fun (M : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) ↦ (C * M) *ᵥ w)
      (fun M₁ M₂ w ↦ by simp [Matrix.mul_add, Matrix.add_mulVec])
      (fun c M w ↦ by simp [Matrix.mul_smul, Matrix.smul_mulVec])
      (fun M w₁ w₂ ↦ by simp [Matrix.mulVec_add])
      (fun c M w ↦ by simp [Matrix.mulVec_smul])).flip v |>.toContinuousLinearMap
  have hexp : NormedSpace.exp (t • A) = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (t • A) ^ n := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hF : F (NormedSpace.exp (t • A)) =
      ∑' n : ℕ, F (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) := by
    rw [hexp]; exact F.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A))
  have hterm : ∀ n : ℕ, F (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) = 0 := fun n ↦ by
    change (C * (((n.factorial : ℝ)⁻¹) • (t • A) ^ n)) *ᵥ v = 0
    rw [smul_pow, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hv_all n, smul_zero, smul_zero]
  rw [Matrix.mulVec_mulVec]; change F (NormedSpace.exp (t • A)) = 0; rw [hF]; simp [hterm]

/-- **Appendix A Theorem 1 (Controlled linear systems)**: For any `tf > 0` and any input `u`
admitting at least one controlled trajectory of `x' = A x + B u`, the system is state observable
on `[0, tf]` if and only if its Kalman observability matrix has full rank `m`. -/
theorem linear_controlled_stateObservable_iff_observabilityRank {m p k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin k → ℝ) {tf : ℝ} (htf : 0 < tf)
    (hex : ∃ x, Matrix.IsControlledLinearTrajectory A B u x) :
    IsLinearControlledObservableOn A B C u tf ↔ Matrix.observabilityRank A C = m := by
  have hrk : Matrix.observabilityRank A C = m ↔ Matrix.unobservableSubmodule A C = ⊥ := by
    simpa [Fintype.card_fin] using
      (Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot A C)
  rw [hrk]
  constructor
  · intro hobs; rw [Submodule.eq_bot_iff]; intro v hv
    rcases hex with ⟨x₁, hx₁⟩
    open Matrix.Norms.L2Operator in
    let z : ℝ → Fin m → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ v
    have hz : ∀ t, HasDerivAt z (A *ᵥ z t) t := fun t ↦ by
      simpa [z, Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A v t
    have hx₂ : Matrix.IsControlledLinearTrajectory A B u (fun t ↦ x₁ t + z t) := by
      rw [Matrix.isControlledLinearTrajectory_iff] at hx₁ ⊢; intro t
      have hadd := (hx₁ t).add (hz t)
      have hvec : A *ᵥ x₁ t + B *ᵥ u t + A *ᵥ z t = A *ᵥ (x₁ t + z t) + B *ᵥ u t := by
        rw [Matrix.mulVec_add]; abel
      rwa [hvec] at hadd
    have hout : ∀ t ∈ Set.Icc 0 tf, C *ᵥ x₁ t = C *ᵥ (x₁ t + z t) := fun t _ ↦ by
      rw [Matrix.mulVec_add, mulVec_exp_smul_eq_zero_of_mem_unobservable hv t, add_zero]
    have h0 : x₁ 0 = x₁ 0 + z 0 :=
      (isLinearControlledObservableOn_iff A B C u tf).mp hobs x₁ (fun t ↦ x₁ t + z t) hx₁ hx₂ hout
    have hz0 : z 0 = v := by simp [z, NormedSpace.exp_zero]
    rw [hz0] at h0
    have : x₁ 0 + 0 = x₁ 0 + v := by simpa using h0
    exact (add_left_cancel this).symm
  · intro hbot; rw [isLinearControlledObservableOn_iff]; intro x₁ x₂ hx₁ hx₂ hout
    rw [Matrix.isControlledLinearTrajectory_iff] at hx₁ hx₂
    let z : ℝ → Fin m → ℝ := fun t ↦ x₁ t - x₂ t
    have hz : ∀ t, HasDerivAt z (A *ᵥ z t) t := fun t ↦ by
      have hsub := (hx₁ t).sub (hx₂ t)
      have hvec : A *ᵥ x₁ t + B *ᵥ u t - (A *ᵥ x₂ t + B *ᵥ u t) = A *ᵥ z t := by
        simp [z, Matrix.mulVec_sub]
      rwa [hvec] at hsub
    have hCz : ∀ t ∈ Set.Icc 0 tf, C *ᵥ z t = 0 := fun t ht ↦ by
      simp [z, Matrix.mulVec_sub, hout t ht]
    have hmem : z 0 ∈ Matrix.unobservableSubmodule A C :=
      Matrix.mem_unobservableSubmodule_iff.mpr (linear_homog_pow_mulVec_zero_of_Icc htf hz hCz)
    rw [hbot, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem

/-- **Appendix A Theorem 1 (Autonomous linear systems)**: For any `tf > 0`, the autonomous linear
system `x' = A x`, `s = C x` is state observable on `[0, tf]` if and only if its Kalman
observability matrix has full rank `m`. -/
theorem linear_autonomous_stateObservable_iff_observabilityRank {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin m) ℝ) {tf : ℝ} (htf : 0 < tf) :
    IsLinearControlledObservableOn A (0 : Matrix (Fin m) (Fin 1) ℝ) C (fun _ ↦ 0) tf ↔
      Matrix.observabilityRank A C = m := by
  refine linear_controlled_stateObservable_iff_observabilityRank A 0 C (fun _ ↦ 0) htf
    ⟨fun _ ↦ 0, ?_⟩
  rw [Matrix.isControlledLinearTrajectory_iff]
  exact fun t ↦ by simpa using hasDerivAt_const t (0 : Fin m → ℝ)

/-- Scalar-output autonomous specialization of Appendix A Theorem 1 directly for
`IsStateObservableOn`. -/
theorem linear_scalar_stateObservable_iff_observabilityRank {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 1) (Fin m) ℝ) {tf : ℝ} (htf : 0 < tf) :
    IsStateObservableOn (fun x ↦ A *ᵥ x) (fun x ↦ (C *ᵥ x) 0) tf ↔
      Matrix.observabilityRank A C = m := by
  rw [← linear_autonomous_stateObservable_iff_observabilityRank A C htf,
    isStateObservableOn_iff, isLinearControlledObservableOn_iff]
  constructor
  · intro hobs x₁ x₂ hx₁ hx₂ hout
    rw [Matrix.isControlledLinearTrajectory_iff] at hx₁ hx₂
    exact hobs x₁ x₂ (fun t ↦ by simpa using hx₁ t) (fun t ↦ by simpa using hx₂ t)
      (fun t ht ↦ congrFun (hout t ht) 0)
  · intro hobs x₁ x₂ hx₁ hx₂ hout
    apply hobs x₁ x₂
    · rw [Matrix.isControlledLinearTrajectory_iff]; intro t; simpa using hx₁ t
    · rw [Matrix.isControlledLinearTrajectory_iff]; intro t; simpa using hx₂ t
    · intro t ht; ext i; fin_cases i; exact hout t ht

end LinearObservability

/-! ### 3. Nonlinear Counterexamples and Local Observability Repair (Erratum 4) -/

section NonlinearObservability

/-- **Erratum 4 Counterexample A**: The 1D nonlinear system `x' = 0`, `h(x) = x³` is globally
state observable on `[0, tf]` for every `tf ≥ 0`, yet its observability matrix at `0` vanishes
identically (rank `0 ≠ 1`). Thus full rank is not necessary for nonlinear state observability. -/
theorem nonlinear_observable_not_fullRank :
    let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
    let h : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 3
    (∀ tf : ℝ, 0 ≤ tf → IsStateObservableOn v h tf) ∧
      observabilityMatrix v h 0 = 0 ∧ (observabilityMatrix v h 0).rank = 0 := by
  intro v h
  have hzero : observabilityMatrix v h 0 = 0 := by
    ext i j; fin_cases i; fin_cases j
    rw [observabilityMatrix_apply, Matrix.zero_apply]
    change fderiv ℝ (Dynamics.iteratedLieDeriv v 0 h) 0 (Pi.single 0 1) = 0
    rw [Dynamics.iteratedLieDeriv_zero]
    let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
    have hp0 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0) p0 0 := p0.hasFDerivAt
    change fderiv ℝ (fun x : Fin 1 → ℝ ↦ (x 0) ^ 3) 0 (Pi.single 0 1) = 0
    rw [(hp0.pow 3).fderiv]; simp [p0]
  refine ⟨?_, hzero, ?_⟩
  · intro tf htf; rw [isStateObservableOn_iff]; intro x₁ x₂ _ _ hout
    have hpow : x₁ 0 0 = x₂ 0 0 :=
      StrictMono.injective (Odd.strictMono_pow (by decide : Odd 3))
        (hout 0 (Set.left_mem_Icc.mpr htf))
    ext i; fin_cases i; exact hpow
  · rw [hzero, Matrix.rank_zero]

private def proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma exp_cos_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ Real.exp (p 1) * Real.cos (p 0))
      ((Real.exp (x 1) * Real.cos (x 0)) • proj2 1 +
        (-(Real.exp (x 1) * Real.sin (x 0))) • proj2 0) x := by
  have hp0 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 0) (proj2 0) x := (proj2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 1) (proj2 1) x := (proj2 1).hasFDerivAt
  convert hp1.exp.mul hp0.cos using 1
  ext w; simp [proj2]; ring

private lemma neg_exp_sin_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ -(Real.exp (p 1) * Real.sin (p 0)))
      ((-(Real.exp (x 1) * Real.sin (x 0))) • proj2 1 +
        (-(Real.exp (x 1) * Real.cos (x 0))) • proj2 0) x := by
  have hp0 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 0) (proj2 0) x := (proj2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 1) (proj2 1) x := (proj2 1).hasFDerivAt
  convert (hp1.exp.mul hp0.sin).neg using 1
  ext w; simp [proj2]; ring

/-- **Erratum 4 Counterexample B**: The 2D nonlinear system `x' = (1, 0)`, `h(x) = exp(x₁) cos(x₀)`
has observability matrix determinant `exp(2 x₁) > 0` (hence full rank `2`) at every point
`x ∈ ℝ²`, yet fails global state observability on `[0, tf]` for every `tf : ℝ` because the
trajectories `t ↦ (t, 0)` and `t ↦ (t + 2π, 0)` are distinct with identical outputs. -/
theorem nonlinear_fullRank_everywhere_not_globalObservable :
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    let h : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (x 1) * Real.cos (x 0)
    (∀ x : Fin 2 → ℝ, (observabilityMatrix v h x).det = Real.exp (2 * x 1) ∧
      (observabilityMatrix v h x).rank = 2) ∧
    (∀ tf : ℝ, ¬ IsStateObservableOn v h tf) := by
  intro v h
  have hL0 : Dynamics.iteratedLieDeriv v 0 h = h := Dynamics.iteratedLieDeriv_zero v h
  have hL1 : Dynamics.iteratedLieDeriv v 1 h = fun p ↦ -(Real.exp (p 1) * Real.sin (p 0)) := by
    funext p
    rw [Dynamics.iteratedLieDeriv_one, Dynamics.lieDeriv_def, (exp_cos_hasFDerivAt p).fderiv]
    simp [v, proj2]
  refine ⟨?_, ?_⟩
  · intro x
    have h00 : observabilityMatrix v h x 0 0 = -(Real.exp (x 1) * Real.sin (x 0)) := by
      rw [observabilityMatrix_apply]
      change fderiv ℝ (Dynamics.iteratedLieDeriv v 0 h) x (Pi.single 0 1) = _
      rw [hL0, (exp_cos_hasFDerivAt x).fderiv]; simp [proj2]
    have h01 : observabilityMatrix v h x 0 1 = Real.exp (x 1) * Real.cos (x 0) := by
      rw [observabilityMatrix_apply]
      change fderiv ℝ (Dynamics.iteratedLieDeriv v 0 h) x (Pi.single 1 1) = _
      rw [hL0, (exp_cos_hasFDerivAt x).fderiv]; simp [proj2]
    have h10 : observabilityMatrix v h x 1 0 = -(Real.exp (x 1) * Real.cos (x 0)) := by
      rw [observabilityMatrix_apply]
      change fderiv ℝ (Dynamics.iteratedLieDeriv v 1 h) x (Pi.single 0 1) = _
      rw [hL1, (neg_exp_sin_hasFDerivAt x).fderiv]; simp [proj2]
    have h11 : observabilityMatrix v h x 1 1 = -(Real.exp (x 1) * Real.sin (x 0)) := by
      rw [observabilityMatrix_apply]
      change fderiv ℝ (Dynamics.iteratedLieDeriv v 1 h) x (Pi.single 1 1) = _
      rw [hL1, (neg_exp_sin_hasFDerivAt x).fderiv]; simp [proj2]
    have hdet : (observabilityMatrix v h x).det = Real.exp (2 * x 1) := by
      rw [Matrix.det_fin_two, h00, h01, h10, h11]
      have hsc : Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 0)
      have hexp : Real.exp (x 1) ^ 2 = Real.exp (2 * x 1) := by rw [sq, ← Real.exp_add, two_mul]
      calc
        -(Real.exp (x 1) * Real.sin (x 0)) * -(Real.exp (x 1) * Real.sin (x 0)) -
            Real.exp (x 1) * Real.cos (x 0) * -(Real.exp (x 1) * Real.cos (x 0))
            = Real.exp (x 1) ^ 2 * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) := by ring
        _ = Real.exp (2 * x 1) := by rw [hsc, mul_one, hexp]
    refine ⟨hdet, ?_⟩
    exact (Matrix.rank_of_det_ne_zero (by rw [hdet]; exact (Real.exp_pos _).ne')).trans
      (Fintype.card_fin 2)
  · intro tf hobs
    let x₁ : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 0]
    let x₂ : ℝ → Fin 2 → ℝ := fun t ↦ ![t + 2 * Real.pi, 0]
    have hx₁ : ∀ t, HasDerivAt x₁ (v (x₁ t)) t := fun t ↦ by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [x₁, v] using hasDerivAt_id' t
      · simpa [x₁, v] using hasDerivAt_const t (0 : ℝ)
    have hx₂ : ∀ t, HasDerivAt x₂ (v (x₂ t)) t := fun t ↦ by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [x₂, v] using (hasDerivAt_id' t).add_const (2 * Real.pi)
      · simpa [x₂, v] using hasDerivAt_const t (0 : ℝ)
    have hout : ∀ t ∈ Set.Icc 0 tf, h (x₁ t) = h (x₂ t) := fun t _ ↦ by
      simp [h, x₁, x₂, Real.cos_add_two_pi]
    have h0 := congrFun ((isStateObservableOn_iff v h tf).mp hobs x₁ x₂ hx₁ hx₂ hout) 0
    simp [x₁, x₂] at h0

/-- **Erratum 4 Repaired Nonlinear Theorem (Hermann-Krener Local Observability)**: If the
Lie-derivative map `Dynamics.normalOutputCoord v h m` is `C¹` at `x₀`, all `L_v^j h` (`j < m`) are
globally differentiable, and `observabilityMatrix v h x₀` is nonsingular (`det ≠ 0`, equivalently
full rank `m`), then there exists an open neighborhood `U` of `x₀` such that initial states in `U`
are uniquely determined by the scalar output `h` over any positive horizon `[0, tf]`. -/
theorem nonlinear_localObservable_of_fullRank {m : ℕ}
    {v : (Fin m → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → ℝ} {x₀ : Fin m → ℝ}
    (hc : ContDiffAt ℝ 1 (Dynamics.normalOutputCoord v h m) x₀)
    (hd : ∀ j < m, Differentiable ℝ (Dynamics.iteratedLieDeriv v j h))
    (hdet : (observabilityMatrix v h x₀).det ≠ 0) :
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ x₀ ∈ U ∧
      ∀ tf : ℝ, 0 < tf →
        ∀ x₁ x₂ : ℝ → Fin m → ℝ,
          x₁ 0 ∈ U → x₂ 0 ∈ U →
          (∀ t, HasDerivAt x₁ (v (x₁ t)) t) → (∀ t, HasDerivAt x₂ (v (x₂ t)) t) →
          (∀ t ∈ Set.Icc 0 tf, h (x₁ t) = h (x₂ t)) → x₁ 0 = x₂ 0 := by
  let O := observabilityMatrix v h x₀
  have hdet' : IsUnit O.det := isUnit_iff_ne_zero.mpr hdet
  let eLin : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin'OfInv
    (Matrix.mul_nonsing_inv O hdet') (Matrix.nonsing_inv_mul O hdet')
  let eCL : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := eLin.symm.toContinuousLinearEquiv
  have hfderiv : HasFDerivAt (Dynamics.normalOutputCoord v h m)
      (eCL : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x₀ := by
    convert (hc.differentiableAt one_ne_zero).hasFDerivAt using 1
    ext w i
    rw [congrFun (fderiv_normalOutputCoord_eq_observabilityMatrix (fun j ↦ hd j.1 j.2 x₀) w) i]
    rfl
  have hstrict : HasStrictFDerivAt (Dynamics.normalOutputCoord v h m)
      (eCL : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x₀ :=
    hc.hasStrictFDerivAt hfderiv one_ne_zero
  let φ := hstrict.toOpenPartialHomeomorph (Dynamics.normalOutputCoord v h m)
  refine ⟨φ.source, φ.open_source, hstrict.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro tf htf x₁ x₂ hx₁U hx₂U hx₁ hx₂ hout
  exact φ.injOn hx₁U hx₂U (normalOutputCoord_eq_of_eqOn_Icc htf hx₁ hx₂ hd hout)

end NonlinearObservability

/-! ### 4. Concrete Appendix A Systems: Rössler and 9D Lorenz -/

section ConcreteSystems

/-- The three-dimensional Rössler vector field (Appendix A, Eq. A.8):
`x' = -y - z`, `y' = x + a y`, `z' = b + x z - c z`. -/
def rosslerVec (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0 + a * x 1, b + x 0 * x 2 - c * x 2]

theorem rosslerVec_def (a b c : ℝ) :
    rosslerVec a b c = fun x ↦ ![-x 1 - x 2, x 0 + a * x 1, b + x 0 * x 2 - c * x 2] := (rfl)

@[simp]
theorem rosslerVec_apply (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerVec a b c x = ![-x 1 - x 2, x 0 + a * x 1, b + x 0 * x 2 - c * x 2] := (rfl)

private def proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma hasFDerivAt_proj3 (i : Fin 3) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun p : Fin 3 → ℝ ↦ p i) (proj3 i) x := (proj3 i).hasFDerivAt

private lemma rossler_obsZ_L1 (a b c : ℝ) :
    Dynamics.iteratedLieDeriv (rosslerVec a b c) 1 (fun p ↦ p 2) =
      fun p ↦ b + p 0 * p 2 - c * p 2 := by
  funext p; rw [Dynamics.iteratedLieDeriv_one]
  change Dynamics.lieDeriv (rosslerVec a b c) (proj3 2) p = _
  rw [Dynamics.lieDeriv_clm]; simp [proj3, rosslerVec_apply]

private lemma rossler_obsZ_L1_hasFDerivAt (b c : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun p : Fin 3 → ℝ ↦ b + p 0 * p 2 - c * p 2)
      (x 2 • proj3 0 + (x 0 - c) • proj3 2) x := by
  have h0 := hasFDerivAt_proj3 0 x; have h2 := hasFDerivAt_proj3 2 x
  convert ((hasFDerivAt_const b x).add (h0.mul h2)).sub (h2.const_mul c) using 1
  ext w; simp [proj3]; ring

private lemma rossler_obsZ_L2 (a b c : ℝ) :
    Dynamics.iteratedLieDeriv (rosslerVec a b c) 2 (fun p ↦ p 2) =
      fun p ↦ p 2 * (-p 1 - p 2) + (p 0 - c) * (b + p 0 * p 2 - c * p 2) := by
  funext p
  rw [Dynamics.iteratedLieDeriv_succ, rossler_obsZ_L1, Dynamics.lieDeriv_def,
    (rossler_obsZ_L1_hasFDerivAt b c p).fderiv]
  simp [proj3, rosslerVec_apply]

private lemma rossler_obsZ_L2_hasFDerivAt_z0 (b c : ℝ) {x : Fin 3 → ℝ} (hx : x 2 = 0) :
    HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 2 * (-p 1 - p 2) + (p 0 - c) * (b + p 0 * p 2 - c * p 2))
      (b • proj3 0 + (-x 1 + (x 0 - c) ^ 2) • proj3 2) x := by
  have h0 := hasFDerivAt_proj3 0 x
  have h1 := hasFDerivAt_proj3 1 x
  have h2 := hasFDerivAt_proj3 2 x
  convert (h2.mul (h1.neg.sub h2)).add
      ((h0.sub (hasFDerivAt_const c x)).mul (rossler_obsZ_L1_hasFDerivAt b c x)) using 1
  ext w; simp [proj3, hx]; ring

/-- For any Rössler parameters `a, b, c` and any point `x` in the plane `z = 0`, the
observability matrix for the single scalar measurement `h(x, y, z) = z` has determinant `0`
(its second column vanishes identically), confirming rank deficiency near the origin. -/
theorem rossler_obsZ_det_zero_on_plane (a b c : ℝ) {x : Fin 3 → ℝ} (hx : x 2 = 0) :
    (observabilityMatrix (rosslerVec a b c) (fun p ↦ p 2) x).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero (1 : Fin 3) fun i ↦ ?_
  fin_cases i
  · rw [observabilityMatrix_apply]
    change fderiv ℝ (Dynamics.iteratedLieDeriv (rosslerVec a b c) 0 (fun p ↦ p 2)) x
        (Pi.single 1 1) = 0
    rw [Dynamics.iteratedLieDeriv_zero]
    change fderiv ℝ (fun p ↦ proj3 2 p) x (Pi.single 1 1) = 0
    rw [(proj3 2).hasFDerivAt.fderiv]; simp [proj3]
  · rw [observabilityMatrix_apply]
    change fderiv ℝ (Dynamics.iteratedLieDeriv (rosslerVec a b c) 1 (fun p ↦ p 2)) x
        (Pi.single 1 1) = 0
    rw [rossler_obsZ_L1, (rossler_obsZ_L1_hasFDerivAt b c x).fderiv]; simp [proj3]
  · rw [observabilityMatrix_apply]
    change fderiv ℝ (Dynamics.iteratedLieDeriv (rosslerVec a b c) 2 (fun p ↦ p 2)) x
        (Pi.single 1 1) = 0
    rw [rossler_obsZ_L2, (rossler_obsZ_L2_hasFDerivAt_z0 b c hx).fderiv]; simp [proj3]

private lemma rossler_obsXZ_L1 (a b c : ℝ) :
    Dynamics.iteratedLieDeriv (rosslerVec a b c) 1 (fun p ↦ p 0 + p 2) =
      fun p ↦ b - p 1 + p 0 * p 2 - (c + 1) * p 2 := by
  funext p; rw [Dynamics.iteratedLieDeriv_one]
  change Dynamics.lieDeriv (rosslerVec a b c) (proj3 0 + proj3 2) p = _
  rw [Dynamics.lieDeriv_clm]; simp [proj3, rosslerVec_apply]; ring

private lemma rossler_obsXZ_L1_hasFDerivAt (b c : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun p : Fin 3 → ℝ ↦ b - p 1 + p 0 * p 2 - (c + 1) * p 2)
      (x 2 • proj3 0 + (-1 : ℝ) • proj3 1 + (x 0 - (c + 1)) • proj3 2) x := by
  have h0 := hasFDerivAt_proj3 0 x
  have h1 := hasFDerivAt_proj3 1 x
  have h2 := hasFDerivAt_proj3 2 x
  convert (((hasFDerivAt_const b x).sub h1).add (h0.mul h2)).sub (h2.const_mul (c + 1)) using 1
  ext w; simp [proj3]; ring

private lemma rossler_obsXZ_L2 (a b c : ℝ) :
    Dynamics.iteratedLieDeriv (rosslerVec a b c) 2 (fun p ↦ p 0 + p 2) =
      fun p ↦ p 2 * (-p 1 - p 2) - (p 0 + a * p 1) +
        (p 0 - (c + 1)) * (b + p 0 * p 2 - c * p 2) := by
  funext p
  rw [Dynamics.iteratedLieDeriv_succ, rossler_obsXZ_L1, Dynamics.lieDeriv_def,
    (rossler_obsXZ_L1_hasFDerivAt b c p).fderiv]
  simp [proj3, rosslerVec_apply]; ring

private lemma rossler_obsXZ_L2_hasFDerivAt_zero (a b c : ℝ) :
    HasFDerivAt
      (fun p : Fin 3 → ℝ ↦ p 2 * (-p 1 - p 2) - (p 0 + a * p 1) +
        (p 0 - (c + 1)) * (b + p 0 * p 2 - c * p 2))
      ((b - 1) • proj3 0 + (-a) • proj3 1 + (c * (c + 1)) • proj3 2) 0 := by
  have h0 := hasFDerivAt_proj3 0 0
  have h1 := hasFDerivAt_proj3 1 0
  have h2 := hasFDerivAt_proj3 2 0
  convert ((h2.mul (h1.neg.sub h2)).sub (h0.add (h1.const_mul a))).add
      ((h0.sub (hasFDerivAt_const (c + 1) 0)).mul (rossler_obsZ_L1_hasFDerivAt b c 0)) using 1
  ext w; simp [proj3]; ring

/-- For the modified Rössler measurement `h'(x, y, z) = x + z`, the observability matrix at the
origin has exact determinant `-(c + 1) * (c + a) + (b - 1)`. -/
theorem rossler_obsXZ_det_origin (a b c : ℝ) :
    (observabilityMatrix (rosslerVec a b c) (fun p ↦ p 0 + p 2) 0).det =
      -(c + 1) * (c + a) + (b - 1) := by
  set M := observabilityMatrix (rosslerVec a b c) (fun p ↦ p 0 + p 2) 0
  have hrow0 : ∀ j : Fin 3, M 0 j = (proj3 0 + proj3 2) (Pi.single j 1) := fun j ↦ by
    simp only [M, observabilityMatrix_apply]
    change fderiv ℝ (Dynamics.iteratedLieDeriv (rosslerVec a b c) 0 (fun p ↦ p 0 + p 2)) 0
        (Pi.single j 1) = _
    rw [Dynamics.iteratedLieDeriv_zero]
    change fderiv ℝ (fun p ↦ (proj3 0 + proj3 2) p) 0 (Pi.single j 1) = _
    rw [(proj3 0 + proj3 2).hasFDerivAt.fderiv]
  have hrow1 : ∀ j : Fin 3, M 1 j =
      ((0 : ℝ) • proj3 0 + (-1 : ℝ) • proj3 1 + (-(c + 1)) • proj3 2) (Pi.single j 1) := fun j ↦ by
    simp only [M, observabilityMatrix_apply]
    change fderiv ℝ (Dynamics.iteratedLieDeriv (rosslerVec a b c) 1 (fun p ↦ p 0 + p 2)) 0
        (Pi.single j 1) = _
    rw [rossler_obsXZ_L1, (rossler_obsXZ_L1_hasFDerivAt b c 0).fderiv]; simp [proj3]
  have hrow2 : ∀ j : Fin 3, M 2 j =
      ((b - 1) • proj3 0 + (-a) • proj3 1 + (c * (c + 1)) • proj3 2) (Pi.single j 1) := fun j ↦ by
    simp only [M, observabilityMatrix_apply]
    change fderiv ℝ (Dynamics.iteratedLieDeriv (rosslerVec a b c) 2 (fun p ↦ p 0 + p 2)) 0
        (Pi.single j 1) = _
    rw [rossler_obsXZ_L2, (rossler_obsXZ_L2_hasFDerivAt_zero a b c).fderiv]
  rw [Matrix.det_fin_three]
  simp only [hrow0, hrow1, hrow2, proj3, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  norm_num; ring

/-- At the canonical Rössler parameters `a = 0.2`, `b = 0.2`, `c = 5.7`, the modified measurement
`h'(x, y, z) = x + z` yields determinant `-4033/100 ≠ 0` and hence full observability rank `3` at
the origin. -/
theorem rossler_obsXZ_rank_origin_canonical :
    (observabilityMatrix (rosslerVec (1 / 5) (1 / 5) (57 / 10)) (fun p ↦ p 0 + p 2) 0).det =
        -4033 / 100 ∧
      (observabilityMatrix (rosslerVec (1 / 5) (1 / 5) (57 / 10))
          (fun p ↦ p 0 + p 2) 0).rank = 3 := by
  have hdet :
      (observabilityMatrix (rosslerVec (1 / 5) (1 / 5) (57 / 10)) (fun p ↦ p 0 + p 2) 0).det =
        -4033 / 100 := by rw [rossler_obsXZ_det_origin]; norm_num
  refine ⟨hdet, ?_⟩
  exact (Matrix.rank_of_det_ne_zero (by rw [hdet]; norm_num)).trans (Fintype.card_fin 3)

/-- The nine-dimensional Lorenz vector field (Appendix A, Eq. A.1), using 0-indexed coordinates
`x 0, ..., x 8` corresponding to `x₁, ..., x₉`. -/
noncomputable def lorenz9DVec (σ b₁ b₂ b₃ b₄ b₅ b₆ R : ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![-σ * (b₁ * x 0 + b₂ * x 6) + x 3 * (b₄ * x 3 - x 1) + b₃ * x 2 * x 4,
    -σ * x 1 + x 0 * x 3 - x 1 * x 4 + x 3 * x 4 - (2 / σ) * x 8,
    σ * (b₂ * x 7 - b₁ * x 2) + x 1 * x 3 - b₄ * x 1 ^ 2 - (b₃ * x 0 * x 4) / σ,
    -σ * x 3 - x 1 * x 2 - x 1 * x 4 + x 3 * x 4 + x 8 / 2,
    -σ * b₅ * x 4 + x 1 ^ 2 / 2 - x 3 ^ 2 / 2,
    -b₆ * x 5 + x 1 * x 8 - x 3 * x 8,
    -b₁ * x 6 - R * x 0 + 2 * x 4 * x 7 - x 3 * x 8,
    -b₁ * x 7 + R * x 2 - 2 * x 4 * x 6 + x 1 * x 8,
    -x 8 + (R + 2 * x 5) * (x 3 - x 1) + x 3 * x 6 - x 1 * x 7]

theorem lorenz9DVec_def (σ b₁ b₂ b₃ b₄ b₅ b₆ R : ℝ) :
    lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R = fun x ↦
      ![-σ * (b₁ * x 0 + b₂ * x 6) + x 3 * (b₄ * x 3 - x 1) + b₃ * x 2 * x 4,
        -σ * x 1 + x 0 * x 3 - x 1 * x 4 + x 3 * x 4 - (2 / σ) * x 8,
        σ * (b₂ * x 7 - b₁ * x 2) + x 1 * x 3 - b₄ * x 1 ^ 2 - (b₃ * x 0 * x 4) / σ,
        -σ * x 3 - x 1 * x 2 - x 1 * x 4 + x 3 * x 4 + x 8 / 2,
        -σ * b₅ * x 4 + x 1 ^ 2 / 2 - x 3 ^ 2 / 2,
        -b₆ * x 5 + x 1 * x 8 - x 3 * x 8,
        -b₁ * x 6 - R * x 0 + 2 * x 4 * x 7 - x 3 * x 8,
        -b₁ * x 7 + R * x 2 - 2 * x 4 * x 6 + x 1 * x 8,
        -x 8 + (R + 2 * x 5) * (x 3 - x 1) + x 3 * x 6 - x 1 * x 7] := (rfl)

@[simp]
theorem lorenz9DVec_apply (σ b₁ b₂ b₃ b₄ b₅ b₆ R : ℝ) (x : Fin 9 → ℝ) :
    lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R x =
      ![-σ * (b₁ * x 0 + b₂ * x 6) + x 3 * (b₄ * x 3 - x 1) + b₃ * x 2 * x 4,
        -σ * x 1 + x 0 * x 3 - x 1 * x 4 + x 3 * x 4 - (2 / σ) * x 8,
        σ * (b₂ * x 7 - b₁ * x 2) + x 1 * x 3 - b₄ * x 1 ^ 2 - (b₃ * x 0 * x 4) / σ,
        -σ * x 3 - x 1 * x 2 - x 1 * x 4 + x 3 * x 4 + x 8 / 2,
        -σ * b₅ * x 4 + x 1 ^ 2 / 2 - x 3 ^ 2 / 2,
        -b₆ * x 5 + x 1 * x 8 - x 3 * x 8,
        -b₁ * x 6 - R * x 0 + 2 * x 4 * x 7 - x 3 * x 8,
        -b₁ * x 7 + R * x 2 - 2 * x 4 * x 6 + x 1 * x 8,
        -x 8 + (R + 2 * x 5) * (x 3 - x 1) + x 3 * x 6 - x 1 * x 7] := (rfl)

private lemma lorenz9DVec_single5 (σ b₁ b₂ b₃ b₄ b₅ b₆ R u : ℝ) :
    lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R (Pi.single (5 : Fin 9) u) =
      Pi.single (5 : Fin 9) (-b₆ * u) := by
  ext i; fin_cases i <;> simp [lorenz9DVec_apply]

private lemma lorenz9D_x6_axis_sol (σ b₁ b₂ b₃ b₄ b₅ b₆ R c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Pi.single (5 : Fin 9) (c * Real.exp (-b₆ * s)))
      (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R (Pi.single (5 : Fin 9) (c * Real.exp (-b₆ * t)))) t := by
  rw [lorenz9DVec_single5, hasDerivAt_pi]; intro i
  by_cases hi : i = (5 : Fin 9)
  · subst hi; simp only [Pi.single_eq_same]
    have hmul : HasDerivAt (fun s : ℝ ↦ -b₆ * s) (-b₆) t := by
      simpa using (hasDerivAt_id' t).const_mul (-b₆)
    convert hmul.exp.const_mul c using 1; ring
  · simp only [Pi.single_eq_of_ne hi]; exact hasDerivAt_const t (0 : ℝ)

private lemma lorenz9DVec_contDiff (σ b₁ b₂ b₃ b₄ b₅ b₆ R : ℝ) :
    ContDiff ℝ ∞ (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) := by
  rw [lorenz9DVec_def, contDiff_pi]; intro i
  have hp : ∀ j : Fin 9, ContDiff ℝ ∞ (fun x : Fin 9 → ℝ ↦ x j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 ↦ ℝ) j).contDiff
  fin_cases i
  · exact (((contDiff_const.mul ((contDiff_const.mul (hp 0)).add (contDiff_const.mul (hp 6)))).add
      ((hp 3).mul ((contDiff_const.mul (hp 3)).sub (hp 1)))).add
      ((contDiff_const.mul (hp 2)).mul (hp 4)))
  · exact (((((contDiff_const.mul (hp 1)).add ((hp 0).mul (hp 3))).sub
      ((hp 1).mul (hp 4))).add ((hp 3).mul (hp 4))).sub (contDiff_const.mul (hp 8)))
  · exact ((((contDiff_const.mul ((contDiff_const.mul (hp 7)).sub
      (contDiff_const.mul (hp 2)))).add ((hp 1).mul (hp 3))).sub
      (contDiff_const.mul ((hp 1).pow 2))).sub
      (((contDiff_const.mul (hp 0)).mul (hp 4)).div_const σ))
  · exact (((((contDiff_const.mul (hp 3)).sub ((hp 1).mul (hp 2))).sub
      ((hp 1).mul (hp 4))).add ((hp 3).mul (hp 4))).add ((hp 8).div_const 2))
  · exact (((contDiff_const.mul (hp 4)).add (((hp 1).pow 2).div_const 2)).sub
      (((hp 3).pow 2).div_const 2))
  · exact (((contDiff_const.mul (hp 5)).add ((hp 1).mul (hp 8))).sub ((hp 3).mul (hp 8)))
  · exact ((((contDiff_const.mul (hp 6)).sub (contDiff_const.mul (hp 0))).add
      ((contDiff_const.mul (hp 4)).mul (hp 7))).sub ((hp 3).mul (hp 8)))
  · exact ((((contDiff_const.mul (hp 7)).add (contDiff_const.mul (hp 2))).sub
      ((contDiff_const.mul (hp 4)).mul (hp 6))).add ((hp 1).mul (hp 8)))
  · exact ((((hp 8).neg.add ((contDiff_const.add (contDiff_const.mul (hp 5))).mul
      ((hp 3).sub (hp 1)))).add ((hp 3).mul (hp 6))).sub ((hp 1).mul (hp 7)))

private lemma contDiff_iteratedLieDeriv_smooth {m : ℕ}
    {v : (Fin m → ℝ) → (Fin m → ℝ)} {h : (Fin m → ℝ) → ℝ}
    (hv : ContDiff ℝ ∞ v) (hh : ContDiff ℝ ∞ h) (k : ℕ) :
    ContDiff ℝ ∞ (Dynamics.iteratedLieDeriv v k h) := by
  rw [← contDiffOn_univ]
  exact Dynamics.contDiffOn_iteratedLieDeriv isOpen_univ hv.contDiffOn hh.contDiffOn k
    (fun _ ↦ by simp) (by simp)

/-- At the origin `0 ∈ ℝ⁹`, the observability matrix of the nine-dimensional Lorenz system with
single scalar measurement `h(x) = x₉` is singular (`det = 0`), because the entire `x₆`-axis is
invariant with identically zero `x₉` output, forcing the `x₆`-column of `O(0)` to vanish. -/
theorem lorenz9D_obsX9_det_zero_origin (σ b₁ b₂ b₃ b₄ b₅ b₆ R : ℝ) :
    (observabilityMatrix (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) (fun p ↦ p 8) 0).det = 0 := by
  have hv := lorenz9DVec_contDiff σ b₁ b₂ b₃ b₄ b₅ b₆ R
  have hh : ContDiff ℝ ∞ (fun p : Fin 9 → ℝ ↦ p 8) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 ↦ ℝ) (8 : Fin 9)).contDiff
  have hsmooth : ∀ j : ℕ, Differentiable ℝ
      (Dynamics.iteratedLieDeriv (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) j (fun p ↦ p 8)) :=
    fun j ↦ (contDiff_iteratedLieDeriv_smooth hv hh j).differentiable (by simp)
  have haxis : ∀ k : ℕ, ∀ c : ℝ,
      Dynamics.iteratedLieDeriv (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) k (fun p ↦ p 8)
        (Pi.single (5 : Fin 9) c) = 0 := by
    intro k c
    let γ : ℝ → Fin 9 → ℝ := fun s ↦ Pi.single (5 : Fin 9) (c * Real.exp (-b₆ * s))
    have hγ0 : γ 0 = Pi.single (5 : Fin 9) c := by simp [γ]
    rw [← hγ0, ← iteratedDeriv_comp_eq_iteratedLieDeriv
      (lorenz9D_x6_axis_sol σ b₁ b₂ b₃ b₄ b₅ b₆ R c) (fun j _ ↦ hsmooth j) 0]
    have hzero : (fun s ↦ γ s 8) = fun _ ↦ (0 : ℝ) := by funext s; simp [γ]
    rw [hzero]; cases k <;> simp
  refine Matrix.det_eq_zero_of_column_eq_zero (5 : Fin 9) fun i ↦ ?_
  rw [observabilityMatrix_apply]
  let e₅ : Fin 9 → ℝ := Pi.single (5 : Fin 9) (1 : ℝ)
  have hline : HasDerivAt (fun c : ℝ ↦ c • e₅) e₅ 0 := by
    simpa [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e₅
  have h0e : (0 : ℝ) • e₅ = (0 : Fin 9 → ℝ) := zero_smul ℝ e₅
  have hf0 : HasFDerivAt
      (Dynamics.iteratedLieDeriv (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) i.1 (fun p ↦ p 8))
      (fderiv ℝ (Dynamics.iteratedLieDeriv (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) i.1
        (fun p ↦ p 8)) 0)
      ((0 : ℝ) • e₅) := by rw [h0e]; exact (hsmooth i.1 0).hasFDerivAt
  have hcomp := hf0.comp_hasDerivAt 0 hline
  have hconst : (fun c : ℝ ↦
      Dynamics.iteratedLieDeriv (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) i.1 (fun p ↦ p 8)
        (c • e₅)) =
      fun _ ↦ (0 : ℝ) := by
    funext c
    have hsc : c • e₅ = Pi.single (5 : Fin 9) c := by ext j; simp [e₅, Pi.single_apply]
    rw [hsc, haxis i.1 c]
  change (fderiv ℝ (Dynamics.iteratedLieDeriv (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) i.1
      (fun p ↦ p 8)) 0) e₅ = 0
  have hcomp' : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      ((fderiv ℝ (Dynamics.iteratedLieDeriv (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) i.1
        (fun p ↦ p 8)) 0) e₅) 0 := by
    simpa [Function.comp_def, hconst] using hcomp
  exact hcomp'.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- The nine-dimensional Lorenz system with single scalar measurement `h(x) = x₉` is not globally
state observable on `[0, tf]` for any `tf : ℝ`, witnessed by the zero equilibrium and the
`x₆`-axis decay trajectory `t ↦ exp(-b₆ t) e₆`. -/
theorem lorenz9D_obsX9_not_stateObservable (σ b₁ b₂ b₃ b₄ b₅ b₆ R tf : ℝ) :
    ¬ IsStateObservableOn (lorenz9DVec σ b₁ b₂ b₃ b₄ b₅ b₆ R) (fun p ↦ p 8) tf := by
  intro hobs
  let γ₀ : ℝ → Fin 9 → ℝ := fun s ↦ Pi.single (5 : Fin 9) (0 * Real.exp (-b₆ * s))
  let γ₁ : ℝ → Fin 9 → ℝ := fun s ↦ Pi.single (5 : Fin 9) (1 * Real.exp (-b₆ * s))
  have h0 := lorenz9D_x6_axis_sol σ b₁ b₂ b₃ b₄ b₅ b₆ R 0
  have h1 := lorenz9D_x6_axis_sol σ b₁ b₂ b₃ b₄ b₅ b₆ R 1
  have hout : ∀ t ∈ Set.Icc 0 tf, γ₀ t 8 = γ₁ t 8 := fun t _ ↦ by simp [γ₀, γ₁]
  have h5 := congrFun ((isStateObservableOn_iff _ _ tf).mp hobs γ₀ γ₁ h0 h1 hout) 5
  simp [γ₀, γ₁] at h5

end ConcreteSystems

end Papers.arxiv_2505_04815
