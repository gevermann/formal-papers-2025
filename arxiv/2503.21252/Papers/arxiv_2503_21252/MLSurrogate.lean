module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21252.ReducedBasisPod

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Time-Vectorized Machine-Learning Surrogate Models and Chain-Rule Gradients

Defines the flattened space-time degree-of-freedom index, continuously differentiable
time-vectorized machine-learning coefficient surrogates $T : \mathbb{R}^P \to
\mathbb{R}^{(K+1) N_{\mathrm{RB}}}$ with vanishing initial state and sensitivity, the reconstructed
trajectory $u_{\mathrm{ML}}(\mu)$ and partial derivative trajectories $d_{\mu_i} u_{\mathrm{ML}}$,
the surrogate objective $\mathcal{J}_{\mathrm{ML}}(\mu)$, its exact chain-rule partial derivatives
and Euclidean gradient, and the uniform training-set interpolation bound together with local
Lipschitz neighborhood accuracy.

## Main declarations

- `Papers.arxiv_2503_21252.mlDofIndex`
- `Papers.arxiv_2503_21252.MLSurrogate`, `Papers.arxiv_2503_21252.MLSurrogate.zero`
- `Papers.arxiv_2503_21252.MLSurrogate.stateTrajectory`,
  `Papers.arxiv_2503_21252.MLSurrogate.dirDerivTrajectory`,
  `Papers.arxiv_2503_21252.MLSurrogate.partialDerivTrajectory`
- `Papers.arxiv_2503_21252.MLSurrogate.objectiveVal`,
  `Papers.arxiv_2503_21252.MLSurrogate.partialDerivFormula`,
  `Papers.arxiv_2503_21252.MLSurrogate.mlGradient`
- `Papers.arxiv_2503_21252.MLSurrogate.fderiv_objectiveVal_eq_partialDerivFormula`,
  `Papers.arxiv_2503_21252.MLSurrogate.inner_mlGradient_eq_fderiv`
- `Papers.arxiv_2503_21252.IsUniformlyWithinTol`,
  `Papers.arxiv_2503_21252.norm_sub_le_of_isUniformlyWithinTol`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Section 4
  (`sec:ML_surrogates`), and Subsection 4.2
  (`ssec:ML_general_considerations`).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators
open PaperLib

namespace Papers.arxiv_2503_21252

/-! ### 1. Time-Vectorized DoF Layout and Differentiable ML Surrogate -/

/-- Flattened linear degree-of-freedom index $k N_{\mathrm{RB}} + n \in \{0, \dots, (K+1) N - 1\}$
indexing time node $k \in \{0, \dots, K\}$ and reduced basis vector $n \in \{0, \dots, N - 1\}$. -/
def mlDofIndex (K N : ℕ) (k : Fin (K + 1)) (n : Fin N) : Fin ((K + 1) * N) :=
  ⟨k.val * N + n.val, by
    have hk : k.val + 1 ≤ K + 1 := k.isLt
    calc k.val * N + n.val < k.val * N + N := Nat.add_lt_add_left n.isLt _
      _ = (k.val + 1) * N := by ring
      _ ≤ (K + 1) * N := Nat.mul_le_mul_right N hk⟩

@[simp, grind =] theorem mlDofIndex_val (K N : ℕ) (k : Fin (K + 1)) (n : Fin N) :
    (mlDofIndex K N k n).val = k.val * N + n.val := by rfl

theorem mlDofIndex_injective (K N : ℕ) :
    Function.Injective (Function.uncurry (mlDofIndex K N)) := by
  rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ h
  have hval : k₁.val * N + n₁.val = k₂.val * N + n₂.val := congrArg Fin.val h
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 n₁
  have hk : k₁.val = k₂.val := by
    have hdiv : (N * k₁.val + n₁.val) / N = (N * k₂.val + n₂.val) / N := by
      rw [mul_comm N, hval, mul_comm N]
    rwa [Nat.mul_add_div hN, Nat.mul_add_div hN, Nat.div_eq_of_lt n₁.isLt,
      Nat.div_eq_of_lt n₂.isLt, add_zero, add_zero] at hdiv
  rw [hk] at hval
  exact Prod.ext (Fin.ext hk) (Fin.ext (Nat.add_left_cancel hval))

/-- Time-vectorized continuously differentiable machine-learning coefficient surrogate mapping
$\mu \in \mathbb{R}^P$ to $(K+1) N_{\mathrm{RB}}$ reduced-basis coefficients relative to
$\psi : \mathrm{Fin}\,N_{\mathrm{RB}} \to V$, with homogeneous initial condition
$u^0_{\mathrm{ML}} \equiv 0$ and vanishing initial sensitivity
$d_{\mu_i} u^0_{\mathrm{ML}} \equiv 0$. -/
structure MLSurrogate (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P K N : ℕ) where
  /-- Reduced basis vectors $\psi_1, \dots, \psi_{N_{\mathrm{RB}}} \in V$. -/
  basis : Fin N → V
  /-- Learned parameter-to-coefficient map $T : \mathbb{R}^P \to \mathbb{R}^{(K+1) N}$. -/
  T : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin ((K + 1) * N))
  /-- Fréchet derivative map $D T(\mu)$ of the learned coefficient operator. -/
  TDeriv : EuclideanSpace ℝ (Fin P) →
    EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin ((K + 1) * N))
  /-- Fréchet differentiability of $T$ at every parameter $\mu$. -/
  hasFDerivAt_T : ∀ μ, HasFDerivAt T (TDeriv μ) μ
  /-- Vanishing initial-time coefficients $\underline{u^0_{\mathrm{ML}}(\mu)}_n = 0$. -/
  zero_init : ∀ μ (n : Fin N), T μ (mlDofIndex K N 0 n) = 0
  /-- Vanishing initial-time coefficient derivatives
  $d_{\mu} \underline{u^0_{\mathrm{ML}}}_n = 0$. -/
  zero_init_deriv : ∀ μ (dμ : EuclideanSpace ℝ (Fin P)) (n : Fin N),
    TDeriv μ dμ (mlDofIndex K N 0 n) = 0

namespace MLSurrogate

variable {V : Type*} {P K N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Trivial zero surrogate $T_0 \equiv 0$ used prior to the first local training dataset
($m = 0$). -/
def zero (basis : Fin N → V) : MLSurrogate V P K N where
  basis := basis
  T _ := 0
  TDeriv _ := 0
  hasFDerivAt_T μ := hasFDerivAt_const 0 μ
  zero_init _ _ := rfl
  zero_init_deriv _ _ _ := rfl

/-- Reconstructed ML primal trajectory
$u_{\mathrm{ML}}(\mu) = \bigl(\sum_{n=1}^{N_{\mathrm{RB}}} T(\mu)_{k N_{\mathrm{RB}} + n}
\psi_n\bigr)_{k=0}^K \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$. -/
def stateTrajectory (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P)) :
    BochnerPrimal V K where
  val k := ∑ n : Fin N, ml.T μ (mlDofIndex K N k n) • ml.basis n
  zero_at_start := by simp [ml.zero_init]

theorem stateTrajectory_val (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin (K + 1)) :
    (ml.stateTrajectory μ).val k =
      ∑ n : Fin N, ml.T μ (mlDofIndex K N k n) • ml.basis n := by rfl

theorem stateTrajectory_step (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin K) :
    (ml.stateTrajectory μ).step k =
      ∑ n : Fin N, ml.T μ (mlDofIndex K N k.succ n) • ml.basis n := by rfl

/-- Every step of `ml.stateTrajectory μ` belongs to the reduced subspace
$\mathrm{span}\{\psi_1, \dots, \psi_N\}$. -/
theorem stateTrajectory_val_mem_podSubspace (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) (k : Fin (K + 1)) :
    (ml.stateTrajectory μ).val k ∈ ReducedOrder.podSubspace ml.basis := by
  rw [stateTrajectory_val, ReducedOrder.podSubspace_def]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨n, rfl⟩

/-- Directional derivative trajectory of $u_{\mathrm{ML}}(\mu)$ along perturbation $d\mu$. -/
def dirDerivTrajectory (ml : MLSurrogate V P K N) (μ dμ : EuclideanSpace ℝ (Fin P)) :
    BochnerPrimal V K where
  val k := ∑ n : Fin N, ml.TDeriv μ dμ (mlDofIndex K N k n) • ml.basis n
  zero_at_start := by simp [ml.zero_init_deriv]

theorem dirDerivTrajectory_val (ml : MLSurrogate V P K N) (μ dμ : EuclideanSpace ℝ (Fin P))
    (k : Fin (K + 1)) :
    (ml.dirDerivTrajectory μ dμ).val k =
      ∑ n : Fin N, ml.TDeriv μ dμ (mlDofIndex K N k n) • ml.basis n := by rfl

/-- Coordinate partial derivative trajectory
$d_{\mu_i} u_{\mathrm{ML}}(\mu) \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ along $e_i$. -/
def partialDerivTrajectory (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P))
    (i : Fin P) : BochnerPrimal V K :=
  ml.dirDerivTrajectory μ (EuclideanSpace.single i 1)

theorem partialDerivTrajectory_def (ml : MLSurrogate V P K N) (μ : EuclideanSpace ℝ (Fin P))
    (i : Fin P) :
    ml.partialDerivTrajectory μ i = ml.dirDerivTrajectory μ (EuclideanSpace.single i 1) := by rfl

theorem partialDerivTrajectory_step (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) (k : Fin K) :
    (ml.partialDerivTrajectory μ i).step k =
      ∑ n : Fin N,
        ml.TDeriv μ (EuclideanSpace.single i 1) (mlDofIndex K N k.succ n) • ml.basis n := by rfl

/-- Every step of `ml.partialDerivTrajectory μ i` belongs to
$\mathrm{span}\{\psi_1, \dots, \psi_N\}$. -/
theorem partialDerivTrajectory_val_mem_podSubspace (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) (k : Fin (K + 1)) :
    (ml.partialDerivTrajectory μ i).val k ∈ ReducedOrder.podSubspace ml.basis := by
  rw [partialDerivTrajectory_def, dirDerivTrajectory_val, ReducedOrder.podSubspace_def]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨n, rfl⟩

/-- Fréchet derivative of each reconstructed step $\mu \mapsto u^k_{\mathrm{ML}}(\mu)$. -/
theorem hasFDerivAt_stateTrajectory_step (ml : MLSurrogate V P K N)
    (μ : EuclideanSpace ℝ (Fin P)) (k : Fin K) :
    HasFDerivAt (fun ν ↦ (ml.stateTrajectory ν).step k)
      (∑ n : Fin N,
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((K + 1) * N) ↦ ℝ)
            (mlDofIndex K N k.succ n)).comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((K + 1) * N) ↦ ℝ) :
              EuclideanSpace ℝ (Fin ((K + 1) * N)) ≃L[ℝ]
                (Fin ((K + 1) * N) → ℝ)).toContinuousLinearMap.comp (ml.TDeriv μ))).smulRight
          (ml.basis n)) μ := by
  have hterm : ∀ n : Fin N,
      HasFDerivAt (fun ν ↦ ml.T ν (mlDofIndex K N k.succ n) • ml.basis n)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((K + 1) * N) ↦ ℝ)
            (mlDofIndex K N k.succ n)).comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((K + 1) * N) ↦ ℝ) :
              EuclideanSpace ℝ (Fin ((K + 1) * N)) ≃L[ℝ]
                (Fin ((K + 1) * N) → ℝ)).toContinuousLinearMap.comp (ml.TDeriv μ))).smulRight
          (ml.basis n)) μ := fun n ↦ by
    let L : EuclideanSpace ℝ (Fin ((K + 1) * N)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((K + 1) * N) ↦ ℝ)
        (mlDofIndex K N k.succ n)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((K + 1) * N) ↦ ℝ) :
          EuclideanSpace ℝ (Fin ((K + 1) * N)) ≃L[ℝ]
            (Fin ((K + 1) * N) → ℝ)).toContinuousLinearMap
    exact (L.hasFDerivAt.comp μ (ml.hasFDerivAt_T μ)).smul_const (ml.basis n)
  convert HasFDerivAt.sum fun n (_ : n ∈ Finset.univ) ↦ hterm n using 1
  funext ν
  rw [stateTrajectory_step, Finset.sum_apply]

/-! ### 2. Surrogate Objective Functional and Chain-Rule Gradient -/

/-- ML surrogate objective functional $\mathcal{J}_{\mathrm{ML}}(\mu) := J(u_{\mathrm{ML}}(\mu);
\mu)$. -/
def objectiveVal {L D : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  prob.objectiveVal (ml.stateTrajectory μ) μ

theorem objectiveVal_def {L D : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    ml.objectiveVal prob μ = prob.objectiveVal (ml.stateTrajectory μ) μ := by rfl

/-- Chain-rule partial derivative formula $d_{\mu_i} \mathcal{J}_{\mathrm{ML}}(\mu)$:
$\Delta t \sum_{k=1}^K \bigl[2 d(u^k_{\mathrm{ML}}(\mu), d_{\mu_i} u^k_{\mathrm{ML}}(\mu))
+ l^k(d_{\mu_i} u^k_{\mathrm{ML}}(\mu))\bigr] + \lambda d_{\mu_i} \mathcal{R}(\mu)$. -/
def partialDerivFormula {L D : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) : ℝ :=
  prob.dt * ∑ k : Fin K,
      (2 * prob.outputBilin ((ml.stateTrajectory μ).step k)
          ((ml.partialDerivTrajectory μ i).step k) +
        prob.outputLinear k ((ml.partialDerivTrajectory μ i).step k)) +
    prob.lam * regDeriv (EuclideanSpace.single i 1)

theorem partialDerivFormula_def {L D : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    ml.partialDerivFormula prob regDeriv μ i =
      prob.dt * ∑ k : Fin K,
          (2 * prob.outputBilin ((ml.stateTrajectory μ).step k)
              ((ml.partialDerivTrajectory μ i).step k) +
            prob.outputLinear k ((ml.partialDerivTrajectory μ i).step k)) +
        prob.lam * regDeriv (EuclideanSpace.single i 1) := by rfl

/-- Euclidean gradient vector $\nabla_\mu \mathcal{J}_{\mathrm{ML}}(\mu) \in \mathbb{R}^P$
assembled from the chain-rule partial derivatives. -/
def mlGradient {L D : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (μ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  WithLp.toLp 2 fun i : Fin P ↦ ml.partialDerivFormula prob regDeriv μ i

@[simp, grind =] theorem mlGradient_apply {L D : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    ml.mlGradient prob regDeriv μ i = ml.partialDerivFormula prob regDeriv μ i := by rfl

/-- Exact Fréchet differentiability and chain-rule derivative of `ml.objectiveVal prob` along
any perturbation $d\mu \in \mathbb{R}^P$. -/
theorem hasFDerivAt_objectiveVal {L D : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)} {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (hreg : HasFDerivAt prob.reg regDeriv μ) :
    HasFDerivAt (ml.objectiveVal prob)
      ((innerSL ℝ (ml.mlGradient prob regDeriv μ)) :
        EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ) μ := by
  let duStep : Fin K → EuclideanSpace ℝ (Fin P) →L[ℝ] V := fun k ↦
    ∑ n : Fin N,
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((K + 1) * N) ↦ ℝ)
          (mlDofIndex K N k.succ n)).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((K + 1) * N) ↦ ℝ) :
            EuclideanSpace ℝ (Fin ((K + 1) * N)) ≃L[ℝ]
              (Fin ((K + 1) * N) → ℝ)).toContinuousLinearMap.comp (ml.TDeriv μ))).smulRight
        (ml.basis n)
  have hduStep_single : ∀ (k : Fin K) (i : Fin P),
      duStep k (EuclideanSpace.single i 1) = (ml.partialDerivTrajectory μ i).step k := by
    intro k i
    rw [partialDerivTrajectory_step]
    simp [duStep, sum_apply, ContinuousLinearMap.smulRight_apply]
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun ν ↦ ‖prob.F ((ml.stateTrajectory ν).step k) - prob.gRef k‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (prob.F ((ml.stateTrajectory μ).step k) - prob.gRef k)).comp
          (prob.F.comp (duStep k)))) μ := fun k ↦ by
    have h1 : HasFDerivAt (fun ν ↦ prob.F ((ml.stateTrajectory ν).step k) - prob.gRef k)
        (prob.F.comp (duStep k)) μ :=
      (prob.F.hasFDerivAt.comp μ (ml.hasFDerivAt_stateTrajectory_step μ k)).sub_const (prob.gRef k)
    convert h1.norm_sq using 1
    ext d; simp [two_smul]
  have hsum : HasFDerivAt
      (fun ν ↦ prob.dt * ∑ k : Fin K,
        ‖prob.F ((ml.stateTrajectory ν).step k) - prob.gRef k‖ ^ 2)
      (prob.dt • ∑ k : Fin K,
        (2 : ℝ) • ((innerSL ℝ (prob.F ((ml.stateTrajectory μ).step k) - prob.gRef k)).comp
          (prob.F.comp (duStep k)))) μ := by
    have h0 := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    convert h0.const_smul prob.dt using 1
    ext d; simp [Finset.sum_apply]
  have hJ : HasFDerivAt (ml.objectiveVal prob)
      (prob.dt • (∑ k : Fin K,
        (2 : ℝ) • ((innerSL ℝ (prob.F ((ml.stateTrajectory μ).step k) - prob.gRef k)).comp
          (prob.F.comp (duStep k)))) + prob.lam • regDeriv) μ := by
    convert hsum.add (hreg.const_smul prob.lam) using 1
    funext ν; rw [objectiveVal_def, ParabolicProblem.objectiveVal_def]; rfl
  convert hJ using 1
  ext dμ
  have hexp : dμ = ∑ i : Fin P, dμ i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hexp, map_sum]
  rw [innerSL_apply_apply, PiLp.inner_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans rfl
  rw [map_smul, smul_eq_mul, mlGradient_apply, partialDerivFormula_def]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, ParabolicProblem.outputBilin_apply,
    ParabolicProblem.outputLinear_apply, inner_sub_left, hduStep_single, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (prob.gRef k)]
  ring

/-- Verification of the chain-rule partial derivative formula:
`fderiv ℝ (ml.objectiveVal prob) μ (e_i) = ml.partialDerivFormula prob regDeriv μ i`. -/
theorem fderiv_objectiveVal_eq_partialDerivFormula {L D : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)} {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (hreg : HasFDerivAt prob.reg regDeriv μ) (i : Fin P) :
    fderiv ℝ (ml.objectiveVal prob) μ (EuclideanSpace.single i 1) =
      ml.partialDerivFormula prob regDeriv μ i := by
  rw [(ml.hasFDerivAt_objectiveVal prob hreg).fderiv, innerSL_apply_apply, PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Riesz representation of the Fréchet derivative of $\mathcal{J}_{\mathrm{ML}}$ by `mlGradient`.
-/
theorem inner_mlGradient_eq_fderiv {L D : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace V]
    (ml : MLSurrogate V P K N) (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)} {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (hreg : HasFDerivAt prob.reg regDeriv μ) (dμ : EuclideanSpace ℝ (Fin P)) :
    ⟪ml.mlGradient prob regDeriv μ, dμ⟫_ℝ = fderiv ℝ (ml.objectiveVal prob) μ dμ := by
  rw [(ml.hasFDerivAt_objectiveVal prob hreg).fderiv, innerSL_apply_apply]

end MLSurrogate

/-! ### 3. Uniform Training-Set Interpolation Tolerance and Local Accuracy -/

/-- Uniform training-set interpolation tolerance predicate:
$\max_{i \in \{1, \dots, N_{\mathrm{train}}\}} \|y_i - T_\eta(x_i)\|_{\mathcal{Y}} \le \eta$. -/
def IsUniformlyWithinTol {X Y : Type*} [SeminormedAddCommGroup Y] {N : ℕ}
    (x : Fin N → X) (y : Fin N → Y) (T : X → Y) (eta : ℝ) : Prop :=
  ∀ i : Fin N, ‖y i - T (x i)‖ ≤ eta

@[simp, grind =] theorem isUniformlyWithinTol_iff {X Y : Type*} [SeminormedAddCommGroup Y]
    {N : ℕ} (x : Fin N → X) (y : Fin N → Y) (T : X → Y) (eta : ℝ) :
    IsUniformlyWithinTol x y T eta ↔ ∀ i : Fin N, ‖y i - T (x i)‖ ≤ eta := by rfl

/-- Local neighborhood accuracy around training points: if $T_\eta$ approximates target samples
$y_i = \tilde{T}(x_i)$ within $\eta$ (`IsUniformlyWithinTol`) and both $\tilde{T}$ and $T_\eta$ are
locally Lipschitz around $x_i$ with constants $L_1, L_2$, then at every $\mu$ in that neighborhood
$\|\tilde{T}(\mu) - T_\eta(\mu)\|_{\mathcal{Y}} \le \eta + (L_1 + L_2)\|\mu - x_i\|_{\mathcal{X}}$.
-/
theorem norm_sub_le_of_isUniformlyWithinTol {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {N : ℕ} {x : Fin N → X} {tildeT T : X → Y} {eta L₁ L₂ : ℝ}
    (hTol : IsUniformlyWithinTol x (fun i ↦ tildeT (x i)) T eta)
    (i : Fin N) {μ : X}
    (hL₁ : ‖tildeT μ - tildeT (x i)‖ ≤ L₁ * ‖μ - x i‖)
    (hL₂ : ‖T (x i) - T μ‖ ≤ L₂ * ‖μ - x i‖) :
    ‖tildeT μ - T μ‖ ≤ eta + (L₁ + L₂) * ‖μ - x i‖ := by
  have hsplit : tildeT μ - T μ =
      (tildeT μ - tildeT (x i)) + (tildeT (x i) - T (x i)) + (T (x i) - T μ) := by abel
  have htri1 := norm_add_le ((tildeT μ - tildeT (x i)) + (tildeT (x i) - T (x i))) (T (x i) - T μ)
  have htri2 := norm_add_le (tildeT μ - tildeT (x i)) (tildeT (x i) - T (x i))
  have hi := hTol i
  rw [hsplit]
  linarith

end Papers.arxiv_2503_21252
