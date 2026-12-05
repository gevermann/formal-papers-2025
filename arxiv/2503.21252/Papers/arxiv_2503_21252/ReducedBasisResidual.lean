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

public import Papers.arxiv_2503_21252.AdjointSensitivity

/-!
# Primal and Adjoint Residual Operators, Galerkin Orthogonality, and State Error Bounds

Defines the primal and adjoint discrete residual functionals in $(V_h')^K$, proves Galerkin
orthogonality on reduced subspaces $V_{\mathrm{RB}} \subseteq V_h$ and exact error-residual
identities, and establishes the certified discrete energy-stability a posteriori error bounds for
primal and adjoint trajectories in the space-time norm $\mathcal{S}$.

## Main declarations

- `Papers.arxiv_2503_21252.ParabolicProblem.primalResidual`,
  `Papers.arxiv_2503_21252.ParabolicProblem.adjointResidual`
- `Papers.arxiv_2503_21252.ParabolicProblem.primalResidual_liftPrimal_apply_mem`,
  `Papers.arxiv_2503_21252.ParabolicProblem.adjointResidual_liftAdjoint_apply_mem`
- `Papers.arxiv_2503_21252.ParabolicProblem.primalErrBound`,
  `Papers.arxiv_2503_21252.ParabolicProblem.adjointErrBound`
- `Papers.arxiv_2503_21252.ParabolicProblem.timeSpaceNorm_primalErr_le`,
  `Papers.arxiv_2503_21252.ParabolicProblem.timeSpaceNorm_adjointErr_le`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Subsection 3.1
  (`sssec:a_post_err_est`), and `\label{eq:dual_error_est}`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2503_21252

namespace ParabolicProblem

variable {V L D : Type*} {P K : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-! ### 1. Residual Operators and Galerkin Orthogonality -/

/-- Primal residual functional $r^k_{\mathrm{pr}}(u, \cdot; \mu) \in V_h'$ at step $k$:
$v \mapsto b(t^k) f(v; \mu) - a(u^k, v; \mu) - \frac{1}{\Delta t} \langle \iota(u^k - u^{k-1}),
\iota v \rangle_L$. -/
def primalResidual (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) (k : Fin K) : StrongDual ℝ V :=
  prob.b (gridTime prob.T K (k.val + 1)) • prob.f μ - (prob.a μ) (u.step k) -
    prob.massFunctional (u.step k - u.prevStep k)

@[simp, grind =] theorem primalResidual_apply (prob : ParabolicProblem V L D P K)
    (u : BochnerPrimal V K) (μ : EuclideanSpace ℝ (Fin P)) (k : Fin K) (v : V) :
    prob.primalResidual u μ k v =
      prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ v -
        prob.a μ (u.step k) v -
        prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι v⟫_ℝ := by
  simp [primalResidual, smul_eq_mul]

/-- Adjoint residual functional $r^k_{\mathrm{ad}}(u, p, \cdot; \mu) \in V_h'$ at step $k$:
$v \mapsto 2 d(u^k, v) + l^k(v) - a(v, p^k; \mu) - \frac{1}{\Delta t} \langle \iota v,
\iota(p^k - p^{k+1}) \rangle_L$. -/
def adjointResidual (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (p : BochnerAdjoint V K) (μ : EuclideanSpace ℝ (Fin P)) (k : Fin K) : StrongDual ℝ V :=
  (2 : ℝ) • prob.outputBilin (u.step k) + prob.outputLinear k -
    (prob.a μ).flip (p.step k) - prob.massFunctional (p.step k - p.nextStep k)

@[simp, grind =] theorem adjointResidual_apply (prob : ParabolicProblem V L D P K)
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin K) (v : V) :
    prob.adjointResidual u p μ k v =
      2 * prob.outputBilin (u.step k) v + prob.outputLinear k v -
        prob.a μ v (p.step k) -
        prob.dt⁻¹ * ⟪prob.ι v, prob.ι (p.step k - p.nextStep k)⟫_ℝ := by
  simp only [adjointResidual, sub_apply, add_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
    massFunctional_apply, real_inner_comm (prob.ι v)]

/-- The primal residual vanishes identically on any primal solution of `prob`. -/
theorem primalResidual_eq_zero_of_isPrimalSolution (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)} {u : BochnerPrimal V K}
    (hu : prob.IsPrimalSolution μ u) (k : Fin K) :
    prob.primalResidual u μ k = 0 := by
  rw [isPrimalSolution_iff] at hu
  ext v
  rw [primalResidual_apply, zero_apply]
  linarith [hu k v]

/-- The adjoint residual vanishes identically on any adjoint solution associated to `u`. -/
theorem adjointResidual_eq_zero_of_isAdjointSolution (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)} {u : BochnerPrimal V K} {p : BochnerAdjoint V K}
    (hp : prob.IsAdjointSolution μ u p) (k : Fin K) :
    prob.adjointResidual u p μ k = 0 := by
  rw [isAdjointSolution_iff] at hp
  ext v
  rw [adjointResidual_apply, zero_apply]
  linarith [hp k v]

/-- Galerkin orthogonality for the projected primal PDE on `V_RB`: the full-order primal residual
vanishes on every test vector $v \in V_{\mathrm{RB}}$. -/
theorem primalResidual_liftPrimal_apply_mem (prob : ParabolicProblem V L D P K)
    (V_RB : Submodule ℝ V) [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P))
    {uRB : BochnerPrimal V_RB K} (hu : (prob.toSubspace V_RB).IsPrimalSolution μ uRB)
    (k : Fin K) {v : V} (hv : v ∈ V_RB) :
    prob.primalResidual (liftPrimal uRB) μ k v = 0 := by
  rw [primalResidual_apply, liftPrimal_step, liftPrimal_prevStep]
  rw [isPrimalSolution_iff] at hu
  have h1 := hu k ⟨v, hv⟩
  simp only [toSubspace_dt, toSubspace_ι, toSubspace_a, toSubspace_b, toSubspace_T,
    toSubspace_f, Submodule.coe_sub] at h1
  linarith

/-- Galerkin orthogonality for the projected adjoint PDE on `V_RB`: the full-order adjoint residual
vanishes on every test vector $v \in V_{\mathrm{RB}}$. -/
theorem adjointResidual_liftAdjoint_apply_mem (prob : ParabolicProblem V L D P K)
    (V_RB : Submodule ℝ V) [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P))
    (uRB : BochnerPrimal V_RB K) {pRB : BochnerAdjoint V_RB K}
    (hp : (prob.toSubspace V_RB).IsAdjointSolution μ uRB pRB)
    (k : Fin K) {v : V} (hv : v ∈ V_RB) :
    prob.adjointResidual (liftPrimal uRB) (liftAdjoint pRB) μ k v = 0 := by
  rw [adjointResidual_apply, liftPrimal_step, liftAdjoint_step, liftAdjoint_nextStep]
  rw [isAdjointSolution_iff] at hp
  have h1 := hp k ⟨v, hv⟩
  simp only [toSubspace_dt, toSubspace_ι, toSubspace_a, toSubspace_outputBilin,
    toSubspace_outputLinear, Submodule.coe_sub] at h1
  linarith

/-- Exact error-residual identity for the primal trajectory error $e = u_h(\mu) - u$. -/
theorem primalResidual_eq_stepForm_error (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) (k : Fin K) (v : V) :
    prob.dt⁻¹ * ⟪prob.ι (((prob.primalTrajectory μ - u).step k) -
        ((prob.primalTrajectory μ - u).prevStep k)), prob.ι v⟫_ℝ +
      prob.a μ ((prob.primalTrajectory μ - u).step k) v =
      prob.primalResidual u μ k v := by
  have hex0 := prob.isPrimalSolution_primalTrajectory μ
  rw [isPrimalSolution_iff] at hex0
  have hex := hex0 k v
  rw [primalResidual_apply, BochnerPrimal.sub_step, BochnerPrimal.sub_prevStep,
    show ((prob.primalTrajectory μ).step k - u.step k) -
        ((prob.primalTrajectory μ).prevStep k - u.prevStep k) =
        ((prob.primalTrajectory μ).step k - (prob.primalTrajectory μ).prevStep k) -
          (u.step k - u.prevStep k) by abel,
    prob.ι.map_sub, inner_sub_left, (prob.a μ).map_sub, sub_apply]
  linarith

/-- Exact error-residual identity for the adjoint trajectory error
$e_{\mathrm{ad}} = p_h(\mu) - p$. -/
theorem adjointResidual_eq_stepForm_error (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) (p : BochnerAdjoint V K)
    (k : Fin K) (v : V) :
    prob.dt⁻¹ * ⟪prob.ι v,
        prob.ι (((prob.adjointTrajectory μ (prob.primalTrajectory μ) - p).step k) -
          ((prob.adjointTrajectory μ (prob.primalTrajectory μ) - p).nextStep k))⟫_ℝ +
      prob.a μ v ((prob.adjointTrajectory μ (prob.primalTrajectory μ) - p).step k) =
      2 * prob.outputBilin ((prob.primalTrajectory μ - u).step k) v +
        prob.adjointResidual u p μ k v := by
  have hex0 := prob.isAdjointSolution_adjointTrajectory μ (prob.primalTrajectory μ)
  rw [isAdjointSolution_iff] at hex0
  have hex := hex0 k v
  rw [adjointResidual_apply, BochnerAdjoint.sub_step, BochnerAdjoint.sub_nextStep,
    BochnerPrimal.sub_step,
    show ((prob.adjointTrajectory μ (prob.primalTrajectory μ)).step k - p.step k) -
        ((prob.adjointTrajectory μ (prob.primalTrajectory μ)).nextStep k - p.nextStep k) =
      ((prob.adjointTrajectory μ (prob.primalTrajectory μ)).step k -
        (prob.adjointTrajectory μ (prob.primalTrajectory μ)).nextStep k) -
        (p.step k - p.nextStep k) by abel,
    prob.ι.map_sub, inner_sub_right, (prob.a μ v).map_sub, prob.outputBilin.map_sub,
    sub_apply]
  linarith

/-! ### 2. Primal and Adjoint A Posteriori Error Bounds -/

/-- Forward-in-time discrete energy stability bound in the Bochner norm $\mathcal{S}$:
if $\frac{1}{\Delta t}\langle \iota(e^k - e^{k-1}), \iota e^k \rangle_L + a(e^k, e^k; \mu) \le
R^k(e^k)$ for all $k$, then $\mathcal{S}(e) \le \alpha_{\mathrm{LB}}(\mu)^{-1} \mathcal{T}(R)$. -/
theorem timeSpaceNorm_le_of_primalStepIneq (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (e : BochnerPrimal V K) (R : Fin K → StrongDual ℝ V)
    (hineq : ∀ k : Fin K,
      prob.dt⁻¹ * ⟪prob.ι (e.step k - e.prevStep k), prob.ι (e.step k)⟫_ℝ +
        prob.a μ (e.step k) (e.step k) ≤ R k (e.step k)) :
    timeSpaceNorm prob.dt e.step ≤
      (prob.alphaLB μ)⁻¹ * dualTimeSpaceNorm prob.dt R := by
  have hdt := prob.dt_pos
  have haLB := prob.alphaLB_pos μ
  have hstep : ∀ k : Fin K,
      (‖prob.ι (e.step k)‖ ^ 2 - ‖prob.ι (e.prevStep k)‖ ^ 2) +
        2 * prob.dt * prob.a μ (e.step k) (e.step k) ≤
        2 * prob.dt * R k (e.step k) := by
    intro k
    have hk := hineq k
    have hmul : prob.dt * (prob.dt⁻¹ * ⟪prob.ι (e.step k - e.prevStep k), prob.ι (e.step k)⟫_ℝ +
        prob.a μ (e.step k) (e.step k)) ≤ prob.dt * R k (e.step k) :=
      mul_le_mul_of_nonneg_left hk hdt.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul] at hmul
    have hid : 2 * ⟪prob.ι (e.step k - e.prevStep k), prob.ι (e.step k)⟫_ℝ =
        ‖prob.ι (e.step k)‖ ^ 2 - ‖prob.ι (e.prevStep k)‖ ^ 2 +
          ‖prob.ι (e.step k) - prob.ι (e.prevStep k)‖ ^ 2 := by
      rw [map_sub, norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (prob.ι (e.prevStep k))]
      ring
    have hnonneg : 0 ≤ ‖prob.ι (e.step k) - prob.ι (e.prevStep k)‖ ^ 2 := sq_nonneg _
    linarith
  have htele : ∑ k : Fin K, (‖prob.ι (e.step k)‖ ^ 2 - ‖prob.ι (e.prevStep k)‖ ^ 2) =
      ‖prob.ι (e.val (Fin.last K))‖ ^ 2 := by
    let g : Fin (K + 1) → ℝ := fun j ↦ ‖prob.ι (e.val j)‖ ^ 2
    have hg0 : g 0 = 0 := by simp [g, e.zero_at_start]
    have hsum1 : (∑ j : Fin (K + 1), g j) = (∑ k : Fin K, g k.castSucc) + g (Fin.last K) :=
      Fin.sum_univ_castSucc g
    have hsum2 : (∑ j : Fin (K + 1), g j) = g 0 + ∑ k : Fin K, g k.succ :=
      Fin.sum_univ_succ g
    have hsub : ∑ k : Fin K, (g k.succ - g k.castSucc) = g (Fin.last K) := by
      rw [Finset.sum_sub_distrib]; linarith
    simpa [g, BochnerPrimal.step_def, BochnerPrimal.prevStep_def] using hsub
  have hsum_ineq : 2 * prob.dt * ∑ k : Fin K, prob.a μ (e.step k) (e.step k) ≤
      2 * prob.dt * ∑ k : Fin K, R k (e.step k) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstep k
    rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hlast : 0 ≤ ‖prob.ι (e.val (Fin.last K))‖ ^ 2 := sq_nonneg _
    linarith
  have hcoer_sum : prob.alphaLB μ * timeSpaceNorm prob.dt e.step ^ 2 ≤
      prob.dt * ∑ k : Fin K, R k (e.step k) := by
    rw [sq_timeSpaceNorm hdt.le, timeSpaceNormSq_def]
    have hcoer : prob.alphaLB μ * (prob.dt * ∑ k : Fin K, ‖e.step k‖ ^ 2) ≤
        prob.dt * ∑ k : Fin K, prob.a μ (e.step k) (e.step k) := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ prob.a_coercive μ (e.step k))
        hdt.le
    linarith
  have hcs : prob.dt * ∑ k : Fin K, R k (e.step k) ≤
      dualTimeSpaceNorm prob.dt R * timeSpaceNorm prob.dt e.step :=
    (le_abs_self _).trans
      (abs_sum_dual_apply_le_dualTimeSpaceNorm_mul_timeSpaceNorm hdt.le R e.step)
  rcases eq_or_lt_of_le (timeSpaceNorm_nonneg prob.dt e.step) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (inv_nonneg.mpr haLB.le) (dualTimeSpaceNorm_nonneg _ _)
  · have hmul : prob.alphaLB μ * timeSpaceNorm prob.dt e.step ≤ dualTimeSpaceNorm prob.dt R := by
      nlinarith [hcoer_sum, hcs, hpos]
    rw [inv_mul_eq_div, le_div_iff₀ haLB, mul_comm]
    exact hmul

/-- Backward-in-time discrete energy stability bound in the Bochner norm $\mathcal{S}$:
if $\frac{1}{\Delta t}\langle \iota e^k, \iota(e^k - e^{k+1}) \rangle_L + a(e^k, e^k; \mu) \le
R^k(e^k)$ for all $k$, then $\mathcal{S}(e) \le \alpha_{\mathrm{LB}}(\mu)^{-1} \mathcal{T}(R)$. -/
theorem timeSpaceNorm_le_of_adjointStepIneq (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (e : BochnerAdjoint V K) (R : Fin K → StrongDual ℝ V)
    (hineq : ∀ k : Fin K,
      prob.dt⁻¹ * ⟪prob.ι (e.step k), prob.ι (e.step k - e.nextStep k)⟫_ℝ +
        prob.a μ (e.step k) (e.step k) ≤ R k (e.step k)) :
    timeSpaceNorm prob.dt e.step ≤
      (prob.alphaLB μ)⁻¹ * dualTimeSpaceNorm prob.dt R := by
  have hdt := prob.dt_pos
  have haLB := prob.alphaLB_pos μ
  have hstep : ∀ k : Fin K,
      (‖prob.ι (e.step k)‖ ^ 2 - ‖prob.ι (e.nextStep k)‖ ^ 2) +
        2 * prob.dt * prob.a μ (e.step k) (e.step k) ≤
        2 * prob.dt * R k (e.step k) := by
    intro k
    have hk := hineq k
    have hmul : prob.dt * (prob.dt⁻¹ * ⟪prob.ι (e.step k), prob.ι (e.step k - e.nextStep k)⟫_ℝ +
        prob.a μ (e.step k) (e.step k)) ≤ prob.dt * R k (e.step k) :=
      mul_le_mul_of_nonneg_left hk hdt.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul] at hmul
    have hid : 2 * ⟪prob.ι (e.step k), prob.ι (e.step k - e.nextStep k)⟫_ℝ =
        ‖prob.ι (e.step k)‖ ^ 2 - ‖prob.ι (e.nextStep k)‖ ^ 2 +
          ‖prob.ι (e.step k) - prob.ι (e.nextStep k)‖ ^ 2 := by
      rw [map_sub, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm (prob.ι (e.nextStep k))]
      ring
    have hnonneg : 0 ≤ ‖prob.ι (e.step k) - prob.ι (e.nextStep k)‖ ^ 2 := sq_nonneg _
    linarith
  have htele : ∑ k : Fin K, (‖prob.ι (e.step k)‖ ^ 2 - ‖prob.ι (e.nextStep k)‖ ^ 2) =
      ‖prob.ι (e.val 0)‖ ^ 2 := by
    let g : Fin (K + 1) → ℝ := fun j ↦ ‖prob.ι (e.val j)‖ ^ 2
    have hglast : g (Fin.last K) = 0 := by simp [g, e.zero_at_end]
    have hsum1 : (∑ j : Fin (K + 1), g j) = (∑ k : Fin K, g k.castSucc) + g (Fin.last K) :=
      Fin.sum_univ_castSucc g
    have hsum2 : (∑ j : Fin (K + 1), g j) = g 0 + ∑ k : Fin K, g k.succ :=
      Fin.sum_univ_succ g
    have hsub : ∑ k : Fin K, (g k.castSucc - g k.succ) = g 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    simpa [g, BochnerAdjoint.step_def, BochnerAdjoint.nextStep_def] using hsub
  have hsum_ineq : 2 * prob.dt * ∑ k : Fin K, prob.a μ (e.step k) (e.step k) ≤
      2 * prob.dt * ∑ k : Fin K, R k (e.step k) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstep k
    rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hzero_nn : 0 ≤ ‖prob.ι (e.val 0)‖ ^ 2 := sq_nonneg _
    linarith
  have hcoer_sum : prob.alphaLB μ * timeSpaceNorm prob.dt e.step ^ 2 ≤
      prob.dt * ∑ k : Fin K, R k (e.step k) := by
    rw [sq_timeSpaceNorm hdt.le, timeSpaceNormSq_def]
    have hcoer : prob.alphaLB μ * (prob.dt * ∑ k : Fin K, ‖e.step k‖ ^ 2) ≤
        prob.dt * ∑ k : Fin K, prob.a μ (e.step k) (e.step k) := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ prob.a_coercive μ (e.step k))
        hdt.le
    linarith
  have hcs : prob.dt * ∑ k : Fin K, R k (e.step k) ≤
      dualTimeSpaceNorm prob.dt R * timeSpaceNorm prob.dt e.step :=
    (le_abs_self _).trans
      (abs_sum_dual_apply_le_dualTimeSpaceNorm_mul_timeSpaceNorm hdt.le R e.step)
  rcases eq_or_lt_of_le (timeSpaceNorm_nonneg prob.dt e.step) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (inv_nonneg.mpr haLB.le) (dualTimeSpaceNorm_nonneg _ _)
  · have hmul : prob.alphaLB μ * timeSpaceNorm prob.dt e.step ≤ dualTimeSpaceNorm prob.dt R := by
      nlinarith [hcoer_sum, hcs, hpos]
    rw [inv_mul_eq_div, le_div_iff₀ haLB, mul_comm]
    exact hmul

/-- Certified a posteriori primal error estimator
$\Delta^{\mathrm{pr}}(u, \mu) := \alpha_{\mathrm{LB}}(\mu)^{-1}
\mathcal{T}(r_{\mathrm{pr}}(u, \cdot; \mu))$. -/
def primalErrBound (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (prob.alphaLB μ)⁻¹ * dualTimeSpaceNorm prob.dt (prob.primalResidual u μ)

theorem primalErrBound_def (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.primalErrBound u μ =
      (prob.alphaLB μ)⁻¹ * dualTimeSpaceNorm prob.dt (prob.primalResidual u μ) := by rfl

theorem primalErrBound_nonneg (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) : 0 ≤ prob.primalErrBound u μ := by
  rw [primalErrBound_def]
  exact mul_nonneg (inv_nonneg.mpr (prob.alphaLB_pos μ).le) (dualTimeSpaceNorm_nonneg _ _)

/-- Certified primal trajectory error bound:
$\mathcal{S}(u_h(\mu) - u) \le \Delta^{\mathrm{pr}}(u, \mu)$ for any approximate trajectory
$u \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$. -/
theorem timeSpaceNorm_primalErr_le (prob : ParabolicProblem V L D P K)
    (u : BochnerPrimal V K) (μ : EuclideanSpace ℝ (Fin P)) :
    timeSpaceNorm prob.dt (prob.primalTrajectory μ - u).step ≤ prob.primalErrBound u μ := by
  rw [primalErrBound_def]
  exact prob.timeSpaceNorm_le_of_primalStepIneq μ (prob.primalTrajectory μ - u)
    (prob.primalResidual u μ) fun k ↦ (prob.primalResidual_eq_stepForm_error μ u k _).le

/-- Certified a posteriori adjoint error estimator
$\Delta^{\mathrm{ad}}(u, p, \mu) := \alpha_{\mathrm{LB}}(\mu)^{-1}
\bigl(8\gamma_d^2 \Delta^{\mathrm{pr}}(u,\mu)^2 +
2\mathcal{T}(r_{\mathrm{ad}}(u,p,\cdot;\mu))^2\bigr)^{1/2}$. -/
def adjointErrBound (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (p : BochnerAdjoint V K) (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (prob.alphaLB μ)⁻¹ *
    Real.sqrt (8 * prob.outputBilinBound ^ 2 * prob.primalErrBound u μ ^ 2 +
      2 * dualTimeSpaceNorm prob.dt (prob.adjointResidual u p μ) ^ 2)

theorem adjointErrBound_def (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (p : BochnerAdjoint V K) (μ : EuclideanSpace ℝ (Fin P)) :
    prob.adjointErrBound u p μ =
      (prob.alphaLB μ)⁻¹ *
        Real.sqrt (8 * prob.outputBilinBound ^ 2 * prob.primalErrBound u μ ^ 2 +
          2 * dualTimeSpaceNorm prob.dt (prob.adjointResidual u p μ) ^ 2) := by rfl

theorem adjointErrBound_nonneg (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (p : BochnerAdjoint V K) (μ : EuclideanSpace ℝ (Fin P)) : 0 ≤ prob.adjointErrBound u p μ := by
  rw [adjointErrBound_def]
  exact mul_nonneg (inv_nonneg.mpr (prob.alphaLB_pos μ).le) (Real.sqrt_nonneg _)

/-- Certified adjoint trajectory error bound:
$\mathcal{S}(p_h(\mu) - p) \le \Delta^{\mathrm{ad}}(u, p, \mu)$ for any approximate trajectories
$u \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ and $p \in Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$. -/
theorem timeSpaceNorm_adjointErr_le (prob : ParabolicProblem V L D P K)
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) (μ : EuclideanSpace ℝ (Fin P)) :
    timeSpaceNorm prob.dt (prob.adjointTrajectory μ (prob.primalTrajectory μ) - p).step ≤
      prob.adjointErrBound u p μ := by
  let R : Fin K → StrongDual ℝ V :=
    fun k ↦ (2 : ℝ) • prob.outputBilin ((prob.primalTrajectory μ - u).step k) +
      prob.adjointResidual u p μ k
  have h1 := prob.timeSpaceNorm_le_of_adjointStepIneq μ
    (prob.adjointTrajectory μ (prob.primalTrajectory μ) - p) R
    fun k ↦ (prob.adjointResidual_eq_stepForm_error μ u p k _).le
  have hT_sq : dualTimeSpaceNorm prob.dt R ^ 2 ≤
      8 * prob.outputBilinBound ^ 2 * prob.primalErrBound u μ ^ 2 +
        2 * dualTimeSpaceNorm prob.dt (prob.adjointResidual u p μ) ^ 2 := by
    have hnorm : ∀ k : Fin K, ‖R k‖ ^ 2 ≤
        8 * prob.outputBilinBound ^ 2 * ‖(prob.primalTrajectory μ - u).step k‖ ^ 2 +
          2 * ‖prob.adjointResidual u p μ k‖ ^ 2 := fun k ↦ by
      have htri : ‖R k‖ ≤ 2 * prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖ +
          ‖prob.adjointResidual u p μ k‖ := by
        have htri0 := norm_add_le
          ((2 : ℝ) • prob.outputBilin ((prob.primalTrajectory μ - u).step k))
          (prob.adjointResidual u p μ k)
        have hd : ‖(2 : ℝ) • prob.outputBilin ((prob.primalTrajectory μ - u).step k)‖ ≤
            2 * prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖ := by
          rw [norm_smul, Real.norm_ofNat]
          have hop : ‖prob.outputBilin ((prob.primalTrajectory μ - u).step k)‖ ≤
              prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg prob.outputBilinBound_nonneg (norm_nonneg _)) fun v ↦ ?_
            rw [Real.norm_eq_abs]
            exact prob.abs_outputBilin_le ((prob.primalTrajectory μ - u).step k) v
          nlinarith
        linarith
      have hsq : ‖R k‖ ^ 2 ≤
          (2 * prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖ +
            ‖prob.adjointResidual u p μ k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2ab : (2 * prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖ +
          ‖prob.adjointResidual u p μ k‖) ^ 2 ≤
          2 * (2 * prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖) ^ 2 +
            2 * ‖prob.adjointResidual u p μ k‖ ^ 2 := by
        nlinarith [sq_nonneg (2 * prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖ -
          ‖prob.adjointResidual u p μ k‖)]
      calc ‖R k‖ ^ 2 ≤
            2 * (2 * prob.outputBilinBound * ‖(prob.primalTrajectory μ - u).step k‖) ^ 2 +
              2 * ‖prob.adjointResidual u p μ k‖ ^ 2 := hsq.trans h2ab
        _ = 8 * prob.outputBilinBound ^ 2 * ‖(prob.primalTrajectory μ - u).step k‖ ^ 2 +
            2 * ‖prob.adjointResidual u p μ k‖ ^ 2 := by ring
    rw [dualTimeSpaceNorm_def, sq_timeSpaceNorm prob.dt_pos.le, timeSpaceNormSq_def]
    have hpr_sq : timeSpaceNorm prob.dt (prob.primalTrajectory μ - u).step ^ 2 ≤
        prob.primalErrBound u μ ^ 2 :=
      pow_le_pow_left₀ (timeSpaceNorm_nonneg _ _) (prob.timeSpaceNorm_primalErr_le u μ) 2
    calc prob.dt * ∑ k : Fin K, ‖R k‖ ^ 2
        ≤ prob.dt * ∑ k : Fin K,
            (8 * prob.outputBilinBound ^ 2 * ‖(prob.primalTrajectory μ - u).step k‖ ^ 2 +
              2 * ‖prob.adjointResidual u p μ k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hnorm k) prob.dt_pos.le
      _ = 8 * prob.outputBilinBound ^ 2 *
            timeSpaceNorm prob.dt (prob.primalTrajectory μ - u).step ^ 2 +
            2 * dualTimeSpaceNorm prob.dt (prob.adjointResidual u p μ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
            dualTimeSpaceNorm_def, sq_timeSpaceNorm prob.dt_pos.le,
            sq_timeSpaceNorm prob.dt_pos.le, timeSpaceNormSq_def, timeSpaceNormSq_def]
          ring
      _ ≤ 8 * prob.outputBilinBound ^ 2 * prob.primalErrBound u μ ^ 2 +
            2 * dualTimeSpaceNorm prob.dt (prob.adjointResidual u p μ) ^ 2 := by
          gcongr
  have hT_sqrt : dualTimeSpaceNorm prob.dt R ≤
      Real.sqrt (8 * prob.outputBilinBound ^ 2 * prob.primalErrBound u μ ^ 2 +
        2 * dualTimeSpaceNorm prob.dt (prob.adjointResidual u p μ) ^ 2) :=
    Real.le_sqrt_of_sq_le hT_sq
  calc timeSpaceNorm prob.dt (prob.adjointTrajectory μ (prob.primalTrajectory μ) - p).step
      ≤ (prob.alphaLB μ)⁻¹ * dualTimeSpaceNorm prob.dt R := h1
    _ ≤ prob.adjointErrBound u p μ := by
        rw [adjointErrBound_def]
        exact mul_le_mul_of_nonneg_left hT_sqrt (inv_nonneg.mpr (prob.alphaLB_pos μ).le)

end ParabolicProblem

end Papers.arxiv_2503_21252
