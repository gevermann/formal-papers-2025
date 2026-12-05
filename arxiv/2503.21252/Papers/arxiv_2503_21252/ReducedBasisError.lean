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

public import Papers.arxiv_2503_21252.ReducedBasisResidual

/-!
# Reduced-Basis Surrogate Model and Certified Objective / Gradient Error Bounds

Develops the Galerkin reduced-basis (`RB-ROM`) approximation on a closed subspace
$V_{\mathrm{RB}} \subseteq V_h$ and establishes the certified a posteriori error bounds for the
reduced objective functional $\mathcal{J}_{\mathrm{RB}}(\mu)$ and its parameter partial derivatives
$d_{\mu_i} \mathcal{J}_{\mathrm{RB}}(\mu)$ and gradient $\nabla_\mu \mathcal{J}_{\mathrm{RB}}(\mu)$.

## Main declarations

- `Papers.arxiv_2503_21252.ParabolicProblem.rbPrimalTrajectory`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbAdjointTrajectory`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbObjective`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbGradient`
- `Papers.arxiv_2503_21252.ParabolicProblem.rbObjErrBound`,
  `Papers.arxiv_2503_21252.ParabolicProblem.rbGradErrBound`
- `Papers.arxiv_2503_21252.ParabolicProblem.abs_rbObjective_sub_le`,
  `Papers.arxiv_2503_21252.ParabolicProblem.abs_rbPartialDeriv_sub_le`,
  `Papers.arxiv_2503_21252.ParabolicProblem.abs_rbPartialDeriv_sub_le_of_abs_b_le_one`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Section 3 (`sec:MOR`), and
  `\label{thm:obj_error_op}`.

## Formalization notes

See `Papers/arxiv_2503_21252/README.md` (`## Formalization Notes`) for the time-modulation factor
$b(t^k)$ in `rbGradErrBound` when $|b(t^k)| > 1$.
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

/-! ### 1. Galerkin Reduced-Basis Surrogate Trajectories and Objective -/

/-- Reduced-basis primal trajectory $u_{\mathrm{RB}}(\mu) \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$
obtained by solving the Galerkin-projected primal PDE on `V_RB` and lifting to `V`. -/
def rbPrimalTrajectory (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) : BochnerPrimal V K :=
  liftPrimal ((prob.toSubspace V_RB).primalTrajectory μ)

theorem rbPrimalTrajectory_def (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) :
    prob.rbPrimalTrajectory V_RB μ =
      liftPrimal ((prob.toSubspace V_RB).primalTrajectory μ) := by rfl

/-- Reduced-basis adjoint trajectory $p_{\mathrm{RB}}(\mu) \in Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$
obtained by solving the Galerkin-projected adjoint PDE on `V_RB` associated to
$u_{\mathrm{RB}}(\mu)$. -/
def rbAdjointTrajectory (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) : BochnerAdjoint V K :=
  liftAdjoint ((prob.toSubspace V_RB).adjointTrajectory μ
    ((prob.toSubspace V_RB).primalTrajectory μ))

theorem rbAdjointTrajectory_def (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) :
    prob.rbAdjointTrajectory V_RB μ =
      liftAdjoint ((prob.toSubspace V_RB).adjointTrajectory μ
        ((prob.toSubspace V_RB).primalTrajectory μ)) := by rfl

/-- Reduced-basis approximate objective functional
$\mathcal{J}_{\mathrm{RB}}(\mu) := J(u_{\mathrm{RB}}(\mu); \mu)$. -/
def rbObjective (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  prob.objectiveVal (prob.rbPrimalTrajectory V_RB μ) μ

theorem rbObjective_def (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) :
    prob.rbObjective V_RB μ = prob.objectiveVal (prob.rbPrimalTrajectory V_RB μ) μ := by rfl

theorem rbObjective_eq_toSubspace (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) :
    prob.rbObjective V_RB μ = (prob.toSubspace V_RB).reducedObjective μ := by
  rw [rbObjective_def, rbPrimalTrajectory_def, reducedObjective_def, toSubspace_objectiveVal]

/-- Reduced-basis Euclidean gradient vector
$\nabla_\mu \mathcal{J}_{\mathrm{RB}}(\mu) \in \mathbb{R}^P$. -/
def rbGradient (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB]
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (μ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  prob.reducedGradient aDeriv fDeriv regDeriv
    (prob.rbPrimalTrajectory V_RB μ) (prob.rbAdjointTrajectory V_RB μ)

@[simp] theorem rbGradient_apply (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB]
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    prob.rbGradient V_RB aDeriv fDeriv regDeriv μ i =
      prob.adjointPartialDeriv aDeriv fDeriv regDeriv
        (prob.rbPrimalTrajectory V_RB μ) (prob.rbAdjointTrajectory V_RB μ) i := by
  simp [rbGradient]

/-! ### 2. Certified Objective and Partial-Derivative Error Bounds -/

/-- Certified a posteriori objective error estimator $\Delta^{\mathcal{J}_{\mathrm{RB}}}(\mu)$:
$\mathcal{T}(r_{\mathrm{ad}}(u_{\mathrm{RB}}, p_{\mathrm{RB}}, \cdot; \mu))
\Delta^{\mathrm{pr}}_{\mathrm{RB}}(\mu) + \gamma_d (\Delta^{\mathrm{pr}}_{\mathrm{RB}}(\mu))^2$. -/
def rbObjErrBound (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  dualTimeSpaceNorm prob.dt
      (prob.adjointResidual (prob.rbPrimalTrajectory V_RB μ) (prob.rbAdjointTrajectory V_RB μ) μ) *
      prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ +
    prob.outputBilinBound * prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ ^ 2

theorem rbObjErrBound_def (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) :
    prob.rbObjErrBound V_RB μ =
      dualTimeSpaceNorm prob.dt
          (prob.adjointResidual (prob.rbPrimalTrajectory V_RB μ)
            (prob.rbAdjointTrajectory V_RB μ) μ) *
          prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ +
        prob.outputBilinBound *
          prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ ^ 2 := by rfl

theorem rbObjErrBound_nonneg (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) :
    0 ≤ prob.rbObjErrBound V_RB μ := by
  rw [rbObjErrBound_def]
  exact add_nonneg
    (mul_nonneg (dualTimeSpaceNorm_nonneg _ _) (prob.primalErrBound_nonneg _ _))
    (mul_nonneg prob.outputBilinBound_nonneg (sq_nonneg _))

/-- Exact dual-weighted objective error identity for any $(u, p)$:
$\mathcal{J}_h(\mu) - J(u; \mu) = \Delta t \sum_{k=1}^K \bigl(r^k_{\mathrm{ad}}(u, p, e^k; \mu)
+ r^k_{\mathrm{pr}}(u, p^k; \mu) + d(e^k, e^k)\bigr)$ where $e = u_h(\mu) - u$. -/
theorem reducedObjective_sub_objectiveVal_eq (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) (p : BochnerAdjoint V K) :
    prob.reducedObjective μ - prob.objectiveVal u μ =
      prob.dt * ∑ k : Fin K,
        (prob.adjointResidual u p μ k ((prob.primalTrajectory μ - u).step k) +
          prob.primalResidual u μ k (p.step k) +
          prob.outputBilin ((prob.primalTrajectory μ - u).step k)
            ((prob.primalTrajectory μ - u).step k)) := by
  let uH := prob.primalTrajectory μ
  let e := uH - u
  have he_step : ∀ k : Fin K, e.step k = uH.step k - u.step k := fun _ ↦ rfl
  have hobj_diff : prob.reducedObjective μ - prob.objectiveVal u μ =
      prob.dt * ∑ k : Fin K,
        (2 * prob.outputBilin (u.step k) (e.step k) + prob.outputLinear k (e.step k) +
          prob.outputBilin (e.step k) (e.step k)) := by
    rw [reducedObjective_def, objectiveVal_eq_expanded, objectiveVal_eq_expanded]
    have hterm : ∀ k : Fin K,
        (prob.outputBilin (uH.step k) (uH.step k) + prob.outputLinear k (uH.step k) +
          ⟪prob.gRef k, prob.gRef k⟫_ℝ) -
        (prob.outputBilin (u.step k) (u.step k) + prob.outputLinear k (u.step k) +
          ⟪prob.gRef k, prob.gRef k⟫_ℝ) =
        2 * prob.outputBilin (u.step k) (e.step k) + prob.outputLinear k (e.step k) +
          prob.outputBilin (e.step k) (e.step k) := fun k ↦ by
      have hsub : uH.step k = u.step k + e.step k := by rw [he_step k]; abel
      rw [hsub, (prob.outputBilin).map_add, add_apply,
        (prob.outputBilin (u.step k)).map_add, (prob.outputBilin (e.step k)).map_add,
        (prob.outputLinear k).map_add, prob.outputBilin_symm (e.step k) (u.step k)]
      ring
    calc (prob.dt * ∑ k : Fin K, (prob.outputBilin (uH.step k) (uH.step k) +
            prob.outputLinear k (uH.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ) +
            prob.lam * prob.reg μ) -
          (prob.dt * ∑ k : Fin K, (prob.outputBilin (u.step k) (u.step k) +
            prob.outputLinear k (u.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ) +
            prob.lam * prob.reg μ)
        = prob.dt * (∑ k : Fin K, (prob.outputBilin (uH.step k) (uH.step k) +
              prob.outputLinear k (uH.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ) -
            ∑ k : Fin K, (prob.outputBilin (u.step k) (u.step k) +
              prob.outputLinear k (u.step k) + ⟪prob.gRef k, prob.gRef k⟫_ℝ)) := by ring
      _ = prob.dt * ∑ k : Fin K,
            ((prob.outputBilin (uH.step k) (uH.step k) + prob.outputLinear k (uH.step k) +
              ⟪prob.gRef k, prob.gRef k⟫_ℝ) -
            (prob.outputBilin (u.step k) (u.step k) + prob.outputLinear k (u.step k) +
              ⟪prob.gRef k, prob.gRef k⟫_ℝ)) := by rw [Finset.sum_sub_distrib]
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hobj_diff]
  have hsbp := prob.sum_inner_primalDiff_eq_sum_inner_adjointDiff e p
  have hpr_sum : ∑ k : Fin K, prob.primalResidual u μ k (p.step k) =
      ∑ k : Fin K, (prob.dt⁻¹ * ⟪prob.ι (e.step k - e.prevStep k), prob.ι (p.step k)⟫_ℝ +
        prob.a μ (e.step k) (p.step k)) :=
    Finset.sum_congr rfl fun k _ ↦ (prob.primalResidual_eq_stepForm_error μ u k (p.step k)).symm
  have hres_sum : ∑ k : Fin K,
      (prob.adjointResidual u p μ k (e.step k) + prob.primalResidual u μ k (p.step k)) =
      ∑ k : Fin K,
        (2 * prob.outputBilin (u.step k) (e.step k) + prob.outputLinear k (e.step k)) := by
    have had : ∑ k : Fin K, prob.adjointResidual u p μ k (e.step k) =
        ∑ k : Fin K,
          (2 * prob.outputBilin (u.step k) (e.step k) + prob.outputLinear k (e.step k)) -
        ∑ k : Fin K, prob.a μ (e.step k) (p.step k) -
        prob.dt⁻¹ * ∑ k : Fin K, ⟪prob.ι (e.step k), prob.ι (p.step k - p.nextStep k)⟫_ℝ := by
      simp_rw [adjointResidual_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpr : ∑ k : Fin K, prob.primalResidual u μ k (p.step k) =
        prob.dt⁻¹ * ∑ k : Fin K, ⟪prob.ι (e.step k), prob.ι (p.step k - p.nextStep k)⟫_ℝ +
        ∑ k : Fin K, prob.a μ (e.step k) (p.step k) := by
      rw [hpr_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsbp]
    rw [Finset.sum_add_distrib, had, hpr]
    ring
  congr 1
  calc ∑ k : Fin K, (2 * prob.outputBilin (u.step k) (e.step k) + prob.outputLinear k (e.step k) +
          prob.outputBilin (e.step k) (e.step k))
      = ∑ k : Fin K,
          (2 * prob.outputBilin (u.step k) (e.step k) + prob.outputLinear k (e.step k)) +
          ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k) := Finset.sum_add_distrib
    _ = ∑ k : Fin K,
          (prob.adjointResidual u p μ k (e.step k) + prob.primalResidual u μ k (p.step k)) +
          ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k) := by rw [← hres_sum]
    _ = ∑ k : Fin K,
          (prob.adjointResidual u p μ k (e.step k) + prob.primalResidual u μ k (p.step k) +
            prob.outputBilin (e.step k) (e.step k)) := by
          simp_rw [← Finset.sum_add_distrib]

/-- Certified a posteriori objective error bound:
$|\mathcal{J}_h(\mu) - \mathcal{J}_{\mathrm{RB}}(\mu)| \le \Delta^{\mathcal{J}_{\mathrm{RB}}}(\mu)$,
where the primal residual against $p_{\mathrm{RB}}$ vanishes identically because primal and adjoint
reduced problems share the same subspace $V_{\mathrm{RB}}$. -/
theorem abs_rbObjective_sub_le (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (μ : EuclideanSpace ℝ (Fin P)) :
    |prob.reducedObjective μ - prob.rbObjective V_RB μ| ≤ prob.rbObjErrBound V_RB μ := by
  let uRB := prob.rbPrimalTrajectory V_RB μ
  let pRB := prob.rbAdjointTrajectory V_RB μ
  let e := prob.primalTrajectory μ - uRB
  have hdiff := prob.reducedObjective_sub_objectiveVal_eq μ uRB pRB
  have hpr_zero : ∀ k : Fin K, prob.primalResidual uRB μ k (pRB.step k) = 0 := fun k ↦ by
    dsimp only [uRB, pRB]
    rw [rbPrimalTrajectory_def, rbAdjointTrajectory_def, liftAdjoint_step]
    exact prob.primalResidual_liftPrimal_apply_mem V_RB μ
      ((prob.toSubspace V_RB).isPrimalSolution_primalTrajectory μ) k
      (((prob.toSubspace V_RB).adjointTrajectory μ
        ((prob.toSubspace V_RB).primalTrajectory μ)).step k).2
  have hsplit : prob.reducedObjective μ - prob.rbObjective V_RB μ =
      prob.dt * ∑ k : Fin K, prob.adjointResidual uRB pRB μ k (e.step k) +
        prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k) := by
    rw [rbObjective_def]
    change prob.reducedObjective μ - prob.objectiveVal uRB μ = _
    rw [hdiff]
    simp_rw [hpr_zero, add_zero, Finset.sum_add_distrib, mul_add]
    rfl
  have h1 : |prob.dt * ∑ k : Fin K, prob.adjointResidual uRB pRB μ k (e.step k)| ≤
      dualTimeSpaceNorm prob.dt (prob.adjointResidual uRB pRB μ) * prob.primalErrBound uRB μ :=
    (abs_sum_dual_apply_le_dualTimeSpaceNorm_mul_timeSpaceNorm prob.dt_pos.le _ e.step).trans
      (mul_le_mul_of_nonneg_left (prob.timeSpaceNorm_primalErr_le uRB μ)
        (dualTimeSpaceNorm_nonneg _ _))
  have h2 : |prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k)| ≤
      prob.outputBilinBound * prob.primalErrBound uRB μ ^ 2 := by
    have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le prob.outputBilinBound_nonneg
      prob.outputBilin prob.abs_outputBilin_le e.step e.step
    have hsq : timeSpaceNorm prob.dt e.step * timeSpaceNorm prob.dt e.step ≤
        prob.primalErrBound uRB μ ^ 2 := by
      rw [← sq]
      exact pow_le_pow_left₀ (timeSpaceNorm_nonneg _ _) (prob.timeSpaceNorm_primalErr_le uRB μ) 2
    calc |prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k)|
        ≤ prob.outputBilinBound * timeSpaceNorm prob.dt e.step * timeSpaceNorm prob.dt e.step := hcs
      _ = prob.outputBilinBound * (timeSpaceNorm prob.dt e.step * timeSpaceNorm prob.dt e.step) :=
          by ring
      _ ≤ prob.outputBilinBound * prob.primalErrBound uRB μ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq prob.outputBilinBound_nonneg
  calc |prob.reducedObjective μ - prob.rbObjective V_RB μ|
      = |prob.dt * ∑ k : Fin K, prob.adjointResidual uRB pRB μ k (e.step k) +
          prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k)| := by rw [hsplit]
    _ ≤ |prob.dt * ∑ k : Fin K, prob.adjointResidual uRB pRB μ k (e.step k)| +
          |prob.dt * ∑ k : Fin K, prob.outputBilin (e.step k) (e.step k)| := abs_add_le _ _
    _ ≤ prob.rbObjErrBound V_RB μ := by rw [rbObjErrBound_def]; exact add_le_add h1 h2

/-- Certified a posteriori partial-derivative error estimator
$\Delta^{d_{\mu_i}\mathcal{J}_{\mathrm{RB}}}(\mu)$ including the forcing modulation factor
$b(t^k)$. -/
def rbGradErrBound (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (fDerivDir : StrongDual ℝ V) (gammaAUB : ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  let uRB := prob.rbPrimalTrajectory V_RB μ
  let pRB := prob.rbAdjointTrajectory V_RB μ
  let dPr := prob.primalErrBound uRB μ
  let dAd := prob.adjointErrBound uRB pRB μ
  dualTimeSpaceNorm prob.dt
      (fun k : Fin K ↦ prob.b (gridTime prob.T K (k.val + 1)) • fDerivDir) * dAd +
    gammaAUB * (dPr * dAd + dPr * timeSpaceNorm prob.dt pRB.step +
      dAd * timeSpaceNorm prob.dt uRB.step)

theorem rbGradErrBound_def (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] (fDerivDir : StrongDual ℝ V) (gammaAUB : ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.rbGradErrBound V_RB fDerivDir gammaAUB μ =
      let uRB := prob.rbPrimalTrajectory V_RB μ
      let pRB := prob.rbAdjointTrajectory V_RB μ
      let dPr := prob.primalErrBound uRB μ
      let dAd := prob.adjointErrBound uRB pRB μ
      dualTimeSpaceNorm prob.dt
          (fun k : Fin K ↦ prob.b (gridTime prob.T K (k.val + 1)) • fDerivDir) * dAd +
        gammaAUB * (dPr * dAd + dPr * timeSpaceNorm prob.dt pRB.step +
          dAd * timeSpaceNorm prob.dt uRB.step) := by rfl

/-- Exact algebraic decomposition of the difference between full-order and reduced-basis
directional adjoint derivatives. -/
theorem adjointDirectionalDeriv_sub_eq (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (uH uRB : BochnerPrimal V K) (pH pRB : BochnerAdjoint V K)
    (dμ : EuclideanSpace ℝ (Fin P)) :
    prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv uH pH dμ -
        prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv uRB pRB dμ =
      prob.dt * ∑ k : Fin K,
        (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) ((pH - pRB).step k) -
          (aDeriv dμ) ((uH - uRB).step k) ((pH - pRB).step k) -
          (aDeriv dμ) ((uH - uRB).step k) (pRB.step k) -
          (aDeriv dμ) (uRB.step k) ((pH - pRB).step k)) := by
  simp only [adjointDirectionalDeriv_def]
  have hterm : ∀ k : Fin K,
      (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pH.step k) -
        (aDeriv dμ) (uH.step k) (pH.step k)) -
      (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pRB.step k) -
        (aDeriv dμ) (uRB.step k) (pRB.step k)) =
      prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) ((pH - pRB).step k) -
        (aDeriv dμ) ((uH - uRB).step k) ((pH - pRB).step k) -
        (aDeriv dμ) ((uH - uRB).step k) (pRB.step k) -
        (aDeriv dμ) (uRB.step k) ((pH - pRB).step k) := fun k ↦ by
    have hus2 : uH.step k = (uH - uRB).step k + uRB.step k := by
      rw [BochnerPrimal.sub_step]; abel
    have hps2 : pH.step k = (pH - pRB).step k + pRB.step k := by
      rw [BochnerAdjoint.sub_step]; abel
    conv_lhs =>
      rw [hus2, hps2, (fDeriv dμ).map_add, (aDeriv dμ).map_add, add_apply,
        (aDeriv dμ ((uH - uRB).step k)).map_add, (aDeriv dμ (uRB.step k)).map_add]
    ring
  calc (prob.dt * ∑ k : Fin K,
          (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pH.step k) -
            (aDeriv dμ) (uH.step k) (pH.step k)) + prob.lam * regDeriv dμ) -
        (prob.dt * ∑ k : Fin K,
          (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pRB.step k) -
            (aDeriv dμ) (uRB.step k) (pRB.step k)) + prob.lam * regDeriv dμ)
      = prob.dt * ((∑ k : Fin K,
            (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pH.step k) -
              (aDeriv dμ) (uH.step k) (pH.step k))) -
          (∑ k : Fin K,
            (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pRB.step k) -
              (aDeriv dμ) (uRB.step k) (pRB.step k)))) := by ring
    _ = prob.dt * ∑ k : Fin K,
          ((prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pH.step k) -
            (aDeriv dμ) (uH.step k) (pH.step k)) -
          (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (pRB.step k) -
            (aDeriv dμ) (uRB.step k) (pRB.step k))) := by
          congr 1; exact (Finset.sum_sub_distrib _ _).symm
    _ = _ := by congr 1; exact Finset.sum_congr rfl fun k _ ↦ hterm k

/-- Exact Fréchet derivative formula for the reduced-basis objective
$\mathcal{J}_{\mathrm{RB}}(\mu)$. -/
theorem fderiv_rbObjective_eq_adjoint (prob : ParabolicProblem V L D P K)
    (V_RB : Submodule ℝ V) [CompleteSpace V_RB] {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ) (dμ : EuclideanSpace ℝ (Fin P)) :
    fderiv ℝ (prob.rbObjective V_RB) μ dμ =
      prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv
        (prob.rbPrimalTrajectory V_RB μ) (prob.rbAdjointTrajectory V_RB μ) dμ := by
  let Bcomp : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V_RB →L[ℝ] V_RB →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun B ↦ B.bilinearComp V_RB.subtypeL V_RB.subtypeL
        map_add' := fun _ _ ↦ by ext x y; rfl
        map_smul' := fun _ _ ↦ by ext x y; rfl }
      1 fun B ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        have h1 : ‖(B.bilinearComp V_RB.subtypeL V_RB.subtypeL) x y‖ ≤ ‖B‖ * ‖x.1‖ * ‖y.1‖ :=
          B.le_opNorm₂ x.1 y.1
        change ‖(B.bilinearComp V_RB.subtypeL V_RB.subtypeL) x y‖ ≤ (1 * ‖B‖ * ‖x‖) * ‖y‖
        rwa [one_mul]
  have haSub : HasFDerivAt (prob.toSubspace V_RB).a (Bcomp.comp aDeriv) μ := by
    convert Bcomp.hasFDerivAt.comp μ ha using 1
    ext ν w v
    exact prob.toSubspace_a V_RB ν w v
  let Fcomp : StrongDual ℝ V →L[ℝ] StrongDual ℝ V_RB :=
    (ContinuousLinearMap.compL ℝ V_RB V ℝ).flip V_RB.subtypeL
  have hfSub : HasFDerivAt (prob.toSubspace V_RB).f (Fcomp.comp fDeriv) μ := by
    convert Fcomp.hasFDerivAt.comp μ hf using 1
    ext ν v
    exact prob.toSubspace_f V_RB ν v
  have hregSub : HasFDerivAt (prob.toSubspace V_RB).reg regDeriv μ := by
    rwa [prob.toSubspace_reg V_RB]
  have hRB_sub_eq : prob.rbObjective V_RB = (prob.toSubspace V_RB).reducedObjective :=
    funext (prob.rbObjective_eq_toSubspace V_RB)
  rw [hRB_sub_eq, (prob.toSubspace V_RB).fderiv_reducedObjective_eq_adjoint haSub hfSub hregSub dμ]
  simp only [adjointDirectionalDeriv_def, rbPrimalTrajectory_def, rbAdjointTrajectory_def,
    toSubspace_dt, toSubspace_T, toSubspace_b, toSubspace_lam, liftPrimal_step, liftAdjoint_step]
  rfl

/-- Certified a posteriori partial-derivative error bound for $\mathcal{J}_{\mathrm{RB}}$:
$|d_{\mu_i} \mathcal{J}_h(\mu) - d_{\mu_i} \mathcal{J}_{\mathrm{RB}}(\mu)| \le
\Delta^{d_{\mu_i}\mathcal{J}_{\mathrm{RB}}}(\mu)$ for any upper bound
$\gamma_{a_{\mu_i}}^{\mathrm{UB}}(\mu) \ge \|a_{\mu_i}(\cdot, \cdot; \mu)\|$. -/
theorem abs_rbPartialDeriv_sub_le (prob : ParabolicProblem V L D P K) (V_RB : Submodule ℝ V)
    [CompleteSpace V_RB] {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ)
    {i : Fin P} {gammaAUB : ℝ} (hγ_nn : 0 ≤ gammaAUB)
    (ha_bd : ∀ w v : V, |(aDeriv (EuclideanSpace.single i 1)) w v| ≤ gammaAUB * ‖w‖ * ‖v‖) :
    |fderiv ℝ prob.reducedObjective μ (EuclideanSpace.single i 1) -
        fderiv ℝ (prob.rbObjective V_RB) μ (EuclideanSpace.single i 1)| ≤
      prob.rbGradErrBound V_RB (fDeriv (EuclideanSpace.single i 1)) gammaAUB μ := by
  let dμ : EuclideanSpace ℝ (Fin P) := EuclideanSpace.single i 1
  let uRB := prob.rbPrimalTrajectory V_RB μ
  let pRB := prob.rbAdjointTrajectory V_RB μ
  let uH := prob.primalTrajectory μ
  let pH := prob.adjointTrajectory μ uH
  let ePr := uH - uRB
  let eAd := pH - pRB
  rw [prob.fderiv_reducedObjective_eq_adjoint ha hf hreg dμ,
    prob.fderiv_rbObjective_eq_adjoint V_RB ha hf hreg dμ, prob.adjointDirectionalDeriv_sub_eq]
  have hsplit : prob.dt * ∑ k : Fin K,
        (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (eAd.step k) -
          (aDeriv dμ) (ePr.step k) (eAd.step k) -
          (aDeriv dμ) (ePr.step k) (pRB.step k) -
          (aDeriv dμ) (uRB.step k) (eAd.step k)) =
      prob.dt * ∑ k : Fin K,
          ((prob.b (gridTime prob.T K (k.val + 1)) • fDeriv dμ) (eAd.step k)) -
        prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (eAd.step k) -
        prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (pRB.step k) -
        prob.dt * ∑ k : Fin K, (aDeriv dμ) (uRB.step k) (eAd.step k) := by
    simp only [smul_apply, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
  rw [hsplit]
  have hpr_bd : timeSpaceNorm prob.dt ePr.step ≤ prob.primalErrBound uRB μ :=
    prob.timeSpaceNorm_primalErr_le uRB μ
  have had_bd : timeSpaceNorm prob.dt eAd.step ≤ prob.adjointErrBound uRB pRB μ :=
    prob.timeSpaceNorm_adjointErr_le uRB pRB μ
  have h0 : |prob.dt * ∑ k : Fin K,
        ((prob.b (gridTime prob.T K (k.val + 1)) • fDeriv dμ) (eAd.step k))| ≤
      dualTimeSpaceNorm prob.dt
        (fun k : Fin K ↦ prob.b (gridTime prob.T K (k.val + 1)) • fDeriv dμ) *
        prob.adjointErrBound uRB pRB μ :=
    (abs_sum_dual_apply_le_dualTimeSpaceNorm_mul_timeSpaceNorm prob.dt_pos.le _ eAd.step).trans
      (mul_le_mul_of_nonneg_left had_bd (dualTimeSpaceNorm_nonneg _ _))
  have h1 : |prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (eAd.step k)| ≤
      gammaAUB * prob.primalErrBound uRB μ * prob.adjointErrBound uRB pRB μ := by
    have hcs := abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le hγ_nn (aDeriv dμ) ha_bd ePr.step
      eAd.step
    calc |prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (eAd.step k)|
        ≤ gammaAUB * timeSpaceNorm prob.dt ePr.step * timeSpaceNorm prob.dt eAd.step := hcs
      _ ≤ gammaAUB * prob.primalErrBound uRB μ * timeSpaceNorm prob.dt eAd.step :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr_bd hγ_nn)
            (timeSpaceNorm_nonneg _ _)
      _ ≤ gammaAUB * prob.primalErrBound uRB μ * prob.adjointErrBound uRB pRB μ :=
          mul_le_mul_of_nonneg_left had_bd (mul_nonneg hγ_nn (prob.primalErrBound_nonneg _ _))
  have h2 : |prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (pRB.step k)| ≤
      gammaAUB * prob.primalErrBound uRB μ * timeSpaceNorm prob.dt pRB.step := by
    refine (abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le hγ_nn (aDeriv dμ) ha_bd ePr.step
      pRB.step).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr_bd hγ_nn)
      (timeSpaceNorm_nonneg _ _)
  have h3 : |prob.dt * ∑ k : Fin K, (aDeriv dμ) (uRB.step k) (eAd.step k)| ≤
      gammaAUB * timeSpaceNorm prob.dt uRB.step * prob.adjointErrBound uRB pRB μ := by
    refine (abs_sum_bilin_le_timeSpaceNorm prob.dt_pos.le hγ_nn (aDeriv dμ) ha_bd uRB.step
      eAd.step).trans ?_
    exact mul_le_mul_of_nonneg_left had_bd (mul_nonneg hγ_nn (timeSpaceNorm_nonneg _ _))
  have htri1 := abs_sub_le
    (prob.dt * ∑ k : Fin K,
      ((prob.b (gridTime prob.T K (k.val + 1)) • fDeriv dμ) (eAd.step k)) -
      prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (eAd.step k) -
      prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (pRB.step k))
    0
    (prob.dt * ∑ k : Fin K, (aDeriv dμ) (uRB.step k) (eAd.step k))
  have htri2 := abs_sub_le
    (prob.dt * ∑ k : Fin K,
      ((prob.b (gridTime prob.T K (k.val + 1)) • fDeriv dμ) (eAd.step k)) -
      prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (eAd.step k))
    0
    (prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (pRB.step k))
  have htri3 := abs_sub_le
    (prob.dt * ∑ k : Fin K,
      ((prob.b (gridTime prob.T K (k.val + 1)) • fDeriv dμ) (eAd.step k)))
    0
    (prob.dt * ∑ k : Fin K, (aDeriv dμ) (ePr.step k) (eAd.step k))
  simp only [sub_zero, zero_sub, abs_neg] at htri1 htri2 htri3
  rw [rbGradErrBound_def]
  dsimp only [dμ]
  change _ ≤ dualTimeSpaceNorm prob.dt _ * prob.adjointErrBound uRB pRB μ +
    gammaAUB * (prob.primalErrBound uRB μ * prob.adjointErrBound uRB pRB μ +
      prob.primalErrBound uRB μ * timeSpaceNorm prob.dt pRB.step +
      prob.adjointErrBound uRB pRB μ * timeSpaceNorm prob.dt uRB.step)
  linarith

/-- When $|b(t^k)| \le 1$ at every active grid time (as in $b(t) = \min\{2t, 1\}$), the
unmodulated partial-derivative bound with $\mathcal{T}((f_{\mu_i}(\cdot;\mu))_{k=1}^K)$ also holds.
-/
theorem abs_rbPartialDeriv_sub_le_of_abs_b_le_one (prob : ParabolicProblem V L D P K)
    (V_RB : Submodule ℝ V) [CompleteSpace V_RB] {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ)
    (hb : ∀ k : Fin K, |prob.b (gridTime prob.T K (k.val + 1))| ≤ 1)
    {i : Fin P} {gammaAUB : ℝ} (hγ_nn : 0 ≤ gammaAUB)
    (ha_bd : ∀ w v : V, |(aDeriv (EuclideanSpace.single i 1)) w v| ≤ gammaAUB * ‖w‖ * ‖v‖) :
    |fderiv ℝ prob.reducedObjective μ (EuclideanSpace.single i 1) -
        fderiv ℝ (prob.rbObjective V_RB) μ (EuclideanSpace.single i 1)| ≤
      let uRB := prob.rbPrimalTrajectory V_RB μ
      let pRB := prob.rbAdjointTrajectory V_RB μ
      let dPr := prob.primalErrBound uRB μ
      let dAd := prob.adjointErrBound uRB pRB μ
      dualTimeSpaceNorm prob.dt (fun _ : Fin K ↦ fDeriv (EuclideanSpace.single i 1)) * dAd +
        gammaAUB * (dPr * dAd + dPr * timeSpaceNorm prob.dt pRB.step +
          dAd * timeSpaceNorm prob.dt uRB.step) := by
  refine (prob.abs_rbPartialDeriv_sub_le V_RB ha hf hreg hγ_nn ha_bd).trans ?_
  rw [rbGradErrBound_def]
  dsimp only
  have hT_le : dualTimeSpaceNorm prob.dt
      (fun k : Fin K ↦ prob.b (gridTime prob.T K (k.val + 1)) •
        fDeriv (EuclideanSpace.single i 1)) ≤
      dualTimeSpaceNorm prob.dt (fun _ : Fin K ↦ fDeriv (EuclideanSpace.single i 1)) := by
    rw [dualTimeSpaceNorm_def, dualTimeSpaceNorm_def, timeSpaceNorm_def, timeSpaceNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [timeSpaceNormSq_def, timeSpaceNormSq_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) prob.dt_pos.le
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have hbk : |prob.b (gridTime prob.T K (k.val + 1))| ^ 2 ≤ 1 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb k) 2
      simpa using h1
    nlinarith [sq_nonneg ‖fDeriv (EuclideanSpace.single i 1)‖]
  have hdAd_nn := prob.adjointErrBound_nonneg (prob.rbPrimalTrajectory V_RB μ)
    (prob.rbAdjointTrajectory V_RB μ) μ
  linarith [mul_le_mul_of_nonneg_right hT_le hdAd_nn]

end ParabolicProblem

end Papers.arxiv_2503_21252
