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

public import Papers.arxiv_2503_21252.ParabolicProblem
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fréchet Differentiability of the Solution Map, Adjoint Gradients, and Lagrangian Equivalence

Proves Fréchet differentiability of the primal solution operator
$A^{\mathrm{pr}} : \mathbb{R}^P \to Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ and of the reduced objective
$\mathcal{J}$, existence of a global minimizer on the compact parameter box $\mathcal{P}$, the
linearized primal sensitivity equation, the exact adjoint gradient formula for $d_{\mu_i}
\mathcal{J}(\mu)$ and $\nabla_\mu \mathcal{J}(\mu)$, and equivalence with the parameter partial
derivative of the discrete Lagrangian $\mathcal{L}(u, \mu, p)$.

## Main declarations

- `Papers.arxiv_2503_21252.ParabolicProblem.stepOp`,
  `Papers.arxiv_2503_21252.ParabolicProblem.isInvertible_stepOp`
- `Papers.arxiv_2503_21252.ParabolicProblem.differentiableAt_primalTrajectory`,
  `Papers.arxiv_2503_21252.ParabolicProblem.exists_isMinOn_reducedObjective`
- `Papers.arxiv_2503_21252.ParabolicProblem.stepForm_primalDeriv`,
  `Papers.arxiv_2503_21252.ParabolicProblem.primalSensitivityTrajectory`
- `Papers.arxiv_2503_21252.ParabolicProblem.adjointDirectionalDeriv`,
  `Papers.arxiv_2503_21252.ParabolicProblem.adjointPartialDeriv`,
  `Papers.arxiv_2503_21252.ParabolicProblem.reducedGradient`
- `Papers.arxiv_2503_21252.ParabolicProblem.fderiv_reducedObjective_eq_adjoint`,
  `Papers.arxiv_2503_21252.ParabolicProblem.partialDeriv_reducedObjective_eq_adjoint`,
  `Papers.arxiv_2503_21252.ParabolicProblem.fderiv_discreteLagrangian_param_eq_adjoint`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Section 2 (`sec:problem`):
  differentiability remark on $A^{\mathrm{pr}}$ and $\mathcal{J}$,
  Lagrangian equivalence remark, and Appendix A.

## Formalization notes

See `Papers/arxiv_2503_21252/README.md` (`## Formalization Notes`) for the $\Delta t$ weight in
`discreteLagrangian`.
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

/-! ### 1. Operator Representation and Differentiability of $A^{\mathrm{pr}}$ -/

/-- Bounded linear operator $V \to_L V$ representing the backward-Euler step form $B_\mu$,
invertible at every $\mu$ by Lax–Milgram. -/
def stepOp (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) : V →L[ℝ] V :=
  InnerProductSpace.continuousLinearMapOfBilin (prob.stepForm μ)

theorem stepOp_def (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) :
    prob.stepOp μ = InnerProductSpace.continuousLinearMapOfBilin (prob.stepForm μ) := by rfl

theorem isInvertible_stepOp (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) : (prob.stepOp μ).IsInvertible :=
  ⟨(prob.isCoercive_stepForm μ).continuousLinearEquivOfBilin, rfl⟩

theorem stepOp_inverse_eq (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (y : V) :
    (prob.stepOp μ).inverse y =
      (prob.isCoercive_stepForm μ).continuousLinearEquivOfBilin.symm y := by
  have h1 : (prob.stepOp μ) ((prob.stepOp μ).inverse y) = y :=
    (prob.isInvertible_stepOp μ).self_apply_inverse y
  exact (prob.isCoercive_stepForm μ).continuousLinearEquivOfBilin.injective (by
    change (prob.stepOp μ) ((prob.stepOp μ).inverse y) = _
    simp [h1])

theorem solvePrimalStep_eq_inverse (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (k : Fin K) (uPrev : V) :
    prob.solvePrimalStep μ k uPrev =
      (prob.stepOp μ).inverse
        ((InnerProductSpace.toDual ℝ V).symm (prob.primalStepRhs μ k uPrev)) := by
  rw [stepOp_inverse_eq, solvePrimalStep_def]
  rw [IsCoercive.solutionOfFunctional_apply, IsCoercive.solutionOfInner_def]

/-- Fréchet derivative of `prob.stepOp` with respect to the parameter $\mu$. -/
theorem hasFDerivAt_stepOp (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    (ha : HasFDerivAt prob.a aDeriv μ) :
    HasFDerivAt prob.stepOp
      (((ContinuousLinearMap.compL ℝ V (StrongDual ℝ V) V)
          (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        aDeriv) μ := by
  let Lcomp : (V →L[ℝ] StrongDual ℝ V) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ V (StrongDual ℝ V) V)
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hstepForm : HasFDerivAt prob.stepForm aDeriv μ := by
    have hconst : HasFDerivAt
        (fun _ : EuclideanSpace ℝ (Fin P) ↦ (prob.dt⁻¹) • (prob.ι.gelfandDual.comp prob.ι))
        (0 : EuclideanSpace ℝ (Fin P) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) μ :=
      hasFDerivAt_const _ μ
    have hsum := hconst.add ha
    convert hsum using 1
    · ext ν v w; rw [stepForm_def]; simp
    · ext dμ v w; simp
  exact Lcomp.hasFDerivAt.comp μ hstepForm

/-- Fréchet differentiability of `prob.primalSeq · m` whenever $a$ and $f$ are Fréchet
differentiable at $\mu$. -/
theorem differentiableAt_primalSeq (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ) :
    ∀ m : ℕ, DifferentiableAt ℝ (fun ν ↦ prob.primalSeq ν m) μ := by
  intro m
  induction m with
  | zero =>
    simp only [primalSeq_zero]
    exact differentiableAt_const 0
  | succ m ih =>
    by_cases hm : m < K
    · have hfn : (fun ν ↦ prob.primalSeq ν (m + 1)) =
          fun ν ↦ (prob.stepOp ν).inverse
            ((InnerProductSpace.toDual ℝ V).symm
              (prob.primalStepRhs ν ⟨m, hm⟩ (prob.primalSeq ν m))) := by
        ext ν
        rw [prob.primalSeq_succ_of_lt ν hm, solvePrimalStep_eq_inverse]
      rw [hfn]
      have hOpDiff : DifferentiableAt ℝ prob.stepOp μ :=
        (prob.hasFDerivAt_stepOp ha).differentiableAt
      have hInvDiff : DifferentiableAt ℝ (fun ν ↦ (prob.stepOp ν).inverse) μ :=
        hOpDiff.clm_inverse_of_completeSpace (prob.isInvertible_stepOp μ)
      have hRhsDiff : DifferentiableAt ℝ
          (fun ν ↦ (InnerProductSpace.toDual ℝ V).symm
            (prob.primalStepRhs ν ⟨m, hm⟩ (prob.primalSeq ν m))) μ := by
        have h1 : DifferentiableAt ℝ
            (fun ν ↦ prob.b (gridTime prob.T K (m + 1)) • prob.f ν) μ :=
          hf.differentiableAt.const_smul (prob.b (gridTime prob.T K (m + 1)))
        have h2 : DifferentiableAt ℝ (fun ν ↦ prob.massFunctional (prob.primalSeq ν m)) μ := by
          have hlin : (fun ν ↦ prob.massFunctional (prob.primalSeq ν m)) =
              fun ν ↦ ((prob.dt⁻¹) • (prob.ι.gelfandDual.comp prob.ι))
                (prob.primalSeq ν m) := by
            funext ν; exact prob.massFunctional_def _
          rw [hlin]
          exact (((prob.dt⁻¹) • (prob.ι.gelfandDual.comp prob.ι)).differentiableAt).comp μ ih
        have hsum : DifferentiableAt ℝ
            (fun ν ↦ prob.primalStepRhs ν ⟨m, hm⟩ (prob.primalSeq ν m)) μ := by
          have hadd := h1.add h2
          convert hadd using 1
          funext ν; rw [prob.primalStepRhs_def]; rfl
        let toDualInv :=
          (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
        exact toDualInv.differentiableAt.comp μ hsum
      exact hInvDiff.clm_apply hRhsDiff
    · have hfn : (fun ν ↦ prob.primalSeq ν (m + 1)) = fun ν ↦ prob.primalSeq ν m := by
        funext ν; exact prob.primalSeq_succ_of_not_lt ν hm
      rw [hfn]
      exact ih

/-- Fréchet differentiability of each active step $\mu \mapsto u^k(\mu)$. -/
theorem differentiableAt_primalTrajectory_step (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ) (k : Fin K) :
    DifferentiableAt ℝ (fun ν ↦ (prob.primalTrajectory ν).step k) μ := by
  simp only [BochnerPrimal.step_def, primalTrajectory_val]
  exact prob.differentiableAt_primalSeq ha hf (k.val + 1)

/-- Fréchet differentiability of the Hilbert-space primal solution operator
$A^{\mathrm{pr}} : \mathbb{R}^P \to Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$. -/
theorem differentiableAt_primalTrajectory (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    (ha : HasFDerivAt prob.a aDeriv μ) (hf : HasFDerivAt prob.f fDeriv μ) :
    DifferentiableAt ℝ prob.primalTrajectory μ := by
  have hpi : DifferentiableAt ℝ
      (fun ν : EuclideanSpace ℝ (Fin P) ↦ fun k : Fin K ↦ (prob.primalTrajectory ν).step k) μ :=
    differentiableAt_pi.mpr fun k ↦ prob.differentiableAt_primalTrajectory_step ha hf k
  let toBochner : (Fin K → V) →L[ℝ] BochnerPrimal V K :=
    BochnerPrimal.stepIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ V)).symm.toContinuousLinearMap
  have heq : prob.primalTrajectory =
      fun ν ↦ toBochner (fun k : Fin K ↦ (prob.primalTrajectory ν).step k) := by
    funext ν
    apply BochnerPrimal.ext_step
    intro k
    change (prob.primalTrajectory ν).step k =
      (BochnerPrimal.stepIsometryEquiv.symm
        (WithLp.toLp 2 fun j ↦ (prob.primalTrajectory ν).step j)).step k
    rw [BochnerPrimal.stepIsometryEquiv_symm_step]
  rw [heq]
  exact toBochner.differentiableAt.comp μ hpi

/-- Existence of a global minimizer $\mu^* \in \mathcal{P}$ for the PDE-constrained optimization
problem when $a$ and $f$ are differentiable and $\mathcal{R}$ is continuous on $\mathcal{P}$. -/
theorem exists_isMinOn_reducedObjective (prob : ParabolicProblem V L D P K)
    (ha : Differentiable ℝ prob.a) (hf : Differentiable ℝ prob.f)
    (hreg : ContinuousOn prob.reg prob.paramDomain) :
    ∃ μStar ∈ prob.paramDomain, IsMinOn prob.reducedObjective prob.paramDomain μStar := by
  have hdiff_step : ∀ k : Fin K, Differentiable ℝ (fun ν ↦ (prob.primalTrajectory ν).step k) :=
    fun k μ ↦ prob.differentiableAt_primalTrajectory_step (ha μ).hasFDerivAt (hf μ).hasFDerivAt k
  have hcont_sum : ∀ s : Finset (Fin K), Continuous
      (fun ν ↦ ∑ k ∈ s, ‖prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k‖ ^ 2) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons k s hks ih =>
      simp_rw [Finset.sum_cons]
      exact (((prob.F.continuous.comp (hdiff_step k).continuous).sub
        continuous_const).norm.pow 2).add ih
  have hcont_track : Continuous
      (fun ν ↦ prob.dt *
        ∑ k : Fin K, ‖prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k‖ ^ 2) :=
    continuous_const.mul (hcont_sum Finset.univ)
  have hcont_J : ContinuousOn prob.reducedObjective prob.paramDomain := by
    have heq : prob.reducedObjective =
        fun ν ↦ prob.dt * ∑ k : Fin K,
          ‖prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k‖ ^ 2 +
          prob.lam * prob.reg ν := by
      funext ν; rw [reducedObjective_def, objectiveVal_def]
    rw [heq]
    exact hcont_track.continuousOn.add (continuousOn_const.mul hreg)
  exact prob.isCompact_paramDomain.exists_isMinOn prob.paramDomain_nonempty hcont_J

/-! ### 2. Primal Sensitivity Equation -/

/-- Linearized backward-Euler primal sensitivity equation satisfied by the directional derivative
$du^k = (D_\mu u^k(\mu))(d\mu)$ of the primal trajectory. -/
theorem stepForm_primalDeriv (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {uDeriv : Fin K → EuclideanSpace ℝ (Fin P) →L[ℝ] V}
    (ha : HasFDerivAt prob.a aDeriv μ)
    (hf : HasFDerivAt prob.f fDeriv μ)
    (huDeriv : ∀ k : Fin K,
      HasFDerivAt (fun ν ↦ (prob.primalTrajectory ν).step k) (uDeriv k) μ)
    (k : Fin K) (dμ : EuclideanSpace ℝ (Fin P)) (v : V) :
    prob.dt⁻¹ * ⟪prob.ι (uDeriv k dμ - (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ dμ
        else 0)), prob.ι v⟫_ℝ +
      prob.a μ (uDeriv k dμ) v =
      prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) v -
        (aDeriv dμ) ((prob.primalTrajectory μ).step k) v := by
  have hEq : (fun ν ↦ prob.dt⁻¹ *
        ⟪prob.ι ((prob.primalTrajectory ν).step k - (prob.primalTrajectory ν).prevStep k),
          prob.ι v⟫_ℝ + prob.a ν ((prob.primalTrajectory ν).step k) v) =
      (fun ν ↦ prob.b (gridTime prob.T K (k.val + 1)) * prob.f ν v) := by
    funext ν
    have hsol := prob.isPrimalSolution_primalTrajectory ν
    rw [isPrimalSolution_iff] at hsol
    exact hsol k v
  have hprev : HasFDerivAt (fun ν ↦ (prob.primalTrajectory ν).prevStep k)
      (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ else 0) μ := by
    by_cases hk : 0 < k.val
    · rw [dite_eq_left hk]
      have hsame : (fun ν ↦ (prob.primalTrajectory ν).prevStep k) =
          fun ν ↦ (prob.primalTrajectory ν).step ⟨k.val - 1, by omega⟩ := by
        ext ν
        change (prob.primalTrajectory ν).val k.castSucc =
          (prob.primalTrajectory ν).val (⟨k.val - 1, by omega⟩ : Fin K).succ
        congr 1; apply Fin.ext; simp; omega
      rw [hsame]
      exact huDeriv ⟨k.val - 1, by omega⟩
    · rw [dite_eq_right hk]
      have hk0 : k.val = 0 := Nat.eq_zero_of_not_pos hk
      have hzero : (fun ν ↦ (prob.primalTrajectory ν).prevStep k) = fun _ ↦ 0 := by
        ext ν
        have hcast : k.castSucc = 0 := by apply Fin.ext; simp [hk0]
        change (prob.primalTrajectory ν).val k.castSucc = 0
        rw [hcast, (prob.primalTrajectory ν).zero_at_start]
      rw [hzero]
      exact hasFDerivAt_const 0 μ
  have hdiff : HasFDerivAt (fun ν ↦ (prob.primalTrajectory ν).step k -
        (prob.primalTrajectory ν).prevStep k)
      (uDeriv k - (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ else 0)) μ :=
    (huDeriv k).sub hprev
  have hiotaDiff : HasFDerivAt
      (fun ν ↦ prob.ι ((prob.primalTrajectory ν).step k - (prob.primalTrajectory ν).prevStep k))
      (prob.ι.comp (uDeriv k - (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ else 0))) μ :=
    prob.ι.hasFDerivAt.comp μ hdiff
  have hmass : HasFDerivAt
      (fun ν ↦ prob.dt⁻¹ * ⟪prob.ι ((prob.primalTrajectory ν).step k -
        (prob.primalTrajectory ν).prevStep k), prob.ι v⟫_ℝ)
      ((prob.dt⁻¹) • ((innerSL ℝ (prob.ι v)).comp
        (prob.ι.comp (uDeriv k - (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ else 0)))))
      μ := by
    have hinner : HasFDerivAt
        (fun ν ↦ ⟪prob.ι v, prob.ι ((prob.primalTrajectory ν).step k -
          (prob.primalTrajectory ν).prevStep k)⟫_ℝ)
        ((innerSL ℝ (prob.ι v)).comp
          (prob.ι.comp (uDeriv k - (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ else 0))))
        μ := (innerSL ℝ (prob.ι v)).hasFDerivAt.comp μ hiotaDiff
    have hinner_smul := hinner.const_smul prob.dt⁻¹
    convert hinner_smul using 1
    ext ν; simp [smul_eq_mul, real_inner_comm]
  have hau : HasFDerivAt (fun ν ↦ prob.a ν ((prob.primalTrajectory ν).step k))
      ((prob.a μ).comp (uDeriv k) + aDeriv.flip ((prob.primalTrajectory μ).step k)) μ :=
    ha.clm_apply (huDeriv k)
  have hauv : HasFDerivAt (fun ν ↦ prob.a ν ((prob.primalTrajectory ν).step k) v)
      (((ContinuousLinearMap.apply ℝ ℝ v).comp
        ((prob.a μ).comp (uDeriv k) + aDeriv.flip ((prob.primalTrajectory μ).step k)))) μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp μ hau
  have hLHS : HasFDerivAt
      (fun ν ↦ prob.dt⁻¹ * ⟪prob.ι ((prob.primalTrajectory ν).step k -
        (prob.primalTrajectory ν).prevStep k), prob.ι v⟫_ℝ +
        prob.a ν ((prob.primalTrajectory ν).step k) v)
      ((prob.dt⁻¹) • ((innerSL ℝ (prob.ι v)).comp
        (prob.ι.comp (uDeriv k - (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ else 0)))) +
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          ((prob.a μ).comp (uDeriv k) + aDeriv.flip ((prob.primalTrajectory μ).step k)))) μ :=
    hmass.add hauv
  have hRHS : HasFDerivAt (fun ν ↦ prob.b (gridTime prob.T K (k.val + 1)) * prob.f ν v)
      (prob.b (gridTime prob.T K (k.val + 1)) •
        ((ContinuousLinearMap.apply ℝ ℝ v).comp fDeriv)) μ := by
    have hf1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp μ hf).const_smul
      (prob.b (gridTime prob.T K (k.val + 1)))
    convert hf1 using 1
    ext ν; simp [smul_eq_mul]
  have hLHS' : HasFDerivAt (fun ν ↦ prob.b (gridTime prob.T K (k.val + 1)) * prob.f ν v)
      ((prob.dt⁻¹) • ((innerSL ℝ (prob.ι v)).comp
        (prob.ι.comp (uDeriv k - (if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ else 0)))) +
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          ((prob.a μ).comp (uDeriv k) + aDeriv.flip ((prob.primalTrajectory μ).step k)))) μ := by
    rw [← hEq]
    exact hLHS
  have heqDeriv := congrArg (fun L : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ ↦ L dμ) (hLHS'.unique hRHS)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply, smul_eq_mul] at heqDeriv
  have hcomm : ⟪prob.ι v, prob.ι ((uDeriv k - (if hk : 0 < k.val then
      uDeriv ⟨k.val - 1, by omega⟩ else 0)) dμ)⟫_ℝ =
      ⟪prob.ι (uDeriv k dμ - (if hk : 0 < k.val then
        uDeriv ⟨k.val - 1, by omega⟩ dμ else 0)), prob.ι v⟫_ℝ := by
    rw [real_inner_comm]
    congr 2
    by_cases hk : 0 < k.val <;> simp [hk, sub_apply]
  rw [hcomm] at heqDeriv
  linarith

/-- Primal parameter sensitivity trajectory $d_{\mu_i} u(\mu) \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$
obtained from the Fréchet derivative of `prob.primalTrajectory` along coordinate $i$. -/
def primalSensitivityTrajectory (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) : BochnerPrimal V K where
  val m := if hm : 0 < m.val then
    fderiv ℝ (fun ν ↦ (prob.primalTrajectory ν).step ⟨m.val - 1, by omega⟩) μ
      (EuclideanSpace.single i 1)
    else 0
  zero_at_start := by simp

theorem primalSensitivityTrajectory_step (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) (k : Fin K) :
    (prob.primalSensitivityTrajectory μ i).step k =
      fderiv ℝ (fun ν ↦ (prob.primalTrajectory ν).step k) μ (EuclideanSpace.single i 1) := by
  simp [primalSensitivityTrajectory, BochnerPrimal.step_def]

theorem primalSensitivityTrajectory_prevStep (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) (k : Fin K) :
    (prob.primalSensitivityTrajectory μ i).prevStep k =
      if hk : 0 < k.val then
        fderiv ℝ (fun ν ↦ (prob.primalTrajectory ν).step ⟨k.val - 1, by omega⟩) μ
          (EuclideanSpace.single i 1)
      else 0 := by
  change (if hm : 0 < k.castSucc.val then _ else 0) = _
  simp only [Fin.val_castSucc]

/-! ### 3. Adjoint Directional & Partial Derivatives, Gradient, and Lagrangian Identity -/

/-- Operator-norm continuity constant $\gamma_{a_{\mu_i}}(\mu) = \|a_{\mu_i}(\cdot, \cdot; \mu)\|$
of a parameter partial derivative of the bilinear form $a$. -/
def derivContinuityConst
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (i : Fin P) : ℝ :=
  ‖aDeriv (EuclideanSpace.single i 1)‖

omit [CompleteSpace V] in
theorem derivContinuityConst_def
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (i : Fin P) :
    derivContinuityConst aDeriv i = ‖aDeriv (EuclideanSpace.single i 1)‖ := by rfl

omit [CompleteSpace V] in
theorem derivContinuityConst_nonneg
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (i : Fin P) :
    0 ≤ derivContinuityConst aDeriv i := by
  rw [derivContinuityConst_def]
  exact norm_nonneg _

omit [CompleteSpace V] in
theorem abs_aDeriv_le_derivContinuityConst
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (i : Fin P) (w v : V) :
    |(aDeriv (EuclideanSpace.single i 1)) w v| ≤
      derivContinuityConst aDeriv i * ‖w‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs, derivContinuityConst_def]
  exact (aDeriv (EuclideanSpace.single i 1)).le_opNorm₂ w v

/-- Adjoint directional derivative functional
$D_\mu \mathcal{J}(\mu)(d\mu) = \Delta t \sum_{k=1}^K \bigl[b(t^k)(f'(\mu)\,d\mu)(p^k)
- (a'(\mu)\,d\mu)(u^k, p^k)\bigr] + \lambda (\mathcal{R}'(\mu)\,d\mu)$. -/
def adjointDirectionalDeriv (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K)
    (dμ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  prob.dt * ∑ k : Fin K,
    (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (p.step k) -
      (aDeriv dμ) (u.step k) (p.step k)) + prob.lam * regDeriv dμ

theorem adjointDirectionalDeriv_def (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K)
    (dμ : EuclideanSpace ℝ (Fin P)) :
    prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv u p dμ =
      prob.dt * ∑ k : Fin K,
        (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (p.step k) -
          (aDeriv dμ) (u.step k) (p.step k)) + prob.lam * regDeriv dμ := by rfl

/-- Adjoint partial derivative $d_{\mu_i} \mathcal{J}(\mu)$ along the $i$-th canonical basis
vector $e_i \in \mathbb{R}^P$. -/
def adjointPartialDeriv (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) (i : Fin P) : ℝ :=
  prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv u p (EuclideanSpace.single i 1)

theorem adjointPartialDeriv_def (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) (i : Fin P) :
    prob.adjointPartialDeriv aDeriv fDeriv regDeriv u p i =
      prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv u p
        (EuclideanSpace.single i 1) := by rfl

/-- Euclidean gradient vector $\nabla_\mu \mathcal{J}(\mu) \in \mathbb{R}^P$ assembled from the
adjoint partial derivatives $(d_{\mu_1} \mathcal{J}(\mu), \dots, d_{\mu_P} \mathcal{J}(\mu))$. -/
def reducedGradient (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) : EuclideanSpace ℝ (Fin P) :=
  WithLp.toLp 2 fun i : Fin P ↦ prob.adjointPartialDeriv aDeriv fDeriv regDeriv u p i

@[simp, grind =] theorem reducedGradient_apply (prob : ParabolicProblem V L D P K)
    (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) (i : Fin P) :
    prob.reducedGradient aDeriv fDeriv regDeriv u p i =
      prob.adjointPartialDeriv aDeriv fDeriv regDeriv u p i := by rfl

/-- Exact adjoint gradient theorem: the directional Fréchet derivative of the reduced objective
$\mathcal{J}(\mu)$ along any perturbation $d\mu \in \mathbb{R}^P$ equals the adjoint formula
evaluated along $u(\mu)$ and $p(\mu)$. -/
theorem fderiv_reducedObjective_eq_adjoint (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ)
    (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ) (dμ : EuclideanSpace ℝ (Fin P)) :
    fderiv ℝ prob.reducedObjective μ dμ =
      prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv
        (prob.primalTrajectory μ)
        (prob.adjointTrajectory μ (prob.primalTrajectory μ)) dμ := by
  let u := prob.primalTrajectory μ
  let p := prob.adjointTrajectory μ u
  let uDeriv : Fin K → EuclideanSpace ℝ (Fin P) →L[ℝ] V :=
    fun k ↦ fderiv ℝ (fun ν ↦ (prob.primalTrajectory ν).step k) μ
  have huDeriv : ∀ k : Fin K, HasFDerivAt (fun ν ↦ (prob.primalTrajectory ν).step k)
      (uDeriv k) μ :=
    fun k ↦ (prob.differentiableAt_primalTrajectory_step ha hf k).hasFDerivAt
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun ν ↦ ‖prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (prob.F (u.step k) - prob.gRef k)).comp
          (prob.F.comp (uDeriv k)))) μ := fun k ↦ by
    have h1 : HasFDerivAt (fun ν ↦ prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k)
        (prob.F.comp (uDeriv k)) μ :=
      (prob.F.hasFDerivAt.comp μ (huDeriv k)).sub_const (prob.gRef k)
    convert h1.norm_sq using 1
    ext d; simp [u, two_smul]
  have hsum : HasFDerivAt
      (fun ν ↦ prob.dt * ∑ k : Fin K, ‖prob.F ((prob.primalTrajectory ν).step k) - prob.gRef k‖ ^ 2)
      (prob.dt • ∑ k : Fin K,
        (2 : ℝ) • ((innerSL ℝ (prob.F (u.step k) - prob.gRef k)).comp
          (prob.F.comp (uDeriv k)))) μ := by
    have hsum0 := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    convert hsum0.const_smul prob.dt using 1
    ext d; simp [Finset.sum_apply]
  have hregTerm : HasFDerivAt (fun ν ↦ prob.lam * prob.reg ν) (prob.lam • regDeriv) μ :=
    hreg.const_smul prob.lam
  have hJ : HasFDerivAt prob.reducedObjective
      (prob.dt • (∑ k : Fin K,
        (2 : ℝ) • ((innerSL ℝ (prob.F (u.step k) - prob.gRef k)).comp (prob.F.comp (uDeriv k)))) +
        prob.lam • regDeriv) μ := by
    convert hsum.add hregTerm using 1
    funext ν; rw [reducedObjective_def, objectiveVal_def]; rfl
  rw [hJ.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    adjointDirectionalDeriv_def]
  have hobj_expand :
      (∑ k : Fin K,
        (2 : ℝ) • ((innerSL ℝ (prob.F (u.step k) - prob.gRef k)).comp
          (prob.F.comp (uDeriv k)))) dμ =
      ∑ k : Fin K, 2 * ⟪prob.F (u.step k) - prob.gRef k, prob.F (uDeriv k dμ)⟫_ℝ := by
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_eq_mul, inner_sub_left]
  rw [hobj_expand]
  have hp_sol := prob.isAdjointSolution_adjointTrajectory μ u
  rw [isAdjointSolution_iff] at hp_sol
  have hobj_adj : ∑ k : Fin K,
      2 * ⟪prob.F (u.step k) - prob.gRef k, prob.F (uDeriv k dμ)⟫_ℝ =
      ∑ k : Fin K, (prob.dt⁻¹ * ⟪prob.ι (uDeriv k dμ), prob.ι (p.step k - p.nextStep k)⟫_ℝ +
        prob.a μ (uDeriv k dμ) (p.step k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpk := hp_sol k (uDeriv k dμ)
    rw [outputBilin_apply, outputLinear_apply] at hpk
    have hinner : 2 * ⟪prob.F (u.step k) - prob.gRef k, prob.F (uDeriv k dμ)⟫_ℝ =
        2 * ⟪prob.F (u.step k), prob.F (uDeriv k dμ)⟫_ℝ +
          (-2 * ⟪prob.F (uDeriv k dμ), prob.gRef k⟫_ℝ) := by
      rw [inner_sub_left, real_inner_comm (prob.gRef k)]; ring
    linarith
  let duBoch : BochnerPrimal V K :=
    { val := fun i ↦ if hi : 0 < i.val then uDeriv ⟨i.val - 1, by omega⟩ dμ else 0
      zero_at_start := by simp }
  have hdu_step : ∀ k : Fin K, duBoch.step k = uDeriv k dμ := fun k ↦ by
    simp [duBoch, BochnerPrimal.step_def]
  have hdu_prev : ∀ k : Fin K, duBoch.prevStep k =
      if hk : 0 < k.val then uDeriv ⟨k.val - 1, by omega⟩ dμ else 0 := fun k ↦ by
    change (if h : 0 < k.castSucc.val then uDeriv ⟨k.castSucc.val - 1, by omega⟩ dμ else 0) = _
    simp only [Fin.val_castSucc]
  have hsbp := prob.sum_inner_primalDiff_eq_sum_inner_adjointDiff duBoch p
  have hsbp' : ∑ k : Fin K, ⟪prob.ι (uDeriv k dμ), prob.ι (p.step k - p.nextStep k)⟫_ℝ =
      ∑ k : Fin K, ⟪prob.ι (uDeriv k dμ - (if hk : 0 < k.val then
        uDeriv ⟨k.val - 1, by omega⟩ dμ else 0)), prob.ι (p.step k)⟫_ℝ := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hsbp.symm.trans
      (Finset.sum_congr rfl fun k _ ↦ ?_))
    · rw [← hdu_step k]
    · rw [← hdu_step k, ← hdu_prev k]
  have hsum_adj : prob.dt * ∑ k : Fin K,
      2 * ⟪prob.F (u.step k) - prob.gRef k, prob.F (uDeriv k dμ)⟫_ℝ =
      prob.dt * ∑ k : Fin K,
        (prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (p.step k) -
          (aDeriv dμ) (u.step k) (p.step k)) := by
    rw [hobj_adj]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsbp']
    have hpr : ∀ k : Fin K,
        prob.dt⁻¹ * ⟪prob.ι (uDeriv k dμ - (if hk : 0 < k.val then
          uDeriv ⟨k.val - 1, by omega⟩ dμ else 0)), prob.ι (p.step k)⟫_ℝ +
        prob.a μ (uDeriv k dμ) (p.step k) =
        prob.b (gridTime prob.T K (k.val + 1)) * (fDeriv dμ) (p.step k) -
          (aDeriv dμ) (u.step k) (p.step k) :=
      fun k ↦ prob.stepForm_primalDeriv ha hf huDeriv k dμ (p.step k)
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hpr k
  rw [hsum_adj]

/-- Partial derivative identity $d_{\mu_i} \mathcal{J}(\mu) = \partial_\mu \mathcal{J}(\mu) e_i$
via the adjoint trajectory $p(\mu)$. -/
theorem partialDeriv_reducedObjective_eq_adjoint (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ)
    (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ) (i : Fin P) :
    fderiv ℝ prob.reducedObjective μ (EuclideanSpace.single i 1) =
      prob.adjointPartialDeriv aDeriv fDeriv regDeriv
        (prob.primalTrajectory μ)
        (prob.adjointTrajectory μ (prob.primalTrajectory μ)) i :=
  prob.fderiv_reducedObjective_eq_adjoint ha hf hreg (EuclideanSpace.single i 1)

/-- Riesz representation of the Fréchet derivative of $\mathcal{J}$ by `prob.reducedGradient`. -/
theorem inner_reducedGradient_eq_fderiv (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ)
    (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ) (dμ : EuclideanSpace ℝ (Fin P)) :
    ⟪prob.reducedGradient aDeriv fDeriv regDeriv
        (prob.primalTrajectory μ) (prob.adjointTrajectory μ (prob.primalTrajectory μ)), dμ⟫_ℝ =
      fderiv ℝ prob.reducedObjective μ dμ := by
  have hexp : dμ = ∑ i : Fin P, dμ i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hexp, map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul,
    prob.partialDeriv_reducedObjective_eq_adjoint ha hf hreg i, reducedGradient_apply]
  simp [RCLike.inner_apply, mul_comm]

/-- Parameter partial derivative of the discrete Lagrangian $\mathcal{L}(u, \mu, p)$ holding
$(u, p)$ fixed equals `adjointDirectionalDeriv`, and therefore coincides with
$D_\mu \mathcal{J}(\mu)(d\mu)$ when $(u, p) = (u(\mu), p(\mu))$. -/
theorem fderiv_discreteLagrangian_param_eq_adjoint (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)}
    {aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (ha : HasFDerivAt prob.a aDeriv μ)
    (hf : HasFDerivAt prob.f fDeriv μ)
    (hreg : HasFDerivAt prob.reg regDeriv μ)
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) (dμ : EuclideanSpace ℝ (Fin P)) :
    fderiv ℝ (fun ν ↦ prob.discreteLagrangian u ν p) μ dμ =
      prob.adjointDirectionalDeriv aDeriv fDeriv regDeriv u p dμ := by
  have hobj : HasFDerivAt (fun ν ↦ prob.objectiveVal u ν) (prob.lam • regDeriv) μ := by
    have h1 := (hasFDerivAt_const
      (prob.dt * ∑ k : Fin K, ‖prob.F (u.step k) - prob.gRef k‖ ^ 2) μ).add
      (hreg.const_smul prob.lam)
    convert h1 using 1
    · funext ν; rw [prob.objectiveVal_def]; rfl
    · simp
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun ν ↦
        prob.b (gridTime prob.T K (k.val + 1)) * prob.f ν (p.step k) -
          prob.a ν (u.step k) (p.step k) -
          prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι (p.step k)⟫_ℝ)
      (prob.b (gridTime prob.T K (k.val + 1)) •
          ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp fDeriv) -
        ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp (aDeriv.flip (u.step k)))) μ := fun k ↦ by
    have hf_k : HasFDerivAt (fun ν ↦ prob.b (gridTime prob.T K (k.val + 1)) * prob.f ν (p.step k))
        (prob.b (gridTime prob.T K (k.val + 1)) •
          ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp fDeriv)) μ := by
      have h0 := ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).hasFDerivAt.comp μ hf).const_smul
        (prob.b (gridTime prob.T K (k.val + 1)))
      convert h0 using 1
      funext ν; simp [smul_eq_mul]
    have ha_k : HasFDerivAt (fun ν ↦ prob.a ν (u.step k) (p.step k))
        ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp (aDeriv.flip (u.step k))) μ := by
      have hu0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin P) ↦ u.step k)
          (0 : EuclideanSpace ℝ (Fin P) →L[ℝ] V) μ :=
        hasFDerivAt_const (u.step k) μ
      have hau := ha.clm_apply hu0
      simp only [ContinuousLinearMap.comp_zero, zero_add] at hau
      exact (ContinuousLinearMap.apply ℝ ℝ (p.step k)).hasFDerivAt.comp μ hau
    exact (hf_k.sub ha_k).sub_const _
  have hpde : HasFDerivAt
      (fun ν ↦ prob.dt * ∑ k : Fin K,
        (prob.b (gridTime prob.T K (k.val + 1)) * prob.f ν (p.step k) -
          prob.a ν (u.step k) (p.step k) -
          prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι (p.step k)⟫_ℝ))
      (prob.dt • ∑ k : Fin K,
        (prob.b (gridTime prob.T K (k.val + 1)) •
            ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp fDeriv) -
          ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp (aDeriv.flip (u.step k))))) μ := by
    have h0 := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    convert h0.const_smul prob.dt using 1
    ext ν; simp [Finset.sum_apply]
  have hL : HasFDerivAt (fun ν ↦ prob.discreteLagrangian u ν p)
      (prob.lam • regDeriv + prob.dt • ∑ k : Fin K,
        (prob.b (gridTime prob.T K (k.val + 1)) •
            ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp fDeriv) -
          ((ContinuousLinearMap.apply ℝ ℝ (p.step k)).comp (aDeriv.flip (u.step k))))) μ := by
    convert hobj.add hpde using 1
    ext ν; exact prob.discreteLagrangian_def u ν p
  rw [hL.fderiv, adjointDirectionalDeriv_def]
  simp only [add_apply, smul_apply, sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

end ParabolicProblem

end Papers.arxiv_2503_21252
