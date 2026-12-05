module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Benjamin Shaffer, Elizabeth
   Armstrong, Michael Meehan, John Hewson, Nathaniel Trask, "Structure-Preserving Digital Twins
   via Conditional Neural Whitney Forms", arXiv:2508.06981 (v1),
   https://arxiv.org/abs/2508.06981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06981.LearningProblem
public import Papers.arxiv_2508_06981.WellPosedness
public import Papers.arxiv_2508_06981.WhitneyComplex

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# End-to-End Synthesis, Transformer Witnesses & Errata Counterexamples (`arXiv:2508.06981v1`)

Connects the conditional cross-attention `ShapeFunctionModel` and `PairwiseFluxModel`, the
coarse-grained Whitney de Rham complex and Kronecker mass-matrix coarsening (`WhitneyComplex`),
discrete Hodge 0-Laplacian assembly, null-space stabilization, and contraction well-posedness
(`WellPosedness`), and equality-constrained quadratic-program feasibility (`LearningProblem`),
together with concrete reduced-order transformer witnesses (`n_pou = 2 < 3 = |ι|`) and compiling
unit-interval counterexamples for all `method.tex` statement discrepancies
(`README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2508_06981.conditionalNeuralWhitney_endToEnd_synthesis`: end-to-end guarantee
  wiring `ShapeFunctionModel` and `PairwiseFluxModel` directly through Kronecker mass coarsening
  `M0Coarse = coarsenMass0 W MP1` and `M1Coarse = coarsenMass1 W MNed`, coarse discrete Hodge
  0-Laplacian `LCoarse = hodgeLaplacian0 (graphGradMat (Fin n_pou)) M1Coarse`, mass stabilization
  `ACoarse = LCoarse + α • M0Coarse`, coarse neural flux perturbation `FCoarse`, unique forward
  solvability, and non-emptiness of the equality-constrained QP KKT feasible set (`method.tex`
  Remarks 3.1 & 3.2).
- `unitInterval_method_steadySign_and_adjointFactor_counterexample`: concrete counterexamples on
  $[0, 1]$ witnessing (1) $\mathcal{F}(\hat{u}) = -\mathbf{f}_\theta \ne \mathbf{f}_\theta$ when
  combining `method.tex` lines 30–31 (`eq:discreteWeakForm`) directly with line 41 (`eq:discrete3`)
  for nonzero forcing, and (2) the discrepancy between the scalar right-hand side written on
  `method.tex` line 59 (`eq:forwardadjoint2`) and the true KKT basis-weighted vector gradient.
- `unitInterval_coarsenMass_transpose_counterexample`: concrete $L^2([0, 1])$ $P_1$/Whitney
  counterexample with a non-symmetric strictly positive column-stochastic matrix $W$ refuting the
  transposed formulas $W^\top \mathbf{M}_{P_1} W$ and
  $(W \otimes W)^\top \mathbf{M}_{\mathrm{Ned}} (W \otimes W)$ on `method.tex` lines 71 & 80.
- `twoElementP1Lam`, `concreteCrossAttnBlock`, `concreteShapeModel`, `concreteFluxModel`,
  `concreteConditionalWhitney_reducedOrder_witness`: concrete 2-element ($3$-node) $P_1$ mesh on
  $[0, 1]$ coarsened to $n_{\mathrm{pou}} = 2 < 3$ partitions by an explicit multi-head
  `ShapeFunctionModel` (`h = 2`, `d_model = 2`, non-empty `blocks`, conditioning-sensitive
  $W(Z_1) \ne W(Z_2)$) and `PairwiseFluxModel`, jointly inhabiting every hypothesis of
  `conditionalNeuralWhitney_endToEnd_synthesis`.

## Source correspondence

- `overview.tex` lines 132–190 (`gustythm`, `convexpouthm`).
- `method.tex` lines 28–94 (`eq:discreteWeakForm`, `eq:discrete3`,
  `eq:forwardadjoint`, Remarks on lines 66–68 and 70–94) and lines 104–162 (`CrossAttnTransformer`,
  `ShapeFunctionModel`, `PairwiseFluxModel`).

## Formalization Notes

See `README.md#formalization-notes` for documented source statement discrepancies in
`arXiv:2508.06981v1`. All results in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06981

open Matrix
open scoped BigOperators Kronecker MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. End-to-End Conditional Neural Whitney Synthesis -/

section EndToEndSynthesis

private lemma posSemidef_massMatrix1_of_symm_nonneg {E W : Type*} [Finite E]
    [AddCommGroup W] [Module ℝ W]
    (ip1 : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hsymm : ∀ u v : W, ip1 u v = ip1 v u)
    (hnonneg : ∀ w : W, 0 ≤ ip1 w w)
    (psi1 : E → W) :
    (massMatrix1 ip1 psi1).PosSemidef := by
  cases nonempty_fintype E
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun c ↦ ?_⟩
  · ext e₁ e₂
    simp [massMatrix1_apply, hsymm (psi1 e₂) (psi1 e₁)]
  · rw [star_trivial]
    have hexp : c ⬝ᵥ (massMatrix1 ip1 psi1 *ᵥ c) = ip1 (∑ e : E, c e • psi1 e)
        (∑ e : E, c e • psi1 e) := by
      simp only [dotProduct, Matrix.mulVec, massMatrix1_apply, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [hsymm (psi1 e₂) (psi1 e₁)]
      ring
    rw [hexp]
    exact hnonneg _

/-- End-to-end synthesis of the Conditional Neural Whitney Forms pipeline (`overview.tex`
`gustythm` & `convexpouthm`; `method.tex` `eq:discrete3`, `eq:forwardadjoint`, Remark 3.1 on
lines 66–68, Remark 3.2 on lines 70–94, `ShapeFunctionModel`, and `PairwiseFluxModel`):
given a fine-scale partition of unity `lam` with zero gradient sum `grad` on `s ⊆ Fin d_x → ℝ`, a
symmetric nonnegative 1-form inner product `ip1`, a `ShapeFunctionModel` with `n_pou > 0` producing
coarse weights $W = M.\mathrm{weightMatrix}(Z, \mathrm{nodes})$, and a scalar `PairwiseFluxModel`
inducing the coarse nonlinear flux term
$\mathbf{F}_{\mathrm{coarse}}(\hat{u}) = \delta_0^\top \mathbf{M}_1^{\mathrm{coarse}}
\mathcal{NN}_P(\hat{u})$:
1. $W$ is strictly positive column-stochastic, and $\psi^0 = \mathrm{coarseBasis0}\,W\,\lambda$ is
   a strictly positive partition of unity on `s` with zero coarse gradient sum;
2. the coarse Whitney spaces satisfy $\mathcal{W}_0^\theta \subseteq \mathcal{W}_0$ and
   $\mathcal{W}_1^\theta \subseteq \mathcal{W}_1$;
3. the coarse mass matrices satisfy $\mathbf{M}_0^{\mathrm{coarse}} =
   W \mathbf{M}_{P_1} W^\top$ and $\mathbf{M}_1^{\mathrm{coarse}} =
   (W \otimes W) \mathbf{M}_{\mathrm{Ned}} (W \otimes W)^\top$;
4. the coarse discrete Hodge 0-Laplacian $\mathbf{L}_{\mathrm{coarse}} =
   \delta_0^\top \mathbf{M}_1^{\mathrm{coarse}} \delta_0$ is positive semidefinite, and for any
   stabilization $\alpha > 0$ with positive definite $\mathbf{M}_0^{\mathrm{coarse}}$ satisfying
   `IsPoincareCoercive M0Coarse Cm` ($C_m > 0$), the stabilized stiffness matrix
   $\mathbf{A}_{\mathrm{coarse}} = \mathbf{L}_{\mathrm{coarse}} +
   \alpha \mathbf{M}_0^{\mathrm{coarse}}$ is symmetric positive definite and satisfies
   `IsPoincareCoercive ACoarse (Cm / α)`;
5. whenever $\mathbf{F}_{\mathrm{coarse}}$ is $C_L$-Lipschitz with
   $\epsilon (C_m / \alpha) C_L < 1$ ($\epsilon > 0$), the stabilized coarse forward equation
   $\mathbf{A}_{\mathrm{coarse}} \hat{u} + \epsilon \mathbf{F}_{\mathrm{coarse}}(\hat{u}) =
   \mathbf{f}_\theta$ has a unique solution $\hat{u}^*$, and for every point-cloud dataset
   `(psi0Cloud, uTarget)` the equality-constrained QP KKT forward feasible set (`method.tex`
   Remark 3.1, lines 66–68) is nonempty. -/
theorem conditionalNeuralWhitney_endToEnd_synthesis
    {d_x d_z n_pou d_model h d_k d_v d_lat d_area hF d_mF d_kF d_vF n_z : ℕ} [NeZero n_pou]
    {ι V D Θ : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [Fintype D]
    (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v)
    (P : PairwiseFluxModel 1 d_lat d_area d_z d_mF hF d_kF d_vF)
    (act : ℝ → ℝ) (epsLN : ℝ)
    (Z : Fin n_z → Fin d_z → ℝ)
    (nodes : ι → (Fin d_x → ℝ))
    (dirArea : Fin n_pou → Fin n_pou → Fin d_area → ℝ)
    {s : Set (Fin d_x → ℝ)}
    {lam : ι → (Fin d_x → ℝ) → ℝ}
    {grad : ι → (Fin d_x → ℝ) → V}
    (hPOU : IsPartitionOfUnityOn s lam)
    (hGrad : HasZeroGradSum s grad)
    (ip0 : ((Fin d_x → ℝ) → ℝ) →ₗ[ℝ] ((Fin d_x → ℝ) → ℝ) →ₗ[ℝ] ℝ)
    (ip1 : ((Fin d_x → ℝ) → V) →ₗ[ℝ] ((Fin d_x → ℝ) → V) →ₗ[ℝ] ℝ)
    (hip1Symm : ∀ u v, ip1 u v = ip1 v u)
    (hip1Nonneg : ∀ w, 0 ≤ ip1 w w)
    {α Cm eps CL : ℝ}
    (hα : 0 < α) (hCm : 0 < Cm) (heps : 0 < eps)
    (hM0PD : (massMatrix0 ip0 (coarseBasis0 (M.weightMatrix act epsLN Z nodes) lam)).PosDef)
    (hM0Coer : IsPoincareCoercive
      (massMatrix0 ip0 (coarseBasis0 (M.weightMatrix act epsLN Z nodes) lam)) Cm)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n_pou),
      ‖WithLp.toLp 2 (((graphGradMat (Fin n_pou))ᵀ *
          massMatrix1 ip1 (fun e : Fin n_pou × Fin n_pou ↦
            whitneyGen1 (coarseBasis0 (M.weightMatrix act epsLN Z nodes) lam)
              (coarseGrad0 (M.weightMatrix act epsLN Z nodes) grad) e.1 e.2)) *ᵥ
          P.scalarFluxOp act epsLN Z dirArea id x.ofLp) -
        WithLp.toLp 2 (((graphGradMat (Fin n_pou))ᵀ *
          massMatrix1 ip1 (fun e : Fin n_pou × Fin n_pou ↦
            whitneyGen1 (coarseBasis0 (M.weightMatrix act epsLN Z nodes) lam)
              (coarseGrad0 (M.weightMatrix act epsLN Z nodes) grad) e.1 e.2)) *ᵥ
          P.scalarFluxOp act epsLN Z dirArea id y.ofLp)‖ ≤ CL * ‖x - y‖)
    (hSmall : eps * (Cm / α) * CL < 1)
    (psi0Cloud : Θ → D → EuclideanSpace ℝ (Fin n_pou))
    (uTarget : D → ℝ)
    (theta : Θ)
    (fTheta : Θ → EuclideanSpace ℝ (Fin n_pou)) :
    let W := M.weightMatrix act epsLN Z nodes
    let psi0 := coarseBasis0 W lam
    let gpsi0 := coarseGrad0 W grad
    let psi1Fine : ι × ι → ((Fin d_x → ℝ) → V) := fun e ↦ whitneyGen1 lam grad e.1 e.2
    let psi1Coarse : Fin n_pou × Fin n_pou → ((Fin d_x → ℝ) → V) :=
      fun e ↦ whitneyGen1 psi0 gpsi0 e.1 e.2
    let M0Coarse := massMatrix0 ip0 psi0
    let M1Coarse := massMatrix1 ip1 psi1Coarse
    let delta0 := graphGradMat (Fin n_pou)
    let LCoarse := hodgeLaplacian0 delta0 M1Coarse
    let ACoarse := LCoarse + α • M0Coarse
    let FCoarse : EuclideanSpace ℝ (Fin n_pou) → EuclideanSpace ℝ (Fin n_pou) :=
      fun u ↦ WithLp.toLp 2 ((delta0ᵀ * M1Coarse) *ᵥ
        P.scalarFluxOp act epsLN Z dirArea id u.ofLp)
    let FOp : Θ → EuclideanSpace ℝ (Fin n_pou) → EuclideanSpace ℝ (Fin n_pou) :=
      fun _ u ↦ perturbedLinearLHS ACoarse eps FCoarse u
    IsPositiveColStochastic W ∧
      IsStrictlyPositivePOUOn s psi0 ∧
      IsPartitionOfUnityOn s psi0 ∧
      HasZeroGradSum s gpsi0 ∧
      whitneySpace0 psi0 ≤ whitneySpace0 lam ∧
      whitneySpace1 psi0 gpsi0 ≤ whitneySpace1 lam grad ∧
      M0Coarse = coarsenMass0 W (massMatrix0 ip0 lam) ∧
      M1Coarse = coarsenMass1 W (massMatrix1 ip1 psi1Fine) ∧
      LCoarse.PosSemidef ∧
      ACoarse.PosDef ∧
      IsPoincareCoercive ACoarse (Cm / α) ∧
      (∀ u : EuclideanSpace ℝ (Fin n_pou),
        (perturbedLinearLHS ACoarse eps FCoarse u).ofLp =
          (α • M0Coarse) *ᵥ u.ofLp +
            discreteSteadyOp delta0 M1Coarse
              (fun v e ↦ eps * P.scalarFluxOp act epsLN Z dirArea id v e) u.ofLp) ∧
      (∃! uHat : EuclideanSpace ℝ (Fin n_pou),
        perturbedLinearLHS ACoarse eps FCoarse uHat = fTheta theta) ∧
      {uHat : EuclideanSpace ℝ (Fin n_pou) |
        fderiv ℝ (fun l ↦ constrainedQPLagrangian psi0Cloud uTarget FOp fTheta uHat l theta) 0 =
          0}.Nonempty := by
  intro W psi0 gpsi0 psi1Fine psi1Coarse M0Coarse M1Coarse delta0 LCoarse ACoarse FCoarse FOp
  have hW : IsPositiveColStochastic W :=
    M.isPositiveColStochastic_weightMatrix act epsLN Z nodes
  have hStrict : IsStrictlyPositivePOUOn s psi0 :=
    isStrictlyPositivePOUOn_coarseBasis0 hPOU hW
  have hCoarsePOU : IsPartitionOfUnityOn s psi0 :=
    isPartitionOfUnityOn_coarseBasis0_of_pos hPOU hW
  have hCoarseGrad : HasZeroGradSum s gpsi0 :=
    hasZeroGradSum_coarseGrad0 hGrad (isPositiveColStochastic_iff.mp hW).2
  have hM1PSD : M1Coarse.PosSemidef :=
    posSemidef_massMatrix1_of_symm_nonneg ip1 hip1Symm hip1Nonneg psi1Coarse
  have hLPSD : LCoarse.PosSemidef := posSemidef_hodgeLaplacian0 delta0 hM1PSD
  obtain ⟨hAPD, hACoer⟩ :=
    posDef_and_poincare_add_smul_mass hLPSD hM0PD hα hCm hM0Coer
  have hDecomp : ∀ u : EuclideanSpace ℝ (Fin n_pou),
      (perturbedLinearLHS ACoarse eps FCoarse u).ofLp =
        (α • M0Coarse) *ᵥ u.ofLp +
          discreteSteadyOp delta0 M1Coarse
            (fun v e ↦ eps * P.scalarFluxOp act epsLN Z dirArea id v e) u.ofLp := by
    intro u
    ext i
    have hsmul : (fun e ↦ eps * P.scalarFluxOp act epsLN Z dirArea id u.ofLp e) =
        eps • P.scalarFluxOp act epsLN Z dirArea id u.ofLp := rfl
    simp only [perturbedLinearLHS_apply, ACoarse, LCoarse, hodgeLaplacian0_def,
      discreteSteadyOp_def, hsmul, Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, FCoarse, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, smul_eq_mul]
    ring
  have hCpNonneg : 0 ≤ Cm / α := div_nonneg hCm.le hα.le
  have hSol : ∃! uHat : EuclideanSpace ℝ (Fin n_pou),
      perturbedLinearLHS ACoarse eps FCoarse uHat = fTheta theta :=
    poincare_existsUnique_solution heps hCpNonneg hACoer hLip hSmall (fTheta theta)
  rcases hSol with ⟨uStar, huStar, huUniq⟩
  have hFeas : uStar ∈ {uHat : EuclideanSpace ℝ (Fin n_pou) |
      fderiv ℝ (fun l ↦ constrainedQPLagrangian psi0Cloud uTarget FOp fTheta uHat l theta) 0 =
        0} := by
    change fderiv ℝ (fun l ↦ constrainedQPLagrangian psi0Cloud uTarget FOp fTheta uStar l theta)
        0 = 0
    rw [kkt_lam_iff_forward_eq]
    exact huStar
  exact ⟨hW, hStrict, hCoarsePOU, hCoarseGrad,
    whitneySpace0_coarseBasis0_le W lam,
    whitneySpace1_coarseBasis0_le W lam grad,
    massMatrix0_coarseBasis0 ip0 W lam,
    massMatrix1_coarseBasis0 ip1 W lam grad,
    hLPSD, hAPD, hACoer, hDecomp, ⟨uStar, huStar, huUniq⟩, ⟨uStar, hFeas⟩⟩

end EndToEndSynthesis

/-! ### 2. Concrete Counterexamples for `method.tex` Discrepancies
(`README.md#formalization-notes`) -/

section MethodErrataCounterexamples

/-- Concrete compiling counterexamples on the unit interval $[0, 1]$ (`Fin 2` $P_1$/Whitney basis)
for the sign and adjoint-factor discrepancies in `method.tex` (`README.md#formalization-notes`):
1. **Steady elimination sign (`method.tex` lines 30–31 vs line 41)**: with nonzero right-hand side
   $\mathbf{f}_\theta = [-1, 1]^\top$, $\mathbf{M}_1 = [1]$ (`unitIntervalM1`), $\delta_0 = [-1, 1]$
   (`unitIntervalDelta`), $\mathcal{NN} = 0$, $\hat{u} = [1/2, -1/2]^\top$, and $\hat{F} = [1]$,
   both semidiscrete equations (`discreteMixedBalanceEq` at $\dot{\hat{u}} = 0$ and
   `discreteMixedFluxEq`) hold simultaneously, yet the eliminated operator (`discreteSteadyOp`,
   `method.tex` line 41) evaluates to $\mathcal{F}(\hat{u}) = [1, -1]^\top = -\mathbf{f}_\theta \ne
   \mathbf{f}_\theta$.
2. **Adjoint right-hand side basis factor (`method.tex` line 59)**: on a single interior sample
   point $x_0 = 1/4 \in [0, 1]$ where $\psi_0(x_0) = [3/4, 1/4]^\top$, $\mathcal{F}(\hat{u}) =
   \hat{u}$ (`DF = id`), $\hat{u} = [0, 0]^\top$, and $u^{\mathrm{target}}(x_0) = 1$, the unique
   KKT adjoint multiplier (`kkt_uHat_iff_adjoint_eq`) is $\lambda = [3/4, 1/4]^\top =
   1 \cdot \psi_0(x_0)$, whose two entries are unequal ($3/4 \ne 1/4$) and neither equals the
   unweighted scalar residual sum $-\sum_d (\hat{u} \cdot \psi_0(x_d) - u^{\mathrm{target}}(x_d))
   = 1$ written on `method.tex` line 59. -/
theorem unitInterval_method_steadySign_and_adjointFactor_counterexample :
    let uHat : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
    let FHat : OrientedPair (Fin 2) → ℝ := fun _ ↦ 1
    let fTheta : Fin 2 → ℝ := ![-1, 1]
    let nnZero : (Fin 2 → ℝ) → (OrientedPair (Fin 2) → ℝ) := fun _ _ ↦ 0
    let psi0Pt : Unit → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![3 / 4, 1 / 4]
    let uTarg : Unit → ℝ := fun _ ↦ 1
    let FOpId : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ u ↦ u
    let fZero : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
    discreteMixedBalanceEq unitIntervalM0 unitIntervalDelta unitIntervalM1 0 FHat fTheta ∧
      discreteMixedFluxEq unitIntervalDelta unitIntervalM1 nnZero uHat FHat ∧
      discreteSteadyOp unitIntervalDelta unitIntervalM1 nnZero uHat = -fTheta ∧
      discreteSteadyOp unitIntervalDelta unitIntervalM1 nnZero uHat ≠ fTheta ∧
      fderiv ℝ (fun u ↦ constrainedQPLagrangian psi0Pt uTarg FOpId fZero u lamStar ()) 0 = 0 ∧
      lamStar 0 ≠ -(∑ d : Unit, (⟪(0 : EuclideanSpace ℝ (Fin 2)), psi0Pt () d⟫_ℝ - uTarg d)) ∧
      lamStar 1 ≠ -(∑ d : Unit, (⟪(0 : EuclideanSpace ℝ (Fin 2)), psi0Pt () d⟫_ℝ - uTarg d)) := by
  intro uHat FHat fTheta nnZero psi0Pt uTarg FOpId fZero lamStar
  let e01 : OrientedPair (Fin 2) := ⟨(0, 1), by decide⟩
  have hEdge : ∀ e : OrientedPair (Fin 2), e = e01 := by
    rintro ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp [e01] at hab ⊢
  have hsub_univ : (Finset.univ : Finset (OrientedPair (Fin 2))) = {e01} := by
    ext e; simp [hEdge e]
  have hM1 : unitIntervalM1 e01 e01 = 1 := by
    rw [unitIntervalM1_apply]
    change (∫ x in (0 : ℝ)..1,
      whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 0 1 x *
        whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 0 1 x) = 1
    have hw : ∀ x : ℝ, whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 0 1 x = 1 := fun x ↦ by
      rw [whitneyGen1_apply, unitIntervalP1Lam_zero, unitIntervalP1Lam_one,
        unitIntervalP1Grad_zero, unitIntervalP1Grad_one, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hw]
    simp
  have hd0 : unitIntervalDelta e01 0 = -1 := by
    simp [unitIntervalDelta_def, e01, orientedGraphGradMat_apply]
  have hd1 : unitIntervalDelta e01 1 = 1 := by
    simp [unitIntervalDelta_def, e01, orientedGraphGradMat_apply]
  have hBal : discreteMixedBalanceEq unitIntervalM0 unitIntervalDelta unitIntervalM1
      0 FHat fTheta := by
    rw [discreteMixedBalanceEq_iff, Matrix.mulVec_zero, zero_add]
    ext i; fin_cases i <;>
      simp [FHat, fTheta, Matrix.mulVec, Matrix.mul_apply, dotProduct, hsub_univ, hM1, hd0, hd1]
  have hFlux : discreteMixedFluxEq unitIntervalDelta unitIntervalM1 nnZero uHat FHat := by
    rw [discreteMixedFluxEq_iff]
    ext e; rw [hEdge e]
    simp [uHat, FHat, nnZero, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
      hsub_univ, hM1, hd0, hd1]
    ring
  have hSteadyNeg : discreteSteadyOp unitIntervalDelta unitIntervalM1 nnZero uHat = -fTheta :=
    discreteMixed_steady_eq_neg_rhs hBal hFlux
  have hSteadyNe : discreteSteadyOp unitIntervalDelta unitIntervalM1 nnZero uHat ≠ fTheta := by
    rw [hSteadyNeg]; intro h
    have h0 := congrFun h 0
    simp [fTheta] at h0
    linarith
  have hIdDeriv : HasFDerivAt (FOpId ()) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 :=
    hasFDerivAt_id 0
  have hKKT : fderiv ℝ
      (fun u ↦ constrainedQPLagrangian psi0Pt uTarg FOpId fZero u lamStar ()) 0 = 0 := by
    rw [kkt_uHat_iff_adjoint_eq psi0Pt uTarg fZero lamStar hIdDeriv,
      ContinuousLinearMap.adjoint_id]
    ext i; fin_cases i <;> simp [lamStar, psi0Pt, uTarg]
  have hNe0 :
      lamStar 0 ≠ -(∑ d : Unit, (⟪(0 : EuclideanSpace ℝ (Fin 2)), psi0Pt () d⟫_ℝ - uTarg d)) := by
    simp only [lamStar, uTarg, Fintype.univ_punit, Finset.sum_singleton, inner_zero_left, zero_sub,
      neg_neg, Matrix.cons_val_zero]
    norm_num
  have hNe1 :
      lamStar 1 ≠ -(∑ d : Unit, (⟪(0 : EuclideanSpace ℝ (Fin 2)), psi0Pt () d⟫_ℝ - uTarg d)) := by
    simp [lamStar, uTarg]
  exact ⟨hBal, hFlux, hSteadyNeg, hSteadyNe, hKKT, hNe0, hNe1⟩

/-- Three-node $P_1$ hat-function partition of unity on $[0, 1]$ with mesh nodes $\{0, 1/2, 1\}$:
$\lambda_0(x) = \max(0, 1 - 2x)$, $\lambda_1(x) = 1 - |2x - 1|$,
$\lambda_2(x) = \max(0, 2x - 1)$. -/
def twoElementP1Lam (a : Fin 3) (x : ℝ) : ℝ :=
  match a with
  | ⟨0, _⟩ => max 0 (1 - 2 * x)
  | ⟨1, _⟩ => 1 - |2 * x - 1|
  | ⟨2, _⟩ => max 0 (2 * x - 1)

/-- Piecewise-constant weak derivatives of `twoElementP1Lam` on $[0, 1]$ (taking left/symmetric
values at $x = 1/2$ so $\sum_{a=0}^2 g_a(x) = 0$ identically for all $x \in \mathbb{R}$). -/
def twoElementP1Grad (a : Fin 3) (x : ℝ) : ℝ :=
  if x ≤ (1 / 2 : ℝ) then
    match a with
    | ⟨0, _⟩ => -2
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
  else
    match a with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => -2
    | ⟨2, _⟩ => 2

/-- Fine mesh nodes $x_0 = 0$, $x_1 = 1/2$, $x_2 = 1$ in $\mathbb{R}^1$ (`Fin 1 → ℝ`). -/
def twoElementNodes (a : Fin 3) : Fin 1 → ℝ :=
  match a with
  | ⟨0, _⟩ => fun _ ↦ 0
  | ⟨1, _⟩ => fun _ ↦ 1 / 2
  | ⟨2, _⟩ => fun _ ↦ 1

/-- `twoElementP1Lam` is a genuine partition of unity on $[0, 1]$ with zero gradient sum
`twoElementP1Grad`. -/
theorem isPartitionOfUnityOn_twoElementP1 :
    IsPartitionOfUnityOn (Set.Icc (0 : ℝ) 1) twoElementP1Lam ∧
      HasZeroGradSum (Set.Icc (0 : ℝ) 1) twoElementP1Grad := by
  refine ⟨isPartitionOfUnityOn_iff.mpr ⟨?_, ?_⟩, hasZeroGradSum_iff.mpr ?_⟩
  · intro a x hx
    rcases hx with ⟨hx0, hx1⟩
    fin_cases a
    · exact le_max_left 0 _
    · change 0 ≤ 1 - |2 * x - 1|
      have habs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · exact le_max_left 0 _
  · intro x hx
    rcases hx with ⟨hx0, hx1⟩
    rw [Fin.sum_univ_three]
    change max 0 (1 - 2 * x) + (1 - |2 * x - 1|) + max 0 (2 * x - 1) = 1
    by_cases hmid : x ≤ 1 / 2
    · have h1 : max 0 (1 - 2 * x) = 1 - 2 * x := max_eq_right (by linarith)
      have h2 : |2 * x - 1| = -(2 * x - 1) := abs_of_nonpos (by linarith)
      have h3 : max 0 (2 * x - 1) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3]; ring
    · push Not at hmid
      have h1 : max 0 (1 - 2 * x) = 0 := max_eq_left (by linarith)
      have h2 : |2 * x - 1| = 2 * x - 1 := abs_of_pos (by linarith)
      have h3 : max 0 (2 * x - 1) = 2 * x - 1 := max_eq_right (by linarith)
      rw [h1, h2, h3]; ring
  · intro x _
    rw [Fin.sum_univ_three]
    by_cases hmid : x ≤ (1 / 2 : ℝ) <;>
      simp only [twoElementP1Grad, hmid, ↓reduceIte] <;> norm_num

/-- Nodal quadrature bilinear form $\mathrm{ip}_0(f, g) = \frac{1}{3} \sum_{a=0}^2 f(x_a) g(x_a)$
on $\mathbb{R}^1 \to \mathbb{R}$, on which the 3-node $P_1$ basis has lumped mass matrix
$\mathbf{M}_{P_1} = \frac{1}{3} I_3$. -/
def nodalIp0 : ((Fin 1 → ℝ) → ℝ) →ₗ[ℝ] ((Fin 1 → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g ↦ (1 / 3 : ℝ) * ∑ a : Fin 3, f (twoElementNodes a) * g (twoElementNodes a)
      map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring }
  map_add' f₁ f₂ := by
    ext g; simp [add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Midpoint quadrature bilinear form
$\mathrm{ip}_1(u, v) = \frac{1}{2}(u(1/4)v(1/4) + u(3/4)v(3/4))$ on 1D vector/1-form fields,
exact for piecewise-constant Whitney 1-forms on the 2-element mesh $[0, 1/2] \cup [1/2, 1]$. -/
def midpointIp1 : ((Fin 1 → ℝ) → ℝ) →ₗ[ℝ] ((Fin 1 → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        (1 / 2 : ℝ) * (u (fun _ ↦ 1 / 4) * v (fun _ ↦ 1 / 4) +
          u (fun _ ↦ 3 / 4) * v (fun _ ↦ 3 / 4))
      map_add' := fun v₁ v₂ ↦ by simp; ring
      map_smul' := fun c v ↦ by simp; ring }
  map_add' u₁ u₂ := by ext v; simp; ring
  map_smul' c u := by ext v; simp; ring

/-- Concrete genuine-carrier counterexamples on $[0, 1]$ for the transpose discrepancy in
`method.tex` Remark 3.2 (lines 71 & 80 vs lines 74 & 83; `README.md#formalization-notes`):
1. **Square $2 \times 2$ case on `unitIntervalP1Lam` ($L^2([0, 1])$ mass matrix)**: for the
   non-symmetric strictly positive column-stochastic matrix
   $W = \begin{bmatrix} 3/4 & 1/2 \\ 1/4 & 1/2 \end{bmatrix}$ (`IsPositiveColStochastic W`), the
   true coarse 0-form $L^2([0, 1])$ mass matrix equals $W \mathbf{M}_{P_1} W^\top$ (`19/48` at
   `(0, 0)`) and differs from the transposed display $W^\top \mathbf{M}_{P_1} W$ (`13/48` at
   `(0, 0)`).
2. **Square $3 \times 3$ case on the 2-element $P_1$ mesh (`twoElementP1Lam` & `midpointIp1`, exact
   $L^2([0, 1])$ inner product on piecewise-constant Whitney 1-forms)**: for the strictly positive
   column-stochastic matrix
   $W_3 = \begin{bmatrix} 3/5 & 1/5 & 1/5 \\ 1/5 & 3/5 & 2/5 \\ 1/5 & 1/5 & 2/5 \end{bmatrix}$
   (`IsPositiveColStochastic W_3`), the true coarse 1-form $L^2([0, 1])$ mass matrix
   `massMatrix1 midpointIp1 psi1Coarse` equals $(W_3 \otimes W_3) \mathbf{M}_{\mathrm{Ned}}
   (W_3 \otimes W_3)^\top$ (`130/625` at `((0, 1), (0, 1))`) and differs from the transposed
   display $(W_3 \otimes W_3)^\top \mathbf{M}_{\mathrm{Ned}} (W_3 \otimes W_3)$ (`136/625` at
   `((0, 1), (0, 1))`). -/
theorem unitInterval_coarsenMass_transpose_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), (1 / 2 : ℝ); (1 / 4 : ℝ), (1 / 2 : ℝ)]
    let MP1 := unitIntervalM0
    let M0Coarse : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        ∫ x in (0 : ℝ)..1,
          coarseBasis0 W unitIntervalP1Lam i x * coarseBasis0 W unitIntervalP1Lam j x
    let W3 : Matrix (Fin 3) (Fin 3) ℝ :=
      !![(3 / 5 : ℝ), (1 / 5 : ℝ), (1 / 5 : ℝ);
         (1 / 5 : ℝ), (3 / 5 : ℝ), (2 / 5 : ℝ);
         (1 / 5 : ℝ), (1 / 5 : ℝ), (2 / 5 : ℝ)]
    let lam3 : Fin 3 → (Fin 1 → ℝ) → ℝ := fun a x ↦ twoElementP1Lam a (x 0)
    let grad3_1D : Fin 3 → (Fin 1 → ℝ) → ℝ := fun a x ↦ twoElementP1Grad a (x 0)
    let psi1Fine3 : Fin 3 × Fin 3 → ((Fin 1 → ℝ) → ℝ) :=
      fun e ↦ whitneyGen1 lam3 grad3_1D e.1 e.2
    let psi1Coarse3 : Fin 3 × Fin 3 → ((Fin 1 → ℝ) → ℝ) :=
      fun e ↦ whitneyGen1 (coarseBasis0 W3 lam3) (coarseGrad0 W3 grad3_1D) e.1 e.2
    let MNed3 := massMatrix1 midpointIp1 psi1Fine3
    let M1Coarse3 := massMatrix1 midpointIp1 psi1Coarse3
    IsPositiveColStochastic W ∧
      IsStrictlyPositivePOUOn (Set.Icc (0 : ℝ) 1) (coarseBasis0 W unitIntervalP1Lam) ∧
      M0Coarse = W * MP1 * Wᵀ ∧
      M0Coarse ≠ Wᵀ * MP1 * W ∧
      IsPositiveColStochastic W3 ∧
      M1Coarse3 = (W3 ⊗ₖ W3) * MNed3 * (W3 ⊗ₖ W3)ᵀ ∧
      M1Coarse3 ≠ (W3 ⊗ₖ W3)ᵀ * MNed3 * (W3 ⊗ₖ W3) := by
  intro W MP1 M0Coarse W3 lam3 grad3_1D psi1Fine3 psi1Coarse3 MNed3 M1Coarse3
  have hW : IsPositiveColStochastic W := by
    rw [isPositiveColStochastic_iff]
    refine ⟨fun i a ↦ ?_, fun a ↦ ?_⟩
    · fin_cases i <;> fin_cases a <;> simp [W]
    · fin_cases a <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have hStrict : IsStrictlyPositivePOUOn (Set.Icc (0 : ℝ) 1) (coarseBasis0 W unitIntervalP1Lam) :=
    isStrictlyPositivePOUOn_coarseBasis0 isPartitionOfUnityOn_unitIntervalP1.1 hW
  have hint00 : (∫ x in (0 : ℝ)..1, (1 - x) * (1 - x)) = 1 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y - y ^ 2 + y ^ 3 / 3) ((1 - x) * (1 - x)) x := fun x _ ↦
      (((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)).add
        ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring)
    have hc : Continuous (fun x : ℝ ↦ (1 - x) * (1 - x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]; norm_num
  have hint01 : (∫ x in (0 : ℝ)..1, (1 - x) * x) = 1 / 6 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 3) ((1 - x) * x) x := fun x _ ↦
      (((hasDerivAt_pow 2 x).div_const 2).sub
        ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring)
    have hc : Continuous (fun x : ℝ ↦ (1 - x) * x) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]; norm_num
  have hint11 : (∫ x in (0 : ℝ)..1, x * x) = 1 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x * x) x := fun x _ ↦
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have hc : Continuous (fun x : ℝ ↦ x * x) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]; norm_num
  have hMP1 : MP1 = !![(1 / 3 : ℝ), (1 / 6 : ℝ); (1 / 6 : ℝ), (1 / 3 : ℝ)] := by
    have hint10 : (∫ x in (0 : ℝ)..1, x * (1 - x)) = 1 / 6 := by
      have heq : (fun x : ℝ ↦ x * (1 - x)) = fun x : ℝ ↦ (1 - x) * x := funext fun x ↦ by ring
      rw [heq, hint01]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MP1, unitIntervalM0_apply, hint00, hint01, hint10, hint11]
  have hpsi0_0 : coarseBasis0 W unitIntervalP1Lam 0 = fun x ↦ 3 / 4 - x / 4 := funext fun x ↦ by
    rw [coarseBasis0_apply, Fin.sum_univ_two, unitIntervalP1Lam_zero, unitIntervalP1Lam_one]
    simp [W]; ring
  have hpsi0_1 : coarseBasis0 W unitIntervalP1Lam 1 = fun x ↦ 1 / 4 + x / 4 := funext fun x ↦ by
    rw [coarseBasis0_apply, Fin.sum_univ_two, unitIntervalP1Lam_zero, unitIntervalP1Lam_one]
    simp [W]; ring
  have hM0Eq : M0Coarse = W * MP1 * Wᵀ := by
    have hc00 : (∫ x in (0 : ℝ)..1, (3 / 4 - x / 4) * (3 / 4 - x / 4)) = 19 / 48 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ 9 / 16 * y - 3 / 16 * y ^ 2 + y ^ 3 / 48)
            ((3 / 4 - x / 4) * (3 / 4 - x / 4)) x := fun x _ ↦
        ((((hasDerivAt_id' x).const_mul (9 / 16 : ℝ)).sub
          ((hasDerivAt_pow 2 x).const_mul (3 / 16 : ℝ))).add
          ((hasDerivAt_pow 3 x).div_const 48)).congr_deriv (by ring)
      have hc : Continuous (fun x : ℝ ↦ (3 / 4 - x / 4) * (3 / 4 - x / 4)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]; norm_num
    have hc01 : (∫ x in (0 : ℝ)..1, (3 / 4 - x / 4) * (1 / 4 + x / 4)) = 11 / 48 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ 3 / 16 * y + 1 / 16 * y ^ 2 - y ^ 3 / 48)
            ((3 / 4 - x / 4) * (1 / 4 + x / 4)) x := fun x _ ↦
        ((((hasDerivAt_id' x).const_mul (3 / 16 : ℝ)).add
          ((hasDerivAt_pow 2 x).const_mul (1 / 16 : ℝ))).sub
          ((hasDerivAt_pow 3 x).div_const 48)).congr_deriv (by ring)
      have hc : Continuous (fun x : ℝ ↦ (3 / 4 - x / 4) * (1 / 4 + x / 4)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]; norm_num
    have hc10 : (∫ x in (0 : ℝ)..1, (1 / 4 + x / 4) * (3 / 4 - x / 4)) = 11 / 48 := by
      have heq : (fun x : ℝ ↦ (1 / 4 + x / 4) * (3 / 4 - x / 4)) =
          fun x : ℝ ↦ (3 / 4 - x / 4) * (1 / 4 + x / 4) := funext fun x ↦ by ring
      rw [heq, hc01]
    have hc11 : (∫ x in (0 : ℝ)..1, (1 / 4 + x / 4) * (1 / 4 + x / 4)) = 7 / 48 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ 1 / 16 * y + 1 / 16 * y ^ 2 + y ^ 3 / 48)
            ((1 / 4 + x / 4) * (1 / 4 + x / 4)) x := fun x _ ↦
        ((((hasDerivAt_id' x).const_mul (1 / 16 : ℝ)).add
          ((hasDerivAt_pow 2 x).const_mul (1 / 16 : ℝ))).add
          ((hasDerivAt_pow 3 x).div_const 48)).congr_deriv (by ring)
      have hc : Continuous (fun x : ℝ ↦ (1 / 4 + x / 4) * (1 / 4 + x / 4)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]; norm_num
    rw [hMP1]
    ext i j
    fin_cases i <;> fin_cases j
    · change (∫ x in (0 : ℝ)..1,
        coarseBasis0 W unitIntervalP1Lam 0 x * coarseBasis0 W unitIntervalP1Lam 0 x) = _
      simp_rw [congrFun hpsi0_0]; rw [hc00]
      simp [W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · change (∫ x in (0 : ℝ)..1,
        coarseBasis0 W unitIntervalP1Lam 0 x * coarseBasis0 W unitIntervalP1Lam 1 x) = _
      simp_rw [congrFun hpsi0_0, congrFun hpsi0_1]; rw [hc01]
      simp [W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · change (∫ x in (0 : ℝ)..1,
        coarseBasis0 W unitIntervalP1Lam 1 x * coarseBasis0 W unitIntervalP1Lam 0 x) = _
      simp_rw [congrFun hpsi0_0, congrFun hpsi0_1]; rw [hc10]
      simp [W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · change (∫ x in (0 : ℝ)..1,
        coarseBasis0 W unitIntervalP1Lam 1 x * coarseBasis0 W unitIntervalP1Lam 1 x) = _
      simp_rw [congrFun hpsi0_1]; rw [hc11]
      simp [W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM0Ne : M0Coarse ≠ Wᵀ * MP1 * W := by
    rw [hM0Eq, hMP1]
    intro h
    have h00 := congrArg (fun M ↦ M 0 0) h
    simp [W, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hW3 : IsPositiveColStochastic W3 := by
    rw [isPositiveColStochastic_iff]
    refine ⟨fun i a ↦ ?_, fun a ↦ ?_⟩
    · fin_cases i <;> fin_cases a <;> simp [W3]
    · fin_cases a <;> simp [W3, Fin.sum_univ_three] <;> norm_num
  have hM1Eq3 : M1Coarse3 = (W3 ⊗ₖ W3) * MNed3 * (W3 ⊗ₖ W3)ᵀ := by
    simpa [M1Coarse3, MNed3, coarsenMass1_def] using
      massMatrix1_coarseBasis0 midpointIp1 W3 lam3 grad3_1D
  have hM1Ne3 : M1Coarse3 ≠ (W3 ⊗ₖ W3)ᵀ * MNed3 * (W3 ⊗ₖ W3) := by
    intro hEq
    have h01 := congrArg (fun M ↦ M (0, 1) (0, 1)) hEq
    have hw14 : ∀ a b : Fin 3,
        psi1Fine3 (a, b) (fun _ ↦ 1 / 4) =
          if a = 0 ∧ b = 1 then 2 else if a = 1 ∧ b = 0 then -2 else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [psi1Fine3, whitneyGen1_apply, lam3, grad3_1D, twoElementP1Lam, twoElementP1Grad,
          smul_eq_mul] <;> norm_num
    have hw34 : ∀ a b : Fin 3,
        psi1Fine3 (a, b) (fun _ ↦ 3 / 4) =
          if a = 1 ∧ b = 2 then 2 else if a = 2 ∧ b = 1 then -2 else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [psi1Fine3, whitneyGen1_apply, lam3, grad3_1D, twoElementP1Lam, twoElementP1Grad,
          smul_eq_mul] <;> norm_num
    have hMNed3_eq : ∀ e₁ e₂ : Fin 3 × Fin 3,
        MNed3 e₁ e₂ = (1 / 2 : ℝ) *
          (psi1Fine3 e₁ (fun _ ↦ 1 / 4) * psi1Fine3 e₂ (fun _ ↦ 1 / 4) +
            psi1Fine3 e₁ (fun _ ↦ 3 / 4) * psi1Fine3 e₂ (fun _ ↦ 3 / 4)) := by
      intro e₁ e₂
      dsimp [MNed3]
      rw [massMatrix1_apply]
      rfl
    rw [hM1Eq3] at h01
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, hMNed3_eq,
      hw14, hw34, Fintype.sum_prod_type, Fin.sum_univ_three, W3] at h01
    norm_num at h01
  exact ⟨hW, hStrict, hM0Eq, hM0Ne, hW3, hM1Eq3, hM1Ne3⟩

end MethodErrataCounterexamples

/-! ### 3. Concrete Reduced-Order Neural-Whitney Instantiation (`n_pou = 2 < 3 = |ι|`) -/

section ConcreteTransformerWitness

/-- Concrete 2-head `CrossAttnBlock` (`h = 2, d_model = 2, d_k = 1, d_v = 1, d_ff = 4`) whose
attention value projection transmits the conditioning vector $Z$ into the token representation. -/
def concreteCrossAttnBlock : CrossAttnBlock 2 2 1 1 4 where
  crossAttn :=
    { heads := fun k ↦
        { wq := { weight := 0, bias := 0 }
          wk := { weight := 0, bias := 0 }
          wv := { weight := Matrix.of fun _ j ↦ if j = k then 1 else 0, bias := 0 } }
      wo := { weight := 1, bias := 0 } }
  ffn :=
    { fc1 := { weight := 0, bias := 0 }
      fc2 := { weight := 0, bias := 0 } }
  norm1 := { gain := ![1, 1], bias := 0 }
  norm2 := { gain := ![1, 1], bias := 0 }

/-- Concrete `ShapeFunctionModel` (`d_x = 1, d_z = 2, n_pou = 2, d_model = 2, h = 2`) with a
non-empty `blocks = [concreteCrossAttnBlock]` stack mapping 1D coordinates conditioned on
$Z \in \mathbb{R}^{1 \times 2}$ to $n_{\mathrm{pou}} = 2$ coarse shape functions. -/
def concreteShapeModel : ShapeFunctionModel 1 2 2 2 2 1 1 where
  backbone :=
    { queryEmbed := { weight := !![(1 : ℝ); (-1 : ℝ)], bias := 0 }
      condEmbed := { weight := 1, bias := 0 }
      blocks := [concreteCrossAttnBlock]
      outProj := { weight := 1, bias := 0 } }

/-- Concrete `PairwiseFluxModel` (`n_fields = 1, d_lat = 1, d_area = 1, d_z = 2, d_model = 2,
h = 2`) with a non-empty `blocks = [concreteCrossAttnBlock]` stack and non-zero query and output
projections producing genuinely state-dependent, non-zero antisymmetric interface fluxes. -/
def concreteFluxModel : PairwiseFluxModel 1 1 1 2 2 2 1 1 where
  stateEncoder := { weight := 1, bias := 0 }
  backbone :=
    { queryEmbed := { weight := !![(1 : ℝ), (0 : ℝ), (0 : ℝ); (-1 : ℝ), (0 : ℝ), (0 : ℝ)],
                      bias := 0 }
      condEmbed := { weight := 1, bias := 0 }
      blocks := [concreteCrossAttnBlock]
      outProj := { weight := !![(1 : ℝ), (0 : ℝ)], bias := 0 } }

private lemma normalized_unit_lipschitz (x y : ℝ) :
    |x / Real.sqrt (x ^ 2 + 1) - y / Real.sqrt (y ^ 2 + 1)| ≤ |x - y| := by
  let g : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + 1)
  have hpx : 0 < x ^ 2 + 1 := by positivity
  have hpy : 0 < y ^ 2 + 1 := by positivity
  have hsx : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr hpx
  have hsy : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.mpr hpy
  by_cases hxy : 0 ≤ x * y
  · have hsq_le : |g x - g y| ^ 2 ≤ |x - y| ^ 2 := by
      rw [sq_abs, sq_abs]
      have hdiff : g x - g y =
          (x * Real.sqrt (y ^ 2 + 1) - y * Real.sqrt (x ^ 2 + 1)) /
            (Real.sqrt (x ^ 2 + 1) * Real.sqrt (y ^ 2 + 1)) := by
        dsimp [g]; field_simp
      rw [hdiff, div_pow, mul_pow, Real.sq_sqrt hpx.le, Real.sq_sqrt hpy.le,
        div_le_iff₀ (mul_pos hpx hpy)]
      have hexp : (x * Real.sqrt (y ^ 2 + 1) - y * Real.sqrt (x ^ 2 + 1)) ^ 2 =
          x ^ 2 * (y ^ 2 + 1) + y ^ 2 * (x ^ 2 + 1) -
            2 * (x * y) * (Real.sqrt (x ^ 2 + 1) * Real.sqrt (y ^ 2 + 1)) := by
        have h1 : (x * Real.sqrt (y ^ 2 + 1)) ^ 2 = x ^ 2 * (y ^ 2 + 1) := by
          rw [mul_pow, Real.sq_sqrt hpy.le]
        have h2 : (y * Real.sqrt (x ^ 2 + 1)) ^ 2 = y ^ 2 * (x ^ 2 + 1) := by
          rw [mul_pow, Real.sq_sqrt hpx.le]
        linarith [sub_sq (x * Real.sqrt (y ^ 2 + 1)) (y * Real.sqrt (x ^ 2 + 1)), h1, h2]
      have hcs_pos : x * y + 1 ≤ Real.sqrt (x ^ 2 + 1) * Real.sqrt (y ^ 2 + 1) := by
        have hp : 0 < x * y + 1 := by linarith
        have hsq : (x * y + 1) ^ 2 ≤ (Real.sqrt (x ^ 2 + 1) * Real.sqrt (y ^ 2 + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpx.le, Real.sq_sqrt hpy.le]
          have hid : (x ^ 2 + 1) * (y ^ 2 + 1) - (x * y + 1) ^ 2 = (x - y) ^ 2 := by ring
          linarith [sq_nonneg (x - y), hid]
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hp.le, Real.sqrt_sq (mul_nonneg hsx.le hsy.le)] at hs
      have hmul_cs : 2 * (x * y) * (x * y + 1) ≤
          2 * (x * y) * (Real.sqrt (x ^ 2 + 1) * Real.sqrt (y ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hcs_pos (by linarith)
      have hid2 : (x - y) ^ 2 * ((x ^ 2 + 1) * (y ^ 2 + 1)) -
          (x ^ 2 * (y ^ 2 + 1) + y ^ 2 * (x ^ 2 + 1) - 2 * (x * y) * (x * y + 1)) =
          (x - y) ^ 2 * (x ^ 2 + y ^ 2 + x ^ 2 * y ^ 2) := by ring
      have hnn : 0 ≤ (x - y) ^ 2 * (x ^ 2 + y ^ 2 + x ^ 2 * y ^ 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith [hexp, hmul_cs, hid2, hnn]
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (abs_nonneg _)] at h1
  · push Not at hxy
    have habs_gx : |g x| ≤ |x| := by
      dsimp [g]
      rw [abs_div, abs_of_pos hsx]
      exact div_le_self (abs_nonneg x) (by
        have h1 : (1 : ℝ) ≤ x ^ 2 + 1 := by linarith [sq_nonneg x]
        have hs := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_one] at hs)
    have habs_gy : |g y| ≤ |y| := by
      dsimp [g]
      rw [abs_div, abs_of_pos hsy]
      exact div_le_self (abs_nonneg y) (by
        have h1 : (1 : ℝ) ≤ y ^ 2 + 1 := by linarith [sq_nonneg y]
        have hs := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_one] at hs)
    have htri : |g x - g y| ≤ |x| + |y| :=
      (abs_sub (g x) (g y)).trans (add_le_add habs_gx habs_gy)
    have hopp : |x| + |y| = |x - y| := by
      have hsq_eq : (|x| + |y|) ^ 2 = |x - y| ^ 2 := by
        rw [sq_abs (x - y)]
        have habs_xy : |x| * |y| = -x * y := by
          rw [← abs_mul, abs_of_neg hxy]; ring
        nlinarith [sq_abs x, sq_abs y, habs_xy]
      have hs := congrArg Real.sqrt hsq_eq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (abs_nonneg _)] at hs
    rwa [hopp] at htri

private lemma concreteCrossAttn_eval_eq (q : Fin 2 → ℝ) (Z : Fin 1 → Fin 2 → ℝ) :
    concreteCrossAttnBlock.crossAttn.eval (NeuralNetwork.fullMask 1 1)
      (fun _ ↦ q) (fun j ↦ Z j) 0 = Z 0 := by
  have hhead : ∀ k : Fin 2,
      (concreteCrossAttnBlock.crossAttn.heads k).eval (NeuralNetwork.fullMask 1 1)
        (fun _ ↦ q) (fun j ↦ Z j) 0 0 = Z 0 k := by
    intro k
    rw [NeuralNetwork.AttentionHead.eval_apply, NeuralNetwork.scaledDotProductAttention_apply]
    have hmem0 : (0 : Fin 1) ∈ NeuralNetwork.fullMask 1 1 0 :=
      NeuralNetwork.mem_fullMask 0 0
    have hmask : NeuralNetwork.fullMask 1 1 0 = {0} := by
      rw [NeuralNetwork.fullMask_def]
      ext j; fin_cases j; simp
    conv_lhs => arg 1; rw [hmask]
    rw [Finset.sum_singleton, NeuralNetwork.attentionWeights_of_mem _ _ _ _ hmem0]
    simp only [hmask]
    have hsm : ({0} : Finset (Fin 1)).softmax
        (fun r ↦ NeuralNetwork.attentionScore 1
          ((concreteCrossAttnBlock.crossAttn.heads k).wq.eval q)
          ((concreteCrossAttnBlock.crossAttn.heads k).wk.eval (Z r))) 0 = 1 := by
      have hsum := Finset.sum_softmax (s := ({0} : Finset (Fin 1))) ⟨0, by simp⟩
        (fun r ↦ NeuralNetwork.attentionScore 1
          ((concreteCrossAttnBlock.crossAttn.heads k).wq.eval q)
          ((concreteCrossAttnBlock.crossAttn.heads k).wk.eval (Z r)))
      rw [Finset.sum_singleton] at hsum
      exact hsum
    rw [hsm, one_mul]
    fin_cases k <;>
      simp [concreteCrossAttnBlock, NeuralNetwork.AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct]
  ext k
  rw [NeuralNetwork.MultiHeadAttention.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
  have hwo : concreteCrossAttnBlock.crossAttn.wo = { weight := 1, bias := 0 } := rfl
  rw [hwo]; simp only [Matrix.one_mulVec, Pi.zero_apply, add_zero]
  have hk : k = finProdFinEquiv (k, (0 : Fin 1)) := by fin_cases k <;> decide
  conv_lhs => rw [hk]
  rw [NeuralNetwork.MultiHeadAttention.concatHeads_finProdFinEquiv]
  exact hhead k

private lemma concreteCrossAttn_ffn_eq_zero (v : Fin 2 → ℝ) :
    concreteCrossAttnBlock.ffn.eval Real.tanh v = 0 := by
  ext i; fin_cases i <;>
    simp [concreteCrossAttnBlock, NeuralNetwork.FeedForwardSublayer.eval_apply,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

private lemma layerNorm_antisymm_pair (a : ℝ) :
    NeuralNetwork.layerNorm 1 ![1, 1] 0 ![a, -a] =
      ![a / Real.sqrt (a ^ 2 + 1), -(a / Real.sqrt (a ^ 2 + 1))] := by
  have hm : NeuralNetwork.coordMean ![a, -a] = 0 := by
    simp [NeuralNetwork.coordMean_def, Fin.sum_univ_two]
  have hv : NeuralNetwork.coordVar ![a, -a] = a ^ 2 := by
    rw [NeuralNetwork.coordVar_def, hm]
    simp [Fin.sum_univ_two]
  ext i; fin_cases i
  · change NeuralNetwork.layerNorm 1 ![1, 1] 0 ![a, -a] 0 = _
    rw [NeuralNetwork.layerNorm_apply, hm, hv]; simp
  · change NeuralNetwork.layerNorm 1 ![1, 1] 0 ![a, -a] 1 = _
    rw [NeuralNetwork.layerNorm_apply, hm, hv]; simp; ring

private lemma concreteShapeModel_conditioning_sensitive :
    let Z₁ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, -2]
    let Z₂ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-2, 2]
    concreteShapeModel.weightMatrix Real.tanh 1 Z₁ twoElementNodes ≠
      concreteShapeModel.weightMatrix Real.tanh 1 Z₂ twoElementNodes := by
  intro Z₁ Z₂ hEq
  have hval := congrArg (fun W ↦ W 0 0 - W 1 0) hEq
  have hattn : ∀ Z : Fin 1 → Fin 2 → ℝ,
      concreteCrossAttnBlock.crossAttn.eval (NeuralNetwork.fullMask 1 1)
        (fun _ ↦ concreteShapeModel.backbone.queryEmbed.eval (twoElementNodes 0))
        (fun j ↦ concreteShapeModel.backbone.condEmbed.eval (Z j)) 0 = Z 0 := by
    intro Z
    have hcond : (fun j ↦ concreteShapeModel.backbone.condEmbed.eval (Z j)) = Z := by
      ext j i; simp [concreteShapeModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    rw [hcond]
    exact concreteCrossAttn_eval_eq _ Z
  have hq0 : concreteShapeModel.backbone.queryEmbed.eval (twoElementNodes 0) = 0 := by
    ext i; fin_cases i <;>
      simp [concreteShapeModel, twoElementNodes, NeuralNetwork.AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct]
  have hln_diff : ∀ v : Fin 2 → ℝ, v 0 > v 1 →
      NeuralNetwork.layerNorm 1 ![1, 1] 0 v 0 > NeuralNetwork.layerNorm 1 ![1, 1] 0 v 1 := by
    intro v hv
    simp only [NeuralNetwork.layerNorm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, Pi.zero_apply, add_zero]
    exact div_lt_div_of_pos_right (by linarith)
      (Real.sqrt_pos.mpr (NeuralNetwork.coordVar_add_pos v zero_lt_one))
  have hln_diff_lt : ∀ v : Fin 2 → ℝ, v 0 < v 1 →
      NeuralNetwork.layerNorm 1 ![1, 1] 0 v 0 < NeuralNetwork.layerNorm 1 ![1, 1] 0 v 1 := by
    intro v hv
    simp only [NeuralNetwork.layerNorm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, Pi.zero_apply, add_zero]
    exact div_lt_div_of_pos_right (by linarith)
      (Real.sqrt_pos.mpr (NeuralNetwork.coordVar_add_pos v zero_lt_one))
  have heval1 : concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₁ (twoElementNodes 0) 0 >
      concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₁ (twoElementNodes 0) 1 := by
    have hev : ∀ i : Fin 2,
        concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₁ (twoElementNodes 0) i =
          NeuralNetwork.layerNorm 1 ![1, 1] 0 (NeuralNetwork.layerNorm 1 ![1, 1] 0 (Z₁ 0)) i := by
      intro i
      rw [CrossAttnTransformer.evalPoint_def, CrossAttnTransformer.evalBatch_def]
      dsimp only
      have hbl : concreteShapeModel.backbone.blocks = [concreteCrossAttnBlock] := rfl
      have hout : concreteShapeModel.backbone.outProj = { weight := 1, bias := 0 } := rfl
      have hn1 : concreteCrossAttnBlock.norm1 = { gain := ![1, 1], bias := 0 } := rfl
      have hn2 : concreteCrossAttnBlock.norm2 = { gain := ![1, 1], bias := 0 } := rfl
      rw [hbl, hout, CrossAttnBlock.evalStack_cons, CrossAttnBlock.evalStack_nil,
        NeuralNetwork.AffineLayer.eval_apply]
      simp only [Matrix.one_mulVec, Pi.zero_apply, add_zero, CrossAttnBlock.eval_apply,
        CrossAttnBlock.attnSublayer_apply, NeuralNetwork.residualSublayer_def,
        NeuralNetwork.LayerNormAffine.eval_def]
      rw [hattn Z₁, hq0, zero_add, hn1, hn2, concreteCrossAttn_ffn_eq_zero, add_zero]
    rw [hev 0, hev 1]
    have hz1 : Z₁ 0 0 > Z₁ 0 1 := by simp [Z₁]
    exact hln_diff _ (hln_diff _ hz1)
  have heval2 : concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₂ (twoElementNodes 0) 0 <
      concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₂ (twoElementNodes 0) 1 := by
    have hev : ∀ i : Fin 2,
        concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₂ (twoElementNodes 0) i =
          NeuralNetwork.layerNorm 1 ![1, 1] 0 (NeuralNetwork.layerNorm 1 ![1, 1] 0 (Z₂ 0)) i := by
      intro i
      rw [CrossAttnTransformer.evalPoint_def, CrossAttnTransformer.evalBatch_def]
      dsimp only
      have hbl : concreteShapeModel.backbone.blocks = [concreteCrossAttnBlock] := rfl
      have hout : concreteShapeModel.backbone.outProj = { weight := 1, bias := 0 } := rfl
      have hn1 : concreteCrossAttnBlock.norm1 = { gain := ![1, 1], bias := 0 } := rfl
      have hn2 : concreteCrossAttnBlock.norm2 = { gain := ![1, 1], bias := 0 } := rfl
      rw [hbl, hout, CrossAttnBlock.evalStack_cons, CrossAttnBlock.evalStack_nil,
        NeuralNetwork.AffineLayer.eval_apply]
      simp only [Matrix.one_mulVec, Pi.zero_apply, add_zero, CrossAttnBlock.eval_apply,
        CrossAttnBlock.attnSublayer_apply, NeuralNetwork.residualSublayer_def,
        NeuralNetwork.LayerNormAffine.eval_def]
      rw [hattn Z₂, hq0, zero_add, hn1, hn2, concreteCrossAttn_ffn_eq_zero, add_zero]
    rw [hev 0, hev 1]
    have hz2 : Z₂ 0 0 < Z₂ 0 1 := by simp [Z₂]
    exact hln_diff_lt _ (hln_diff_lt _ hz2)
  have hsm1 : concreteShapeModel.weightMatrix Real.tanh 1 Z₁ twoElementNodes 0 0 >
      concreteShapeModel.weightMatrix Real.tanh 1 Z₁ twoElementNodes 1 0 := by
    simp only [ShapeFunctionModel.weightMatrix_apply, ShapeFunctionModel.eval_apply,
      Finset.softmax_apply]
    have hden : 0 < ∑ j : Fin 2,
        Real.exp (concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₁ (twoElementNodes 0) j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr heval1) hden
  have hsm2 : concreteShapeModel.weightMatrix Real.tanh 1 Z₂ twoElementNodes 0 0 <
      concreteShapeModel.weightMatrix Real.tanh 1 Z₂ twoElementNodes 1 0 := by
    simp only [ShapeFunctionModel.weightMatrix_apply, ShapeFunctionModel.eval_apply,
      Finset.softmax_apply]
    have hden : 0 < ∑ j : Fin 2,
        Real.exp (concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₂ (twoElementNodes 0) j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr heval2) hden
  linarith

private def concreteFluxCurve (s : ℝ) : ℝ :=
  (s + 2) / Real.sqrt (2 * (s + 2) ^ 2 + 1)

private lemma concreteFluxCurve_lipschitz (a b : ℝ) :
    |concreteFluxCurve a - concreteFluxCurve b| ≤ |a - b| := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hid_g : ∀ s : ℝ, concreteFluxCurve s =
      (1 / Real.sqrt 2) *
        ((Real.sqrt 2 * (s + 2)) / Real.sqrt ((Real.sqrt 2 * (s + 2)) ^ 2 + 1)) := by
    intro s
    have hsq2 : (Real.sqrt 2 * (s + 2)) ^ 2 = 2 * (s + 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    dsimp [concreteFluxCurve]
    rw [hsq2]
    field_simp [hs2.ne']
  rw [hid_g a, hid_g b, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hs2)]
  have hlip := normalized_unit_lipschitz (Real.sqrt 2 * (a + 2)) (Real.sqrt 2 * (b + 2))
  have hsub : Real.sqrt 2 * (a + 2) - Real.sqrt 2 * (b + 2) = Real.sqrt 2 * (a - b) := by ring
  rw [hsub, abs_mul, abs_of_pos hs2] at hlip
  have hmul := mul_le_mul_of_nonneg_left hlip (one_div_nonneg.mpr hs2.le)
  rwa [← mul_assoc, one_div_mul_cancel hs2.ne', one_mul] at hmul

private lemma concreteFluxModel_scalarFluxOp_eq
    (dirArea : Fin 2 → Fin 2 → Fin 1 → ℝ) (v : Fin 2 → ℝ) (e : Fin 2 × Fin 2) :
    concreteFluxModel.scalarFluxOp Real.tanh 1 (fun _ : Fin 1 ↦ ![2, -2]) dirArea id v e =
      (1 / 2 : ℝ) * (concreteFluxCurve (v e.1) - concreteFluxCurve (v e.2)) := by
  let Z₁ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, -2]
  have hraw : ∀ (ui uj area : Fin 1 → ℝ),
      concreteFluxModel.rawFlux Real.tanh 1 Z₁ ui uj area 0 = concreteFluxCurve (ui 0) := by
    intro ui uj area
    have htok0 : concreteFluxModel.pairToken ui uj area 0 = ui 0 := by
      rw [PairwiseFluxModel.pairToken_def]
      have h0 : (0 : Fin 3) = Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 1)) := rfl
      rw [h0, Fin.append_left, Fin.append_left]
      simp [concreteFluxModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    have hqe : concreteFluxModel.backbone.queryEmbed.eval
        (concreteFluxModel.pairToken ui uj area) = ![ui 0, -ui 0] := by
      ext i
      rw [NeuralNetwork.AffineLayer.eval_apply]
      have hqw : concreteFluxModel.backbone.queryEmbed =
          { weight := !![(1 : ℝ), (0 : ℝ), (0 : ℝ); (-1 : ℝ), (0 : ℝ), (0 : ℝ)], bias := 0 } := rfl
      rw [hqw]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, htok0]
    have hattnF : concreteCrossAttnBlock.crossAttn.eval (NeuralNetwork.fullMask 1 1)
        (fun _ ↦ concreteFluxModel.backbone.queryEmbed.eval
          (concreteFluxModel.pairToken ui uj area))
        (fun j ↦ concreteFluxModel.backbone.condEmbed.eval (Z₁ j)) 0 = Z₁ 0 := by
      have hcond : (fun j ↦ concreteFluxModel.backbone.condEmbed.eval (Z₁ j)) = Z₁ := by
        ext j i; simp [concreteFluxModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
      rw [hcond]; exact concreteCrossAttn_eval_eq _ Z₁
    have hvec_add : ![ui 0, -ui 0] + Z₁ 0 = ![ui 0 + 2, -(ui 0 + 2)] := by
      ext i; fin_cases i
      · simp [Z₁]
      · simp [Z₁]; ring
    rw [PairwiseFluxModel.rawFlux_def, CrossAttnTransformer.evalPoint_def,
      CrossAttnTransformer.evalBatch_def]
    dsimp only
    have hbl : concreteFluxModel.backbone.blocks = [concreteCrossAttnBlock] := rfl
    have hout : concreteFluxModel.backbone.outProj =
        { weight := !![(1 : ℝ), (0 : ℝ)], bias := 0 } := rfl
    have hn1 : concreteCrossAttnBlock.norm1 = { gain := ![1, 1], bias := 0 } := rfl
    have hn2 : concreteCrossAttnBlock.norm2 = { gain := ![1, 1], bias := 0 } := rfl
    rw [hbl, hout, CrossAttnBlock.evalStack_cons, CrossAttnBlock.evalStack_nil,
      NeuralNetwork.AffineLayer.eval_apply]
    simp only [CrossAttnBlock.eval_apply, CrossAttnBlock.attnSublayer_apply,
      NeuralNetwork.residualSublayer_def, NeuralNetwork.LayerNormAffine.eval_def]
    rw [hattnF, hqe, hvec_add, hn1, hn2, layerNorm_antisymm_pair (ui 0 + 2),
      concreteCrossAttn_ffn_eq_zero, add_zero,
      layerNorm_antisymm_pair ((ui 0 + 2) / Real.sqrt ((ui 0 + 2) ^ 2 + 1))]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Pi.zero_apply, add_zero,
      one_mul, zero_mul]
    dsimp [concreteFluxCurve]
    set t := ui 0 + 2
    have htpos : 0 < t ^ 2 + 1 := by positivity
    have htsqrt : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr htpos
    have hden_eq : Real.sqrt ((t / Real.sqrt (t ^ 2 + 1)) ^ 2 + 1) =
        Real.sqrt (2 * t ^ 2 + 1) / Real.sqrt (t ^ 2 + 1) := by
      have hinside : (t / Real.sqrt (t ^ 2 + 1)) ^ 2 + 1 =
          (2 * t ^ 2 + 1) / (t ^ 2 + 1) := by
        rw [div_pow, Real.sq_sqrt htpos.le]
        field_simp
        ring
      rw [hinside, Real.sqrt_div (by positivity)]
    rw [hden_eq, div_div_div_cancel_right₀ htsqrt.ne']
  rw [PairwiseFluxModel.scalarFluxOp_apply, PairwiseFluxModel.evalAntisymm_apply, hraw, hraw]
  rfl

private lemma concreteFluxCurve_one_ne_neg_one :
    concreteFluxCurve 1 - concreteFluxCurve (-1) ≠ 0 := by
  have hlt : concreteFluxCurve (-1) < concreteFluxCurve 1 := by
    have hm1 : concreteFluxCurve (-1) = 1 / Real.sqrt 3 := by
      dsimp [concreteFluxCurve]; norm_num
    have hp1 : concreteFluxCurve 1 = 3 / Real.sqrt 19 := by
      dsimp [concreteFluxCurve]; norm_num
    rw [hm1, hp1, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (1 * Real.sqrt 19) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 19, Real.sqrt_nonneg 3]
  linarith

/-- Concrete non-vacuity and reduced-order instantiation theorem (`n_pou = 2 < 3 = |ι|`) on
$[0, 1]$:
1. `concreteCrossAttnBlock` (`h = 2, d_model = 2`), `concreteShapeModel` (`blocks.length = 1`), and
   `concreteFluxModel` (`blocks.length = 1`) are concrete non-degenerate instances of all four
   neural-Whitney structures, with `concreteShapeModel` genuinely sensitive to the conditioning
   variable $Z$ ($W(Z_1) \ne W(Z_2)$) and `concreteFluxModel` producing genuinely non-zero,
   state-dependent nonlinear coarse fluxes (`FCoarse (WithLp.toLp 2 ![1, -1]) ≠ 0`);
2. coarsening the 3-node $P_1$ partition of unity on $[0, 1]$ (`twoElementP1Lam ∘ head`) to
   $n_{\mathrm{pou}} = 2$ coarse shape functions satisfies **all** hypotheses of
   `conditionalNeuralWhitney_endToEnd_synthesis` simultaneously for a concrete positive coupling
   $\epsilon > 0$, yielding a strictly positive coarse partition of unity, Kronecker mass
   coarsening, positive definite stabilized coarse operator $\mathbf{A}_{\mathrm{coarse}} =
   \mathbf{L}_{\mathrm{coarse}} + \mathbf{M}_0^{\mathrm{coarse}}$, unique nonlinear forward
   solvability, and a nonempty equality-constrained QP KKT feasible set. -/
theorem concreteConditionalWhitney_reducedOrder_witness :
    let Z₁ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, -2]
    let Z₂ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-2, 2]
    let s1D : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let lamFine : Fin 3 → (Fin 1 → ℝ) → ℝ := fun a x ↦ twoElementP1Lam a (x 0)
    let gradFine : Fin 3 → (Fin 1 → ℝ) → ℝ := fun a x ↦ twoElementP1Grad a (x 0)
    let dirArea : Fin 2 → Fin 2 → Fin 1 → ℝ := fun i j _ ↦ (j.val : ℝ) - (i.val : ℝ)
    let W := concreteShapeModel.weightMatrix Real.tanh 1 Z₁ twoElementNodes
    let psi0 := coarseBasis0 W lamFine
    let gpsi0 := coarseGrad0 W gradFine
    let M0Coarse := massMatrix0 nodalIp0 psi0
    let M1Coarse := massMatrix1 midpointIp1
      (fun e : Fin 2 × Fin 2 ↦ whitneyGen1 psi0 gpsi0 e.1 e.2)
    let ACoarse := hodgeLaplacian0 (graphGradMat (Fin 2)) M1Coarse + (1 : ℝ) • M0Coarse
    let FCoarse : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 (((graphGradMat (Fin 2))ᵀ * M1Coarse) *ᵥ
        concreteFluxModel.scalarFluxOp Real.tanh 1 Z₁ dirArea id u.ofLp)
    let psi0Cloud : Unit → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ d ↦ WithLp.toLp 2 (fun i ↦ psi0 i (fun _ ↦ if d = 0 then 1 / 4 else 3 / 4))
    let uTarget : Fin 2 → ℝ := ![1, 0]
    let fTheta : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
    concreteShapeModel.backbone.blocks.length = 1 ∧
      concreteFluxModel.backbone.blocks.length = 1 ∧
      concreteShapeModel.weightMatrix Real.tanh 1 Z₁ twoElementNodes ≠
        concreteShapeModel.weightMatrix Real.tanh 1 Z₂ twoElementNodes ∧
      concreteFluxModel.scalarFluxOp Real.tanh 1 Z₁ dirArea id ![1, -1] (0, 1) ≠ 0 ∧
      FCoarse (WithLp.toLp 2 ![1, -1]) ≠ 0 ∧
      IsPositiveColStochastic W ∧
      IsStrictlyPositivePOUOn s1D psi0 ∧
      M0Coarse = coarsenMass0 W (massMatrix0 nodalIp0 lamFine) ∧
      M1Coarse = coarsenMass1 W (massMatrix1 midpointIp1
        (fun e : Fin 3 × Fin 3 ↦ whitneyGen1 lamFine gradFine e.1 e.2)) ∧
      ACoarse.PosDef ∧
      ∃ eps : ℝ, 0 < eps ∧
        (∃! uHat : EuclideanSpace ℝ (Fin 2),
          perturbedLinearLHS ACoarse eps FCoarse uHat = fTheta ()) ∧
        {uHat : EuclideanSpace ℝ (Fin 2) |
          fderiv ℝ (fun l ↦ constrainedQPLagrangian psi0Cloud uTarget
            (fun _ u ↦ perturbedLinearLHS ACoarse eps FCoarse u) fTheta uHat l ()) 0 =
            0}.Nonempty := by
  intro Z₁ Z₂ s1D lamFine gradFine dirArea W psi0 gpsi0 M0Coarse M1Coarse ACoarse FCoarse
    psi0Cloud uTarget fTheta
  have hPOU1D : IsPartitionOfUnityOn s1D lamFine := by
    rw [isPartitionOfUnityOn_iff]
    refine ⟨fun a x hx ↦ (isPartitionOfUnityOn_iff.mp isPartitionOfUnityOn_twoElementP1.1).1 a
        (x 0) hx,
      fun x hx ↦ (isPartitionOfUnityOn_iff.mp isPartitionOfUnityOn_twoElementP1.1).2 (x 0) hx⟩
  have hGrad1D : HasZeroGradSum s1D gradFine :=
    hasZeroGradSum_iff.mpr fun x hx ↦
      (hasZeroGradSum_iff.mp isPartitionOfUnityOn_twoElementP1.2) (x 0) hx
  have hip1Symm : ∀ u v, midpointIp1 u v = midpointIp1 v u := fun u v ↦ by
    simp [midpointIp1]; ring
  have hip1Nonneg : ∀ w, 0 ≤ midpointIp1 w w := fun w ↦ by
    simp only [midpointIp1, LinearMap.coe_mk, AddHom.coe_mk]
    nlinarith [mul_self_nonneg (w (fun _ ↦ 1 / 4)), mul_self_nonneg (w (fun _ ↦ 3 / 4))]
  have hW : IsPositiveColStochastic W :=
    concreteShapeModel.isPositiveColStochastic_weightMatrix Real.tanh 1 Z₁ twoElementNodes
  have hlamDelta : ∀ a b : Fin 3, lamFine a (twoElementNodes b) = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [lamFine, twoElementP1Lam, twoElementNodes] <;> norm_num
  have hpsiAtNode : ∀ (i : Fin 2) (b : Fin 3), psi0 i (twoElementNodes b) = W i b := by
    intro i b
    dsimp [psi0]
    rw [coarseBasis0_apply, Fin.sum_univ_three]
    fin_cases b <;> simp [hlamDelta]
  have hW_col0_ne_col2 : W 0 0 ≠ W 0 2 := by
    intro hcol
    have hcond : (fun j ↦ concreteShapeModel.backbone.condEmbed.eval (Z₁ j)) = Z₁ := by
      ext j i; simp [concreteShapeModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    have hattn0 : concreteCrossAttnBlock.crossAttn.eval (NeuralNetwork.fullMask 1 1)
        (fun _ ↦ concreteShapeModel.backbone.queryEmbed.eval (twoElementNodes 0))
        (fun j ↦ concreteShapeModel.backbone.condEmbed.eval (Z₁ j)) 0 = Z₁ 0 := by
      rw [hcond]; exact concreteCrossAttn_eval_eq _ Z₁
    have hattn2 : concreteCrossAttnBlock.crossAttn.eval (NeuralNetwork.fullMask 1 1)
        (fun _ ↦ concreteShapeModel.backbone.queryEmbed.eval (twoElementNodes 2))
        (fun j ↦ concreteShapeModel.backbone.condEmbed.eval (Z₁ j)) 0 = Z₁ 0 := by
      rw [hcond]; exact concreteCrossAttn_eval_eq _ Z₁
    have hq0 : concreteShapeModel.backbone.queryEmbed.eval (twoElementNodes 0) = ![0, 0] := by
      ext i; fin_cases i <;>
        simp [concreteShapeModel, twoElementNodes, NeuralNetwork.AffineLayer.eval_apply,
          Matrix.mulVec, dotProduct]
    have hq2 : concreteShapeModel.backbone.queryEmbed.eval (twoElementNodes 2) = ![1, -1] := by
      ext i; fin_cases i <;>
        simp [concreteShapeModel, twoElementNodes, NeuralNetwork.AffineLayer.eval_apply,
          Matrix.mulVec, dotProduct]
    have hln1_0 : NeuralNetwork.layerNorm 1 ![1, 1] 0 (![0, 0] + Z₁ 0) =
        ![2 / Real.sqrt 5, -(2 / Real.sqrt 5)] := by
      have hv0 : ![0, 0] + Z₁ 0 = ![2, -2] := by ext i; fin_cases i <;> simp [Z₁]
      have h5 : (2 : ℝ) ^ 2 + 1 = 5 := by norm_num
      rw [hv0, layerNorm_antisymm_pair 2, h5]
    have hln1_2 : NeuralNetwork.layerNorm 1 ![1, 1] 0 (![1, -1] + Z₁ 0) =
        ![3 / Real.sqrt 10, -(3 / Real.sqrt 10)] := by
      have hv2 : ![1, -1] + Z₁ 0 = ![3, -3] := by ext i; fin_cases i <;> simp [Z₁] <;> norm_num
      have h10 : (3 : ℝ) ^ 2 + 1 = 10 := by norm_num
      rw [hv2, layerNorm_antisymm_pair 3, h10]
    have hlt_a : 2 / Real.sqrt 5 < 3 / Real.sqrt 10 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (2 * Real.sqrt 10) ^ 2 < (3 * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 10, Real.sqrt_nonneg 5]
    have hln2_lt :
        NeuralNetwork.layerNorm 1 ![1, 1] 0 ![2 / Real.sqrt 5, -(2 / Real.sqrt 5)] 0 <
          NeuralNetwork.layerNorm 1 ![1, 1] 0 ![3 / Real.sqrt 10, -(3 / Real.sqrt 10)] 0 := by
      have hsym : ∀ a : ℝ,
          NeuralNetwork.layerNorm 1 ![1, 1] 0 ![a, -a] 0 = a / Real.sqrt (a ^ 2 + 1) := by
        intro a
        have hm : NeuralNetwork.coordMean ![a, -a] = 0 := by
          simp [NeuralNetwork.coordMean_def, Fin.sum_univ_two]
        have hv : NeuralNetwork.coordVar ![a, -a] = a ^ 2 := by
          rw [NeuralNetwork.coordVar_def, hm]
          simp [Fin.sum_univ_two]
        rw [NeuralNetwork.layerNorm_apply, hm, hv]; simp
      rw [hsym, hsym]
      set a := 2 / Real.sqrt 5
      set b := 3 / Real.sqrt 10
      have ha_pos : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      have hb_pos : 0 < b := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
      have hab_sq : a ^ 2 < b ^ 2 := by nlinarith [hlt_a]
      have hsq : (a * Real.sqrt (b ^ 2 + 1)) ^ 2 < (b * Real.sqrt (a ^ 2 + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith [hab_sq]
      have hlhs_pos : 0 < a * Real.sqrt (b ^ 2 + 1) :=
        mul_pos ha_pos (Real.sqrt_pos.mpr (by positivity))
      have hrhs_pos : 0 < b * Real.sqrt (a ^ 2 + 1) :=
        mul_pos hb_pos (Real.sqrt_pos.mpr (by positivity))
      nlinarith [hsq, hlhs_pos, hrhs_pos]
    have hsym1 : ∀ a : ℝ,
        NeuralNetwork.layerNorm 1 ![1, 1] 0 ![a, -a] 1 =
          -NeuralNetwork.layerNorm 1 ![1, 1] 0 ![a, -a] 0 := by
      intro a
      have hm : NeuralNetwork.coordMean ![a, -a] = 0 := by
        simp [NeuralNetwork.coordMean_def, Fin.sum_univ_two]
      rw [NeuralNetwork.layerNorm_apply, NeuralNetwork.layerNorm_apply, hm]; simp; ring
    have hev0 : concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₁ (twoElementNodes 0) =
        NeuralNetwork.layerNorm 1 ![1, 1] 0 ![2 / Real.sqrt 5, -(2 / Real.sqrt 5)] := by
      ext i
      rw [CrossAttnTransformer.evalPoint_def, CrossAttnTransformer.evalBatch_def]
      dsimp only
      have hbl : concreteShapeModel.backbone.blocks = [concreteCrossAttnBlock] := rfl
      have hout : concreteShapeModel.backbone.outProj = { weight := 1, bias := 0 } := rfl
      rw [hbl, hout, CrossAttnBlock.evalStack_cons, CrossAttnBlock.evalStack_nil,
        NeuralNetwork.AffineLayer.eval_apply]
      simp only [Matrix.one_mulVec, Pi.zero_apply, add_zero, CrossAttnBlock.eval_apply,
        CrossAttnBlock.attnSublayer_apply, NeuralNetwork.residualSublayer_def,
        NeuralNetwork.LayerNormAffine.eval_def]
      rw [hattn0, hq0]
      have hn1 : concreteCrossAttnBlock.norm1 = { gain := ![1, 1], bias := 0 } := rfl
      have hn2 : concreteCrossAttnBlock.norm2 = { gain := ![1, 1], bias := 0 } := rfl
      rw [hn1, hn2, hln1_0, concreteCrossAttn_ffn_eq_zero, add_zero]
    have hev2 : concreteShapeModel.backbone.evalPoint Real.tanh 1 Z₁ (twoElementNodes 2) =
        NeuralNetwork.layerNorm 1 ![1, 1] 0 ![3 / Real.sqrt 10, -(3 / Real.sqrt 10)] := by
      ext i
      rw [CrossAttnTransformer.evalPoint_def, CrossAttnTransformer.evalBatch_def]
      dsimp only
      have hbl : concreteShapeModel.backbone.blocks = [concreteCrossAttnBlock] := rfl
      have hout : concreteShapeModel.backbone.outProj = { weight := 1, bias := 0 } := rfl
      rw [hbl, hout, CrossAttnBlock.evalStack_cons, CrossAttnBlock.evalStack_nil,
        NeuralNetwork.AffineLayer.eval_apply]
      simp only [Matrix.one_mulVec, Pi.zero_apply, add_zero, CrossAttnBlock.eval_apply,
        CrossAttnBlock.attnSublayer_apply, NeuralNetwork.residualSublayer_def,
        NeuralNetwork.LayerNormAffine.eval_def]
      rw [hattn2, hq2]
      have hn1 : concreteCrossAttnBlock.norm1 = { gain := ![1, 1], bias := 0 } := rfl
      have hn2 : concreteCrossAttnBlock.norm2 = { gain := ![1, 1], bias := 0 } := rfl
      rw [hn1, hn2, hln1_2, concreteCrossAttn_ffn_eq_zero, add_zero]
    have hsm_lt : W 0 0 < W 0 2 := by
      simp only [W, ShapeFunctionModel.weightMatrix_apply, ShapeFunctionModel.eval_apply,
        Finset.softmax_apply, Fin.sum_univ_two, hev0, hev2, hsym1]
      set u := NeuralNetwork.layerNorm 1 ![1, 1] 0 ![2 / Real.sqrt 5, -(2 / Real.sqrt 5)] 0
      set v := NeuralNetwork.layerNorm 1 ![1, 1] 0 ![3 / Real.sqrt 10, -(3 / Real.sqrt 10)] 0
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hexp_lt : Real.exp u * Real.exp (-v) < Real.exp v * Real.exp (-u) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
        linarith [hln2_lt]
      linarith
    exact hsm_lt.ne hcol
  have hM0Symm : M0Coarse.IsSymm := by
    ext i j; simp [M0Coarse, massMatrix0_apply, nodalIp0, mul_comm]
  have hM0PD : M0Coarse.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM0Symm, fun {x} hx ↦ ?_⟩
    rw [star_trivial]
    have hquad : x ⬝ᵥ (M0Coarse *ᵥ x) =
        (1 / 3 : ℝ) * ∑ b : Fin 3, (∑ i : Fin 2, x i * W i b) ^ 2 := by
      simp only [M0Coarse, dotProduct, Matrix.mulVec, massMatrix0_apply, nodalIp0,
        LinearMap.coe_mk, AddHom.coe_mk, hpsiAtNode, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have hsum0 : ∑ b : Fin 3, (∑ i : Fin 2, x i * W i b) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hb0 : ∀ b : Fin 3, ∑ i : Fin 2, x i * W i b = 0 := fun b ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 b
        (Finset.mem_univ b))
    have hc0 := hb0 0
    have hc2 := hb0 2
    rw [Fin.sum_univ_two] at hc0 hc2
    have hcol0 : W 0 0 + W 1 0 = 1 := by
      simpa [Fin.sum_univ_two] using (isPositiveColStochastic_iff.mp hW).2 0
    have hcol2 : W 0 2 + W 1 2 = 1 := by
      simpa [Fin.sum_univ_two] using (isPositiveColStochastic_iff.mp hW).2 2
    have hdet : W 0 0 * W 1 2 - W 0 2 * W 1 0 ≠ 0 := by
      have hid : W 0 0 * (1 - W 0 2) - W 0 2 * (1 - W 0 0) = W 0 0 - W 0 2 := by ring
      have hw12 : W 1 2 = 1 - W 0 2 := by linarith
      have hw10 : W 1 0 = 1 - W 0 0 := by linarith
      rw [hw12, hw10, hid]
      exact sub_ne_zero.mpr hW_col0_ne_col2
    have hx0 : x 0 = 0 := by
      have hlin : (W 0 0 * W 1 2 - W 0 2 * W 1 0) * x 0 =
          W 1 2 * (x 0 * W 0 0 + x 1 * W 1 0) - W 1 0 * (x 0 * W 0 2 + x 1 * W 1 2) := by ring
      rw [hc0, hc2, mul_zero, mul_zero, sub_self] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hdet
    have hx1 : x 1 = 0 := by
      rw [hx0, zero_mul, zero_add] at hc0
      exact (mul_eq_zero.mp hc0).resolve_right ((isPositiveColStochastic_iff.mp hW).1 1 0).ne'
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have ha_pos : 0 < M0Coarse 0 0 := by
    have h0 := (Matrix.posDef_iff_dotProduct_mulVec.mp hM0PD).2 (show (![1, 0] : Fin 2 → ℝ) ≠ 0 by
      intro hc; have := congrFun hc 0; norm_num at this)
    simpa [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hc_pos : 0 < M0Coarse 1 1 := by
    have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hM0PD).2 (show (![0, 1] : Fin 2 → ℝ) ≠ 0 by
      intro hc; have := congrFun hc 1; norm_num at this)
    simpa [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hb_symm : M0Coarse 1 0 = M0Coarse 0 1 := congrFun (congrFun hM0Symm 0) 1
  have hdet_pos : 0 < M0Coarse 0 0 * M0Coarse 1 1 - M0Coarse 0 1 ^ 2 := by
    let v : Fin 2 → ℝ := ![-M0Coarse 0 1, M0Coarse 0 0]
    have hv_ne : v ≠ 0 := by
      intro hv; have := congrFun hv 1; simp [v] at this; linarith
    have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM0PD).2 hv_ne
    simp only [star_trivial, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hb_symm] at hv_pos
    have hfactor : -M0Coarse 0 1 * (M0Coarse 0 0 * -M0Coarse 0 1 + M0Coarse 0 1 * M0Coarse 0 0) +
        M0Coarse 0 0 * (M0Coarse 0 1 * -M0Coarse 0 1 + M0Coarse 1 1 * M0Coarse 0 0) =
        M0Coarse 0 0 * (M0Coarse 0 0 * M0Coarse 1 1 - M0Coarse 0 1 ^ 2) := by ring
    rw [hfactor] at hv_pos
    exact pos_of_mul_pos_right hv_pos ha_pos.le
  let trM := M0Coarse 0 0 + M0Coarse 1 1
  let detM := M0Coarse 0 0 * M0Coarse 1 1 - M0Coarse 0 1 ^ 2
  let Cm : ℝ := trM / detM
  have htr_pos : 0 < trM := add_pos ha_pos hc_pos
  have hCm : 0 < Cm := div_pos htr_pos hdet_pos
  have hM0Coer : IsPoincareCoercive M0Coarse Cm := by
    rw [isPoincareCoercive_iff]
    intro x
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hinner : ⟪x, M0Coarse.toEuclideanLin x⟫_ℝ =
        M0Coarse 0 0 * x 0 ^ 2 + 2 * M0Coarse 0 1 * x 0 * x 1 + M0Coarse 1 1 * x 1 ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (M0Coarse *ᵥ x.ofLp) ⬝ᵥ x.ofLp = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb_symm]
      ring
    rw [hnorm, hinner]
    change x 0 ^ 2 + x 1 ^ 2 ≤ (trM / detM) *
      (M0Coarse 0 0 * x 0 ^ 2 + 2 * M0Coarse 0 1 * x 0 * x 1 + M0Coarse 1 1 * x 1 ^ 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hdet_pos]
    have hsq : 0 ≤ (M0Coarse 0 0 * x 0 + M0Coarse 0 1 * x 1) ^ 2 +
        (M0Coarse 0 1 * x 0 + M0Coarse 1 1 * x 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hid : trM * (M0Coarse 0 0 * x 0 ^ 2 + 2 * M0Coarse 0 1 * x 0 * x 1 +
          M0Coarse 1 1 * x 1 ^ 2) - (x 0 ^ 2 + x 1 ^ 2) * detM =
        (M0Coarse 0 0 * x 0 + M0Coarse 0 1 * x 1) ^ 2 +
          (M0Coarse 0 1 * x 0 + M0Coarse 1 1 * x 1) ^ 2 := by
      dsimp [trM, detM]
      ring
    linarith
  have hscalarFlux : ∀ (v : Fin 2 → ℝ) (e : Fin 2 × Fin 2),
      concreteFluxModel.scalarFluxOp Real.tanh 1 Z₁ dirArea id v e =
        (1 / 2 : ℝ) * (concreteFluxCurve (v e.1) - concreteFluxCurve (v e.2)) :=
    concreteFluxModel_scalarFluxOp_eq dirArea
  have hScalarNe :
      concreteFluxModel.scalarFluxOp Real.tanh 1 Z₁ dirArea id ![1, -1] (0, 1) ≠ 0 := by
    rw [hscalarFlux]
    change (1 / 2 : ℝ) * (concreteFluxCurve 1 - concreteFluxCurve (-1)) ≠ 0
    exact mul_ne_zero (by norm_num) concreteFluxCurve_one_ne_neg_one
  have hw01_14 : whitneyGen1 psi0 gpsi0 0 1 (fun _ ↦ 1 / 4) =
      2 * (W 0 0 * W 1 1 - W 1 0 * W 0 1) := by
    have hl0 : lamFine 0 (fun _ ↦ 1 / 4) = 1 / 2 := by simp [lamFine, twoElementP1Lam]; norm_num
    have hl1 : lamFine 1 (fun _ ↦ 1 / 4) = 1 / 2 := by simp [lamFine, twoElementP1Lam]; norm_num
    have hl2 : lamFine 2 (fun _ ↦ 1 / 4) = 0 := by simp [lamFine, twoElementP1Lam]; norm_num
    have hg0 : gradFine 0 (fun _ ↦ 1 / 4) = -2 := by simp [gradFine, twoElementP1Grad]; norm_num
    have hg1 : gradFine 1 (fun _ ↦ 1 / 4) = 2 := by simp [gradFine, twoElementP1Grad]; norm_num
    have hg2 : gradFine 2 (fun _ ↦ 1 / 4) = 0 := by simp [gradFine, twoElementP1Grad]; norm_num
    simp only [whitneyGen1_apply, psi0, gpsi0, coarseBasis0_apply, coarseGrad0_apply,
      Fin.sum_univ_three, hl0, hl1, hl2, hg0, hg1, hg2, smul_eq_mul]
    ring
  have hw01_34 : whitneyGen1 psi0 gpsi0 0 1 (fun _ ↦ 3 / 4) =
      2 * (W 0 1 * W 1 2 - W 1 1 * W 0 2) := by
    have hl0 : lamFine 0 (fun _ ↦ 3 / 4) = 0 := by simp [lamFine, twoElementP1Lam]; norm_num
    have hl1 : lamFine 1 (fun _ ↦ 3 / 4) = 1 / 2 := by simp [lamFine, twoElementP1Lam]; norm_num
    have hl2 : lamFine 2 (fun _ ↦ 3 / 4) = 1 / 2 := by simp [lamFine, twoElementP1Lam]; norm_num
    have hg0 : gradFine 0 (fun _ ↦ 3 / 4) = 0 := by simp [gradFine, twoElementP1Grad]; norm_num
    have hg1 : gradFine 1 (fun _ ↦ 3 / 4) = -2 := by simp [gradFine, twoElementP1Grad]; norm_num
    have hg2 : gradFine 2 (fun _ ↦ 3 / 4) = 2 := by simp [gradFine, twoElementP1Grad]; norm_num
    simp only [whitneyGen1_apply, psi0, gpsi0, coarseBasis0_apply, coarseGrad0_apply,
      Fin.sum_univ_three, hl0, hl1, hl2, hg0, hg1, hg2, smul_eq_mul]
    ring
  have hM1_diff_pos : 0 < M1Coarse (0, 1) (0, 1) - M1Coarse (1, 0) (0, 1) := by
    have hanti : ∀ x, whitneyGen1 psi0 gpsi0 1 0 x = -whitneyGen1 psi0 gpsi0 0 1 x :=
      whitneyGen1_swap psi0 gpsi0 0 1
    have hdiag_eq : M1Coarse (0, 1) (0, 1) - M1Coarse (1, 0) (0, 1) =
        2 * M1Coarse (0, 1) (0, 1) := by
      dsimp [M1Coarse]
      rw [massMatrix1_apply, massMatrix1_apply]
      simp only [midpointIp1, LinearMap.coe_mk, AddHom.coe_mk, hanti]
      ring
    rw [hdiag_eq]
    have hval01 : M1Coarse (0, 1) (0, 1) =
        2 * (W 0 0 * W 1 1 - W 1 0 * W 0 1) ^ 2 +
          2 * (W 0 1 * W 1 2 - W 1 1 * W 0 2) ^ 2 := by
      dsimp [M1Coarse]
      rw [massMatrix1_apply]
      simp only [midpointIp1, LinearMap.coe_mk, AddHom.coe_mk, hw01_14, hw01_34]
      ring
    rw [hval01]
    by_contra hnp
    push Not at hnp
    have hsq1 : W 0 0 * W 1 1 - W 1 0 * W 0 1 = 0 := by
      nlinarith [sq_nonneg (W 0 0 * W 1 1 - W 1 0 * W 0 1),
        sq_nonneg (W 0 1 * W 1 2 - W 1 1 * W 0 2)]
    have hsq2 : W 0 1 * W 1 2 - W 1 1 * W 0 2 = 0 := by
      nlinarith [sq_nonneg (W 0 0 * W 1 1 - W 1 0 * W 0 1),
        sq_nonneg (W 0 1 * W 1 2 - W 1 1 * W 0 2)]
    have hc0 : W 0 0 + W 1 0 = 1 := by
      simpa [Fin.sum_univ_two] using (isPositiveColStochastic_iff.mp hW).2 0
    have hc1 : W 0 1 + W 1 1 = 1 := by
      simpa [Fin.sum_univ_two] using (isPositiveColStochastic_iff.mp hW).2 1
    have hc2 : W 0 2 + W 1 2 = 1 := by
      simpa [Fin.sum_univ_two] using (isPositiveColStochastic_iff.mp hW).2 2
    have hw00_eq : W 0 0 = W 0 1 := by
      have h10 : W 1 0 = 1 - W 0 0 := by linarith
      have h11 : W 1 1 = 1 - W 0 1 := by linarith
      rw [h10, h11] at hsq1
      linarith
    have hw01_eq : W 0 1 = W 0 2 := by
      have h11 : W 1 1 = 1 - W 0 1 := by linarith
      have h12 : W 1 2 = 1 - W 0 2 := by linarith
      rw [h11, h12] at hsq2
      linarith
    exact hW_col0_ne_col2 (hw00_eq.trans hw01_eq)
  have hFCoarse_formula : ∀ u : EuclideanSpace ℝ (Fin 2),
      (FCoarse u) 0 =
        -(M1Coarse (0, 1) (0, 1) - M1Coarse (1, 0) (0, 1)) *
          (concreteFluxCurve (u 0) - concreteFluxCurve (u 1)) ∧
      (FCoarse u) 1 =
        (M1Coarse (0, 1) (0, 1) - M1Coarse (1, 0) (0, 1)) *
          (concreteFluxCurve (u 0) - concreteFluxCurve (u 1)) := by
    intro u
    have hM1Symm : ∀ e₁ e₂, M1Coarse e₁ e₂ = M1Coarse e₂ e₁ := by
      intro e₁ e₂; dsimp [M1Coarse]; rw [massMatrix1_apply, massMatrix1_apply, hip1Symm]
    have hanti_diag : ∀ i : Fin 2, whitneyGen1 psi0 gpsi0 i i = 0 :=
      fun i ↦ funext (whitneyGen1_self psi0 gpsi0 i)
    have hM1_00 : ∀ e, M1Coarse (0, 0) e = 0 := by
      intro e; dsimp [M1Coarse]; rw [massMatrix1_apply, hanti_diag]; simp [midpointIp1]
    have hM1_11 : ∀ e, M1Coarse (1, 1) e = 0 := by
      intro e; dsimp [M1Coarse]; rw [massMatrix1_apply, hanti_diag]; simp [midpointIp1]
    have hM1_10_10 : M1Coarse (1, 0) (1, 0) = M1Coarse (0, 1) (0, 1) := by
      have hanti : ∀ x, whitneyGen1 psi0 gpsi0 1 0 x = -whitneyGen1 psi0 gpsi0 0 1 x :=
        whitneyGen1_swap psi0 gpsi0 0 1
      dsimp [M1Coarse]; rw [massMatrix1_apply, massMatrix1_apply]
      simp only [midpointIp1, LinearMap.coe_mk, AddHom.coe_mk, hanti]; ring
    have hM1_01_10 : M1Coarse (0, 1) (1, 0) = M1Coarse (1, 0) (0, 1) := hM1Symm (0, 1) (1, 0)
    constructor
    · change (((graphGradMat (Fin 2))ᵀ * M1Coarse) *ᵥ
        concreteFluxModel.scalarFluxOp Real.tanh 1 Z₁ dirArea id u.ofLp) 0 = _
      simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, graphGradMat_apply, hscalarFlux,
        hM1_00, hM1_11, hM1_10_10, hM1_01_10]
      norm_num
      ring
    · change (((graphGradMat (Fin 2))ᵀ * M1Coarse) *ᵥ
        concreteFluxModel.scalarFluxOp Real.tanh 1 Z₁ dirArea id u.ofLp) 1 = _
      simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, graphGradMat_apply, hscalarFlux,
        hM1_00, hM1_11, hM1_10_10, hM1_01_10]
      norm_num
      ring
  have hFCoarseNe : FCoarse (WithLp.toLp 2 ![1, -1]) ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simp only [PiLp.zero_apply] at h0
    rw [(hFCoarse_formula (WithLp.toLp 2 ![1, -1])).2] at h0
    have hflux1 :
        concreteFluxCurve ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) 0) -
          concreteFluxCurve ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 :=
      concreteFluxCurve_one_ne_neg_one
    exact mul_ne_zero hM1_diff_pos.ne' hflux1 h0
  let K : ℝ := M1Coarse (0, 1) (0, 1) - M1Coarse (1, 0) (0, 1)
  let CL : ℝ := 2 * K
  have hCL_pos : 0 < CL := mul_pos (by norm_num) hM1_diff_pos
  have hLip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖FCoarse x - FCoarse y‖ ≤ CL * ‖x - y‖ := by
    intro x y
    set d0 := concreteFluxCurve (x 0) - concreteFluxCurve (y 0)
    set d1 := concreteFluxCurve (x 1) - concreteFluxCurve (y 1)
    have hnormF : ‖FCoarse x - FCoarse y‖ ^ 2 = 2 * K ^ 2 * (d0 - d1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, (hFCoarse_formula x).1,
        (hFCoarse_formula x).2, (hFCoarse_formula y).1, (hFCoarse_formula y).2]
      dsimp [K, d0, d1]
      ring
    have hnormXY : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hg0 : d0 ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      rw [← sq_abs d0, ← sq_abs (x 0 - y 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (concreteFluxCurve_lipschitz (x 0) (y 0)) 2
    have hg1 : d1 ^ 2 ≤ (x 1 - y 1) ^ 2 := by
      rw [← sq_abs d1, ← sq_abs (x 1 - y 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (concreteFluxCurve_lipschitz (x 1) (y 1)) 2
    have htwo_ab : (d0 - d1) ^ 2 ≤ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      have hid : 2 * (d0 ^ 2 + d1 ^ 2) - (d0 - d1) ^ 2 = (d0 + d1) ^ 2 := by ring
      linarith [sq_nonneg (d0 + d1), hid, hg0, hg1]
    have hsq_bound : ‖FCoarse x - FCoarse y‖ ^ 2 ≤ (CL * ‖x - y‖) ^ 2 := by
      rw [hnormF, mul_pow, hnormXY]
      have hmul := mul_le_mul_of_nonneg_left htwo_ab (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (sq_nonneg K))
      have hcl : 2 * K ^ 2 * (2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) =
          CL ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        dsimp [CL]; ring
      rwa [hcl] at hmul
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg hCL_pos.le (norm_nonneg _))] at hsqrt
  let eps : ℝ := 1 / (2 * ((Cm / 1) * CL + 1))
  have heps_pos : 0 < eps := by
    dsimp [eps]
    exact div_pos zero_lt_one (by positivity)
  have hSmall : eps * (Cm / 1) * CL < 1 := by
    have hden_pos : 0 < (Cm / 1) * CL + 1 := by positivity
    have heq : eps * (Cm / 1) * CL = ((Cm / 1) * CL) / (2 * ((Cm / 1) * CL + 1)) := by
      dsimp [eps]; ring
    rw [heq, div_lt_one (mul_pos (by norm_num) hden_pos)]
    linarith [mul_pos (div_pos hCm zero_lt_one) hCL_pos]
  have hSynth := conditionalNeuralWhitney_endToEnd_synthesis
    concreteShapeModel concreteFluxModel Real.tanh 1 Z₁ twoElementNodes dirArea
    hPOU1D hGrad1D nodalIp0 midpointIp1 hip1Symm hip1Nonneg
    zero_lt_one hCm heps_pos
    hM0PD hM0Coer hLip hSmall psi0Cloud uTarget () fTheta
  rcases hSynth with ⟨hW', hStrict, _, _, _, _, hM0Eq, hM1Eq, _, hAPD, _, _, hSol, hFeas⟩
  exact ⟨rfl, rfl, concreteShapeModel_conditioning_sensitive, hScalarNe, hFCoarseNe, hW', hStrict,
    hM0Eq, hM1Eq, hAPD, ⟨eps, heps_pos, hSol, hFeas⟩⟩

end ConcreteTransformerWitness

end Papers.arxiv_2508_06981
