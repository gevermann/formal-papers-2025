module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
Giuseppe Notarstefano, "Nonlinear MPC for Feedback-Interconnected Systems: a Suboptimal and
Reduced-Order Model Approach", arXiv:2511.19336 (2026-04-02), https://arxiv.org/abs/2511.19336.
Original paper copyright (c) 2026 Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2511_19336/README.md.
-/

public import PaperLib.Optimization.Control.SingularPerturbation

/-!
# Problem Formulation, MPC Architecture, and Standing Assumptions (`arXiv:2511.19336`)

Euclidean state and boundary-layer error carriers, two-timescale feedback-interconnected plant
dynamics, reduced-order finite-horizon Model Predictive Control (MPC) problem, suboptimal optimizer
dynamics, standing Lyapunov stability assumptions, frozen-slow subsystem stability theorems, and
closed-loop / boundary-layer coordinate maps for `arXiv:2511.19336`.

## Main declarations

- `Papers.arxiv_2511_19336.ClosedLoopState`, `Papers.arxiv_2511_19336.mkClosedLoopState`,
  `Papers.arxiv_2511_19336.clSlow`, `Papers.arxiv_2511_19336.clFast`,
  `Papers.arxiv_2511_19336.clOpt`, `Papers.arxiv_2511_19336.norm_sq_closedLoopState`,
  `Papers.arxiv_2511_19336.BoundaryLayerError`,
  `Papers.arxiv_2511_19336.mkBoundaryLayerError`, `Papers.arxiv_2511_19336.closedLoopDomain`.
- `Papers.arxiv_2511_19336.IsSlowFastPlant`,
  `Papers.arxiv_2511_19336.HasExpStableFastManifold`,
  `Papers.arxiv_2511_19336.HasExpStableFastManifold.norm_xiEq_sub_le_add`,
  `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_fastSubsystem`.
- `Papers.arxiv_2511_19336.reducedMap`, `Papers.arxiv_2511_19336.horizonBlock`,
  `Papers.arxiv_2511_19336.horizonProj`,
  `Papers.arxiv_2511_19336.horizonProj_eq_horizonBlock_zero`,
  `Papers.arxiv_2511_19336.norm_horizonProj_le`,
  `Papers.arxiv_2511_19336.norm_horizonProj_sub_le`,
  `Papers.arxiv_2511_19336.reducedRollout`, `Papers.arxiv_2511_19336.finiteHorizonMPCCost`,
  `Papers.arxiv_2511_19336.IsAdmissibleMPCSequence`,
  `Papers.arxiv_2511_19336.IsOptimalMPCSolution`.
- `Papers.arxiv_2511_19336.HasExpStableSuboptimalOptimizer`,
  `Papers.arxiv_2511_19336.HasExpStableSuboptimalOptimizer.gradL_zero`,
  `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_optimizer`,
  `Papers.arxiv_2511_19336.HasExpStableReducedSystem`.
- `Papers.arxiv_2511_19336.closedLoopStep`, `Papers.arxiv_2511_19336.closedLoopEquilibrium`,
  `Papers.arxiv_2511_19336.closedLoopEquilibrium_mem`,
  `Papers.arxiv_2511_19336.closedLoopStep_equilibrium`.
- `Papers.arxiv_2511_19336.tildeFast`, `Papers.arxiv_2511_19336.tildeMPC`,
  `Papers.arxiv_2511_19336.deltaXiEq`, `Papers.arxiv_2511_19336.boundaryLayerNextXiRaw`,
  `Papers.arxiv_2511_19336.boundaryLayerNextXi`, `Papers.arxiv_2511_19336.boundaryLayerSet`.

## Source correspondence

Corresponds to `final_sbm_arxiv_subopt_mpc_.tex`:
- Section 2, `\eqref{eqp:plant}`, and Assumption 1:
  `Papers.arxiv_2511_19336.IsSlowFastPlant`.
- Section 2, Assumption 2, `\eqref{eq:xieq}`, and `\eqref{eq:U}`: `HasExpStableFastManifold`,
  `Papers.arxiv_2511_19336.HasExpStableFastManifold.norm_xiEq_sub_le_add`,
  `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_fastSubsystem`.
- Section 3.1, `\eqref{eq:red}`, `\eqref{eq:MPC_problem}`,
  `\eqref{eq:mpc_dyn}`, and `\eqref{eq:projection_map}`: `Papers.arxiv_2511_19336.reducedMap`,
  `Papers.arxiv_2511_19336.horizonBlock`, `Papers.arxiv_2511_19336.horizonProj`,
  `Papers.arxiv_2511_19336.norm_horizonProj_le`,
  `Papers.arxiv_2511_19336.norm_horizonProj_sub_le`,
  `Papers.arxiv_2511_19336.reducedRollout`, `Papers.arxiv_2511_19336.finiteHorizonMPCCost`,
  `Papers.arxiv_2511_19336.IsAdmissibleMPCSequence`,
  `Papers.arxiv_2511_19336.IsOptimalMPCSolution`.
- Section 3.1, Assumption 3, `\eqref{eq:optimum_equilibrium}`, and
  `\eqref{eq:cL}`:
  `Papers.arxiv_2511_19336.HasExpStableSuboptimalOptimizer`,
  `Papers.arxiv_2511_19336.HasExpStableSuboptimalOptimizer.gradL_zero`,
  `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_optimizer`.
- Section 3.1, Assumption 4, `\eqref{eq:W}`, and Section 4.2, `\eqref{eq:reduced_system}`:
  `Papers.arxiv_2511_19336.HasExpStableReducedSystem`.
- Section 3.2, `\eqref{eq:interconnected_sys}`, and Theorem 1 (`\label{th:main}` equilibrium state):
  `Papers.arxiv_2511_19336.ClosedLoopState`, `Papers.arxiv_2511_19336.closedLoopDomain`,
  `Papers.arxiv_2511_19336.closedLoopStep`, `Papers.arxiv_2511_19336.closedLoopEquilibrium`,
  `Papers.arxiv_2511_19336.closedLoopEquilibrium_mem`,
  `Papers.arxiv_2511_19336.closedLoopStep_equilibrium`.
- Section 4.1, `\eqref{eq:BL_not_compact}`, `\eqref{eq:tilde_definitions}`, and Lemma 1
  (`\label{lemma:bl}` domain
  `\mathcal{S}` and update `\tilde{\xi}^+`): `Papers.arxiv_2511_19336.BoundaryLayerError`,
  `Papers.arxiv_2511_19336.boundaryLayerNextXiRaw`, `Papers.arxiv_2511_19336.tildeFast`,
  `Papers.arxiv_2511_19336.tildeMPC`, `Papers.arxiv_2511_19336.deltaXiEq`,
  `Papers.arxiv_2511_19336.boundaryLayerNextXi`, `Papers.arxiv_2511_19336.boundaryLayerSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_19336

/-! ### 1. Canonical Euclidean state and error-coordinate carriers -/

/-- Full closed-loop state `(x, ξ, z) ∈ ℝⁿ × ℝᵖ × ℝ^{Tm}` equipped with the Euclidean `ℓ₂`
product norm (`‖w‖² = ‖x‖² + ‖ξ‖² + ‖z‖²`). -/
abbrev ClosedLoopState (n p T m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (T * m))))

/-- Boundary-layer error state `(ξ̃, z̃) ∈ ℝᵖ × ℝ^{Tm}` equipped with the Euclidean `ℓ₂` product
norm (`‖e‖² = ‖ξ̃‖² + ‖z̃‖²`). -/
abbrev BoundaryLayerError (p T m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (T * m)))

section Carriers

variable {n p T m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin p))
  (z : EuclideanSpace ℝ (Fin (T * m))) (w w₁ w₂ : ClosedLoopState n p T m)

/-- Construct a `ClosedLoopState` from slow plant state `x`, fast plant state `ξ`, and optimizer
state `z`. -/
noncomputable def mkClosedLoopState : ClosedLoopState n p T m :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (ξ, z))

/-- Definitional equality for `Papers.arxiv_2511_19336.mkClosedLoopState`. -/
theorem mkClosedLoopState_def :
    mkClosedLoopState x ξ z = WithLp.toLp 2 (x, WithLp.toLp 2 (ξ, z)) := rfl

/-- Slow plant state component `x` of a `ClosedLoopState`. -/
def clSlow : EuclideanSpace ℝ (Fin n) := (WithLp.ofLp w).1

/-- Definitional equality for `Papers.arxiv_2511_19336.clSlow`. -/
theorem clSlow_def : clSlow w = (WithLp.ofLp w).1 := rfl

/-- Fast plant state component `ξ` of a `ClosedLoopState`. -/
def clFast : EuclideanSpace ℝ (Fin p) := (WithLp.ofLp (WithLp.ofLp w).2).1

/-- Definitional equality for `Papers.arxiv_2511_19336.clFast`. -/
theorem clFast_def : clFast w = (WithLp.ofLp (WithLp.ofLp w).2).1 := rfl

/-- Suboptimal MPC optimizer state component `z` of a `ClosedLoopState`. -/
def clOpt : EuclideanSpace ℝ (Fin (T * m)) := (WithLp.ofLp (WithLp.ofLp w).2).2

/-- Definitional equality for `Papers.arxiv_2511_19336.clOpt`. -/
theorem clOpt_def : clOpt w = (WithLp.ofLp (WithLp.ofLp w).2).2 := rfl

@[simp] theorem clSlow_mkClosedLoopState : clSlow (mkClosedLoopState x ξ z) = x := rfl

@[simp] theorem clFast_mkClosedLoopState : clFast (mkClosedLoopState x ξ z) = ξ := rfl

@[simp] theorem clOpt_mkClosedLoopState : clOpt (mkClosedLoopState x ξ z) = z := rfl

@[simp] theorem mkClosedLoopState_eta : mkClosedLoopState (clSlow w) (clFast w) (clOpt w) = w := rfl

@[simp]
theorem mkClosedLoopState_zero :
    mkClosedLoopState (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin p))
      (0 : EuclideanSpace ℝ (Fin (T * m))) = 0 := rfl

/-- Squared Euclidean norm decomposition `‖w‖² = ‖clSlow w‖² + ‖clFast w‖² + ‖clOpt w‖²` on
`ClosedLoopState`. -/
theorem norm_sq_closedLoopState :
    ‖w‖ ^ 2 = ‖clSlow w‖ ^ 2 + ‖clFast w‖ ^ 2 + ‖clOpt w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖clSlow w‖ ^ 2 + (‖clFast w‖ ^ 2 + ‖clOpt w‖ ^ 2) =
    ‖clSlow w‖ ^ 2 + ‖clFast w‖ ^ 2 + ‖clOpt w‖ ^ 2
  ring

@[simp] theorem clSlow_sub : clSlow (w₁ - w₂) = clSlow w₁ - clSlow w₂ := rfl

@[simp] theorem clFast_sub : clFast (w₁ - w₂) = clFast w₁ - clFast w₂ := rfl

@[simp] theorem clOpt_sub : clOpt (w₁ - w₂) = clOpt w₁ - clOpt w₂ := rfl

/-- Construct a `BoundaryLayerError` vector from fast error `ξt` and optimizer error `zt`. -/
noncomputable def mkBoundaryLayerError (ξt : EuclideanSpace ℝ (Fin p))
    (zt : EuclideanSpace ℝ (Fin (T * m))) : BoundaryLayerError p T m :=
  WithLp.toLp 2 (ξt, zt)

/-- Definitional equality for `Papers.arxiv_2511_19336.mkBoundaryLayerError`. -/
theorem mkBoundaryLayerError_def (ξt : EuclideanSpace ℝ (Fin p))
    (zt : EuclideanSpace ℝ (Fin (T * m))) :
    mkBoundaryLayerError ξt zt = WithLp.toLp 2 (ξt, zt) := rfl

@[simp]
theorem norm_sq_mkBoundaryLayerError (ξt : EuclideanSpace ℝ (Fin p))
    (zt : EuclideanSpace ℝ (Fin (T * m))) :
    ‖mkBoundaryLayerError ξt zt‖ ^ 2 = ‖ξt‖ ^ 2 + ‖zt‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

@[simp]
theorem norm_sq_sub_mkBoundaryLayerError
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin p)) (z₁ z₂ : EuclideanSpace ℝ (Fin (T * m))) :
    ‖mkBoundaryLayerError ξ₁ z₁ - mkBoundaryLayerError ξ₂ z₂‖ ^ 2 =
      ‖ξ₁ - ξ₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- Subset of `ClosedLoopState` whose slow, fast, and optimizer components lie in `X`, `Xi`, and
`Z`, respectively. -/
def closedLoopDomain (X : Set (EuclideanSpace ℝ (Fin n)))
    (Xi : Set (EuclideanSpace ℝ (Fin p))) (Z : Set (EuclideanSpace ℝ (Fin (T * m)))) :
    Set (ClosedLoopState n p T m) :=
  {w | clSlow w ∈ X ∧ clFast w ∈ Xi ∧ clOpt w ∈ Z}

/-- Definitional equality for `Papers.arxiv_2511_19336.closedLoopDomain`. -/
theorem closedLoopDomain_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (Xi : Set (EuclideanSpace ℝ (Fin p))) (Z : Set (EuclideanSpace ℝ (Fin (T * m)))) :
    closedLoopDomain X Xi Z = {w | clSlow w ∈ X ∧ clFast w ∈ Xi ∧ clOpt w ∈ Z} := rfl

end Carriers

@[simp, grind =]
theorem mem_closedLoopDomain_iff {n p T m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Xi : Set (EuclideanSpace ℝ (Fin p))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
    {w : ClosedLoopState n p T m} :
    w ∈ closedLoopDomain X Xi Z ↔ clSlow w ∈ X ∧ clFast w ∈ Xi ∧ clOpt w ∈ Z := Iff.rfl

/-! ### 2. Slow–fast plant and fast-manifold stability assumptions -/

section SlowFastDefs

variable {n p m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p))
  (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (cG : EuclideanSpace ℝ (Fin p) → ℝ)
  (gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (X : Set (EuclideanSpace ℝ (Fin n))) (Xi : Set (EuclideanSpace ℝ (Fin p)))
  (Uset : Set (EuclideanSpace ℝ (Fin m)))

/-- Two-timescale feedback-interconnected discrete-time plant `(f, g)` on `X × Xi × Uset` with
forward invariance of `X` and `Xi` for all `δ > 0`, `δ * Lf`-Lipschitz sensitivity of the slow
update `f` in `(ξ, u)`, and `Lg`-Lipschitz sensitivity of the fast update `g` in `(ξ, u)`
uniformly across `δ ∈ Ioo 0 δbar₁`. -/
def IsSlowFastPlant (δbar₁ Lf Lg : ℝ) : Prop :=
  0 < δbar₁ ∧ 0 < Lf ∧ 0 < Lg ∧
    (∀ x ∈ X, ∀ ξ ∈ Xi, ∀ u ∈ Uset, ∀ δ > 0, f x ξ u δ ∈ X) ∧
    (∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset, ∀ δ > 0, g ξ x u δ ∈ Xi) ∧
    (∀ δ ∈ Ioo 0 δbar₁, ∀ x ∈ X, ∀ ξ₁ ∈ Xi, ∀ ξ₂ ∈ Xi, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
      ‖f x ξ₁ u₁ δ - f x ξ₂ u₂ δ‖ ≤ δ * Lf * (‖ξ₁ - ξ₂‖ + ‖u₁ - u₂‖)) ∧
    (∀ δ ∈ Ioo 0 δbar₁, ∀ ξ₁ ∈ Xi, ∀ ξ₂ ∈ Xi, ∀ x ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
      ‖g ξ₁ x u₁ δ - g ξ₂ x u₂ δ‖ ≤ Lg * ‖ξ₁ - ξ₂‖ + Lg * ‖u₁ - u₂‖)

/-- Definitional equality for `Papers.arxiv_2511_19336.IsSlowFastPlant`. -/
theorem isSlowFastPlant_def (δbar₁ Lf Lg : ℝ) :
    IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg =
      (0 < δbar₁ ∧ 0 < Lf ∧ 0 < Lg ∧
        (∀ x ∈ X, ∀ ξ ∈ Xi, ∀ u ∈ Uset, ∀ δ > 0, f x ξ u δ ∈ X) ∧
        (∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset, ∀ δ > 0, g ξ x u δ ∈ Xi) ∧
        (∀ δ ∈ Ioo 0 δbar₁, ∀ x ∈ X, ∀ ξ₁ ∈ Xi, ∀ ξ₂ ∈ Xi, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
          ‖f x ξ₁ u₁ δ - f x ξ₂ u₂ δ‖ ≤ δ * Lf * (‖ξ₁ - ξ₂‖ + ‖u₁ - u₂‖)) ∧
        (∀ δ ∈ Ioo 0 δbar₁, ∀ ξ₁ ∈ Xi, ∀ ξ₂ ∈ Xi, ∀ x ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
          ‖g ξ₁ x u₁ δ - g ξ₂ x u₂ δ‖ ≤ Lg * ‖ξ₁ - ξ₂‖ + Lg * ‖u₁ - u₂‖)) := rfl

/-- Uniformly globally exponentially stable fast equilibrium manifold `xiEq : X × Uset → Xi` for
the fast plant map `g`: `xiEq` is `Lxi`-Lipschitz in the Euclidean product norm, satisfies the
fixed-point identity `g (xiEq x u) x u δ = xiEq x u` for all `δ > 0`, and admits a smooth Lyapunov
function `cG` with `a₄`-Lipschitz gradient `gradG` satisfying quadratic sandwich bounds `(a₁, a₂)`
and uniform one-step quadratic decrease `a₃` across `δ ∈ Ioo 0 δbar₂`. -/
def HasExpStableFastManifold (Lxi δbar₂ a₁ a₂ a₃ a₄ : ℝ) : Prop :=
  0 ≤ Lxi ∧ 0 < δbar₂ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
    (∀ x ∈ X, ∀ u ∈ Uset, xiEq x u ∈ Xi) ∧
    (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
      ‖xiEq x₁ u₁ - xiEq x₂ u₂‖ ≤ Lxi * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖) ∧
    (∀ x ∈ X, ∀ u ∈ Uset, ∀ δ > 0, g (xiEq x u) x u δ = xiEq x u) ∧
    TauCeti.HasLipschitzGrad a₄ cG gradG ∧
    (∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset,
      a₁ * ‖ξ - xiEq x u‖ ^ 2 ≤ cG (ξ - xiEq x u) ∧
        cG (ξ - xiEq x u) ≤ a₂ * ‖ξ - xiEq x u‖ ^ 2) ∧
    (∀ δ ∈ Ioo 0 δbar₂, ∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset,
      cG (g ξ x u δ - xiEq x u) - cG (ξ - xiEq x u) ≤ -a₃ * ‖ξ - xiEq x u‖ ^ 2)

/-- Definitional equality for `Papers.arxiv_2511_19336.HasExpStableFastManifold`. -/
theorem hasExpStableFastManifold_def (Lxi δbar₂ a₁ a₂ a₃ a₄ : ℝ) :
    HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄ =
      (0 ≤ Lxi ∧ 0 < δbar₂ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
        (∀ x ∈ X, ∀ u ∈ Uset, xiEq x u ∈ Xi) ∧
        (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
          ‖xiEq x₁ u₁ - xiEq x₂ u₂‖ ≤ Lxi * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖) ∧
        (∀ x ∈ X, ∀ u ∈ Uset, ∀ δ > 0, g (xiEq x u) x u δ = xiEq x u) ∧
        TauCeti.HasLipschitzGrad a₄ cG gradG ∧
        (∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset,
          a₁ * ‖ξ - xiEq x u‖ ^ 2 ≤ cG (ξ - xiEq x u) ∧
            cG (ξ - xiEq x u) ≤ a₂ * ‖ξ - xiEq x u‖ ^ 2) ∧
        (∀ δ ∈ Ioo 0 δbar₂, ∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset,
          cG (g ξ x u δ - xiEq x u) - cG (ξ - xiEq x u) ≤ -a₃ * ‖ξ - xiEq x u‖ ^ 2)) := rfl

end SlowFastDefs

section SlowFastLemmas

variable {n p m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {cG : EuclideanSpace ℝ (Fin p) → ℝ}
  {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Xi : Set (EuclideanSpace ℝ (Fin p))}
  {Uset : Set (EuclideanSpace ℝ (Fin m))}
  {δbar₁ Lf Lg Lxi δbar₂ a₁ a₂ a₃ a₄ : ℝ}

@[simp, grind =]
theorem isSlowFastPlant_iff :
    IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg ↔
      0 < δbar₁ ∧ 0 < Lf ∧ 0 < Lg ∧
        (∀ x ∈ X, ∀ ξ ∈ Xi, ∀ u ∈ Uset, ∀ δ > 0, f x ξ u δ ∈ X) ∧
        (∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset, ∀ δ > 0, g ξ x u δ ∈ Xi) ∧
        (∀ δ ∈ Ioo 0 δbar₁, ∀ x ∈ X, ∀ ξ₁ ∈ Xi, ∀ ξ₂ ∈ Xi, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
          ‖f x ξ₁ u₁ δ - f x ξ₂ u₂ δ‖ ≤ δ * Lf * (‖ξ₁ - ξ₂‖ + ‖u₁ - u₂‖)) ∧
        (∀ δ ∈ Ioo 0 δbar₁, ∀ ξ₁ ∈ Xi, ∀ ξ₂ ∈ Xi, ∀ x ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
          ‖g ξ₁ x u₁ δ - g ξ₂ x u₂ δ‖ ≤ Lg * ‖ξ₁ - ξ₂‖ + Lg * ‖u₁ - u₂‖) := Iff.rfl

@[simp, grind =]
theorem hasExpStableFastManifold_iff :
    HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄ ↔
      0 ≤ Lxi ∧ 0 < δbar₂ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
        (∀ x ∈ X, ∀ u ∈ Uset, xiEq x u ∈ Xi) ∧
        (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
          ‖xiEq x₁ u₁ - xiEq x₂ u₂‖ ≤ Lxi * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖) ∧
        (∀ x ∈ X, ∀ u ∈ Uset, ∀ δ > 0, g (xiEq x u) x u δ = xiEq x u) ∧
        TauCeti.HasLipschitzGrad a₄ cG gradG ∧
        (∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset,
          a₁ * ‖ξ - xiEq x u‖ ^ 2 ≤ cG (ξ - xiEq x u) ∧
            cG (ξ - xiEq x u) ≤ a₂ * ‖ξ - xiEq x u‖ ^ 2) ∧
        (∀ δ ∈ Ioo 0 δbar₂, ∀ ξ ∈ Xi, ∀ x ∈ X, ∀ u ∈ Uset,
          cG (g ξ x u δ - xiEq x u) - cG (ξ - xiEq x u) ≤ -a₃ * ‖ξ - xiEq x u‖ ^ 2) := Iff.rfl

/-- Sum-norm Lipschitz bound `‖xiEq x₁ u₁ - xiEq x₂ u₂‖ ≤ Lxi * (‖x₁ - x₂‖ + ‖u₁ - u₂‖)` deduced
from Euclidean product-norm Lipschitz continuity of `xiEq`. -/
theorem HasExpStableFastManifold.norm_xiEq_sub_le_add
    (h : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : u₁ ∈ Uset) (hu₂ : u₂ ∈ Uset) :
    ‖xiEq x₁ u₁ - xiEq x₂ u₂‖ ≤ Lxi * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by
  have hlip := h.2.2.2.2.2.2.2.1 x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂
  have hprod : ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ ≤ ‖x₁ - x₂‖ + ‖u₁ - u₂‖ := by
    have hsq : ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ ^ 2 ≤ (‖x₁ - x₂‖ + ‖u₁ - u₂‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 ≤ (‖x₁ - x₂‖ + ‖u₁ - u₂‖) ^ 2
      nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (u₁ - u₂)]
    exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  exact hlip.trans (mul_le_mul_of_nonneg_left hprod h.1)

/-- For every fixed slow state `x ∈ X`, control input `u ∈ Uset`, and timescale parameter
`δ ∈ Ioo 0 δbar₂`, the equilibrium `xiEq x u` is discrete-time globally exponentially stable in
`Xi` under the frozen-slow fast subsystem map `ξ ↦ g ξ x u δ`. -/
theorem isDiscreteGloballyExpStableIn_fastSubsystem
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ Uset)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δbar₂) :
    Dynamics.IsDiscreteGloballyExpStableIn (fun ξ ↦ g ξ x u δ) Xi (xiEq x u) :=
  Dynamics.isDiscreteGloballyExpStableIn_of_quadratic_lyapunov
    (V := fun ξ ↦ cG (ξ - xiEq x u)) hFast.2.2.1 hFast.2.2.2.1 hFast.2.2.2.2.1
    (fun ξ hξ ↦ hPlant.2.2.2.2.1 ξ hξ x hx u hu δ hδ.1)
    (fun ξ hξ ↦ (hFast.2.2.2.2.2.2.2.2.2.2.1 ξ hξ x hx u hu).1)
    (fun ξ hξ ↦ (hFast.2.2.2.2.2.2.2.2.2.2.1 ξ hξ x hx u hu).2)
    (fun ξ hξ ↦ hFast.2.2.2.2.2.2.2.2.2.2.2 δ hδ ξ hξ x hx u hu)

end SlowFastLemmas

/-! ### 3. Reduced dynamics, finite-horizon MPC problem, projection, and optimizer assumptions -/

/-- Extract the `τ`-th control block `u^τ ∈ ℝᵐ` from a stacked prediction-horizon vector
`z ∈ ℝ^{Tm}` (`τ : Fin T`). -/
noncomputable def horizonBlock {T m : ℕ} (z : EuclideanSpace ℝ (Fin (T * m))) (τ : Fin T) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    z ⟨τ.val * m + i.val, lt_of_lt_of_le
      (lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt _) (Nat.succ_mul τ.val m).symm)
      (Nat.mul_le_mul_right m (Nat.succ_le_of_lt τ.isLt))⟩

/-- Definitional equality for `Papers.arxiv_2511_19336.horizonBlock`. -/
theorem horizonBlock_def {T m : ℕ} (z : EuclideanSpace ℝ (Fin (T * m))) (τ : Fin T) :
    horizonBlock z τ = WithLp.toLp 2 fun i : Fin m ↦
      z ⟨τ.val * m + i.val, lt_of_lt_of_le
        (lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt _) (Nat.succ_mul τ.val m).symm)
        (Nat.mul_le_mul_right m (Nat.succ_le_of_lt τ.isLt))⟩ := rfl

@[simp]
theorem horizonBlock_apply_coord {T m : ℕ} (z : EuclideanSpace ℝ (Fin (T * m))) (τ : Fin T)
    (i : Fin m) :
    horizonBlock z τ i = z ⟨τ.val * m + i.val, lt_of_lt_of_le
      (lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt _) (Nat.succ_mul τ.val m).symm)
      (Nat.mul_le_mul_right m (Nat.succ_le_of_lt τ.isLt))⟩ := rfl

section HorizonProj

variable {T m : ℕ} [NeZero T]

/-- Continuous linear first-input projection extracting the initial control block `u^0 ∈ ℝᵐ` from a
stacked prediction-horizon vector `z ∈ ℝ^{Tm}` for any positive horizon `T` (`[NeZero T]`). -/
noncomputable def horizonProj :
    EuclideanSpace ℝ (Fin (T * m)) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toLinearMap :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin m ↦
        z ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne T)))⟩
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  cont := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin m ↦ ℝ).comp (continuous_pi fun i ↦ ?_)
    exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 fun _ : Fin (T * m) ↦ ℝ)

/-- Definitional equality for `Papers.arxiv_2511_19336.horizonProj` evaluated at `z`. -/
theorem horizonProj_def (z : EuclideanSpace ℝ (Fin (T * m))) :
    horizonProj z = WithLp.toLp 2 fun i : Fin m ↦
      z ⟨i.val, lt_of_lt_of_le i.isLt
        (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne T)))⟩ := rfl

@[simp]
theorem horizonProj_apply_coord (z : EuclideanSpace ℝ (Fin (T * m))) (i : Fin m) :
    horizonProj z i = z ⟨i.val, lt_of_lt_of_le i.isLt
      (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne T)))⟩ := rfl

/-- First-input projection `horizonProj z` coincides with block `0` of `horizonBlock z`. -/
theorem horizonProj_eq_horizonBlock_zero (z : EuclideanSpace ℝ (Fin (T * m))) :
    horizonProj z = horizonBlock z ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩ := by
  ext i
  rw [horizonProj_apply_coord, horizonBlock_apply_coord]
  simp only [Nat.zero_mul, Nat.zero_add]

/-- Nonexpansiveness of the first-input projection: `‖horizonProj z‖ ≤ ‖z‖` in Euclidean norm. -/
theorem norm_horizonProj_le (z : EuclideanSpace ℝ (Fin (T * m))) :
    ‖horizonProj z‖ ≤ ‖z‖ := by
  have hsq : ‖horizonProj z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    let emb : Fin m ↪ Fin (T * m) :=
      { toFun := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne T)))⟩
        inj' := fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij) }
    calc
      ∑ i : Fin m, (horizonProj z i) ^ 2 = ∑ i ∈ Finset.univ.map emb, (z i) ^ 2 := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ j : Fin (T * m), (z j) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (z j)
  exact le_of_sq_le_sq hsq (norm_nonneg z)

/-- 1-Lipschitz bound `‖horizonProj z₁ - horizonProj z₂‖ ≤ ‖z₁ - z₂‖` in Euclidean norm. -/
theorem norm_horizonProj_sub_le (z₁ z₂ : EuclideanSpace ℝ (Fin (T * m))) :
    ‖horizonProj z₁ - horizonProj z₂‖ ≤ ‖z₁ - z₂‖ := by
  rw [← map_sub]; exact norm_horizonProj_le (z₁ - z₂)

end HorizonProj

section ReducedMPC

variable {n p T m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))

/-- Reduced-order slow dynamics map `f_R(x, u, δ) := f(x, ξ^{\mathrm{eq}}(x, u), u, δ)` obtained by
evaluating `f` on the fast equilibrium manifold `xiEq`. -/
def reducedMap (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  f x (xiEq x u) u δ

/-- Definitional equality for `Papers.arxiv_2511_19336.reducedMap`. -/
theorem reducedMap_def (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    reducedMap f xiEq x u δ = f x (xiEq x u) u δ := rfl

@[simp]
theorem reducedMap_apply (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    reducedMap f xiEq x u δ = f x (xiEq x u) u δ := rfl

/-- Predicted reduced-order state trajectory `τ ↦ x^τ` starting from `x₀` under stacked input
sequence `z ∈ ℝ^{Tm}` and optimizer sampling parameter `δMPC` for steps `0 ≤ τ ≤ T` (held constant
past `T`). -/
noncomputable def reducedRollout (δMPC : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (T * m))) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | τ + 1 =>
    if hτ : τ < T then
      reducedMap f xiEq (reducedRollout δMPC x₀ z τ) (horizonBlock z ⟨τ, hτ⟩) δMPC
    else
      reducedRollout δMPC x₀ z τ

/-- Initial state of `Papers.arxiv_2511_19336.reducedRollout` at step `0`. -/
@[simp]
theorem reducedRollout_zero (δMPC : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (T * m))) :
    reducedRollout f xiEq δMPC x₀ z 0 = x₀ := rfl

/-- One-step recurrence for `Papers.arxiv_2511_19336.reducedRollout` at step `τ + 1`. -/
@[simp]
theorem reducedRollout_succ (δMPC : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (T * m))) (τ : ℕ) :
    reducedRollout f xiEq δMPC x₀ z (τ + 1) =
      if hτ : τ < T then
        reducedMap f xiEq (reducedRollout f xiEq δMPC x₀ z τ) (horizonBlock z ⟨τ, hτ⟩) δMPC
      else
        reducedRollout f xiEq δMPC x₀ z τ := rfl

/-- Finite-horizon reduced-order MPC objective
`∑_{τ=0}^{T-1} stageCost(x^τ, u^τ) + termCost(x^T)` along `reducedRollout`. -/
noncomputable def finiteHorizonMPCCost
    (stageCost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (termCost : EuclideanSpace ℝ (Fin n) → ℝ)
    (δMPC : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (T * m))) : ℝ :=
  (∑ τ : Fin T, stageCost (reducedRollout f xiEq δMPC x₀ z τ.val) (horizonBlock z τ)) +
    termCost (reducedRollout f xiEq δMPC x₀ z T)

/-- Definitional equality for `Papers.arxiv_2511_19336.finiteHorizonMPCCost`. -/
theorem finiteHorizonMPCCost_def
    (stageCost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (termCost : EuclideanSpace ℝ (Fin n) → ℝ)
    (δMPC : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (T * m))) :
    finiteHorizonMPCCost f xiEq stageCost termCost δMPC x₀ z =
      (∑ τ : Fin T, stageCost (reducedRollout f xiEq δMPC x₀ z τ.val) (horizonBlock z τ)) +
        termCost (reducedRollout f xiEq δMPC x₀ z T) := rfl

/-- Constraint admissibility predicate for a stacked input sequence `z ∈ ℝ^{Tm}` from initial slow
state `x₀`: stage constraints `u^τ ∈ Uc` and `x^{τ+1} ∈ Xc` for all `τ : Fin T`, together with
terminal constraint `x^T ∈ Xf`. -/
def IsAdmissibleMPCSequence (Uc : Set (EuclideanSpace ℝ (Fin m)))
    (Xc Xf : Set (EuclideanSpace ℝ (Fin n)))
    (δMPC : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (T * m))) : Prop :=
  (∀ τ : Fin T, horizonBlock z τ ∈ Uc ∧ reducedRollout f xiEq δMPC x₀ z (τ.val + 1) ∈ Xc) ∧
    reducedRollout f xiEq δMPC x₀ z T ∈ Xf

/-- Definitional equality for `Papers.arxiv_2511_19336.IsAdmissibleMPCSequence`. -/
theorem isAdmissibleMPCSequence_def (Uc : Set (EuclideanSpace ℝ (Fin m)))
    (Xc Xf : Set (EuclideanSpace ℝ (Fin n)))
    (δMPC : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (T * m))) :
    IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x₀ z =
      ((∀ τ : Fin T,
          horizonBlock z τ ∈ Uc ∧ reducedRollout f xiEq δMPC x₀ z (τ.val + 1) ∈ Xc) ∧
        reducedRollout f xiEq δMPC x₀ z T ∈ Xf) := rfl

/-- Optimality predicate stating that `zStar` maps every slow state `x ∈ X` to the unique strict
minimizer in `Z` of `finiteHorizonMPCCost` among all sequences satisfying
`IsAdmissibleMPCSequence`. -/
def IsOptimalMPCSolution (stageCost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (termCost : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Z : Set (EuclideanSpace ℝ (Fin (T * m))))
    (Uc : Set (EuclideanSpace ℝ (Fin m))) (Xc Xf : Set (EuclideanSpace ℝ (Fin n)))
    (δMPC : ℝ) (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))) : Prop :=
  ∀ x ∈ X, zStar x ∈ Z ∧ IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x (zStar x) ∧
    ∀ z ∈ Z, IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x z → z ≠ zStar x →
      finiteHorizonMPCCost f xiEq stageCost termCost δMPC x (zStar x) <
        finiteHorizonMPCCost f xiEq stageCost termCost δMPC x z

/-- Definitional equality for `Papers.arxiv_2511_19336.IsOptimalMPCSolution`. -/
theorem isOptimalMPCSolution_def
    (stageCost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (termCost : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Z : Set (EuclideanSpace ℝ (Fin (T * m))))
    (Uc : Set (EuclideanSpace ℝ (Fin m))) (Xc Xf : Set (EuclideanSpace ℝ (Fin n)))
    (δMPC : ℝ) (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))) :
    IsOptimalMPCSolution f xiEq stageCost termCost X Z Uc Xc Xf δMPC zStar =
      (∀ x ∈ X, zStar x ∈ Z ∧ IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x (zStar x) ∧
        ∀ z ∈ Z, IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x z → z ≠ zStar x →
          finiteHorizonMPCCost f xiEq stageCost termCost δMPC x (zStar x) <
            finiteHorizonMPCCost f xiEq stageCost termCost δMPC x z) := rfl

end ReducedMPC

section ReducedMPCIff

variable {n p T m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {stageCost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
  {termCost : EuclideanSpace ℝ (Fin n) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
  {Uc : Set (EuclideanSpace ℝ (Fin m))} {Xc Xf : Set (EuclideanSpace ℝ (Fin n))}
  {δMPC : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}

@[simp, grind =]
theorem isAdmissibleMPCSequence_iff :
    IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x₀ z ↔
      (∀ τ : Fin T,
        horizonBlock z τ ∈ Uc ∧ reducedRollout f xiEq δMPC x₀ z (τ.val + 1) ∈ Xc) ∧
        reducedRollout f xiEq δMPC x₀ z T ∈ Xf := Iff.rfl

@[simp, grind =]
theorem isOptimalMPCSolution_iff :
    IsOptimalMPCSolution f xiEq stageCost termCost X Z Uc Xc Xf δMPC zStar ↔
      ∀ x ∈ X, zStar x ∈ Z ∧ IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x (zStar x) ∧
        ∀ z ∈ Z, IsAdmissibleMPCSequence f xiEq Uc Xc Xf δMPC x z → z ≠ zStar x →
          finiteHorizonMPCCost f xiEq stageCost termCost δMPC x (zStar x) <
            finiteHorizonMPCCost f xiEq stageCost termCost δMPC x z := Iff.rfl

end ReducedMPCIff

section OptimizerAndReducedDefs

variable {n p T m : ℕ} [NeZero T]
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m)))
  (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m)))
  (cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ)
  (gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m)))
  (W : EuclideanSpace ℝ (Fin n) → ℝ)
  (gradW : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (X : Set (EuclideanSpace ℝ (Fin n))) (Z : Set (EuclideanSpace ℝ (Fin (T * m))))
  (Uset : Set (EuclideanSpace ℝ (Fin m))) (xStar : EuclideanSpace ℝ (Fin n))

/-- Uniformly globally exponentially stable suboptimal MPC update map `A : Z × X → Z` with
projected control values in `Uset`, fixed point `zStar x ∈ Z` for each `x ∈ X`, and a globally
nonnegative smooth Lyapunov function `cL` with `b₄`-Lipschitz gradient `gradL` satisfying quadratic
sandwich bounds `(b₁, b₂)` and one-step quadratic decrease `b₃` on `Z × X`. -/
def HasExpStableSuboptimalOptimizer (b₁ b₂ b₃ b₄ : ℝ) : Prop :=
  0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
    (∀ z ∈ Z, ∀ x ∈ X, A z x ∈ Z) ∧ (∀ z ∈ Z, horizonProj z ∈ Uset) ∧
    (∀ x ∈ X, zStar x ∈ Z) ∧ (∀ x ∈ X, zStar x = A (zStar x) x) ∧
    (∀ z : EuclideanSpace ℝ (Fin (T * m)), 0 ≤ cL z) ∧ TauCeti.HasLipschitzGrad b₄ cL gradL ∧
    (∀ z ∈ Z, ∀ x ∈ X,
      b₁ * ‖z - zStar x‖ ^ 2 ≤ cL (z - zStar x) ∧ cL (z - zStar x) ≤ b₂ * ‖z - zStar x‖ ^ 2) ∧
    (∀ z ∈ Z, ∀ x ∈ X, cL (A z x - zStar x) - cL (z - zStar x) ≤ -b₃ * ‖z - zStar x‖ ^ 2)

/-- Definitional equality for `Papers.arxiv_2511_19336.HasExpStableSuboptimalOptimizer`. -/
theorem hasExpStableSuboptimalOptimizer_def (b₁ b₂ b₃ b₄ : ℝ) :
    HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄ =
      (0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
        (∀ z ∈ Z, ∀ x ∈ X, A z x ∈ Z) ∧ (∀ z ∈ Z, horizonProj z ∈ Uset) ∧
        (∀ x ∈ X, zStar x ∈ Z) ∧ (∀ x ∈ X, zStar x = A (zStar x) x) ∧
        (∀ z : EuclideanSpace ℝ (Fin (T * m)), 0 ≤ cL z) ∧ TauCeti.HasLipschitzGrad b₄ cL gradL ∧
        (∀ z ∈ Z, ∀ x ∈ X,
          b₁ * ‖z - zStar x‖ ^ 2 ≤ cL (z - zStar x) ∧ cL (z - zStar x) ≤ b₂ * ‖z - zStar x‖ ^ 2) ∧
        (∀ z ∈ Z, ∀ x ∈ X,
          cL (A z x - zStar x) - cL (z - zStar x) ≤ -b₃ * ‖z - zStar x‖ ^ 2)) := rfl

/-- Exponential stability of `xStar ∈ X` for the reduced-order closed-loop map
`x ↦ reducedMap f xiEq x (horizonProj (zStar x)) δ` across `δ ∈ Ioo 0 δbar₃`, certified by a
differentiable Lyapunov function `W` on `X` with `c₄`-Lipschitz gradient `gradW`, quadratic
sandwich bounds `(c₁, c₂)`, `δ * c₃` one-step quadratic decrease, and `δ * LfR` linear drift
bound. -/
def HasExpStableReducedSystem (δbar₃ c₁ c₂ c₃ c₄ LfR : ℝ) : Prop :=
  xStar ∈ X ∧ 0 < δbar₃ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < LfR ∧
    (∀ x ∈ X, HasFDerivAt W (innerSL ℝ (gradW x)) x) ∧
    (∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖gradW x₁ - gradW x₂‖ ≤ c₄ * ‖x₁ - x₂‖) ∧
    (∀ x ∈ X, c₁ * ‖x - xStar‖ ^ 2 ≤ W x ∧ W x ≤ c₂ * ‖x - xStar‖ ^ 2) ∧
    (∀ δ ∈ Ioo 0 δbar₃, ∀ x ∈ X,
      W (reducedMap f xiEq x (horizonProj (zStar x)) δ) - W x ≤ -δ * c₃ * ‖x - xStar‖ ^ 2) ∧
    (∀ δ ∈ Ioo 0 δbar₃, ∀ x ∈ X,
      ‖reducedMap f xiEq x (horizonProj (zStar x)) δ - x‖ ≤ δ * LfR * ‖x - xStar‖)

/-- Definitional equality for `Papers.arxiv_2511_19336.HasExpStableReducedSystem`. -/
theorem hasExpStableReducedSystem_def (δbar₃ c₁ c₂ c₃ c₄ LfR : ℝ) :
    HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR =
      (xStar ∈ X ∧ 0 < δbar₃ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < LfR ∧
        (∀ x ∈ X, HasFDerivAt W (innerSL ℝ (gradW x)) x) ∧
        (∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖gradW x₁ - gradW x₂‖ ≤ c₄ * ‖x₁ - x₂‖) ∧
        (∀ x ∈ X, c₁ * ‖x - xStar‖ ^ 2 ≤ W x ∧ W x ≤ c₂ * ‖x - xStar‖ ^ 2) ∧
        (∀ δ ∈ Ioo 0 δbar₃, ∀ x ∈ X,
          W (reducedMap f xiEq x (horizonProj (zStar x)) δ) - W x ≤ -δ * c₃ * ‖x - xStar‖ ^ 2) ∧
        (∀ δ ∈ Ioo 0 δbar₃, ∀ x ∈ X,
          ‖reducedMap f xiEq x (horizonProj (zStar x)) δ - x‖ ≤ δ * LfR * ‖x - xStar‖)) := rfl

end OptimizerAndReducedDefs

/-! ### 4. Closed-loop dynamics and boundary-layer error coordinates -/

section TildeMPC

variable {n T m : ℕ}
  (A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m)))
  (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m)))
  (zt : EuclideanSpace ℝ (Fin (T * m))) (x : EuclideanSpace ℝ (Fin n))

/-- Shifted optimizer error map `A(zt + zStar x, x) - zStar x` in boundary-layer error
coordinates. -/
def tildeMPC : EuclideanSpace ℝ (Fin (T * m)) := A (zt + zStar x) x - zStar x

/-- Definitional equality for `Papers.arxiv_2511_19336.tildeMPC`. -/
theorem tildeMPC_def : tildeMPC A zStar zt x = A (zt + zStar x) x - zStar x := rfl

@[simp] theorem tildeMPC_apply : tildeMPC A zStar zt x = A (zt + zStar x) x - zStar x := rfl

end TildeMPC

section ClosedLoopAndBoundaryLayer

variable {n p T m : ℕ} [NeZero T]
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p))
  (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m)))
  (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m)))
  (ξt : EuclideanSpace ℝ (Fin p)) (x xStar : EuclideanSpace ℝ (Fin n))
  (zt zt' : EuclideanSpace ℝ (Fin (T * m))) (δ : ℝ) (w : ClosedLoopState n p T m)

/-- One-step update of the interconnected closed-loop system coupling the slow plant `f`, fast
plant `g`, first-input projection `horizonProj`, and suboptimal MPC optimizer `A`. -/
noncomputable def closedLoopStep : ClosedLoopState n p T m :=
  mkClosedLoopState
    (f (clSlow w) (clFast w) (horizonProj (clOpt w)) δ)
    (g (clFast w) (clSlow w) (horizonProj (clOpt w)) δ)
    (A (clOpt w) (clSlow w))

/-- Definitional equality for `Papers.arxiv_2511_19336.closedLoopStep`. -/
theorem closedLoopStep_def :
    closedLoopStep f g A δ w =
      mkClosedLoopState
        (f (clSlow w) (clFast w) (horizonProj (clOpt w)) δ)
        (g (clFast w) (clSlow w) (horizonProj (clOpt w)) δ)
        (A (clOpt w) (clSlow w)) := rfl

/-- Explicit `mkClosedLoopState` representation of `Papers.arxiv_2511_19336.closedLoopStep`. -/
theorem closedLoopStep_eq_mkClosedLoopState :
    closedLoopStep f g A δ w =
      mkClosedLoopState
        (f (clSlow w) (clFast w) (horizonProj (clOpt w)) δ)
        (g (clFast w) (clSlow w) (horizonProj (clOpt w)) δ)
        (A (clOpt w) (clSlow w)) := rfl

@[simp]
theorem clSlow_closedLoopStep :
    clSlow (closedLoopStep f g A δ w) = f (clSlow w) (clFast w) (horizonProj (clOpt w)) δ := rfl

@[simp]
theorem clFast_closedLoopStep :
    clFast (closedLoopStep f g A δ w) = g (clFast w) (clSlow w) (horizonProj (clOpt w)) δ := rfl

@[simp]
theorem clOpt_closedLoopStep : clOpt (closedLoopStep f g A δ w) = A (clOpt w) (clSlow w) := rfl

/-- Composite closed-loop equilibrium state
`(xStar, xiEq xStar (horizonProj (zStar xStar)), zStar xStar)`. -/
noncomputable def closedLoopEquilibrium : ClosedLoopState n p T m :=
  mkClosedLoopState xStar (xiEq xStar (horizonProj (zStar xStar))) (zStar xStar)

/-- Definitional equality for `Papers.arxiv_2511_19336.closedLoopEquilibrium`. -/
theorem closedLoopEquilibrium_def :
    closedLoopEquilibrium xiEq zStar xStar =
      mkClosedLoopState xStar (xiEq xStar (horizonProj (zStar xStar))) (zStar xStar) := rfl

/-- Explicit `mkClosedLoopState` representation of
`Papers.arxiv_2511_19336.closedLoopEquilibrium`. -/
theorem closedLoopEquilibrium_eq_mkClosedLoopState :
    closedLoopEquilibrium xiEq zStar xStar =
      mkClosedLoopState xStar (xiEq xStar (horizonProj (zStar xStar))) (zStar xStar) := rfl

@[simp]
theorem clSlow_closedLoopEquilibrium : clSlow (closedLoopEquilibrium xiEq zStar xStar) = xStar :=
  rfl

@[simp]
theorem clFast_closedLoopEquilibrium :
    clFast (closedLoopEquilibrium xiEq zStar xStar) = xiEq xStar (horizonProj (zStar xStar)) := rfl

@[simp]
theorem clOpt_closedLoopEquilibrium :
    clOpt (closedLoopEquilibrium xiEq zStar xStar) = zStar xStar := rfl

/-- Shifted decoupled fast plant map
`g(ξt + xiEq x (horizonProj (zt + zStar x)), x, horizonProj (zt + zStar x), δ)`
`- xiEq x (horizonProj (zt + zStar x))` in boundary-layer error coordinates. -/
noncomputable def tildeFast : EuclideanSpace ℝ (Fin p) :=
  g (ξt + xiEq x (horizonProj (zt + zStar x))) x (horizonProj (zt + zStar x)) δ -
    xiEq x (horizonProj (zt + zStar x))

/-- Definitional equality for `Papers.arxiv_2511_19336.tildeFast`. -/
theorem tildeFast_def :
    tildeFast g xiEq zStar ξt x zt δ =
      g (ξt + xiEq x (horizonProj (zt + zStar x))) x (horizonProj (zt + zStar x)) δ -
        xiEq x (horizonProj (zt + zStar x)) := rfl

@[simp]
theorem tildeFast_apply :
    tildeFast g xiEq zStar ξt x zt δ =
      g (ξt + xiEq x (horizonProj (zt + zStar x))) x (horizonProj (zt + zStar x)) δ -
        xiEq x (horizonProj (zt + zStar x)) := rfl

/-- Fast-equilibrium shift
`xiEq x (horizonProj (zt + zStar x)) - xiEq x (horizonProj (zt' + zStar x))` between two optimizer
error states `zt` and `zt'` at slow state `x`. -/
noncomputable def deltaXiEq : EuclideanSpace ℝ (Fin p) :=
  xiEq x (horizonProj (zt + zStar x)) - xiEq x (horizonProj (zt' + zStar x))

/-- Definitional equality for `Papers.arxiv_2511_19336.deltaXiEq`. -/
theorem deltaXiEq_def :
    deltaXiEq xiEq zStar x zt zt' =
      xiEq x (horizonProj (zt + zStar x)) - xiEq x (horizonProj (zt' + zStar x)) := rfl

@[simp]
theorem deltaXiEq_apply :
    deltaXiEq xiEq zStar x zt zt' =
      xiEq x (horizonProj (zt + zStar x)) - xiEq x (horizonProj (zt' + zStar x)) := rfl

/-- Unfactored one-step boundary-layer fast error update
`g(ξt + xiEq x (horizonProj (zt + zStar x)), x, horizonProj (zt + zStar x), δ)`
`- xiEq x (horizonProj (A (zt + zStar x) x))` at frozen slow state `x`. -/
noncomputable def boundaryLayerNextXiRaw : EuclideanSpace ℝ (Fin p) :=
  g (ξt + xiEq x (horizonProj (zt + zStar x))) x (horizonProj (zt + zStar x)) δ -
    xiEq x (horizonProj (A (zt + zStar x) x))

/-- Definitional equality for `Papers.arxiv_2511_19336.boundaryLayerNextXiRaw`. -/
theorem boundaryLayerNextXiRaw_def :
    boundaryLayerNextXiRaw g xiEq A zStar ξt x zt δ =
      g (ξt + xiEq x (horizonProj (zt + zStar x))) x (horizonProj (zt + zStar x)) δ -
        xiEq x (horizonProj (A (zt + zStar x) x)) := rfl

@[simp]
theorem boundaryLayerNextXiRaw_apply :
    boundaryLayerNextXiRaw g xiEq A zStar ξt x zt δ =
      g (ξt + xiEq x (horizonProj (zt + zStar x))) x (horizonProj (zt + zStar x)) δ -
        xiEq x (horizonProj (A (zt + zStar x) x)) := rfl

/-- Factored one-step boundary-layer fast error update
`tildeFast g xiEq zStar ξt x zt δ + deltaXiEq xiEq zStar x zt (tildeMPC A zStar zt x)` at frozen
slow state `x`. -/
noncomputable def boundaryLayerNextXi : EuclideanSpace ℝ (Fin p) :=
  tildeFast g xiEq zStar ξt x zt δ + deltaXiEq xiEq zStar x zt (tildeMPC A zStar zt x)

/-- Definitional equality for `Papers.arxiv_2511_19336.boundaryLayerNextXi`. -/
theorem boundaryLayerNextXi_def :
    boundaryLayerNextXi g xiEq A zStar ξt x zt δ =
      tildeFast g xiEq zStar ξt x zt δ + deltaXiEq xiEq zStar x zt (tildeMPC A zStar zt x) := rfl

@[simp]
theorem boundaryLayerNextXi_apply :
    boundaryLayerNextXi g xiEq A zStar ξt x zt δ =
      tildeFast g xiEq zStar ξt x zt δ + deltaXiEq xiEq zStar x zt (tildeMPC A zStar zt x) := rfl

/-- Set of admissible boundary-layer triples `(ξt, x, zt)` satisfying `x ∈ X`,
`ξt + xiEq x (horizonProj (zt + zStar x)) ∈ Xi`, and `zt + zStar x ∈ Z`. -/
def boundaryLayerSet (X : Set (EuclideanSpace ℝ (Fin n))) (Xi : Set (EuclideanSpace ℝ (Fin p)))
    (Z : Set (EuclideanSpace ℝ (Fin (T * m)))) :
    Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin (T * m))) :=
  {q | q.2.1 ∈ X ∧ q.1 + xiEq q.2.1 (horizonProj (q.2.2 + zStar q.2.1)) ∈ Xi ∧
    q.2.2 + zStar q.2.1 ∈ Z}

/-- Definitional equality for `Papers.arxiv_2511_19336.boundaryLayerSet`. -/
theorem boundaryLayerSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (Xi : Set (EuclideanSpace ℝ (Fin p))) (Z : Set (EuclideanSpace ℝ (Fin (T * m)))) :
    boundaryLayerSet xiEq zStar X Xi Z =
      {q | q.2.1 ∈ X ∧ q.1 + xiEq q.2.1 (horizonProj (q.2.2 + zStar q.2.1)) ∈ Xi ∧
        q.2.2 + zStar q.2.1 ∈ Z} := rfl

end ClosedLoopAndBoundaryLayer

section OptimizerAndClosedLoopLemmas

variable {n p T m : ℕ} [NeZero T]
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {cG : EuclideanSpace ℝ (Fin p) → ℝ}
  {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}
  {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
  {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
  {W : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradW : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Xi : Set (EuclideanSpace ℝ (Fin p))}
  {Uset : Set (EuclideanSpace ℝ (Fin m))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
  {ξt : EuclideanSpace ℝ (Fin p)} {x xStar : EuclideanSpace ℝ (Fin n)}
  {zt : EuclideanSpace ℝ (Fin (T * m))}
  {Lxi δbar₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ δbar₃ c₁ c₂ c₃ c₄ LfR : ℝ}

@[simp, grind =]
theorem hasExpStableSuboptimalOptimizer_iff :
    HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄ ↔
      0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
        (∀ z ∈ Z, ∀ x ∈ X, A z x ∈ Z) ∧ (∀ z ∈ Z, horizonProj z ∈ Uset) ∧
        (∀ x ∈ X, zStar x ∈ Z) ∧ (∀ x ∈ X, zStar x = A (zStar x) x) ∧
        (∀ z : EuclideanSpace ℝ (Fin (T * m)), 0 ≤ cL z) ∧ TauCeti.HasLipschitzGrad b₄ cL gradL ∧
        (∀ z ∈ Z, ∀ x ∈ X,
          b₁ * ‖z - zStar x‖ ^ 2 ≤ cL (z - zStar x) ∧ cL (z - zStar x) ≤ b₂ * ‖z - zStar x‖ ^ 2) ∧
        (∀ z ∈ Z, ∀ x ∈ X,
          cL (A z x - zStar x) - cL (z - zStar x) ≤ -b₃ * ‖z - zStar x‖ ^ 2) := Iff.rfl

/-- When `X` is nonempty, global nonnegativity of `cL` combined with `cL 0 ≤ 0` forces Fermat
stationarity `gradL 0 = 0`. -/
theorem HasExpStableSuboptimalOptimizer.gradL_zero
    (h : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hX : X.Nonempty) : gradL 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hcL0 : cL 0 = 0 := by
    have h0 := h.2.2.2.2.2.2.2.2.1 0
    have hupp := (h.2.2.2.2.2.2.2.2.2.2.1 (zStar x₀) (h.2.2.2.2.2.2.1 x₀ hx₀) x₀ hx₀).2
    simp at hupp
    linarith
  exact h.2.2.2.2.2.2.2.2.2.1.grad_eq_zero_of_isMin fun z _ ↦ by
    simpa [hcL0] using h.2.2.2.2.2.2.2.2.1 z

/-- For every fixed slow state `x ∈ X`, the optimal input sequence `zStar x` is discrete-time
globally exponentially stable in `Z` under the suboptimal MPC update map `z ↦ A z x`. -/
theorem isDiscreteGloballyExpStableIn_optimizer
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hx : x ∈ X) :
    Dynamics.IsDiscreteGloballyExpStableIn (fun z ↦ A z x) Z (zStar x) :=
  Dynamics.isDiscreteGloballyExpStableIn_of_quadratic_lyapunov
    (V := fun z ↦ cL (z - zStar x)) hOpt.1 hOpt.2.1 hOpt.2.2.1
    (fun z hz ↦ hOpt.2.2.2.2.1 z hz x hx)
    (fun z hz ↦ (hOpt.2.2.2.2.2.2.2.2.2.2.1 z hz x hx).1)
    (fun z hz ↦ (hOpt.2.2.2.2.2.2.2.2.2.2.1 z hz x hx).2)
    (fun z hz ↦ hOpt.2.2.2.2.2.2.2.2.2.2.2 z hz x hx)

@[simp, grind =]
theorem hasExpStableReducedSystem_iff :
    HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR ↔
      xStar ∈ X ∧ 0 < δbar₃ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < LfR ∧
        (∀ x ∈ X, HasFDerivAt W (innerSL ℝ (gradW x)) x) ∧
        (∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖gradW x₁ - gradW x₂‖ ≤ c₄ * ‖x₁ - x₂‖) ∧
        (∀ x ∈ X, c₁ * ‖x - xStar‖ ^ 2 ≤ W x ∧ W x ≤ c₂ * ‖x - xStar‖ ^ 2) ∧
        (∀ δ ∈ Ioo 0 δbar₃, ∀ x ∈ X,
          W (reducedMap f xiEq x (horizonProj (zStar x)) δ) - W x ≤ -δ * c₃ * ‖x - xStar‖ ^ 2) ∧
        (∀ δ ∈ Ioo 0 δbar₃, ∀ x ∈ X,
          ‖reducedMap f xiEq x (horizonProj (zStar x)) δ - x‖ ≤ δ * LfR * ‖x - xStar‖) := Iff.rfl

@[simp, grind =]
theorem mem_boundaryLayerSet_iff :
    (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z ↔
      x ∈ X ∧ ξt + xiEq x (horizonProj (zt + zStar x)) ∈ Xi ∧ zt + zStar x ∈ Z := Iff.rfl

/-- Under the fast-manifold, suboptimal-optimizer, and reduced-system stability assumptions,
`closedLoopEquilibrium xiEq zStar xStar` belongs to `closedLoopDomain X Xi Z`. -/
theorem closedLoopEquilibrium_mem
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR) :
    closedLoopEquilibrium xiEq zStar xStar ∈ closedLoopDomain X Xi Z := by
  have hx : xStar ∈ X := hRed.1
  have hz : zStar xStar ∈ Z := hOpt.2.2.2.2.2.2.1 xStar hx
  have hu : horizonProj (zStar xStar) ∈ Uset := hOpt.2.2.2.2.2.1 (zStar xStar) hz
  exact ⟨hx, hFast.2.2.2.2.2.2.1 xStar hx _ hu, hz⟩

/-- Under the fast-manifold, suboptimal-optimizer, and reduced-system stability assumptions,
`closedLoopEquilibrium xiEq zStar xStar` is a fixed point of `closedLoopStep f g A δ` for every
`δ ∈ Ioo 0 δbar₃`. -/
theorem closedLoopStep_equilibrium
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δbar₃) :
    closedLoopStep f g A δ (closedLoopEquilibrium xiEq zStar xStar) =
      closedLoopEquilibrium xiEq zStar xStar := by
  have hx : xStar ∈ X := hRed.1
  have hz : zStar xStar ∈ Z := hOpt.2.2.2.2.2.2.1 xStar hx
  have hu : horizonProj (zStar xStar) ∈ Uset := hOpt.2.2.2.2.2.1 (zStar xStar) hz
  have hdrift := hRed.2.2.2.2.2.2.2.2.2.2.2 δ hδ xStar hx
  rw [sub_self, norm_zero, mul_zero] at hdrift
  have hslow : f xStar (xiEq xStar (horizonProj (zStar xStar))) (horizonProj (zStar xStar)) δ =
      xStar := sub_eq_zero.mp (norm_le_zero_iff.mp hdrift)
  have hfast : g (xiEq xStar (horizonProj (zStar xStar))) xStar (horizonProj (zStar xStar)) δ =
      xiEq xStar (horizonProj (zStar xStar)) :=
    hFast.2.2.2.2.2.2.2.2.1 xStar hx (horizonProj (zStar xStar)) hu δ hδ.1
  have hopt : A (zStar xStar) xStar = zStar xStar := (hOpt.2.2.2.2.2.2.2.1 xStar hx).symm
  rw [closedLoopStep_def, clSlow_closedLoopEquilibrium, clFast_closedLoopEquilibrium,
    clOpt_closedLoopEquilibrium, hslow, hfast, hopt, closedLoopEquilibrium_def]

end OptimizerAndClosedLoopLemmas

end Papers.arxiv_2511_19336
