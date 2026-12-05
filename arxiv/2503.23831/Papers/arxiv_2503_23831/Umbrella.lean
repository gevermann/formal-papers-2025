
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Fullana, Alejandro Quirós Rodríguez,
   Vincent Le Chenadec, Taraneh Sayadi, "Adjoint-based optimization of the Rayleigh-Bénard
   instability with melting boundary", arXiv:2503.23831, https://arxiv.org/abs/2503.23831.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23831.ShapeCalculus
public import Papers.arxiv_2503_23831.ForwardProblem
public import Papers.arxiv_2503_23831.AdjointProblem
public import Papers.arxiv_2503_23831.OptimizationControl

/-!
# Adjoint-Based Optimization of the Rayleigh–Bénard Instability with Melting Boundary

Formalization in Lean 4 (`arXiv:2503.23831v1`) of Tomas Fullana, Alejandro Quirós Rodríguez,
Vincent Le Chenadec, and Taraneh Sayadi, *"Adjoint-based optimization of the Rayleigh-Bénard
instability with melting boundary"* (2025), verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- `Papers.«arxiv-2503.23831».ShapeCalculus`: 2D Euclidean differential operators (`grad2`,
  `div2`, `laplacian2`), signed-distance level-set representation (`\eqref{eq:signature}`,
  `\eqref{eq:normal_vector}`), periodic smooth interfaces (`PeriodicCurve2D`,
  `MovingPeriodicCurve2D`), and complete proofs of Appendix A Theorem A
  (`\label{theo:boundary_integral}`), Theorem B (`\label{theo:surface_transport}`), and
  Corollary 1 / Corollary B (`\label{coro:surface_transport}`).
- `Papers.«arxiv-2503.23831».ForwardProblem`: dimensionless parameters (`Pr`, `Ra`, `St`,
  `Ra_eff`, `Ra_c ≈ 1707.76` with subcritical `Ra = 10⁴` and supercritical `Ra = 10⁵` regime
  proofs), the forward Boussinesq–Stefan PDE system (`\eqref{FP}`), the Stefan interface velocity
  equivalence (`\eqref{eq:stefan condition}` ↔ `FP.j`), the 2D first-order upwind CFL convex
  maximum principle (`\eqref{eq:discrete_velo}`), and the Mikula et al. semi-implicit
  signed-distance reinitialization scheme (`\eqref{eq:mikula1}`–`\eqref{eq:mikula7}`) including
  strict diagonal dominance and injectivity.
- `Papers.«arxiv-2503.23831».AdjointProblem`: tracking-type cost functional
  (`\eqref{eq:cost_functional}`), PDE-constrained minimization problem (`\eqref{MP}`), incomplete
  continuous adjoint system (`\eqref{AP}`) freezing the fluid velocity field, and first-variation
  integration-by-parts identities for temperature (`\eqref{eq:LT}`), moving level-set interface
  (`\eqref{eq:Lphi}`), and boundary control gradient (`\eqref{eq:Grad}`).
- `Papers.«arxiv-2503.23831».OptimizationControl`: limited-memory BFGS (`Algorithm \ref{alg:LBFGS}`)
  rank-two inverse-Hessian update, secant equation, symmetry and positive-definiteness preservation,
  strict descent direction theorem, stopping criteria, and the two upper-boundary cooling actuator
  parametrizations (`\eqref{eq:basis1}`, `\eqref{eq:basis2}`) with Case 1 and Case 2 benchmark
  bounds.

## Scope

All analytical derivations, PDE/interface formulations, finite-difference scheme properties,
continuous adjoint variations, L-BFGS curvature updates, and actuator parametrizations from
Sections 2–4 and Appendix A of `arXiv:2503.23831v1` are formalized without `sorry` or custom
axioms. Numerical PDE simulation trajectories and empirical figures in Section 4 (`Ra = 10⁴` and
`Ra = 10⁵` Basilisk / Quadtree runs) are outside the scope of deductive proof; the analytical
benchmark regime bounds and actuator target formulas from Section 4 are proved directly.
-/

@[expose] public section

namespace Papers.arxiv_2503_23831

/-- End-to-end structural summary connecting the main analytical pillars of `arXiv:2503.23831v1`:
1. Moving-curve transport identity (`\label{theo:surface_transport}`),
2. Stefan normal-velocity equivalence (`\eqref{eq:stefan condition}` ↔ `FP.j`), and
3. BFGS inverse-Hessian strict descent under the secant curvature condition
   (`Algorithm \ref{alg:LBFGS}`). -/
theorem rayleigh_benard_melting_adjoint_summary :
    (∀ {b : ℝ} (γ : MovingPeriodicCurve2D b) {f : ℝ → Vec2 → ℝ},
      ContDiff ℝ 1 (Function.uncurry f) →
      ∀ t : ℝ,
        HasDerivAt
          (fun s ↦ ∫ η in (0 : ℝ)..b, f s (γ.pos s η) * ‖deriv (γ.pos s) η‖)
          (∫ η in (0 : ℝ)..b,
            (materialTimeDeriv γ f t η +
              f t (γ.pos t η) * γ.tangentialDivVelocity t η) *
              ‖deriv (γ.pos t) η‖) t) ∧
    (∀ {φ T_S T_L : Vec2 → ℝ} {x : Vec2} {φ_t v : ℝ},
      grad2 φ x ≠ 0 →
      v = normalGradJump φ T_S T_L x →
      (φ_t + v * ‖grad2 φ x‖ = 0 ↔
        φ_t = -inner ℝ (grad2 T_S x - grad2 T_L x) (grad2 φ x))) ∧
    (∀ {d : ℕ} {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)},
      (∀ v ≠ 0, 0 < inner ℝ (H v) v) →
      ∀ {s y : EuclideanSpace ℝ (Fin d)}, 0 < inner ℝ s y →
      ∀ {g : EuclideanSpace ℝ (Fin d)}, g ≠ 0 →
        inner ℝ g (bfgsSearchDirection (bfgsInverseUpdate H s y) g) < 0) :=
  ⟨fun γ _ hf t ↦ hasDerivAt_movingCurveIntegral γ hf t,
   fun hφ hv ↦ stefan_normal_velocity_equiv hφ hv,
   fun hH _ _ hsy _ hg ↦ bfgsInverseUpdate_descent hH hsy hg⟩

/-- Complete Appendix A shape-calculus summary: Theorem A
(`hasDerivAt_curveIntegral_normalPerturbation`), Theorem B
(`hasDerivAt_movingCurveIntegral`), and Corollary 1 / Corollary B
(`integral_movingCurve_ibp`). -/
theorem appendixA_shape_calculus_summary :
    (∀ {b : ℝ} (γ : PeriodicCurve2D b) {φ δφ f : Vec2 → ℝ},
      ContDiff ℝ 2 φ →
      (∀ ξ, grad2 φ (γ.pos ξ) ≠ 0) →
      (∀ ξ, inner ℝ (unitTangent γ ξ) (unitNormal φ (γ.pos ξ)) = 0) →
      ContDiff ℝ 1 δφ →
      ContDiff ℝ 1 f →
      let n : ℝ → Vec2 := fun ξ ↦ unitNormal φ (γ.pos ξ)
      let η : ℝ → ℝ := fun ξ ↦ -(δφ (γ.pos ξ) / ‖grad2 φ (γ.pos ξ)‖)
      let γ_pert : ℝ → ℝ → Vec2 := fun lam ξ ↦ γ.pos ξ + lam • (η ξ • n ξ)
      HasDerivAt
        (fun lam ↦ ∫ ξ in (0 : ℝ)..b, f (γ_pert lam ξ) * ‖deriv (γ_pert lam) ξ‖)
        (-∫ ξ in (0 : ℝ)..b,
          (δφ (γ.pos ξ) / ‖grad2 φ (γ.pos ξ)‖) *
            (normalDeriv φ f (γ.pos ξ) + f (γ.pos ξ) * meanCurvature γ n ξ) *
            ‖deriv γ.pos ξ‖)
        0) ∧
    (∀ {b : ℝ} (γ : MovingPeriodicCurve2D b) {f : ℝ → Vec2 → ℝ},
      ContDiff ℝ 1 (Function.uncurry f) →
      ∀ t : ℝ,
        HasDerivAt
          (fun s ↦ ∫ η in (0 : ℝ)..b, f s (γ.pos s η) * ‖deriv (γ.pos s) η‖)
          (∫ η in (0 : ℝ)..b,
            (materialTimeDeriv γ f t η +
              f t (γ.pos t η) * γ.tangentialDivVelocity t η) *
              ‖deriv (γ.pos t) η‖) t) ∧
    (∀ {b T : ℝ} (γ : MovingPeriodicCurve2D b) {ghat hhat : ℝ → Vec2 → ℝ},
      ContDiff ℝ 1 (Function.uncurry ghat) →
      ContDiff ℝ 1 (Function.uncurry hhat) →
      (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b,
        ghat t (γ.pos t ξ) * deriv (fun s ↦ hhat s (γ.pos t ξ)) t * ‖deriv (γ.pos t) ξ‖) =
        (∫ ξ in (0 : ℝ)..b, ghat T (γ.pos T ξ) * hhat T (γ.pos T ξ) * ‖deriv (γ.pos T) ξ‖) -
        (∫ ξ in (0 : ℝ)..b, ghat 0 (γ.pos 0 ξ) * hhat 0 (γ.pos 0 ξ) * ‖deriv (γ.pos 0) ξ‖) -
        (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b,
          (deriv (fun s ↦ ghat s (γ.pos t ξ)) t * hhat t (γ.pos t ξ) +
            inner ℝ (γ.velocity t ξ) (grad2 (fun x ↦ ghat t x * hhat t x) (γ.pos t ξ)) +
            ghat t (γ.pos t ξ) * hhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
            ‖deriv (γ.pos t) ξ‖)) :=
  ⟨fun γ _ _ _ hφ_diff hφ_grad hφ_orth hδφ_diff hf_diff ↦
      hasDerivAt_curveIntegral_normalPerturbation γ hφ_diff hφ_grad hφ_orth hδφ_diff hf_diff,
   fun γ _ hf t ↦ hasDerivAt_movingCurveIntegral γ hf t,
   fun γ _ _ hg hh ↦ integral_movingCurve_ibp γ hg hh⟩

end Papers.arxiv_2503_23831
