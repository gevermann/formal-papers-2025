module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, David
   González-Sánchez, "A first-order condition for discrete-time distribution steering",
   arXiv:2508.21026, https://arxiv.org/abs/2508.21026. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21026.SyntheticGradient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Example 2.4.1: Transporting a Gaussian

This module formalizes the dynamics, target map, synthetic gradient, and closed-form projected
gradient descent convergence for the one-step Gaussian transport example from Section 2.4.1 of
Corella and González-Sánchez (arXiv:2508.21026).

## Main declarations

- `Papers.arxiv_2508_21026.gaussianTransportDrift`,
  `Papers.arxiv_2508_21026.gaussianTransportCtrlVec`,
  `Papers.arxiv_2508_21026.gaussianTransportDyn`,
  `Papers.arxiv_2508_21026.gaussianTransportTarget`,
  `Papers.arxiv_2508_21026.gaussianTransportIterate`,
  `Papers.arxiv_2508_21026.gaussianTransportOptPolicy`: dynamics, target map, closed-form
  synthetic gradient descent iterates, and exact optimal policy for Example 2.4.1.
- `Papers.arxiv_2508_21026.gaussianTransportCtrlVec_norm_sq_bounds`,
  `Papers.arxiv_2508_21026.gaussianTransport_proposition2_1_hyps`,
  `Papers.arxiv_2508_21026.gaussianTransport_partialU`,
  `Papers.arxiv_2508_21026.gaussianTransport_syntheticGradient_ae`,
  `Papers.arxiv_2508_21026.gaussianTransport_gd_ae_eq_iterate`,
  `Papers.arxiv_2508_21026.gaussianTransportIterate_closedForm`,
  `Papers.arxiv_2508_21026.gaussianTransportIterate_tendsto`,
  `Papers.arxiv_2508_21026.gaussianTransport_gd_tendsto_ae`: feasibility, synthetic gradient,
  closed-form recursion, and convergence for `0 < α < 2 / 5`.

## Source correspondence

- Section 2.4.1 ("Transporting a Gaussian"): `gaussianTransportDrift`,
  `gaussianTransportCtrlVec`, `gaussianTransportDyn`, `gaussianTransportTarget`,
  `gaussianTransport_syntheticGradient_ae`, `gaussianTransportIterate`,
  `gaussianTransport_gd_ae_eq_iterate`, `gaussianTransportIterate_closedForm`,
  `gaussianTransportIterate_tendsto`, `gaussianTransport_gd_tendsto_ae`,
  `gaussianTransportOptPolicy`.

## Formalization Notes

- Minor notation typos in Section 2.4.1 (`pafa.tex` lines 307 and 340 write $m \in \mathbb{R}^d$
  for $m \in \mathbb{R}^2$ and $\mu$ for $m$); formalized consistently on
  `EuclideanSpace ℝ (Fin 2)`.
- Convergence in `pafa.tex` line 337 states $\alpha < 2/5$, tacitly requiring $0 < \alpha$.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2508_21026

/-! ### Auxiliary Euclidean Basis and Coordinate Helpers -/

section Helpers

private noncomputable def basisTwo (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

private noncomputable def coordTwo (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerSL ℝ (basisTwo i)

private noncomputable def basisOneZero : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.basisFun (Fin 1) ℝ 0

private noncomputable def coordOneZero : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  innerSL ℝ basisOneZero

private lemma coordTwo_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordTwo i x = x i :=
  EuclideanSpace.basisFun_inner (Fin 2) ℝ x i

private lemma coordOneZero_apply (u : EuclideanSpace ℝ (Fin 1)) : coordOneZero u = u 0 :=
  EuclideanSpace.basisFun_inner (Fin 1) ℝ u 0

private lemma basisTwo_apply (i j : Fin 2) : basisTwo i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [basisTwo, EuclideanSpace.basisFun_apply]

private lemma basisTwo_norm (i : Fin 2) : ‖basisTwo i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i

private lemma eucl1_eq_basis_smul (u : EuclideanSpace ℝ (Fin 1)) :
    u = (u 0) • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  ext i
  fin_cases i
  simp [EuclideanSpace.basisFun_apply]

private lemma eucl1_norm_eq_abs (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

end Helpers

/-! ### Example 2.4.1: Definitions and Closed-Form Convergence -/

section GaussianTransport

/-- Nonlinear drift vector field $f(x) = (\sin x_0, -\sin x_1)^\top$ in Example 2.4.1. -/
noncomputable def gaussianTransportDrift (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.sin (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (-Real.sin (x 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `gaussianTransportDrift`. -/
theorem gaussianTransportDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportDrift x =
      Real.sin (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (-Real.sin (x 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  rfl

/-- First coordinate of `gaussianTransportDrift`. -/
@[simp, grind =]
lemma gaussianTransportDrift_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportDrift x 0 = Real.sin (x 0) := by
  simp [gaussianTransportDrift_def, EuclideanSpace.basisFun_apply]

/-- Second coordinate of `gaussianTransportDrift`. -/
@[simp, grind =]
lemma gaussianTransportDrift_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportDrift x 1 = -Real.sin (x 1) := by
  simp [gaussianTransportDrift_def, EuclideanSpace.basisFun_apply]

/-- Control vector field $G(x) = (1, 1 + \cos x_0)^\top$ in Example 2.4.1. -/
noncomputable def gaussianTransportCtrlVec (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (1 + Real.cos (x 0)) • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `gaussianTransportCtrlVec`. -/
theorem gaussianTransportCtrlVec_def (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportCtrlVec x =
      (1 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (1 + Real.cos (x 0)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  rfl

/-- First coordinate of `gaussianTransportCtrlVec`. -/
@[simp, grind =]
lemma gaussianTransportCtrlVec_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportCtrlVec x 0 = 1 := by
  simp [gaussianTransportCtrlVec_def, EuclideanSpace.basisFun_apply]

/-- Second coordinate of `gaussianTransportCtrlVec`. -/
@[simp, grind =]
lemma gaussianTransportCtrlVec_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportCtrlVec x 1 = 1 + Real.cos (x 0) := by
  simp [gaussianTransportCtrlVec_def, EuclideanSpace.basisFun_apply]

/-- One-step control-affine transition dynamics
$x_{t+1} = x + f(x) + u_0 G(x)$ in Example 2.4.1. -/
noncomputable def gaussianTransportDyn (_t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  x + gaussianTransportDrift x + (u 0) • gaussianTransportCtrlVec x

/-- Definitional unfolding of `gaussianTransportDyn`. -/
theorem gaussianTransportDyn_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    gaussianTransportDyn t x u =
      x + gaussianTransportDrift x + (u 0) • gaussianTransportCtrlVec x :=
  rfl

/-- First coordinate of `gaussianTransportDyn`. -/
@[simp, grind =]
lemma gaussianTransportDyn_apply_zero (t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    gaussianTransportDyn t x u 0 = x 0 + Real.sin (x 0) + u 0 := by
  simp [gaussianTransportDyn_def]

/-- Second coordinate of `gaussianTransportDyn`. -/
@[simp, grind =]
lemma gaussianTransportDyn_apply_one (t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    gaussianTransportDyn t x u 1 =
      x 1 - Real.sin (x 1) + u 0 * (1 + Real.cos (x 0)) := by
  simp [gaussianTransportDyn_def, sub_eq_add_neg]

/-- Target transport map $\mathfrak{t}(x) = x - m$ in Example 2.4.1. -/
def gaussianTransportTarget (m x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - m

/-- Definitional unfolding of `gaussianTransportTarget`. -/
theorem gaussianTransportTarget_def (m x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportTarget m x = x - m :=
  rfl

/-- First coordinate of `gaussianTransportTarget`. -/
@[simp, grind =]
lemma gaussianTransportTarget_apply_zero (m x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportTarget m x 0 = x 0 - m 0 :=
  rfl

/-- Second coordinate of `gaussianTransportTarget`. -/
@[simp, grind =]
lemma gaussianTransportTarget_apply_one (m x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportTarget m x 1 = x 1 - m 1 :=
  rfl

/-- Recursive synthetic gradient descent policy iterates for Example 2.4.1:
$\varphi^{i+1}(x) = \varphi^i(x) - \alpha \, G(x)^\top (f(x) + \varphi^i(x) \cdot G(x) + m)$. -/
noncomputable def gaussianTransportIterate (m : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  Nat.rec φ₀ fun _ prev x ↦
    prev x - α •
      (⟪gaussianTransportCtrlVec x,
          gaussianTransportDrift x + (prev x 0) • gaussianTransportCtrlVec x + m⟫ •
        EuclideanSpace.basisFun (Fin 1) ℝ 0)

/-- Definitional unfolding of `gaussianTransportIterate`. -/
theorem gaussianTransportIterate_def (m : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (i : ℕ) :
    gaussianTransportIterate m α φ₀ i =
      Nat.rec φ₀ (fun _ prev x ↦
        prev x - α •
          (⟪gaussianTransportCtrlVec x,
              gaussianTransportDrift x + (prev x 0) • gaussianTransportCtrlVec x + m⟫ •
            EuclideanSpace.basisFun (Fin 1) ℝ 0)) i :=
  rfl

/-- Initial iterate (`i = 0`) of `gaussianTransportIterate`. -/
@[simp, grind =]
lemma gaussianTransportIterate_zero (m : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) :
    gaussianTransportIterate m α φ₀ 0 = φ₀ :=
  rfl

/-- Step relation (`i + 1`) of `gaussianTransportIterate`. -/
@[simp, grind =]
lemma gaussianTransportIterate_succ (m : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (i : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportIterate m α φ₀ (i + 1) x =
      gaussianTransportIterate m α φ₀ i x - α •
        (⟪gaussianTransportCtrlVec x,
            gaussianTransportDrift x +
              (gaussianTransportIterate m α φ₀ i x 0) • gaussianTransportCtrlVec x + m⟫ •
          EuclideanSpace.basisFun (Fin 1) ℝ 0) :=
  rfl

/-- Exact pointwise optimal policy $\hat{\varphi}(x) = -G(x)^\top (f(x) + m) / |G(x)|^2$
in Example 2.4.1. -/
noncomputable def gaussianTransportOptPolicy (m x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  (-(⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
      ‖gaussianTransportCtrlVec x‖ ^ 2)) •
    EuclideanSpace.basisFun (Fin 1) ℝ 0

/-- Definitional unfolding of `gaussianTransportOptPolicy`. -/
theorem gaussianTransportOptPolicy_def (m x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportOptPolicy m x =
      (-(⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
          ‖gaussianTransportCtrlVec x‖ ^ 2)) •
        EuclideanSpace.basisFun (Fin 1) ℝ 0 :=
  rfl

/-- Coordinate evaluation of `gaussianTransportOptPolicy`. -/
@[simp, grind =]
lemma gaussianTransportOptPolicy_apply_zero (m x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportOptPolicy m x 0 =
      -(⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
        ‖gaussianTransportCtrlVec x‖ ^ 2) := by
  simp [gaussianTransportOptPolicy_def, EuclideanSpace.basisFun_apply]

/-- Squared Euclidean norm of `gaussianTransportCtrlVec x`. -/
theorem gaussianTransportCtrlVec_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gaussianTransportCtrlVec x‖ ^ 2 = 1 + (1 + Real.cos (x 0)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    gaussianTransportCtrlVec_apply_zero, gaussianTransportCtrlVec_apply_one, one_pow]

/-- Uniform squared-norm bounds $1 \le |G(x)|^2 \le 5$ for all $x \in \mathbb{R}^2$. -/
theorem gaussianTransportCtrlVec_norm_sq_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ ‖gaussianTransportCtrlVec x‖ ^ 2 ∧ ‖gaussianTransportCtrlVec x‖ ^ 2 ≤ 5 := by
  rw [gaussianTransportCtrlVec_norm_sq_eq]
  have hcos1 : -1 ≤ Real.cos (x 0) := Real.neg_one_le_cos (x 0)
  have hcos2 : Real.cos (x 0) ≤ 1 := Real.cos_le_one (x 0)
  have hsq_nonneg : 0 ≤ (1 + Real.cos (x 0)) ^ 2 := sq_nonneg _
  have hsq_le : (1 + Real.cos (x 0)) ^ 2 ≤ 4 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the Example 2.4.1 drift vector field `gaussianTransportDrift`. -/
lemma continuous_gaussianTransportDrift : Continuous gaussianTransportDrift := by
  have hfun : gaussianTransportDrift = fun x ↦
      Real.sin (coordTwo 0 x) • basisTwo 0 + (-Real.sin (coordTwo 1 x)) • basisTwo 1 := by
    funext x
    rw [gaussianTransportDrift_def, coordTwo_apply, coordTwo_apply]
    rfl
  rw [hfun]
  exact ((Real.continuous_sin.comp (coordTwo 0).continuous).smul continuous_const).add
    (((Real.continuous_sin.comp (coordTwo 1).continuous).neg).smul continuous_const)

/-- Continuity of the Example 2.4.1 control vector field `gaussianTransportCtrlVec`. -/
lemma continuous_gaussianTransportCtrlVec : Continuous gaussianTransportCtrlVec := by
  have hfun : gaussianTransportCtrlVec = fun x ↦
      (1 : ℝ) • basisTwo 0 + (1 + Real.cos (coordTwo 0 x)) • basisTwo 1 := by
    funext x
    rw [gaussianTransportCtrlVec_def, coordTwo_apply]
    rfl
  rw [hfun]
  exact continuous_const.add
    ((continuous_const.add (Real.continuous_cos.comp (coordTwo 0).continuous)).smul
      continuous_const)

private lemma continuous_gaussianTransportDyn (t : ℕ) :
    Continuous (Function.uncurry (gaussianTransportDyn t)) := by
  have hfun : Function.uncurry (gaussianTransportDyn t) = fun p ↦
      p.1 + gaussianTransportDrift p.1 + (coordOneZero p.2) • gaussianTransportCtrlVec p.1 := by
    funext p
    rw [Function.uncurry_apply_pair, gaussianTransportDyn_def, coordOneZero_apply]
  rw [hfun]
  exact (continuous_fst.add (continuous_gaussianTransportDrift.comp continuous_fst)).add
    (((coordOneZero.continuous).comp continuous_snd).smul
      (continuous_gaussianTransportCtrlVec.comp continuous_fst))

/-- Uniform Euclidean norm bound `‖gaussianTransportDrift x‖ ≤ 2` for all `x ∈ ℝ^2`. -/
lemma gaussianTransportDrift_norm_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gaussianTransportDrift x‖ ≤ 2 := by
  have hsq : ‖gaussianTransportDrift x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      gaussianTransportDrift_apply_zero, gaussianTransportDrift_apply_one, neg_sq]
    nlinarith [Real.sin_sq_le_one (x 0), Real.sin_sq_le_one (x 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Verification of all hypotheses of `exists_finite_steeringCost_policy` for Example 2.4.1
with initial Gaussian law $\mathcal{N}(m, I)$ and horizon $T = 1$. -/
theorem gaussianTransport_proposition2_1_hyps (m : EuclideanSpace ℝ (Fin 2)) :
    let P := ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    IsProbabilityMeasure P ∧ U.Nonempty ∧
      Measurable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 P ∧
      Measurable (gaussianTransportTarget m) ∧
      MemLp (gaussianTransportTarget m) 2 (P.map id) ∧
      (∀ t < 1, ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
        IsCompact {u ∈ U | ‖gaussianTransportDyn t x u‖ ≤ r}) ∧
      (∀ t < 1, Continuous (Function.uncurry (gaussianTransportDyn t))) ∧
      (∀ t < 1, ∃ m_t : ℝ, 0 < m_t ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
        ∃ u ∈ U, ‖gaussianTransportDyn t x u‖ ≤ m_t * (1 + ‖x‖)) := by
  dsimp only
  have hprob : IsProbabilityMeasure
      (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    inferInstance
  have hid_memLp : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have htgt_cont : Continuous (gaussianTransportTarget m) := continuous_id.sub continuous_const
  have htgt_memLp : MemLp (gaussianTransportTarget m) 2
      ((ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)).map id) := by
    rw [Measure.map_id]
    exact hid_memLp.sub (memLp_const m)
  have hcompact : ∀ t < 1, ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      IsCompact {u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) |
        ‖gaussianTransportDyn t x u‖ ≤ r} := by
    intro t _ x r _
    have hcont_u : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ gaussianTransportDyn t x u) :=
      (continuous_gaussianTransportDyn t).comp (continuous_const.prodMk continuous_id)
    have hclosed : IsClosed
        {u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) |
          ‖gaussianTransportDyn t x u‖ ≤ r} := by
      simpa only [Set.mem_univ, true_and] using isClosed_le hcont_u.norm continuous_const
    have hG_norm : 1 ≤ ‖gaussianTransportCtrlVec x‖ := by
      have h1 := (gaussianTransportCtrlVec_norm_sq_bounds x).1
      exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by simpa only [one_pow] using h1)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1))
      (r + ‖x + gaussianTransportDrift x‖)).of_isClosed_subset hclosed fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdyn_norm : ‖gaussianTransportDyn t x u‖ ≤ r := hu.2
    have hsmul_eq : (u 0) • gaussianTransportCtrlVec x =
        gaussianTransportDyn t x u - (x + gaussianTransportDrift x) := by
      rw [gaussianTransportDyn_def]; abel
    have hle1 : ‖u‖ ≤ ‖(u 0) • gaussianTransportCtrlVec x‖ := by
      rw [norm_smul, Real.norm_eq_abs, ← eucl1_norm_eq_abs]
      exact le_mul_of_one_le_right (norm_nonneg u) hG_norm
    have hle2 : ‖(u 0) • gaussianTransportCtrlVec x‖ ≤ r + ‖x + gaussianTransportDrift x‖ := by
      rw [hsmul_eq]
      exact (norm_sub_le _ _).trans (add_le_add hdyn_norm le_rfl)
    exact hle1.trans hle2
  have hgrowth : ∀ t < 1, ∃ m_t : ℝ, 0 < m_t ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ∃ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        ‖gaussianTransportDyn t x u‖ ≤ m_t * (1 + ‖x‖) := by
    intro _ _
    refine ⟨2, by norm_num, fun x ↦ ⟨0, Set.mem_univ _, ?_⟩⟩
    rw [gaussianTransportDyn_def, PiLp.zero_apply, zero_smul, add_zero]
    exact (norm_add_le x (gaussianTransportDrift x)).trans
      (by linarith [gaussianTransportDrift_norm_le x, norm_nonneg x])
  exact ⟨hprob, Set.univ_nonempty, measurable_id, hid_memLp, htgt_cont.measurable, htgt_memLp,
    hcompact, fun t _ ↦ continuous_gaussianTransportDyn t, hgrowth⟩

/-- Explicit formula for `(partialU (gaussianTransportDyn t) x u).adjoint v` at any step `t`. -/
theorem gaussianTransport_partialU_at (t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)) :
    (partialU (gaussianTransportDyn t) x u).adjoint v =
      ⟪gaussianTransportCtrlVec x, v⟫ • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  have hderiv : HasFDerivAt (fun w ↦ gaussianTransportDyn t x w)
      (coordOneZero.smulRight (gaussianTransportCtrlVec x)) u := by
    have heq : (fun w ↦ gaussianTransportDyn t x w) =
        fun w ↦ (x + gaussianTransportDrift x) +
          (coordOneZero.smulRight (gaussianTransportCtrlVec x)) w := by
      funext w
      simp [gaussianTransportDyn_def, coordOneZero_apply]
    rw [heq]
    exact (coordOneZero.smulRight (gaussianTransportCtrlVec x)).hasFDerivAt.const_add _
  have hpU : partialU (gaussianTransportDyn t) x u =
      coordOneZero.smulRight (gaussianTransportCtrlVec x) := by
    rw [partialU_def]
    exact hderiv.fderiv
  rw [hpU]
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.smulRight_apply,
    coordOneZero_apply, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_basisFun_real]
  ring

/-- Explicit adjoint formula `(partialU (gaussianTransportDyn 0) x u).adjoint v =
⟪gaussianTransportCtrlVec x, v⟫ • b0` in Example 2.4.1. -/
theorem gaussianTransport_partialU (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)) :
    (partialU (gaussianTransportDyn 0) x u).adjoint v =
      ⟪gaussianTransportCtrlVec x, v⟫ • EuclideanSpace.basisFun (Fin 1) ℝ 0 :=
  gaussianTransport_partialU_at 0 x u v

private lemma gaussianTransport_syntheticGradient_ae_seq (m : EuclideanSpace ℝ (Fin 2))
    {φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hφ0 : Measurable (φ 0)) :
    ∀ᵐ x ∂(ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      syntheticGradient (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
        1 gaussianTransportDyn id (gaussianTransportTarget m) φ 0 x =
        ⟪gaussianTransportCtrlVec x,
            gaussianTransportDrift x + (φ 0 x 0) • gaussianTransportCtrlVec x + m⟫ •
          EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  have hlam := condAdjointFun_horizon_one_ae
    (P := ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (f := gaussianTransportDyn) (x₀ := id) (tgt := gaussianTransportTarget m) (φ := φ)
    measurable_id (continuous_gaussianTransportDyn 0).measurable hφ0
    (continuous_id.sub continuous_const).measurable
  rw [Measure.map_id] at hlam
  filter_upwards [hlam] with x hx
  rw [syntheticGradient_def, zero_add, hx, gaussianTransport_partialU]
  congr 2
  rw [gaussianTransportDyn_def, gaussianTransportTarget_def]
  abel

/-- Almost-sure synthetic gradient formula in Example 2.4.1:
$[\nabla \mathcal{J}(\varphi)](x) = G(x)^\top (f(x) + \varphi(x) G(x) + m)$
almost everywhere under $\mathcal{N}(m, I)$. -/
theorem gaussianTransport_syntheticGradient_ae (m : EuclideanSpace ℝ (Fin 2))
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)} (hφ : Measurable φ) :
    ∀ᵐ x ∂(ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      syntheticGradient (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
        1 gaussianTransportDyn id (gaussianTransportTarget m) (fun _ ↦ φ) 0 x =
        ⟪gaussianTransportCtrlVec x,
            gaussianTransportDrift x + (φ x 0) • gaussianTransportCtrlVec x + m⟫ •
          EuclideanSpace.basisFun (Fin 1) ℝ 0 :=
  gaussianTransport_syntheticGradient_ae_seq m hφ

/-- Global differentiability of the Example 2.4.1 dynamics `gaussianTransportDyn t`. -/
theorem gaussianTransportDyn_differentiable (t : ℕ) :
    Differentiable ℝ (Function.uncurry (gaussianTransportDyn t)) := by
  have hfun : Function.uncurry (gaussianTransportDyn t) = fun p ↦
      p.1 + (Real.sin (coordTwo 0 p.1) • basisTwo 0 + (-Real.sin (coordTwo 1 p.1)) • basisTwo 1) +
        (coordOneZero p.2) •
          ((1 : ℝ) • basisTwo 0 + (1 + Real.cos (coordTwo 0 p.1)) • basisTwo 1) := by
    funext p
    rw [Function.uncurry_apply_pair, gaussianTransportDyn_def, gaussianTransportDrift_def,
      gaussianTransportCtrlVec_def, coordTwo_apply, coordTwo_apply, coordOneZero_apply]
    rfl
  rw [hfun]
  have hc0 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      coordTwo 0 p.1) := (coordTwo 0).differentiable.comp differentiable_fst
  have hc1 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      coordTwo 1 p.1) := (coordTwo 1).differentiable.comp differentiable_fst
  have hcu : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      coordOneZero p.2) := coordOneZero.differentiable.comp differentiable_snd
  have hdrift : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      Real.sin (coordTwo 0 p.1) • basisTwo 0 + (-Real.sin (coordTwo 1 p.1)) • basisTwo 1) :=
    ((Real.differentiable_sin.comp hc0).smul_const (basisTwo 0)).add
      ((Real.differentiable_sin.comp hc1).neg.smul_const (basisTwo 1))
  have hG : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      (1 : ℝ) • basisTwo 0 + (1 + Real.cos (coordTwo 0 p.1)) • basisTwo 1) :=
    (differentiable_const _).add
      (((differentiable_const (1 : ℝ)).add (Real.differentiable_cos.comp hc0)).smul_const
        (basisTwo 1))
  exact (differentiable_fst.add hdrift).add (hcu.smul hG)

/-- Almost-sure agreement between `projectedGradientDescent` (with unconstrained control set)
and the explicit recursion `gaussianTransportIterate` for every iteration $i \in \mathbb{N}$. -/
theorem gaussianTransport_gd_ae_eq_iterate (m : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    {φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)} (hφ₀ : Measurable φ₀)
    (i : ℕ) :
    ∀ᵐ x ∂(ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      projectedGradientDescent
        (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
        1 Set.univ gaussianTransportDyn id (gaussianTransportTarget m) α (fun _ ↦ φ₀) i 0 x =
        gaussianTransportIterate m α φ₀ i x := by
  let P := ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hφ₀_pol : IsMarkovPolicy (n := 2) (m := 1) 1 Set.univ (fun _ ↦ φ₀) :=
    fun _ _ ↦ ⟨hφ₀, fun _ ↦ Set.mem_univ _⟩
  induction i with
  | zero =>
    rw [projectedGradientDescent_zero, gaussianTransportIterate_zero]
    exact ae_of_all P fun _ ↦ rfl
  | succ i ih =>
    let ψ := projectedGradientDescent P 1 Set.univ gaussianTransportDyn id
      (gaussianTransportTarget m) α (fun _ ↦ φ₀) i
    have hψ_pol : IsMarkovPolicy 1 Set.univ ψ :=
      isMarkovPolicy_projectedGradientDescent P Set.univ_nonempty isClosed_univ convex_univ id
        (gaussianTransportTarget m) α (fun t _ ↦ gaussianTransportDyn_differentiable t) hφ₀_pol i
    have hsg := gaussianTransport_syntheticGradient_ae_seq m (hψ_pol.measurable Nat.zero_lt_one)
    filter_upwards [ih, hsg] with x hx hsg_x
    have hx' : ψ 0 x = gaussianTransportIterate m α φ₀ i x := hx
    rw [projectedGradientDescent_succ, syntheticGradientStep_apply,
      Metric.nearestPointProj_of_mem (Set.mem_univ _), hsg_x]
    dsimp only [ψ, P] at hx' ⊢
    rw [hx', gaussianTransportIterate_succ]

/-- Closed-form expression for the $i$-th iterate `gaussianTransportIterate`:
$\varphi^i(x) = (1 - \alpha |G(x)|^2)^i \varphi^0(x) -
\frac{G(x)^\top (f(x) + m)}{|G(x)|^2} (1 - (1 - \alpha |G(x)|^2)^i)$. -/
theorem gaussianTransportIterate_closedForm (m : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (i : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportIterate m α φ₀ i x =
      ((1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2) ^ i * φ₀ x 0 -
        (⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
          ‖gaussianTransportCtrlVec x‖ ^ 2) *
          (1 - (1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2) ^ i)) •
        EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  let G := gaussianTransportCtrlVec x
  let F := gaussianTransportDrift x + m
  let r := 1 - α * ‖G‖ ^ 2
  let opt := ⟪G, F⟫ / ‖G‖ ^ 2
  have hG_ne : ‖G‖ ^ 2 ≠ 0 := by
    linarith [(gaussianTransportCtrlVec_norm_sq_bounds x).1]
  induction i with
  | zero =>
    rw [gaussianTransportIterate_zero, pow_zero, one_mul, sub_self, mul_zero, sub_zero]
    exact eucl1_eq_basis_smul (φ₀ x)
  | succ i ih =>
    have hcoord : (gaussianTransportIterate m α φ₀ i x) 0 =
        r ^ i * φ₀ x 0 - opt * (1 - r ^ i) := by
      rw [ih]
      simp [EuclideanSpace.basisFun_apply, r, opt, G, F]
    have hinner :
        ⟪gaussianTransportCtrlVec x, gaussianTransportDrift x +
            (gaussianTransportIterate m α φ₀ i x 0) • gaussianTransportCtrlVec x + m⟫ =
          ⟪G, F⟫ + (gaussianTransportIterate m α φ₀ i x 0) * ‖G‖ ^ 2 := by
      have hvec : gaussianTransportDrift x +
          (gaussianTransportIterate m α φ₀ i x 0) • gaussianTransportCtrlVec x + m =
          F + (gaussianTransportIterate m α φ₀ i x 0) • G := by
        dsimp only [F, G]; abel
      change ⟪G, gaussianTransportDrift x +
        (gaussianTransportIterate m α φ₀ i x 0) • G + m⟫ = _
      rw [hvec, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
    rw [gaussianTransportIterate_succ, hinner, hcoord, ih]
    ext k
    fin_cases k
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, Fin.zero_eta, ↓reduceIte, mul_one]
    dsimp only [r, opt, G, F]
    set q := ⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
      ‖gaussianTransportCtrlVec x‖ ^ 2
    set s := 1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2
    have hGF : q * ‖gaussianTransportCtrlVec x‖ ^ 2 =
        ⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ :=
      div_mul_cancel₀ _ hG_ne
    rw [← hGF]
    ring

/-- Coordinate form of `gaussianTransportIterate_closedForm`. -/
lemma gaussianTransportIterate_closedForm_apply_zero (m : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (i : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianTransportIterate m α φ₀ i x 0 =
      (1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2) ^ i * φ₀ x 0 -
        (⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
          ‖gaussianTransportCtrlVec x‖ ^ 2) *
          (1 - (1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2) ^ i) := by
  rw [gaussianTransportIterate_closedForm]
  simp [EuclideanSpace.basisFun_apply]

/-- Contraction bound $|1 - \alpha |G(x)|^2| < 1$ and pointwise convergence
$\varphi^i(x) \to \hat{\varphi}(x)$ for every $0 < \alpha < 2 / 5$ and $x \in \mathbb{R}^2$. -/
theorem gaussianTransportIterate_tendsto (m : EuclideanSpace ℝ (Fin 2)) {α : ℝ}
    (hα0 : 0 < α) (hα5 : α < 2 / 5)
    (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    |1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2| < 1 ∧
      Tendsto (fun i ↦ gaussianTransportIterate m α φ₀ i x) atTop
        (𝓝 (gaussianTransportOptPolicy m x)) := by
  obtain ⟨hG1, hG5⟩ := gaussianTransportCtrlVec_norm_sq_bounds x
  have hlt1 : 1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2 < 1 := by
    have : 0 < α * ‖gaussianTransportCtrlVec x‖ ^ 2 := mul_pos hα0 (by linarith)
    linarith
  have hgt_neg1 : -1 < 1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2 := by
    have : α * ‖gaussianTransportCtrlVec x‖ ^ 2 ≤ α * 5 := mul_le_mul_of_nonneg_left hG5 hα0.le
    linarith
  have habs : |1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2| < 1 := abs_lt.mpr ⟨hgt_neg1, hlt1⟩
  refine ⟨habs, ?_⟩
  have hpow : Tendsto (fun i ↦ (1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  let c : ℝ := ⟪gaussianTransportCtrlVec x, gaussianTransportDrift x + m⟫ /
    ‖gaussianTransportCtrlVec x‖ ^ 2
  have hlim : Tendsto (fun i ↦
      ((1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2) ^ i * φ₀ x 0 -
        c * (1 - (1 - α * ‖gaussianTransportCtrlVec x‖ ^ 2) ^ i)) •
        EuclideanSpace.basisFun (Fin 1) ℝ 0) atTop
      (𝓝 ((0 * φ₀ x 0 - c * (1 - 0)) • EuclideanSpace.basisFun (Fin 1) ℝ 0)) :=
    ((hpow.mul_const (φ₀ x 0)).sub
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow))).smul_const _
  simp_rw [gaussianTransportIterate_closedForm]
  simpa only [zero_mul, sub_zero, mul_one, zero_sub, gaussianTransportOptPolicy_def] using hlim

/-- Almost-sure convergence of `projectedGradientDescent` to `gaussianTransportOptPolicy`
under $\mathcal{N}(m, I)$ for any measurable initial policy $\varphi_0$ and $0 < \alpha < 2/5$. -/
theorem gaussianTransport_gd_tendsto_ae (m : EuclideanSpace ℝ (Fin 2)) {α : ℝ}
    (hα0 : 0 < α) (hα5 : α < 2 / 5)
    {φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)} (hφ₀ : Measurable φ₀) :
    ∀ᵐ x ∂(ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      Tendsto (fun i ↦ projectedGradientDescent
        (ProbabilityTheory.multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ))
        1 Set.univ gaussianTransportDyn id (gaussianTransportTarget m) α (fun _ ↦ φ₀) i 0 x)
        atTop (𝓝 (gaussianTransportOptPolicy m x)) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ gaussianTransport_gd_ae_eq_iterate m α hφ₀ i] with x hx
  simpa only [hx] using (gaussianTransportIterate_tendsto m hα0 hα5 φ₀ x).2

end GaussianTransport

end Papers.arxiv_2508_21026
