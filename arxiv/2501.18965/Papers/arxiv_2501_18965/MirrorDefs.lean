module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Alexander Hägele, Adrien
   Taylor, Umut Simsekli, Francis Bach, "The Surprising Agreement Between Convex Optimization
   Theory and Learning-Rate Scheduling for Large Model Training", arXiv:2501.18965v2,
   https://arxiv.org/abs/2501.18965v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.RegularNorm.Basic
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2501_18965.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Mirror Descent Dual-Norm Bounds, Bregman Potentials, and Trajectories

This module formalizes the foundational definitions and APIs for the stochastic mirror descent
analysis on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), building on `Seminorm`,
`NormedSpace.IsNorm`, and `NormedSpace.dualSeminorm`, from Appendix F
(`\label{sec:app:mirror-descent}`, `appendix.tex:518-543`) of Fabian Schaipp, Alexander Hägele,
Adrien Taylor, Umut Simsekli, and Francis Bach, *The Surprising Agreement Between Convex
Optimization Theory and Learning-Rate Scheduling for Large Model Training* (`arXiv:2501.18965v2`),
under standard Lean axioms.

## Main declarations

- **Dual-norm Cauchy–Schwarz and Young's inequality**:
  `Papers.arxiv_2501_18965.inner_smul_le_strong_convex_young`.
- **Mirror-map Bregman divergence and $C^1$ strongly convex potentials**:
  `Papers.arxiv_2501_18965.mirrorBregmanDiv`,
  `Papers.arxiv_2501_18965.mirrorBregmanDiv_eq_subgradBregmanDiv`,
  `Papers.arxiv_2501_18965.mirrorBregmanDiv_three_point`,
  `Papers.arxiv_2501_18965.IsStronglyConvexMirrorMap`,
  `Papers.arxiv_2501_18965.IsStronglyConvexMirrorMap.comp_linearMap`,
  `Papers.arxiv_2501_18965.IsStronglyConvexMirrorMap.lower_bound`,
  `Papers.arxiv_2501_18965.isStronglyConvexMirrorMap_euclidean_of_strongConvexOn`,
  `Papers.arxiv_2501_18965.isStronglyConvexMirrorMap_half_norm_sq`.
- **Mirror descent step objective, Fermat optimality, and stochastic trajectories**:
  `Papers.arxiv_2501_18965.mirrorStepObjective`,
  `Papers.arxiv_2501_18965.mirror_first_order_optimality`,
  `Papers.arxiv_2501_18965.IsMeasurableWrtMirrorIterate`,
  `Papers.arxiv_2501_18965.IsMirrorDescentTrajectory`,
  `Papers.arxiv_2501_18965.IsUnitSGDTrajectory.toIsMirrorDescentTrajectory`.

## Source correspondence

- Appendix F (`\label{sec:app:mirror-descent}`, `appendix.tex:518-543`):
  - Arbitrary norm, dual norm, and Young inequality: `appendix.tex:525, 565-568`.
  - Bregman divergence $B_\psi$, $\mu$-strong convexity of $C^1$ mirror potential $\psi$, and
    three-point identity (`\eqref{eqn:bregman-three-point}`): `appendix.tex:527-535`.
  - Stochastic mirror descent update (`\eqref{eqn:mirror-update}`) and first-order optimality
    condition (`\eqref{eqn:mirror-opt-cond}`): `appendix.tex:537-543, 553-556`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set BigOperators PaperLib
open scoped InnerProductSpace

namespace Papers.arxiv_2501_18965

/-! ### 1. Dual-Norm Cauchy–Schwarz and Young's Inequality -/

section DualNormAndYoung

/-- **Generalized Cauchy–Schwarz + Young inequality bound**: for any definite seminorm
`N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))`, any $\mu > 0$, $\eta \in \mathbb{R}$, and
$x, y, g \in \mathbb{R}^d$,
$$\langle x - y, \eta g \rangle \le \frac{\mu}{2} N(x - y)^2 +
  \frac{\eta^2}{2\mu} \|g\|_*^2.$$ -/
theorem inner_smul_le_strong_convex_young {d : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : NormedSpace.IsNorm N)
    {μ : ℝ} (hμ : 0 < μ) (x y g : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    ⟪x - y, η • g⟫_ℝ ≤
      (μ / 2) * (N (x - y)) ^ 2 +
        (η ^ 2 / (2 * μ)) * (NormedSpace.dualSeminorm N g) ^ 2 := by
  have hcs : ⟪x - y, η • g⟫_ℝ ≤ |η| * N (x - y) * NormedSpace.dualSeminorm N g := by
    calc ⟪x - y, η • g⟫_ℝ = ⟪η • (x - y), g⟫_ℝ := by
          rw [real_inner_smul_right, real_inner_smul_left]
      _ ≤ |⟪η • (x - y), g⟫_ℝ| := le_abs_self _
      _ ≤ N (η • (x - y)) * NormedSpace.dualSeminorm N g :=
          NormedSpace.abs_inner_le_mul_dualSeminorm hN (η • (x - y)) g
      _ = |η| * N (x - y) * NormedSpace.dualSeminorm N g := by
          rw [map_smul_eq_mul, Real.norm_eq_abs]
  have hyoung : |η| * N (x - y) * NormedSpace.dualSeminorm N g ≤
      (μ / 2) * (N (x - y)) ^ 2 +
        (η ^ 2 / (2 * μ)) * (NormedSpace.dualSeminorm N g) ^ 2 := by
    have hsq : 0 ≤ (μ * N (x - y) - |η| * NormedSpace.dualSeminorm N g) ^ 2 / (2 * μ) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hident :
        (μ / 2) * (N (x - y)) ^ 2 + (η ^ 2 / (2 * μ)) * (NormedSpace.dualSeminorm N g) ^ 2 -
          |η| * N (x - y) * NormedSpace.dualSeminorm N g =
        (μ * N (x - y) - |η| * NormedSpace.dualSeminorm N g) ^ 2 / (2 * μ) := by
      have hμ_ne : μ ≠ 0 := hμ.ne'
      have habs : |η| ^ 2 = η ^ 2 := sq_abs η
      field_simp [hμ_ne]
      linear_combination (NormedSpace.dualSeminorm N g) ^ 2 * habs.symm
    linarith
  exact hcs.trans hyoung

end DualNormAndYoung

/-! ### 2. Bregman Divergence $B_\psi$, $\mu$-Strong Convexity, and Three-Point Identity -/

section MirrorBregmanDivergence

/-- The Bregman divergence
$B_\psi(x, y) := \psi(x) - \psi(y) - \langle x - y, \nabla \psi(y) \rangle$
associated with a mirror potential $\psi : \mathbb{R}^d \to \mathbb{R}$, defined as the
specialization of `Optimization.subgradBregmanDiv` at the gradient $\nabla \psi(y)$. -/
noncomputable def mirrorBregmanDiv {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Optimization.subgradBregmanDiv ψ (gradient ψ y) x y

/-- Definitional unfolding of `mirrorBregmanDiv`. -/
theorem mirrorBregmanDiv_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    mirrorBregmanDiv ψ x y = ψ x - ψ y - ⟪x - y, gradient ψ y⟫_ℝ := by
  rw [mirrorBregmanDiv, Optimization.subgradBregmanDiv_def, real_inner_comm]

/-- Identification of `mirrorBregmanDiv` with `Optimization.subgradBregmanDiv` at the gradient. -/
theorem mirrorBregmanDiv_eq_subgradBregmanDiv {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    mirrorBregmanDiv ψ x y = Optimization.subgradBregmanDiv ψ (gradient ψ y) x y := by rfl

/-- The Bregman divergence $B_\psi(x, x)$ vanishes on the diagonal. -/
@[simp, grind =] theorem mirrorBregmanDiv_self {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mirrorBregmanDiv ψ x x = 0 :=
  Optimization.subgradBregmanDiv_self ψ (gradient ψ x) x

/-- **Bregman three-point identity** (Appendix F, `\eqref{eqn:bregman-three-point}`,
`appendix.tex:533-535`): for any $\psi : \mathbb{R}^d \to \mathbb{R}$ and
$x, y, z \in \mathbb{R}^d$,
$B_\psi(z, x) + B_\psi(x, y) - B_\psi(z, y) =
\langle \nabla \psi(y) - \nabla \psi(x), z - x \rangle$. -/
theorem mirrorBregmanDiv_three_point {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    mirrorBregmanDiv ψ z x + mirrorBregmanDiv ψ x y - mirrorBregmanDiv ψ z y =
      ⟪gradient ψ y - gradient ψ x, z - x⟫_ℝ :=
  Optimization.subgradBregmanDiv_three_point ψ (gradient ψ x) (gradient ψ y) z x y

/-- Three-point rearrangement used in the mirror-descent single-step decomposition:
$$\langle u - x_{t+1}, \nabla \psi(x_{t+1}) - \nabla \psi(x_t) \rangle =
  B_\psi(u, x_t) - B_\psi(u, x_{t+1}) - B_\psi(x_{t+1}, x_t).$$ -/
theorem inner_sub_gradient_eq_mirrorBregmanDiv {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u x_next x_curr : EuclideanSpace ℝ (Fin d)) :
    ⟪u - x_next, gradient ψ x_next - gradient ψ x_curr⟫_ℝ =
      mirrorBregmanDiv ψ u x_curr - mirrorBregmanDiv ψ u x_next -
        mirrorBregmanDiv ψ x_next x_curr := by
  simp only [mirrorBregmanDiv_def, inner_sub_left, inner_sub_right]; ring

/-- A mirror potential $\psi : \mathbb{R}^d \to \mathbb{R}$ is $\mu$-strongly convex with respect
to a seminorm $N$ (Appendix F, `appendix.tex:527-531`) when $\psi$ is continuously differentiable
($C^1$) on $\mathbb{R}^d$ and satisfies the $\mu$-strong convexity inequality with respect to $N$.
The quadratic Bregman lower bound $B_\psi(x, y) \ge \frac{\mu}{2} N(x - y)^2$ is derived as a
theorem (`IsStronglyConvexMirrorMap.lower_bound`). -/
structure IsStronglyConvexMirrorMap {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (μ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 ψ
  stronglyConvex : ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 →
    ψ (a • x + b • y) ≤ a * ψ x + b * ψ y - a * b * (μ / 2) * (N (x - y)) ^ 2

/-- Definitional unfolding of `IsStronglyConvexMirrorMap`. -/
theorem isStronglyConvexMirrorMap_def {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (μ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvexMirrorMap N μ ψ ↔
      ContDiff ℝ 1 ψ ∧
      ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 →
        ψ (a • x + b • y) ≤ a * ψ x + b * ψ y - a * b * (μ / 2) * (N (x - y)) ^ 2 :=
  ⟨fun h ↦ ⟨h.contDiff, h.stronglyConvex⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Precomposing a $\mu$-strongly convex mirror potential $\psi$ with respect to $N$ by a
continuous linear map $L$ yields a $\mu$-strongly convex mirror potential with respect to
$N \circ L$. -/
theorem IsStronglyConvexMirrorMap.comp_linearMap {d : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsStronglyConvexMirrorMap
      (N.comp (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) μ
      (fun x ↦ ψ (L x)) where
  contDiff := hψ.contDiff.comp L.contDiff
  stronglyConvex x y a b ha hb hab := by
    have h := hψ.stronglyConvex (x := L x) (y := L y) ha hb hab
    simpa only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, map_add, map_smul,
      map_sub] using h

/-- Any `IsStronglyConvexMirrorMap` is everywhere Fréchet differentiable. -/
theorem IsStronglyConvexMirrorMap.differentiable {d : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsStronglyConvexMirrorMap N μ ψ) : Differentiable ℝ ψ :=
  hψ.contDiff.differentiable one_ne_zero

/-- Quadratic Bregman lower bound $B_\psi(x, y) \ge \frac{\mu}{2} N(x - y)^2$ derived from
`IsStronglyConvexMirrorMap` for any seminorm $N$. -/
theorem IsStronglyConvexMirrorMap.lower_bound {d : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (x y : EuclideanSpace ℝ (Fin d)) : (μ / 2) * (N (x - y)) ^ 2 ≤ mirrorBregmanDiv ψ x y := by
  by_cases hxy : x = y
  · subst hxy; simp [map_zero N]
  · set v : EuclideanSpace ℝ (Fin d) := x - y
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [mirrorBregmanDiv_def, real_inner_comm]
    have hgoal : ⟪gradient ψ y, v⟫_ℝ + (μ / 2) * (N v) ^ 2 ≤ ψ x - ψ y := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hhf : HasFDerivAt ψ (innerSL ℝ (gradient ψ y)) y :=
        hasGradientAt_iff_hasFDerivAt.mp (hψ.differentiable y).hasGradientAt
      have hε' : 0 < ε / (2 * ‖v‖) := by positivity
      have hlo := (Asymptotics.isLittleO_iff.mp hhf.isLittleO) hε'
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hlo
      set M : ℝ := |μ / 2| * (N v) ^ 2 + 1
      have hM_pos : 0 < M := by positivity
      set t : ℝ := min (1 / 2) (min (δ / (2 * ‖v‖)) (ε / (2 * M)))
      have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_δ : t ≤ δ / (2 * ‖v‖) := le_trans (min_le_right _ _) (min_le_left _ _)
      have ht_le_ε : t ≤ ε / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
      set z : EuclideanSpace ℝ (Fin d) := t • x + (1 - t) • y
      have hz_sub : z - y = t • v := by dsimp [z, v]; module
      have hz_dist : dist z y < δ := by
        rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have h1 : t * ‖v‖ ≤ δ / (2 * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right ht_le_δ hv_pos.le
        have h2 : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hv_pos.ne']
        linarith
      have hfo := hball hz_dist
      simp only [innerSL_apply_apply, Real.norm_eq_abs, hz_sub, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at hfo
      have hfo_lo :
          -(ε / (2 * ‖v‖) * (t * ‖v‖)) ≤ ψ z - ψ y - t * ⟪gradient ψ y, v⟫_ℝ := (abs_le.mp hfo).1
      have hfo_err : ε / (2 * ‖v‖) * (t * ‖v‖) = t * (ε / 2) := by field_simp [hv_pos.ne']
      rw [hfo_err] at hfo_lo
      have hsc := hψ.stronglyConvex (x := x) (y := y) ht_pos.le (by linarith)
        (by ring : t + (1 - t) = 1)
      change ψ z ≤ t * ψ x + (1 - t) * ψ y - t * (1 - t) * (μ / 2) * (N v) ^ 2 at hsc
      have hcomb : t * (⟪gradient ψ y, v⟫_ℝ + (μ / 2) * (N v) ^ 2 - (ψ x - ψ y)) ≤
          t * (ε / 2 + t * (μ / 2) * (N v) ^ 2) := by linarith
      have hdiv : ⟪gradient ψ y, v⟫_ℝ + (μ / 2) * (N v) ^ 2 - (ψ x - ψ y) ≤
          ε / 2 + t * (μ / 2) * (N v) ^ 2 := le_of_mul_le_mul_left hcomb ht_pos
      have hrem : t * (μ / 2) * (N v) ^ 2 ≤ ε / 2 := by
        have h1 : (μ / 2) * (N v) ^ 2 ≤ M := by
          dsimp [M]; linarith [le_abs_self (μ / 2), mul_le_mul_of_nonneg_right
            (le_abs_self (μ / 2)) (sq_nonneg (N v))]
        have h2 : t * ((μ / 2) * (N v) ^ 2) ≤ t * M := mul_le_mul_of_nonneg_left h1 ht_pos.le
        have h3 : t * M ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_right ht_le_ε hM_pos.le
        have h4 : ε / (2 * M) * M = ε / 2 := by field_simp [hM_pos.ne']
        linarith
      linarith
    linarith

/-- For any $\mu$-strongly convex mirror potential $\psi$ with $\mu \ge 0$ and seminorm $N$, the
Bregman divergence $B_\psi(x, y)$ is everywhere nonnegative. -/
theorem mirrorBregmanDiv_nonneg_of_isStronglyConvexMirrorMap {d : ℕ}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : 0 ≤ μ) (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ mirrorBregmanDiv ψ x y :=
  (mul_nonneg (by positivity) (pow_nonneg (apply_nonneg N (x - y)) 2)).trans (hψ.lower_bound x y)

/-- A continuously differentiable function $\psi : \mathbb{R}^d \to \mathbb{R}$ satisfying
`StrongConvexOn Set.univ μ ψ` is a $\mu$-strongly convex mirror potential with respect to the
Euclidean norm. -/
theorem isStronglyConvexMirrorMap_euclidean_of_strongConvexOn {d : ℕ}
    {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hconv : StrongConvexOn Set.univ μ ψ) :
    IsStronglyConvexMirrorMap (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) μ ψ := by
  refine ⟨hψ, fun x y a b ha hb hab ↦ ?_⟩
  have h := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul, coe_normSeminorm] at h ⊢
  linarith

private lemma toDual_eq_innerSL {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v = innerSL ℝ v := by ext w; simp

private lemma hasGradientAt_half_norm_sq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) y y := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ y) = innerSL ℝ y := by
    ext w; simp
  rwa [hclm] at h

/-- For the Euclidean mirror potential $\psi(x) = \frac{1}{2}\|x\|_2^2$, the Bregman divergence is
$B_\psi(x, y) = \frac{1}{2}\|x - y\|_2^2$. -/
@[grind =] theorem mirrorBregmanDiv_half_norm_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    mirrorBregmanDiv (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [mirrorBregmanDiv_def, (hasGradientAt_half_norm_sq y).gradient, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

/-- `simp`-normal-form specialization of `mirrorBregmanDiv_half_norm_sq` (`2⁻¹ * ‖z‖ ^ 2`). -/
@[simp, grind =] theorem mirrorBregmanDiv_inv_two_mul_norm_sq {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    mirrorBregmanDiv (fun z : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ)⁻¹ * ‖z‖ ^ 2) x y =
      (2 : ℝ)⁻¹ * ‖x - y‖ ^ 2 := by
  simpa only [one_div] using mirrorBregmanDiv_half_norm_sq x y

/-- The half-squared Euclidean norm $\psi(x) = \frac{1}{2}\|x\|_2^2$ is a $1$-strongly convex
mirror potential with respect to the Euclidean norm on $\mathbb{R}^d$. -/
theorem isStronglyConvexMirrorMap_half_norm_sq {d : ℕ} :
    IsStronglyConvexMirrorMap (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) 1
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) where
  contDiff := contDiff_const.mul (contDiff_norm_sq (E := EuclideanSpace ℝ (Fin d)) (𝕜 := ℝ))
  stronglyConvex x y a b ha hb hab := by
    simp only [coe_normSeminorm]
    have hnorm : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
      ring
    have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hident :
        a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
          a * b * (1 / 2 : ℝ) * ‖x - y‖ ^ 2 - (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2 = 0 := by
      rw [hnorm, hsub]
      linear_combination -(1 / 2 : ℝ) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab
    linarith

end MirrorBregmanDivergence

/-! ### 3. Stochastic Mirror Descent Update, Optimality Condition, and Trajectories -/

section MirrorUpdateAndTrajectory

/-- Objective minimized at step $t$ of stochastic mirror descent (Appendix F,
`\eqref{eqn:mirror-update}`, `appendix.tex:538-540`):
$$y \mapsto \eta_t \langle g_t, y - x_t \rangle + B_\psi(y, x_t).$$ -/
noncomputable def mirrorStepObjective {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (η_t : ℝ)
    (g_t x_t y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  η_t * ⟪g_t, y - x_t⟫_ℝ + mirrorBregmanDiv ψ y x_t

/-- Definitional unfolding of `mirrorStepObjective`. -/
theorem mirrorStepObjective_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (η_t : ℝ)
    (g_t x_t y : EuclideanSpace ℝ (Fin d)) :
    mirrorStepObjective ψ η_t g_t x_t y = η_t * ⟪g_t, y - x_t⟫_ℝ + mirrorBregmanDiv ψ y x_t := by
  rfl

@[simp, grind =] theorem mirrorStepObjective_apply {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (η_t : ℝ) (g_t x_t y : EuclideanSpace ℝ (Fin d)) :
    mirrorStepObjective ψ η_t g_t x_t y = η_t * ⟪g_t, y - x_t⟫_ℝ + mirrorBregmanDiv ψ y x_t := by
  rfl

private lemma hasFDerivAt_inner_sub_const {d : ℕ} (v x_t y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z - x_t⟫_ℝ) (innerSL ℝ v) y := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z - x_t⟫_ℝ) =
      fun z ↦ (innerSL ℝ v) z - ⟪v, x_t⟫_ℝ := by ext z; simp [inner_sub_right]
  rw [hfun]; exact (innerSL ℝ v).hasFDerivAt.sub_const _

/-- For fixed anchor $x_t$, the map $y \mapsto B_\psi(y, x_t)$ has gradient
$\nabla \psi(y) - \nabla \psi(x_t)$ at any point $y$ where $\psi$ is differentiable. -/
theorem hasGradientAt_mirrorBregmanDiv_left {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {y x_t : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ ψ y) :
    HasGradientAt (fun z ↦ mirrorBregmanDiv ψ z x_t) (gradient ψ y - gradient ψ x_t) y := by
  have hfun : (fun z ↦ mirrorBregmanDiv ψ z x_t) =
      fun z ↦ ψ z - ψ x_t - ⟪gradient ψ x_t, z - x_t⟫_ℝ := by
    ext z; rw [mirrorBregmanDiv_eq_subgradBregmanDiv, Optimization.subgradBregmanDiv_def]
  rw [hfun, hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  have hψ_fderiv : HasFDerivAt ψ (innerSL ℝ (gradient ψ y)) y :=
    toDual_eq_innerSL (gradient ψ y) ▸ hψ.hasGradientAt.hasFDerivAt
  have hlin : HasFDerivAt (fun z ↦ ⟪gradient ψ x_t, z - x_t⟫_ℝ)
      (innerSL ℝ (gradient ψ x_t)) y :=
    hasFDerivAt_inner_sub_const (gradient ψ x_t) x_t y
  have hsub := (hψ_fderiv.sub_const (ψ x_t)).sub hlin
  have hclm : innerSL ℝ (gradient ψ y) - innerSL ℝ (gradient ψ x_t) =
      innerSL ℝ (gradient ψ y - gradient ψ x_t) := by ext w; simp
  rwa [hclm] at hsub

/-- The mirror descent step objective
$y \mapsto \eta_t \langle g_t, y - x_t \rangle + B_\psi(y, x_t)$
has gradient $\eta_t g_t + \nabla \psi(y) - \nabla \psi(x_t)$ at any point $y$ where $\psi$ is
differentiable. -/
theorem hasGradientAt_mirrorStepObjective {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {η_t : ℝ}
    {g_t x_t y : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ ψ y) :
    HasGradientAt (mirrorStepObjective ψ η_t g_t x_t)
      (η_t • g_t + gradient ψ y - gradient ψ x_t) y := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  have hlin : HasFDerivAt (fun z ↦ η_t * ⟪g_t, z - x_t⟫_ℝ) (innerSL ℝ (η_t • g_t)) y := by
    have hfun : (fun z ↦ η_t * ⟪g_t, z - x_t⟫_ℝ) = fun z ↦ ⟪η_t • g_t, z - x_t⟫_ℝ := by
      ext z; simp [real_inner_smul_left]
    rw [hfun]; exact hasFDerivAt_inner_sub_const (η_t • g_t) x_t y
  have hbreg : HasFDerivAt (fun z ↦ mirrorBregmanDiv ψ z x_t)
      (innerSL ℝ (gradient ψ y - gradient ψ x_t)) y :=
    toDual_eq_innerSL (gradient ψ y - gradient ψ x_t) ▸
      (hasGradientAt_mirrorBregmanDiv_left (x_t := x_t) hψ).hasFDerivAt
  have hadd := hlin.add hbreg
  have hclm : innerSL ℝ (η_t • g_t) + innerSL ℝ (gradient ψ y - gradient ψ x_t) =
      innerSL ℝ (η_t • g_t + gradient ψ y - gradient ψ x_t) := by ext w; simp; ring
  rwa [hclm] at hadd

/-- **First-order optimality condition for stochastic mirror descent**
(Appendix F, `\eqref{eqn:mirror-opt-cond}`, `appendix.tex:554-556`):
if $\psi$ is differentiable on $\mathbb{R}^d$ and $x_{t+1}$ minimizes
`mirrorStepObjective ψ η_t g_t x_t` over $\mathbb{R}^d$, then
$$\eta_t g_t + \nabla \psi(x_{t+1}) - \nabla \psi(x_t) = 0.$$ -/
theorem mirror_first_order_optimality {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Differentiable ℝ ψ) {η_t : ℝ} {g_t x_t x_next : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (mirrorStepObjective ψ η_t g_t x_t) Set.univ x_next) :
    η_t • g_t + gradient ψ x_next - gradient ψ x_t = 0 := by
  have hgrad := hasGradientAt_mirrorStepObjective
    (η_t := η_t) (g_t := g_t) (x_t := x_t) (hψ x_next)
  have hfderiv : HasFDerivAt (mirrorStepObjective ψ η_t g_t x_t)
      (innerSL ℝ (η_t • g_t + gradient ψ x_next - gradient ψ x_t)) x_next :=
    toDual_eq_innerSL (η_t • g_t + gradient ψ x_next - gradient ψ x_t) ▸ hgrad.hasFDerivAt
  have hfderiv_zero : fderiv ℝ (mirrorStepObjective ψ η_t g_t x_t) x_next = 0 :=
    (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hfderiv_eq := hfderiv.fderiv; rw [hfderiv_zero] at hfderiv_eq
  set v := η_t • g_t + gradient ψ x_next - gradient ψ x_t
  have hv : ⟪v, v⟫_ℝ = 0 := by simpa using ContinuousLinearMap.ext_iff.mp hfderiv_eq.symm v
  exact inner_self_eq_zero.mp hv

/-- For the Euclidean mirror potential $\psi(z) = \frac{1}{2}\|z\|_2^2$, the standard subgradient
update $x_{t+1} = x_t - \eta_t g_t$ globally minimizes `mirrorStepObjective ψ η_t g_t x_t`. -/
theorem isMinOn_mirrorStepObjective_half_norm_sq {d : ℕ}
    (η_t : ℝ) (g_t x_t : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (mirrorStepObjective (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      η_t g_t x_t) Set.univ (x_t - η_t • g_t) := by
  intro y _
  simp only [Set.mem_ofPred_eq, mirrorStepObjective_def, mirrorBregmanDiv_half_norm_sq]
  have hdiff : x_t - η_t • g_t - x_t = -(η_t • g_t) := by abel
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(y - x_t) + η_t • g_t‖ ^ 2 := by positivity
  have hexpand : (1 / 2 : ℝ) * ‖(y - x_t) + η_t • g_t‖ ^ 2 =
      (1 / 2 : ℝ) * ‖y - x_t‖ ^ 2 + η_t * ⟪g_t, y - x_t⟫_ℝ + (1 / 2 : ℝ) * ‖η_t • g_t‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (y - x_t) g_t]; ring
  have hinner_self : η_t * ⟪g_t, -(η_t • g_t)⟫_ℝ = -‖η_t • g_t‖ ^ 2 := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hdiff, norm_neg, hinner_self]; linarith

/-- A random reference vector $u : \Omega \to \mathbb{R}^d$ is measurable with respect to mirror
descent iterate $x_k$ over horizon $T$ when $u = \varphi \circ x_k$ for some measurable
$\varphi : \mathbb{R}^d \to \mathbb{R}^d$, the Bregman divergences $B_\psi(u, x_t)$ are
$\mathbb{P}$-integrable for $k \le t \le T + 1$, and $(z, s) \mapsto f(z, s)$ is integrable under
$(\mathrm{Measure.map}\ u\ \mathbb{P}) \times \nu$. -/
def IsMeasurableWrtMirrorIterate {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (u : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), Measurable φ ∧ u = φ ∘ x k) ∧
  (∀ t ∈ Finset.Icc k (T + 1), Integrable (fun ω ↦ mirrorBregmanDiv ψ (u ω) (x t ω)) ℙ) ∧
  Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2) ((Measure.map u ℙ).prod ν)

/-- Definitional unfolding of `IsMeasurableWrtMirrorIterate`. -/
theorem isMeasurableWrtMirrorIterate_def {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) (ν : Measure S)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (u : Ω → EuclideanSpace ℝ (Fin d)) :
    IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u =
      ((∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), Measurable φ ∧ u = φ ∘ x k) ∧
      (∀ t ∈ Finset.Icc k (T + 1), Integrable (fun ω ↦ mirrorBregmanDiv ψ (u ω) (x t ω)) ℙ) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
        ((Measure.map u ℙ).prod ν)) := by rfl

@[simp, grind =] theorem isMeasurableWrtMirrorIterate_iff {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {ℙ : Measure Ω} {ν : Measure S}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} :
    IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u ↔
      (∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), Measurable φ ∧ u = φ ∘ x k) ∧
      (∀ t ∈ Finset.Icc k (T + 1), Integrable (fun ω ↦ mirrorBregmanDiv ψ (u ω) (x t ω)) ℙ) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
        ((Measure.map u ℙ).prod ν) := by rfl

/-- If `u` is measurable with respect to `x k` and `x k` is measurable, then `u` is measurable. -/
theorem IsMeasurableWrtMirrorIterate.measurable {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {ℙ : Measure Ω} {ν : Measure S}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u) (hxk : Measurable (x k)) :
    Measurable u := by rcases hu.1 with ⟨φ, hφ, rfl⟩; exact hφ.comp hxk

/-- If `u` is measurable with respect to `x k` and `x k` is independent of `Y`, then `u` is
independent of `Y`. -/
theorem IsMeasurableWrtMirrorIterate.indepFun {d : ℕ} {Ω S α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace α] {ℙ : Measure Ω} {ν : Measure S}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → α}
    (hu : IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u)
    (hind : ProbabilityTheory.IndepFun (x k) Y ℙ) : ProbabilityTheory.IndepFun u Y ℙ := by
  rcases hu.1 with ⟨φ, hφ, rfl⟩; exact hind.comp hφ measurable_id

/-- Stochastic mirror descent trajectory over horizon $T$ generated by `\eqref{eqn:mirror-update}`
(Appendix F, `appendix.tex:537-540`): at each step $1 \le t \le T$,
$g_t(\omega) \in \partial f(x_t(\omega), s_t(\omega))$ and $x_{t+1}(\omega)$ minimizes
$y \mapsto \eta_t \langle g_t(\omega), y - x_t(\omega) \rangle + B_\psi(y, x_t(\omega))$ on
$\mathbb{R}^d$, where $s_t$ has law $\nu$ and is independent of $x_k$ for $1 \le k \le t$,
together with integrability of dual subgradient second moments, Bregman divergences, and sample
evaluations. -/
structure IsMirrorDescentTrajectory {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (T : ℕ) (η : ℕ → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → S) : Prop where
  step_min : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
    IsMinOn (mirrorStepObjective ψ (η t) (g t ω) (x t ω)) Set.univ (x (t + 1) ω)
  subgrad : ∀ t ∈ Finset.Icc 1 T, ∀ ω, g t ω ∈ sampleSubdiff f (s t ω) (x t ω)
  measurable_x : ∀ t ∈ Finset.Icc 1 (T + 1), Measurable (x t)
  measurable_s : ∀ t ∈ Finset.Icc 1 T, Measurable (s t)
  law_s : ∀ t ∈ Finset.Icc 1 T, Measure.map (s t) ℙ = ν
  indep_x_s : ∀ k ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc k T, ProbabilityTheory.IndepFun (x k) (s t) ℙ
  integrable_dualNorm_g_sq : ∀ t ∈ Finset.Icc 1 T,
    Integrable (fun ω ↦ (NormedSpace.dualSeminorm N (g t ω)) ^ 2) ℙ
  integrable_bregman_const : ∀ t ∈ Finset.Icc 1 (T + 1), ∀ z : EuclideanSpace ℝ (Fin d),
    Integrable (fun ω ↦ mirrorBregmanDiv ψ z (x t ω)) ℙ
  integrable_bregman_x : ∀ k ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc k (T + 1),
    Integrable (fun ω ↦ mirrorBregmanDiv ψ (x k ω) (x t ω)) ℙ
  integrable_sample_x : ∀ k ∈ Finset.Icc 1 T,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2) ((Measure.map (x k) ℙ).prod ν)
  integrable_sample_const : ∀ z : EuclideanSpace ℝ (Fin d),
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
      ((Measure.map (fun _ : Ω ↦ z) ℙ).prod ν)

/-- For any $k \in \{1, \ldots, T\}$, the iterate $x_k$ is measurable with respect to itself. -/
theorem IsMirrorDescentTrajectory.isMeasurableWrtMirrorIterate_self {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {ℙ : Measure Ω} {ν : Measure S}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s) {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k (x k) :=
  ⟨⟨id, measurable_id, rfl⟩, htraj.integrable_bregman_x k hk, htraj.integrable_sample_x k hk⟩

/-- For any $k \in \{1, \ldots, T\}$ and deterministic point $x_\star \in \mathbb{R}^d$, the
constant reference vector $\omega \mapsto x_\star$ is measurable with respect to $x_k$. -/
theorem IsMirrorDescentTrajectory.isMeasurableWrtMirrorIterate_const {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {ℙ : Measure Ω} {ν : Measure S}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k (fun _ ↦ xStar) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine ⟨⟨fun _ ↦ xStar, measurable_const, rfl⟩, fun t ht ↦ ?_,
    htraj.integrable_sample_const xStar⟩
  obtain ⟨htk, htT⟩ := Finset.mem_Icc.mp ht
  exact htraj.integrable_bregman_const t (Finset.mem_Icc.mpr ⟨hk1.trans htk, htT⟩) xStar

/-- Every standard Euclidean stochastic subgradient trajectory (`IsUnitSGDTrajectory`) over a
finite measure space is an instance of `IsMirrorDescentTrajectory` with
`N = normSeminorm ℝ (EuclideanSpace ℝ (Fin d))` and $\psi(z) = \frac{1}{2}\|z\|_2^2$. -/
theorem IsUnitSGDTrajectory.toIsMirrorDescentTrajectory {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {ν : Measure S}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) :
    IsMirrorDescentTrajectory ℙ ν (normSeminorm ℝ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) f T η x g s where
  step_min t ht ω := by
    rw [htraj.step t ht ω]; exact isMinOn_mirrorStepObjective_half_norm_sq (η t) (g t ω) (x t ω)
  subgrad := htraj.subgrad
  measurable_x := htraj.measurable_x
  measurable_s := htraj.measurable_s
  law_s := htraj.law_s
  indep_x_s := htraj.indep_x_s
  integrable_dualNorm_g_sq t ht := by
    simpa [NormedSpace.dualSeminorm_normSeminorm] using htraj.integrable_norm_g_sq t ht
  integrable_bregman_const t ht z := by
    simp only [mirrorBregmanDiv_half_norm_sq, norm_sub_rev z]
    exact (htraj.integrable_norm_sub_const_sq ht z).const_mul (1 / 2 : ℝ)
  integrable_bregman_x k hk t ht := by
    simp only [mirrorBregmanDiv_half_norm_sq, norm_sub_rev (x k _)]
    exact (htraj.integrable_norm_sub_x_sq hk ht).const_mul (1 / 2 : ℝ)
  integrable_sample_x := htraj.integrable_sample_x
  integrable_sample_const := htraj.integrable_sample_const

end MirrorUpdateAndTrajectory

end Papers.arxiv_2501_18965
