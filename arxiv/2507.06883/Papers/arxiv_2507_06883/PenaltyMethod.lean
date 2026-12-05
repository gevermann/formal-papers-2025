module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja,
and Taufik Abrão, "Manifolds in Power Systems Optimization", arXiv:2507.06883 (v1),
https://arxiv.org/abs/2507.06883. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exterior Penalty Method and Squared-Residual Cost Gradient Calculus

This module formalizes the exterior penalty method and the complex and real squared-residual cost
and gradient calculus from Sections V-A-1 and V-B-1 of Lucca Rodrigues Pinto, Wilson de Souza
Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja, and Taufik Abrão, *Manifolds in Power
Systems Optimization* (`arXiv:2507.06883v1`).

Given a constrained minimization problem $\min_{x \in S} f(x)$ on a topological space $X$, an
exterior penalty function $P : X \to \mathbb{R}$ is continuous, everywhere nonnegative, and zero
precisely on $S$. Minimizing the augmented objective $\theta(x) = f(x) + c P(x)$ for increasing
penalty parameters $c > 0$ produces monotonically nonincreasing constraint violations $P(x_k)$,
monotonically nondecreasing objective values $f(x_k)$, and monotonically nondecreasing augmented
objectives $\theta_k(x_k)$; any limit point $\bar x$ of global penalty minimizers as
$c_k \to +\infty$ is feasible, globally minimizes $f$ over $S$, and satisfies
$c_k P(x_k) \to 0$.

For functional inequality and equality constraints $g_i(x) \le 0$ and $h_j(x) = 0$, we construct
both the general kernel sum penalty $\sum_i \phi(g_i(x)) + \sum_j \psi(h_j(x))$ and the $p$-power
penalty $\sum_i [\max\{0, g_i(x)\}]^p + \sum_j |h_j(x)|^p$ for integers $p \ge 1$ (together with
sharpness at $p = 0$). Specializing to $p = 2$ equality residuals yields the complex squared
residual cost $\sum_i \|h_i(x)\|^2 = \sum_i (\mathrm{Re}(h_i(x))^2 + \mathrm{Im}(h_i(x))^2)$ with
Fréchet derivative $v \mapsto 2 \sum_i \mathrm{Re}(\overline{h_i(x)} \, dh_i(x)(v))$, as well as
the real squared residual cost $\sum_i h_i(x)^2$ with Euclidean gradient
$2 J_h(x)^T h(x)$.

## Main declarations

- `PowerFlow.IsExteriorPenalty`: exterior penalty axioms (continuity, nonnegativity, and zero-locus
  equivalence $P(x) = 0 \iff x \in S$).
- `PowerFlow.augmentedObjective`: augmented objective $\theta(x) = f(x) + c P(x)$, together with
  `PowerFlow.augmentedObjective_le_of_mem`, `PowerFlow.penalty_antitone_of_minimizers`,
  `PowerFlow.isMinOn_of_penalty_eq_zero`, and `PowerFlow.isMinOn_of_tendsto_penalty_minimizers`.
- `PowerFlow.compositePenalty`, `PowerFlow.ineqPenaltyTerm`, `PowerFlow.eqPenaltyTerm`,
  `PowerFlow.functionalPenalty`: general $(\phi, \psi)$ penalty and $p$-power functional penalty,
  with `PowerFlow.isExteriorPenalty_functionalPenalty` for $p \ge 1$ and sharpness witness
  `PowerFlow.ineqPenaltyTerm_zero_ne_zero` at $p = 0$.
- `PowerFlow.complexResidualCost`, `PowerFlow.hasFDerivAt_norm_sq_complex`,
  `PowerFlow.hasFDerivAt_complexResidualCost`, `PowerFlow.hasGradientAt_complexResidualCost`,
  `PowerFlow.gradient_complexResidualCost_apply`: complex squared-residual cost, zero-residual
  characterization, real-imaginary decomposition, Fréchet derivative, and Hilbert/Euclidean
  gradient formulas.
- `PowerFlow.realResidualCost`, `PowerFlow.hasFDerivAt_realResidualCost`,
  `PowerFlow.hasGradientAt_realResidualCost`, `PowerFlow.residualJacobian`,
  `PowerFlow.gradient_realResidualCost_ofLp`: real squared-residual cost, Fréchet derivative,
  Hilbert gradient, and Euclidean Jacobian-transpose formula $2 J_h(x)^T h(x)$.
- `PowerFlow.benchmarkRealResidual`, `PowerFlow.benchmarkComplexResidual`,
  `PowerFlow.benchmarkIneqConstraint`: concrete nonlinear two-dimensional benchmark on
  `EuclideanSpace ℝ (Fin 2)` instantiating `IsExteriorPenalty`, `complexResidualCost`, and
  `realResidualCost`.

## Source correspondence

- Section V-A-1, exterior penalty method, augmented objective, and convergence of penalty
  minimizers: `PowerFlow.IsExteriorPenalty`, `PowerFlow.augmentedObjective`,
  `PowerFlow.augmentedObjective_le_of_mem`, `PowerFlow.penalty_antitone_of_minimizers`,
  `PowerFlow.isMinOn_of_penalty_eq_zero`, `PowerFlow.isMinOn_of_tendsto_penalty_minimizers`,
  `PowerFlow.compositePenalty`, `PowerFlow.isExteriorPenalty_compositePenalty`.
- `\label{phipsi}`: `PowerFlow.ineqPenaltyTerm`, `PowerFlow.eqPenaltyTerm`,
  `PowerFlow.ineqPenaltyTerm_eq_zero_iff`, `PowerFlow.eqPenaltyTerm_eq_zero_iff`,
  `PowerFlow.ineqPenaltyTerm_zero_ne_zero`.
- `\label{FP:alpha}`: `PowerFlow.functionalPenalty`,
  `PowerFlow.isExteriorPenalty_functionalPenalty`.
- `\label{fcost}`: `PowerFlow.complexResidualCost`, `PowerFlow.realResidualCost`,
  `PowerFlow.isExteriorPenalty_complexResidualCost`,
  `PowerFlow.isExteriorPenalty_realResidualCost`.
- `\label{manifold1}`: `PowerFlow.complexResidualCost_eq_zero_iff`.
- `\label{fcost_complex}`: `PowerFlow.complexResidualCost_eq_sum_re_sq_add_im_sq`.
- `\label{FP:grad_complex}`: `PowerFlow.hasFDerivAt_norm_sq_complex`,
  `PowerFlow.hasFDerivAt_complexResidualCost`,
  `PowerFlow.fderiv_complexResidualCost_apply`,
  `PowerFlow.fderiv_complexResidualCost_apply_re_im`,
  `PowerFlow.hasGradientAt_complexResidualCost`,
  `PowerFlow.gradient_complexResidualCost_apply`.
- `\label{manifold3}`: `PowerFlow.realResidualCost_eq_zero_iff`.
- `\label{FP:grad}`: `PowerFlow.hasFDerivAt_realResidualCost`,
  `PowerFlow.hasGradientAt_realResidualCost`, `PowerFlow.residualJacobian`,
  `PowerFlow.gradient_realResidualCost_ofLp` (where the residual factor written componentwise as
  $h_i(x)$ in `\label{FP:grad}` denotes the full residual column vector `fun i ↦ h i x`).

-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.«arxiv_2507_06883».PowerFlow

/-! ### Section V-A-1: Exterior Penalty Functions and Global Convergence -/

section ExteriorPenalty

variable {X : Type*}

/-- The augmented objective $\theta(x) = f(x) + c P(x)$ associated with an objective function
`f : X → ℝ`, a penalty parameter `c : ℝ`, and a penalty function `P : X → ℝ`. -/
def augmentedObjective (f : X → ℝ) (c : ℝ) (P : X → ℝ) (x : X) : ℝ := f x + c * P x

lemma augmentedObjective_def (f : X → ℝ) (c : ℝ) (P : X → ℝ) :
    augmentedObjective f c P = fun x ↦ f x + c * P x := rfl

@[simp, grind =]
lemma augmentedObjective_apply (f : X → ℝ) (c : ℝ) (P : X → ℝ) (x : X) :
    augmentedObjective f c P x = f x + c * P x := rfl

variable [TopologicalSpace X]

/-- An exterior penalty function `P : X → ℝ` for a feasible set `S : Set X` on a topological
space `X`: `P` is continuous, nonnegative everywhere, and vanishes if and only if `x ∈ S`. -/
class IsExteriorPenalty (S : Set X) (P : X → ℝ) : Prop where
  /-- Continuity of the exterior penalty function `P`. -/
  continuous_penalty : Continuous P
  /-- Nonnegativity of `P x` at every point `x : X`. -/
  penalty_nonneg : ∀ x, 0 ≤ P x
  /-- Exact characterization of the feasible set `S` as the zero locus of `P`. -/
  penalty_eq_zero_iff : ∀ x, P x = 0 ↔ x ∈ S

/-- If `P` is an exterior penalty for `S` and `x ∈ S`, then `P x = 0`. -/
lemma penalty_eq_zero_of_mem {S : Set X} {P : X → ℝ} [IsExteriorPenalty S P] {x : X}
    (hx : x ∈ S) : P x = 0 :=
  (IsExteriorPenalty.penalty_eq_zero_iff x).mpr hx

/-- If `P` is an exterior penalty for `S` and `x ∉ S`, then `P x ≠ 0`. -/
lemma penalty_ne_zero_of_notMem {S : Set X} {P : X → ℝ} [IsExteriorPenalty S P] {x : X}
    (hx : x ∉ S) : P x ≠ 0 :=
  mt (IsExteriorPenalty.penalty_eq_zero_iff x).mp hx

/-- Any infeasible point `x ∉ S` incurs a strictly positive exterior penalty `0 < P x`. -/
theorem penalty_pos_of_notMem {S : Set X} {P : X → ℝ} [IsExteriorPenalty S P] {x : X}
    (hx : x ∉ S) : 0 < P x :=
  (IsExteriorPenalty.penalty_nonneg (S := S) x).lt_of_ne' (penalty_ne_zero_of_notMem hx)

/-- An exterior penalty is strictly positive at `x` if and only if `x ∉ S`. -/
lemma penalty_pos_iff_notMem {S : Set X} {P : X → ℝ} [IsExteriorPenalty S P] {x : X} :
    0 < P x ↔ x ∉ S :=
  ⟨fun h hx ↦ h.ne' (penalty_eq_zero_of_mem hx), penalty_pos_of_notMem⟩

/-- Any feasible set admitting an exterior penalty function is closed. -/
theorem isClosed_of_isExteriorPenalty {S : Set X} (P : X → ℝ) [IsExteriorPenalty S P] :
    IsClosed S := by
  have hS : S = P ⁻¹' {0} := by
    ext x
    simpa only [mem_preimage, mem_singleton_iff] using
      (IsExteriorPenalty.penalty_eq_zero_iff (S := S) (P := P) x).symm
  rw [hS]
  exact isClosed_singleton.preimage (IsExteriorPenalty.continuous_penalty (S := S))

/-- On the feasible set `S`, the augmented objective `f x + c * P x` coincides with `f x`. -/
lemma augmentedObjective_of_mem {S : Set X} (f : X → ℝ) (c : ℝ) (P : X → ℝ)
    [IsExteriorPenalty S P] {x : X} (hx : x ∈ S) :
    augmentedObjective f c P x = f x := by
  simp [penalty_eq_zero_of_mem hx]

/-- Continuity of the augmented objective when `f` is continuous and `P` is an exterior penalty. -/
theorem continuous_augmentedObjective (S : Set X) {f : X → ℝ} (hf : Continuous f) (c : ℝ)
    (P : X → ℝ) [IsExteriorPenalty S P] :
    Continuous (augmentedObjective f c P) :=
  hf.add (continuous_const.mul (IsExteriorPenalty.continuous_penalty (S := S)))

/-- For any global minimizer `x₁` of `augmentedObjective f c₁ P` and any feasible point
`xStar ∈ S`, the optimal augmented value is bounded above by `f xStar`. -/
theorem augmentedObjective_le_of_mem {S : Set X} {f P : X → ℝ} [IsExteriorPenalty S P]
    {c₁ : ℝ} {x₁ xStar : X}
    (hmin₁ : IsMinOn (augmentedObjective f c₁ P) Set.univ x₁) (hxStar : xStar ∈ S) :
    augmentedObjective f c₁ P x₁ ≤ f xStar := by
  calc
    augmentedObjective f c₁ P x₁ ≤ augmentedObjective f c₁ P xStar := hmin₁ (mem_univ xStar)
    _ = f xStar := augmentedObjective_of_mem f c₁ P hxStar

/-- **Monotonicity of exterior penalty minimizers**: if `0 < c₁ < c₂` and `x₁`, `x₂` globally
minimize `augmentedObjective f c₁ P` and `augmentedObjective f c₂ P` on `X`, then
`P x₂ ≤ P x₁`, `f x₁ ≤ f x₂`, and
`augmentedObjective f c₁ P x₁ ≤ augmentedObjective f c₂ P x₂`. -/
theorem penalty_antitone_of_minimizers {S : Set X} {f P : X → ℝ} [IsExteriorPenalty S P]
    {c₁ c₂ : ℝ} {x₁ x₂ : X} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hmin₁ : IsMinOn (augmentedObjective f c₁ P) Set.univ x₁)
    (hmin₂ : IsMinOn (augmentedObjective f c₂ P) Set.univ x₂) :
    P x₂ ≤ P x₁ ∧ f x₁ ≤ f x₂ ∧
      augmentedObjective f c₁ P x₁ ≤ augmentedObjective f c₂ P x₂ := by
  have h1 : f x₁ + c₁ * P x₁ ≤ f x₂ + c₁ * P x₂ := hmin₁ (mem_univ x₂)
  have h2 : f x₂ + c₂ * P x₂ ≤ f x₁ + c₂ * P x₁ := hmin₂ (mem_univ x₁)
  have hP₂ : 0 ≤ P x₂ := IsExteriorPenalty.penalty_nonneg (S := S) x₂
  have hP_le : P x₂ ≤ P x₁ := by
    have hdiff : (c₂ - c₁) * P x₂ ≤ (c₂ - c₁) * P x₁ := by linarith
    exact le_of_mul_le_mul_left hdiff (sub_pos.mpr hc₁₂)
  have hf_le : f x₁ ≤ f x₂ := by
    have hmul : c₁ * (P x₂ - P x₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc₁.le (sub_nonpos.mpr hP_le)
    linarith
  have hθ_le : augmentedObjective f c₁ P x₁ ≤ augmentedObjective f c₂ P x₂ := by
    simp only [augmentedObjective_apply]
    have hmul : c₁ * P x₂ ≤ c₂ * P x₂ := mul_le_mul_of_nonneg_right hc₁₂.le hP₂
    linarith
  exact ⟨hP_le, hf_le, hθ_le⟩

/-- If a global minimizer `x₁` of `augmentedObjective f c P` achieves zero penalty `P x₁ = 0`,
then `x₁` is feasible and globally minimizes `f` over `S`. -/
theorem isMinOn_of_penalty_eq_zero {S : Set X} {f P : X → ℝ} [IsExteriorPenalty S P]
    {c : ℝ} {x₁ : X}
    (hmin : IsMinOn (augmentedObjective f c P) Set.univ x₁) (hP : P x₁ = 0) :
    x₁ ∈ S ∧ IsMinOn f S x₁ := by
  refine ⟨(IsExteriorPenalty.penalty_eq_zero_iff x₁).mp hP, fun y hy ↦ ?_⟩
  have hle := augmentedObjective_le_of_mem hmin hy
  simpa [augmentedObjective_apply, hP] using hle

/-- **Exterior penalty global convergence theorem** (Fiacco–McCormick; Bazaraa–Sherali–Shetty):
if `f : X → ℝ` is continuous, `P : X → ℝ` is an exterior penalty for a nonempty set `S ⊆ X`,
`c k → +∞`, each `x k` globally minimizes `augmentedObjective f (c k) P` on `X`, and `x k → xBar`,
then `xBar ∈ S`, `xBar` globally minimizes `f` on `S`, and `c k * P (x k) → 0`. -/
theorem isMinOn_of_tendsto_penalty_minimizers {S : Set X} {f P : X → ℝ} [IsExteriorPenalty S P]
    {c : ℕ → ℝ} {x : ℕ → X} {xBar : X} (hf : Continuous f) (hS : S.Nonempty)
    (hc : Tendsto c atTop atTop)
    (hmin : ∀ k, IsMinOn (augmentedObjective f (c k) P) Set.univ (x k))
    (hx : Tendsto x atTop (𝓝 xBar)) :
    xBar ∈ S ∧ IsMinOn f S xBar ∧ Tendsto (fun k ↦ c k * P (x k)) atTop (𝓝 0) := by
  have hfx : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := hf.continuousAt.tendsto.comp hx
  have hPx : Tendsto (fun k ↦ P (x k)) atTop (𝓝 (P xBar)) :=
    (IsExteriorPenalty.continuous_penalty (S := S)).continuousAt.tendsto.comp hx
  have hxBar_mem : xBar ∈ S := by
    rw [← IsExteriorPenalty.penalty_eq_zero_iff (S := S) (P := P)]
    by_contra hP_ne
    have hP_pos : 0 < P xBar :=
      (IsExteriorPenalty.penalty_nonneg (S := S) xBar).lt_of_ne' hP_ne
    obtain ⟨x₀, hx₀⟩ := hS
    have hP_half : ∀ᶠ k in atTop, P xBar / 2 < P (x k) :=
      hPx.eventually (lt_mem_nhds (half_lt_self hP_pos))
    have hf_low : ∀ᶠ k in atTop, f xBar - 1 < f (x k) :=
      hfx.eventually (lt_mem_nhds (by linarith))
    let B : ℝ := max 1 ((f x₀ - f xBar + 1) / (P xBar / 2))
    have hc_high : ∀ᶠ k in atTop, B < c k := hc.eventually_gt_atTop B
    obtain ⟨k, ⟨hPk, hfk⟩, hck⟩ := ((hP_half.and hf_low).and hc_high).exists
    have hck_pos : 0 < c k := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hck.le)
    have hhalf_pos : 0 < P xBar / 2 := half_pos hP_pos
    have hB_lt : (f x₀ - f xBar + 1) / (P xBar / 2) < c k :=
      lt_of_le_of_lt (le_max_right _ _) hck
    have hprod1 : f x₀ - f xBar + 1 < c k * (P xBar / 2) := (div_lt_iff₀ hhalf_pos).mp hB_lt
    have hprod2 : c k * (P xBar / 2) < c k * P (x k) :=
      mul_lt_mul_of_pos_left hPk hck_pos
    have hub : f (x k) + c k * P (x k) ≤ f x₀ :=
      augmentedObjective_le_of_mem (hmin k) hx₀
    linarith
  have hc_nonneg : ∀ᶠ k in atTop, 0 ≤ c k := hc.eventually_ge_atTop 0
  have hBar_min : IsMinOn f S xBar := by
    intro y hy
    have hle_ev : ∀ᶠ k in atTop, f (x k) ≤ f y := by
      filter_upwards [hc_nonneg] with k hck
      have hub := augmentedObjective_le_of_mem (hmin k) hy
      have hpen_nonneg : 0 ≤ c k * P (x k) :=
        mul_nonneg hck (IsExteriorPenalty.penalty_nonneg (S := S) (x k))
      simp only [augmentedObjective_apply] at hub
      linarith
    exact le_of_tendsto hfx hle_ev
  have hpen_tendsto : Tendsto (fun k ↦ c k * P (x k)) atTop (𝓝 0) := by
    have hlo : ∀ᶠ k in atTop, 0 ≤ c k * P (x k) := by
      filter_upwards [hc_nonneg] with k hck
      exact mul_nonneg hck (IsExteriorPenalty.penalty_nonneg (S := S) (x k))
    have hhi : ∀ᶠ k in atTop, c k * P (x k) ≤ f xBar - f (x k) := by
      refine Eventually.of_forall fun k ↦ ?_
      have hub := augmentedObjective_le_of_mem (hmin k) hxBar_mem
      simp only [augmentedObjective_apply] at hub
      linarith
    have hsub : Tendsto (fun k ↦ f xBar - f (x k)) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := f xBar)).sub hfx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub hlo hhi
  exact ⟨hxBar_mem, hBar_min, hpen_tendsto⟩

/-- Under the hypotheses of `isMinOn_of_tendsto_penalty_minimizers`, the optimal augmented
objective values `augmentedObjective f (c k) P (x k)` converge to `f xBar`. -/
theorem tendsto_augmentedObjective_of_tendsto_penalty_minimizers
    {S : Set X} {f P : X → ℝ} [IsExteriorPenalty S P] {c : ℕ → ℝ} {x : ℕ → X} {xBar : X}
    (hf : Continuous f) (hS : S.Nonempty) (hc : Tendsto c atTop atTop)
    (hmin : ∀ k, IsMinOn (augmentedObjective f (c k) P) Set.univ (x k))
    (hx : Tendsto x atTop (𝓝 xBar)) :
    Tendsto (fun k ↦ augmentedObjective f (c k) P (x k)) atTop (𝓝 (f xBar)) := by
  have hconv := isMinOn_of_tendsto_penalty_minimizers hf hS hc hmin hx
  have hfx : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := hf.continuousAt.tendsto.comp hx
  simpa [augmentedObjective_apply] using hfx.add hconv.2.2

end ExteriorPenalty

/-! ### Section V-A-1: General Kernel Penalties and `p`-Power Functional Penalties -/

section FunctionalPenalty

variable {X ι κ : Type*}

/-- General additive functional penalty $\alpha(x) = \sum_i \phi(g_i(x)) + \sum_j \psi(h_j(x))$
built from inequality penalty kernel `φ`, equality penalty kernel `ψ`, inequality constraints `g`,
and equality constraints `h`. -/
def compositePenalty [Fintype ι] [Fintype κ] (φ ψ : ℝ → ℝ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : ℝ :=
  (∑ i, φ (g i x)) + (∑ j, ψ (h j x))

lemma compositePenalty_def [Fintype ι] [Fintype κ] (φ ψ : ℝ → ℝ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) :
    compositePenalty φ ψ g h = fun x ↦ (∑ i, φ (g i x)) + (∑ j, ψ (h j x)) := rfl

@[simp, grind =]
lemma compositePenalty_apply [Fintype ι] [Fintype κ] (φ ψ : ℝ → ℝ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) :
    compositePenalty φ ψ g h x = (∑ i, φ (g i x)) + (∑ j, ψ (h j x)) := rfl

/-- Any continuous kernels `φ, ψ : ℝ → ℝ` with `φ = 0` on `(-∞, 0]`, `φ > 0` on `(0, ∞)`,
`ψ 0 = 0`, and `ψ > 0` away from `0` induce a genuine exterior penalty for
`{x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}`. -/
theorem isExteriorPenalty_compositePenalty [TopologicalSpace X] [Fintype ι] [Fintype κ]
    {φ ψ : ℝ → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} (hφ_cont : Continuous φ)
    (hφ_nonpos : ∀ y ≤ 0, φ y = 0) (hφ_pos : ∀ y > 0, 0 < φ y)
    (hψ_cont : Continuous ψ) (hψ_zero : ψ 0 = 0) (hψ_pos : ∀ y ≠ 0, 0 < ψ y)
    (hg : ∀ i, Continuous (g i)) (hh : ∀ j, Continuous (h j)) :
    IsExteriorPenalty {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}
      (compositePenalty φ ψ g h) := by
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y ↦
    (le_or_gt y 0).elim (fun hy ↦ by simp [hφ_nonpos y hy]) fun hy ↦ (hφ_pos y hy).le
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦
    (eq_or_ne y 0).elim (fun hy ↦ by simp [hy, hψ_zero]) fun hy ↦ (hψ_pos y hy).le
  refine ⟨by unfold compositePenalty; fun_prop, fun x ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ hφ_nn (g i x)) (Finset.sum_nonneg fun j _ ↦ hψ_nn (h j x)),
    fun x ↦ ?_⟩
  have hφ_iff : ∀ y, φ y = 0 ↔ y ≤ 0 := fun y ↦
    ⟨fun hz ↦ le_of_not_gt fun hy ↦ (hφ_pos y hy).ne' hz, hφ_nonpos y⟩
  have hψ_iff : ∀ y, ψ y = 0 ↔ y = 0 := fun y ↦
    ⟨fun hz ↦ by_contra fun hy ↦ (hψ_pos y hy).ne' hz, fun hy ↦ hy ▸ hψ_zero⟩
  simp only [compositePenalty_apply, mem_ofPred_eq]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ hφ_nn (g i x))
      (Finset.sum_nonneg fun j _ ↦ hψ_nn (h j x)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hφ_nn (g i x),
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hψ_nn (h j x)]
  simp [hφ_iff, hψ_iff]

/-- The `p`-power inequality penalty kernel $\phi(y) = [\max\{0, y\}]^p$. -/
def ineqPenaltyTerm (p : ℕ) (y : ℝ) : ℝ := (max 0 y) ^ p

lemma ineqPenaltyTerm_def (p : ℕ) : ineqPenaltyTerm p = fun y ↦ (max 0 y) ^ p := rfl

@[simp, grind =]
lemma ineqPenaltyTerm_apply (p : ℕ) (y : ℝ) : ineqPenaltyTerm p y = (max 0 y) ^ p := rfl

lemma ineqPenaltyTerm_nonneg (p : ℕ) (y : ℝ) : 0 ≤ ineqPenaltyTerm p y :=
  pow_nonneg (le_max_left 0 y) p

/-- Continuity of `ineqPenaltyTerm p` on `ℝ`. -/
theorem continuous_ineqPenaltyTerm (p : ℕ) : Continuous (ineqPenaltyTerm p) :=
  (continuous_const.max continuous_id).pow p

lemma ineqPenaltyTerm_eq_zero_of_nonpos {p : ℕ} (hp : 1 ≤ p) {y : ℝ} (hy : y ≤ 0) :
    ineqPenaltyTerm p y = 0 := by
  simp [max_eq_left hy, zero_pow (Nat.one_le_iff_ne_zero.mp hp)]

lemma ineqPenaltyTerm_pos_of_pos (p : ℕ) {y : ℝ} (hy : 0 < y) : 0 < ineqPenaltyTerm p y := by
  simp [max_eq_right hy.le, pow_pos hy p]

/-- For `1 ≤ p`, `ineqPenaltyTerm p y = 0` if and only if `y ≤ 0`. -/
theorem ineqPenaltyTerm_eq_zero_iff {p : ℕ} (hp : 1 ≤ p) {y : ℝ} :
    ineqPenaltyTerm p y = 0 ↔ y ≤ 0 := by
  refine ⟨fun hz ↦ ?_, ineqPenaltyTerm_eq_zero_of_nonpos hp⟩
  by_contra hy
  exact (ineqPenaltyTerm_pos_of_pos p (lt_of_not_ge hy)).ne' hz

/-- At exponent `p = 0`, `ineqPenaltyTerm 0 y` is identically `1`. -/
@[grind =]
lemma ineqPenaltyTerm_zero (y : ℝ) : ineqPenaltyTerm 0 y = 1 := by simp

/-- **Sharpness of `1 ≤ p` in `ineqPenaltyTerm`**: at `p = 0`, the feasible negative input
`y = -1 ≤ 0` evaluates to `ineqPenaltyTerm 0 (-1) = 1 ≠ 0`, violating zero penalty on `(-∞, 0]`. -/
theorem ineqPenaltyTerm_zero_ne_zero : ineqPenaltyTerm 0 (-1) ≠ 0 := by simp

/-- The `p`-power equality penalty kernel $\psi(y) = |y|^p$. -/
def eqPenaltyTerm (p : ℕ) (y : ℝ) : ℝ := |y| ^ p

lemma eqPenaltyTerm_def (p : ℕ) : eqPenaltyTerm p = fun y ↦ |y| ^ p := rfl

@[simp, grind =]
lemma eqPenaltyTerm_apply (p : ℕ) (y : ℝ) : eqPenaltyTerm p y = |y| ^ p := rfl

lemma eqPenaltyTerm_nonneg (p : ℕ) (y : ℝ) : 0 ≤ eqPenaltyTerm p y :=
  pow_nonneg (abs_nonneg y) p

/-- Continuity of `eqPenaltyTerm p` on `ℝ`. -/
theorem continuous_eqPenaltyTerm (p : ℕ) : Continuous (eqPenaltyTerm p) :=
  continuous_abs.pow p

lemma eqPenaltyTerm_zero {p : ℕ} (hp : 1 ≤ p) : eqPenaltyTerm p 0 = 0 := by
  simp [zero_pow (Nat.one_le_iff_ne_zero.mp hp)]

lemma eqPenaltyTerm_pos_of_ne_zero (p : ℕ) {y : ℝ} (hy : y ≠ 0) : 0 < eqPenaltyTerm p y :=
  pow_pos (abs_pos.mpr hy) p

/-- For `1 ≤ p`, `eqPenaltyTerm p y = 0` if and only if `y = 0`. -/
theorem eqPenaltyTerm_eq_zero_iff {p : ℕ} (hp : 1 ≤ p) {y : ℝ} :
    eqPenaltyTerm p y = 0 ↔ y = 0 := by
  simp [eqPenaltyTerm, pow_eq_zero_iff (Nat.one_le_iff_ne_zero.mp hp)]

/-- The `p`-power functional penalty
$\alpha(x) = \sum_i [\max\{0, g_i(x)\}]^p + \sum_j |h_j(x)|^p$ for inequality constraints `g` and
equality constraints `h`. -/
def functionalPenalty [Fintype ι] [Fintype κ] (p : ℕ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : ℝ :=
  (∑ i, ineqPenaltyTerm p (g i x)) + (∑ j, eqPenaltyTerm p (h j x))

lemma functionalPenalty_def [Fintype ι] [Fintype κ] (p : ℕ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) :
    functionalPenalty p g h =
      fun x ↦ (∑ i, ineqPenaltyTerm p (g i x)) + (∑ j, eqPenaltyTerm p (h j x)) := rfl

@[simp, grind =]
lemma functionalPenalty_apply [Fintype ι] [Fintype κ] (p : ℕ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) :
    functionalPenalty p g h x =
      (∑ i, ineqPenaltyTerm p (g i x)) + (∑ j, eqPenaltyTerm p (h j x)) := rfl

lemma functionalPenalty_eq_compositePenalty [Fintype ι] [Fintype κ] (p : ℕ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) :
    functionalPenalty p g h =
      compositePenalty (ineqPenaltyTerm p) (eqPenaltyTerm p) g h := rfl

lemma functionalPenalty_nonneg [Fintype ι] [Fintype κ] (p : ℕ)
    (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) :
    0 ≤ functionalPenalty p g h x :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ ineqPenaltyTerm_nonneg p (g i x))
    (Finset.sum_nonneg fun j _ ↦ eqPenaltyTerm_nonneg p (h j x))

/-- For any integer `1 ≤ p` and continuous constraint families `g` and `h`,
`functionalPenalty p g h` is an exterior penalty for `{x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}`. -/
theorem isExteriorPenalty_functionalPenalty [TopologicalSpace X] [Fintype ι] [Fintype κ]
    {p : ℕ} {g : ι → X → ℝ} {h : κ → X → ℝ} (hp : 1 ≤ p)
    (hg : ∀ i, Continuous (g i)) (hh : ∀ j, Continuous (h j)) :
    IsExteriorPenalty {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}
      (functionalPenalty p g h) :=
  isExteriorPenalty_compositePenalty
    (continuous_ineqPenaltyTerm p)
    (fun _ hy ↦ ineqPenaltyTerm_eq_zero_of_nonpos hp hy)
    (fun _ hy ↦ ineqPenaltyTerm_pos_of_pos p hy)
    (continuous_eqPenaltyTerm p)
    (eqPenaltyTerm_zero hp)
    (fun _ hy ↦ eqPenaltyTerm_pos_of_ne_zero p hy)
    hg hh

end FunctionalPenalty

/-! ### Section V-A-1: Complex Squared-Residual Cost and Gradient Calculus -/

section ComplexResidual

variable {ι E : Type*}

/-- Sum-of-squared-magnitudes residual cost $\mathrm{cost}(x) = \sum_i \|h_i(x)\|^2$ for a finite
family of complex-valued residual maps `h : ι → E → ℂ`. -/
noncomputable def complexResidualCost [Fintype ι] (h : ι → E → ℂ) (x : E) : ℝ := ∑ i, ‖h i x‖ ^ 2

lemma complexResidualCost_def [Fintype ι] (h : ι → E → ℂ) :
    complexResidualCost h = fun x ↦ ∑ i, ‖h i x‖ ^ 2 := rfl

@[simp, grind =]
lemma complexResidualCost_apply [Fintype ι] (h : ι → E → ℂ) (x : E) :
    complexResidualCost h x = ∑ i, ‖h i x‖ ^ 2 := rfl

lemma complexResidualCost_nonneg [Fintype ι] (h : ι → E → ℂ) (x : E) :
    0 ≤ complexResidualCost h x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖h i x‖

/-- Zero-residual characterization of the complex feasible locus
$\mathcal{M} = \{x \mid h(x) = 0\}$: `complexResidualCost h x = 0` if and only if
`∀ i, h i x = 0`. -/
@[grind =]
theorem complexResidualCost_eq_zero_iff [Fintype ι] {h : ι → E → ℂ} {x : E} :
    complexResidualCost h x = 0 ↔ ∀ i, h i x = 0 := by
  rw [complexResidualCost_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖h i x‖]
  simp

/-- Real-and-imaginary decomposition of the complex squared-residual cost:
$\sum_i \|h_i(x)\|^2 = \sum_i (\mathrm{Re}(h_i(x))^2 + \mathrm{Im}(h_i(x))^2)$. -/
theorem complexResidualCost_eq_sum_re_sq_add_im_sq [Fintype ι] (h : ι → E → ℂ) (x : E) :
    complexResidualCost h x = ∑ i, ((h i x).re ^ 2 + (h i x).im ^ 2) := by
  simp only [complexResidualCost_apply, sq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]

lemma complexResidualCost_eq_functionalPenalty [Fintype ι] (h : ι → E → ℂ) (x : E) :
    complexResidualCost h x = functionalPenalty 2 Empty.elim (fun i y ↦ ‖h i y‖) x := by
  simp [complexResidualCost_apply, functionalPenalty_apply]

/-- When every complex residual component `h i` is continuous, `complexResidualCost h` is an
exterior penalty for the zero-residual set `{x | ∀ i, h i x = 0}`. -/
theorem isExteriorPenalty_complexResidualCost [TopologicalSpace E] [Fintype ι]
    {h : ι → E → ℂ} (hh : ∀ i, Continuous (h i)) :
    IsExteriorPenalty {x | ∀ i, h i x = 0} (complexResidualCost h) where
  continuous_penalty := by unfold complexResidualCost; fun_prop
  penalty_nonneg := complexResidualCost_nonneg h
  penalty_eq_zero_iff _ := complexResidualCost_eq_zero_iff

/-- Algebraic identity equating the real-imaginary derivative combination
`2 * z.re * w.re + 2 * z.im * w.im` with the compact conjugate formula
`2 * (star z * w).re`. -/
lemma two_mul_re_mul_add_two_mul_im_mul (z w : ℂ) :
    2 * z.re * w.re + 2 * z.im * w.im = 2 * (star z * w).re := by
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

section NormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-component Fréchet derivative of a squared complex magnitude `y ↦ ‖g y‖ ^ 2`: if `g` has
real Fréchet derivative `dg : E →L[ℝ] ℂ` at `x`, then `y ↦ ‖g y‖ ^ 2` has Fréchet derivative
`2 • Complex.reCLM.comp (star (g x) • dg)` at `x`, sending `v` to `2 * (star (g x) * dg v).re`
(equivalently `2 * (g x).re * (dg v).re + 2 * (g x).im * (dg v).im`). -/
theorem hasFDerivAt_norm_sq_complex {g : E → ℂ} {dg : E →L[ℝ] ℂ} {x : E}
    (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y ↦ ‖g y‖ ^ 2) (2 • Complex.reCLM.comp (star (g x) • dg)) x := by
  have hre : HasFDerivAt (fun y ↦ (g y).re) (Complex.reCLM.comp dg) x :=
    Complex.reCLM.hasFDerivAt.comp x hg
  have him : HasFDerivAt (fun y ↦ (g y).im) (Complex.imCLM.comp dg) x :=
    Complex.imCLM.hasFDerivAt.comp x hg
  have hsum := (hre.pow 2).add (him.pow 2)
  have hfun : (fun y ↦ ‖g y‖ ^ 2) = fun y ↦ (g y).re ^ 2 + (g y).im ^ 2 := by
    ext y
    simp only [sq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  rw [hfun]
  convert hsum using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [← two_mul_re_mul_add_two_mul_im_mul]

/-- Fréchet derivative of `complexResidualCost h` in compact conjugate form: if each component
`h i` has real Fréchet derivative `dh i : E →L[ℝ] ℂ` at `x`, then `complexResidualCost h` has
Fréchet derivative `2 • ∑ i, Complex.reCLM.comp (star (h i x) • dh i)` at `x`. -/
theorem hasFDerivAt_complexResidualCost [Fintype ι] {h : ι → E → ℂ} {dh : ι → E →L[ℝ] ℂ} {x : E}
    (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) :
    HasFDerivAt (complexResidualCost h)
      (2 • ∑ i, Complex.reCLM.comp (star (h i x) • dh i)) x := by
  have hsum :
      HasFDerivAt (fun y ↦ ∑ i : ι, ‖h i y‖ ^ 2)
        (∑ i : ι, (2 • Complex.reCLM.comp (star (h i x) • dh i))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_norm_sq_complex (hdh i)
  rw [← Finset.smul_sum] at hsum
  exact hsum

/-- Evaluation of `fderiv ℝ (complexResidualCost h) x` in compact conjugate form
`2 * ∑ i, (star (h i x) * dh i v).re`. -/
theorem fderiv_complexResidualCost_apply [Fintype ι] {h : ι → E → ℂ} {dh : ι → E →L[ℝ] ℂ} {x : E}
    (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) (v : E) :
    fderiv ℝ (complexResidualCost h) x v =
      2 * ∑ i, (star (h i x) * dh i v).re := by
  rw [(hasFDerivAt_complexResidualCost hdh).fderiv]
  simp

/-- Evaluation of `fderiv ℝ (complexResidualCost h) x` in expanded real-and-imaginary form
`∑ i, (2 * (h i x).re * (dh i v).re + 2 * (h i x).im * (dh i v).im)`. -/
theorem fderiv_complexResidualCost_apply_re_im [Fintype ι] {h : ι → E → ℂ} {dh : ι → E →L[ℝ] ℂ}
    {x : E} (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) (v : E) :
    fderiv ℝ (complexResidualCost h) x v =
      ∑ i, (2 * (h i x).re * (dh i v).re + 2 * (h i x).im * (dh i v).im) := by
  rw [fderiv_complexResidualCost_apply hdh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [two_mul_re_mul_add_two_mul_im_mul]

end NormedSpace

section HilbertSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space gradient of `complexResidualCost h`: if each `h i` has real Fréchet derivative
`dh i : E →L[ℝ] ℂ` at `x`, then `complexResidualCost h` has gradient
`2 • ∑ i, (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp (star (h i x) • dh i))` at `x`. -/
theorem hasGradientAt_complexResidualCost [Fintype ι] {h : ι → E → ℂ} {dh : ι → E →L[ℝ] ℂ} {x : E}
    (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) :
    HasGradientAt (complexResidualCost h)
      (2 • ∑ i, (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp (star (h i x) • dh i)))
      x := by
  have hf := (hasFDerivAt_complexResidualCost hdh).hasGradientAt
  simpa only [map_nsmul, map_sum] using hf

/-- Decomposition of `gradient (complexResidualCost h) x` in terms of the real-part and
imaginary-part component gradients:
$\nabla \mathrm{cost}(x) = \sum_i (2 h_i^{\mathrm{Re}}(x) \nabla h_i^{\mathrm{Re}}(x) +
2 h_i^{\mathrm{Im}}(x) \nabla h_i^{\mathrm{Im}}(x))$. -/
theorem gradient_complexResidualCost_eq_sum_re_im [Fintype ι] {h : ι → E → ℂ}
    {dh : ι → E →L[ℝ] ℂ} {x : E} (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) :
    gradient (complexResidualCost h) x =
      ∑ i, ((2 * (h i x).re) • gradient (fun y ↦ (h i y).re) x +
        (2 * (h i x).im) • gradient (fun y ↦ (h i y).im) x) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  simp only [toDual_gradient, map_sum, map_add, map_smul, sum_apply, add_apply, smul_apply,
    smul_eq_mul]
  rw [fderiv_complexResidualCost_apply_re_im hdh]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : fderiv ℝ (fun y ↦ (h i y).re) x = Complex.reCLM.comp (dh i) :=
    (Complex.reCLM.hasFDerivAt.comp x (hdh i)).fderiv
  have him : fderiv ℝ (fun y ↦ (h i y).im) x = Complex.imCLM.comp (dh i) :=
    (Complex.imCLM.hasFDerivAt.comp x (hdh i)).fderiv
  simp [hre, him]

end HilbertSpace

section Euclidean

variable {κ : Type*}

/-- Complex residual Jacobian matrix on `EuclideanSpace ℝ κ`, with `(i, k)` entry given by
evaluating `dh i` on `EuclideanSpace.single k 1`. -/
noncomputable def complexResidualJacobian (dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℂ) :
    Matrix ι κ ℂ :=
  fun i k ↦ by classical exact dh i (EuclideanSpace.single k 1)

lemma complexResidualJacobian_def (dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℂ) :
    complexResidualJacobian dh =
      fun i k ↦ by classical exact dh i (EuclideanSpace.single k 1) := rfl

@[simp, grind =]
lemma complexResidualJacobian_apply [DecidableEq κ]
    (dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℂ) (i : ι) (k : κ) :
    complexResidualJacobian dh i k = dh i (EuclideanSpace.single k 1) := by
  simp only [complexResidualJacobian]; congr 1; ext j; simp

/-- Coordinate formula for `gradient (complexResidualCost h) x` on `EuclideanSpace ℝ κ` in terms
of `complexResidualJacobian` (requiring no `DecidableEq κ` assumption). -/
theorem gradient_complexResidualCost_ofLp [Fintype ι] [Fintype κ]
    {h : ι → EuclideanSpace ℝ κ → ℂ} {dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℂ}
    {x : EuclideanSpace ℝ κ} (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) (k : κ) :
    (gradient (complexResidualCost h) x).ofLp k =
      2 * ∑ i, (star (h i x) * complexResidualJacobian dh i k).re := by
  classical
  have hinner :
      inner ℝ (gradient (complexResidualCost h) x) (EuclideanSpace.single k (1 : ℝ)) =
        (gradient (complexResidualCost h) x).ofLp k := by
    simpa using EuclideanSpace.inner_single_right k (1 : ℝ) (gradient (complexResidualCost h) x)
  rw [← hinner, inner_gradient_left, fderiv_complexResidualCost_apply hdh]
  simp

/-- Concrete coordinate formula for `gradient (complexResidualCost h) x` on `EuclideanSpace ℝ κ`
evaluated along the `k`-th standard basis vector `EuclideanSpace.single k 1`. -/
theorem gradient_complexResidualCost_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    {h : ι → EuclideanSpace ℝ κ → ℂ} {dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℂ}
    {x : EuclideanSpace ℝ κ} (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) (k : κ) :
    gradient (complexResidualCost h) x k =
      2 * ∑ i, (star (h i x) * dh i (EuclideanSpace.single k 1)).re := by
  simpa using gradient_complexResidualCost_ofLp hdh k

end Euclidean

end ComplexResidual

/-! ### Section V-B-1: Real Squared-Residual Cost and Jacobian-Transpose Gradient -/

section RealResidual

variable {ι E : Type*}

/-- Sum-of-squares residual cost $\mathrm{cost}(x) = \sum_i h_i(x)^2$ for a finite family of
real-valued residual maps `h : ι → E → ℝ`. -/
def realResidualCost [Fintype ι] (h : ι → E → ℝ) (x : E) : ℝ := ∑ i, (h i x) ^ 2

lemma realResidualCost_def [Fintype ι] (h : ι → E → ℝ) :
    realResidualCost h = fun x ↦ ∑ i, (h i x) ^ 2 := rfl

@[simp, grind =]
lemma realResidualCost_apply [Fintype ι] (h : ι → E → ℝ) (x : E) :
    realResidualCost h x = ∑ i, (h i x) ^ 2 := rfl

lemma realResidualCost_nonneg [Fintype ι] (h : ι → E → ℝ) (x : E) :
    0 ≤ realResidualCost h x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i x)

/-- Zero-residual characterization of the real feasible locus $\mathcal{M} = \{x \mid h(x) = 0\}$:
`realResidualCost h x = 0` if and only if `∀ i, h i x = 0`. -/
@[grind =]
theorem realResidualCost_eq_zero_iff [Fintype ι] {h : ι → E → ℝ} {x : E} :
    realResidualCost h x = 0 ↔ ∀ i, h i x = 0 := by
  rw [realResidualCost_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (h i x)]
  simp

lemma complexResidualCost_ofReal [Fintype ι] (h : ι → E → ℝ) (x : E) :
    complexResidualCost (fun i y ↦ (h i y : ℂ)) x = realResidualCost h x := by
  simp [complexResidualCost_apply, realResidualCost_apply, sq_abs]

lemma realResidualCost_eq_functionalPenalty [Fintype ι] (h : ι → E → ℝ) (x : E) :
    realResidualCost h x = functionalPenalty 2 Empty.elim h x := by
  simp [realResidualCost_apply, functionalPenalty_apply, sq_abs]

/-- When every real residual component `h i` is continuous, `realResidualCost h` is an exterior
penalty for `{x | ∀ i, h i x = 0}`. -/
theorem isExteriorPenalty_realResidualCost [TopologicalSpace E] [Fintype ι]
    {h : ι → E → ℝ} (hh : ∀ i, Continuous (h i)) :
    IsExteriorPenalty {x | ∀ i, h i x = 0} (realResidualCost h) where
  continuous_penalty := by unfold realResidualCost; fun_prop
  penalty_nonneg := realResidualCost_nonneg h
  penalty_eq_zero_iff _ := realResidualCost_eq_zero_iff

section NormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-component Fréchet derivative of a squared real residual `y ↦ (g y) ^ 2`. -/
theorem hasFDerivAt_sq_real {g : E → ℝ} {dg : E →L[ℝ] ℝ} {x : E}
    (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y ↦ (g y) ^ 2) ((2 * g x) • dg) x := by
  convert hg.pow 2 using 1
  ext v
  simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]

/-- Fréchet derivative of `realResidualCost h`: if each `h i` has Fréchet derivative `dh i` at `x`,
then `realResidualCost h` has Fréchet derivative `∑ i, (2 * h i x) • dh i` at `x`. -/
theorem hasFDerivAt_realResidualCost [Fintype ι] {h : ι → E → ℝ} {dh : ι → E →L[ℝ] ℝ} {x : E}
    (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) :
    HasFDerivAt (realResidualCost h) (∑ i, (2 * h i x) • dh i) x :=
  HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_sq_real (hdh i)

/-- Evaluation of `fderiv ℝ (realResidualCost h) x` at `v : E` as `∑ i, 2 * h i x * dh i v`. -/
theorem fderiv_realResidualCost_apply [Fintype ι] {h : ι → E → ℝ} {dh : ι → E →L[ℝ] ℝ} {x : E}
    (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) (v : E) :
    fderiv ℝ (realResidualCost h) x v = ∑ i, 2 * h i x * dh i v := by
  rw [(hasFDerivAt_realResidualCost hdh).fderiv]
  simp [mul_assoc]

end NormedSpace

section HilbertSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space gradient of `realResidualCost h`: if each `h i` has Fréchet derivative `dh i` at
`x`, then `realResidualCost h` has gradient
`∑ i, (2 * h i x) • (InnerProductSpace.toDual ℝ E).symm (dh i)` at `x`. -/
theorem hasGradientAt_realResidualCost [Fintype ι] {h : ι → E → ℝ} {dh : ι → E →L[ℝ] ℝ} {x : E}
    (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) :
    HasGradientAt (realResidualCost h)
      (∑ i, (2 * h i x) • (InnerProductSpace.toDual ℝ E).symm (dh i)) x := by
  have hf := (hasFDerivAt_realResidualCost hdh).hasGradientAt
  simpa only [map_sum, map_smul] using hf

/-- Gradient of `realResidualCost h` expressed directly in terms of component gradients `gh i`:
if `HasGradientAt (h i) (gh i) x` for all `i`, then `realResidualCost h` has gradient
`∑ i, (2 * h i x) • gh i` at `x`. -/
theorem hasGradientAt_realResidualCost_of_hasGradientAt [Fintype ι] {h : ι → E → ℝ}
    {gh : ι → E} {x : E} (hgh : ∀ i, HasGradientAt (h i) (gh i) x) :
    HasGradientAt (realResidualCost h) (∑ i, (2 * h i x) • gh i) x := by
  have hf := hasGradientAt_realResidualCost fun i ↦ (hgh i).hasFDerivAt
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hf

/-- Component-gradient sum formula $\nabla \sum_i h_i(x)^2 = \sum_i 2 h_i(x) \nabla h_i(x)$ at any
point `x` where all residual components are differentiable. -/
theorem gradient_realResidualCost_eq_sum [Fintype ι] {h : ι → E → ℝ} {x : E}
    (hh : ∀ i, DifferentiableAt ℝ (h i) x) :
    gradient (realResidualCost h) x = ∑ i, (2 * h i x) • gradient (h i) x :=
  (hasGradientAt_realResidualCost_of_hasGradientAt fun i ↦ (hh i).hasGradientAt).gradient

end HilbertSpace

section Euclidean

variable {κ : Type*}

/-- Real residual Jacobian matrix $J_h(x)$ of a family of Fréchet derivatives
`dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ`, with `(i, k)` entry given by evaluating `dh i` on
`EuclideanSpace.single k 1`. -/
noncomputable def residualJacobian (dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ) :
    Matrix ι κ ℝ :=
  fun i k ↦ by classical exact dh i (EuclideanSpace.single k 1)

lemma residualJacobian_def (dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ) :
    residualJacobian dh =
      fun i k ↦ by classical exact dh i (EuclideanSpace.single k 1) := rfl

@[simp, grind =]
lemma residualJacobian_apply [DecidableEq κ]
    (dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ) (i : ι) (k : κ) :
    residualJacobian dh i k = dh i (EuclideanSpace.single k 1) := by
  simp only [residualJacobian]; congr 1; ext j; simp

/-- **Jacobian-transpose gradient formula** $\nabla \mathrm{cost}(x) = 2 J_h(x)^T h(x)$ on
`EuclideanSpace ℝ κ`: if each `h i` has Fréchet derivative `dh i` at `x`, then
`(gradient (realResidualCost h) x).ofLp` equals
`2 • ((residualJacobian dh).transpose *ᵥ fun i ↦ h i x)`. -/
theorem gradient_realResidualCost_ofLp [Fintype ι] [Fintype κ]
    {h : ι → EuclideanSpace ℝ κ → ℝ} {dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ κ} (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) :
    (gradient (realResidualCost h) x).ofLp =
      2 • ((residualJacobian dh).transpose *ᵥ fun i ↦ h i x) := by
  classical
  funext k
  have hinner :
      inner ℝ (gradient (realResidualCost h) x) (EuclideanSpace.single k (1 : ℝ)) =
        (gradient (realResidualCost h) x).ofLp k := by
    simpa using EuclideanSpace.inner_single_right k (1 : ℝ) (gradient (realResidualCost h) x)
  rw [← hinner, inner_gradient_left, fderiv_realResidualCost_apply hdh]
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, residualJacobian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coordinate-level evaluation of the Jacobian-transpose gradient formula on
`EuclideanSpace ℝ κ`. -/
theorem gradient_realResidualCost_apply [Fintype ι] [Fintype κ]
    {h : ι → EuclideanSpace ℝ κ → ℝ} {dh : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ κ} (hdh : ∀ i, HasFDerivAt (h i) (dh i) x) (k : κ) :
    gradient (realResidualCost h) x k =
      2 * ((residualJacobian dh).transpose *ᵥ fun i ↦ h i x) k := by
  simpa [nsmul_eq_mul] using congr_fun (gradient_realResidualCost_ofLp hdh) k

end Euclidean

end RealResidual

/-! ### Non-Degenerate Two-Dimensional Nonlinear Benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section BenchmarkFin2

/-- Nonlinear quadratic inequality constraint $g_0(x) = x_0^2 + x_1^2 - 1 \le 0$ (closed unit disk
voltage-magnitude bound) on `EuclideanSpace ℝ (Fin 2)`. -/
def benchmarkIneqConstraint : Unit → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1

/-- Nonlinear two-component real residual map on `EuclideanSpace ℝ (Fin 2)` with components
$h_0(x) = x_0^2 + x_1^2 - 1$ and $h_1(x) = x_0 x_1$. -/
def benchmarkRealResidual : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1, fun x ↦ x 0 * x 1]

/-- Nonlinear two-component complex residual map on `EuclideanSpace ℝ (Fin 2)` modeling a complex
voltage residual $V(x)^2 - 1$ alongside $V(x) - 1$ for $V(x) = x_0 + i x_1$. -/
def benchmarkComplexResidual : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ :=
  ![fun x ↦ ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ^ 2 - 1,
    fun x ↦ ((x 0 : ℂ) - 1) + (x 1 : ℂ) * Complex.I]

lemma continuous_benchmarkIneqConstraint (u : Unit) :
    Continuous (benchmarkIneqConstraint u) := by
  unfold benchmarkIneqConstraint; fun_prop

lemma continuous_benchmarkRealResidual (i : Fin 2) :
    Continuous (benchmarkRealResidual i) := by
  fin_cases i <;> (dsimp [benchmarkRealResidual]; fun_prop)

lemma continuous_benchmarkComplexResidual (i : Fin 2) :
    Continuous (benchmarkComplexResidual i) := by
  fin_cases i <;> (dsimp [benchmarkComplexResidual]; fun_prop)

/-- Concrete `IsExteriorPenalty` instance for the quadratic functional penalty combining
`benchmarkIneqConstraint` and `benchmarkRealResidual` on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsExteriorPenaltyBenchmarkFunctional :
    IsExteriorPenalty
      {x : EuclideanSpace ℝ (Fin 2) |
        (∀ u, benchmarkIneqConstraint u x ≤ 0) ∧ (∀ i, benchmarkRealResidual i x = 0)}
      (functionalPenalty 2 benchmarkIneqConstraint benchmarkRealResidual) :=
  isExteriorPenalty_functionalPenalty (by decide)
    continuous_benchmarkIneqConstraint continuous_benchmarkRealResidual

/-- Concrete `IsExteriorPenalty` instance for `realResidualCost benchmarkRealResidual` on
`EuclideanSpace ℝ (Fin 2)`. -/
instance instIsExteriorPenaltyBenchmarkReal :
    IsExteriorPenalty {x : EuclideanSpace ℝ (Fin 2) | ∀ i, benchmarkRealResidual i x = 0}
      (realResidualCost benchmarkRealResidual) :=
  isExteriorPenalty_realResidualCost continuous_benchmarkRealResidual

/-- Concrete `IsExteriorPenalty` instance for `complexResidualCost benchmarkComplexResidual` on
`EuclideanSpace ℝ (Fin 2)`. -/
instance instIsExteriorPenaltyBenchmarkComplex :
    IsExteriorPenalty {x : EuclideanSpace ℝ (Fin 2) | ∀ i, benchmarkComplexResidual i x = 0}
      (complexResidualCost benchmarkComplexResidual) :=
  isExteriorPenalty_complexResidualCost continuous_benchmarkComplexResidual

/-- Explicit Fréchet derivative family for `benchmarkRealResidual` at
`x : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def benchmarkRealFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ![(2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
    (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]

/-- Proof that `benchmarkRealFDeriv x` is the exact Fréchet derivative of `benchmarkRealResidual`
at every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_benchmarkRealResidual (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (benchmarkRealResidual i) (benchmarkRealFDeriv x i) x := by
  have hp0 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  fin_cases i
  · dsimp [benchmarkRealResidual, benchmarkRealFDeriv]
    simpa using ((hasFDerivAt_sq_real hp0).add (hasFDerivAt_sq_real hp1)).sub_const 1
  · dsimp [benchmarkRealResidual, benchmarkRealFDeriv]
    convert hp0.mul hp1 using 1
    ext v
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring

/-- Explicit real Fréchet derivative family for `benchmarkComplexResidual` at
`x : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def benchmarkComplexFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  let dV : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  ![(2 * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) • dV, dV]

/-- Proof that `benchmarkComplexFDeriv x` is the exact real Fréchet derivative of
`benchmarkComplexResidual` at every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_benchmarkComplexResidual (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (benchmarkComplexResidual i) (benchmarkComplexFDeriv x i) x := by
  let L0 := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  let L1 := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 : ℂ)) L0 x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 : ℂ)) L1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hdV : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 : ℂ) + (y 1 : ℂ) * Complex.I)
      (L0 + Complex.I • L1) x := by
    convert hc0.add (hc1.mul_const Complex.I) using 1
  fin_cases i
  · dsimp [benchmarkComplexResidual, benchmarkComplexFDeriv]
    convert (hdV.pow 2).sub_const 1 using 1; ext v
    simp only [L0, L1, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, EuclideanSpace.coe_proj, smul_eq_mul, Nat.add_one_sub_one, pow_one,
      nsmul_eq_mul, Nat.cast_ofNat]
  · dsimp [benchmarkComplexResidual, benchmarkComplexFDeriv]
    convert (hc0.sub_const 1).add (hc1.mul_const Complex.I) using 1

/-- Sanity check on `EuclideanSpace ℝ (Fin 2)`: at the nominal point `(1, 0)` all three benchmark
penalties vanish, whereas at the infeasible point `(2, 1)` we obtain strictly positive costs
`realResidualCost = 20`, `complexResidualCost = 22`, exact real Jacobian-transpose gradient
`(36, 24)`, and exact complex residual cost gradient `(34, 26)`. -/
theorem benchmark_nonlinear_fin2_sanity :
    let xNom : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xInf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    functionalPenalty 2 benchmarkIneqConstraint benchmarkRealResidual xNom = 0 ∧
      realResidualCost benchmarkRealResidual xNom = 0 ∧
      complexResidualCost benchmarkComplexResidual xNom = 0 ∧
      realResidualCost benchmarkRealResidual xInf = 20 ∧
      complexResidualCost benchmarkComplexResidual xInf = 22 ∧
      gradient (realResidualCost benchmarkRealResidual) xInf 0 = 36 ∧
      gradient (realResidualCost benchmarkRealResidual) xInf 1 = 24 ∧
      gradient (complexResidualCost benchmarkComplexResidual) xInf 0 = 34 ∧
      gradient (complexResidualCost benchmarkComplexResidual) xInf 1 = 26 := by
  intro xNom xInf
  have hreal (k : Fin 2) :=
    gradient_realResidualCost_apply (hasFDerivAt_benchmarkRealResidual xInf) k
  have hcomp (k : Fin 2) :=
    gradient_complexResidualCost_apply (hasFDerivAt_benchmarkComplexResidual xInf) k
  refine ⟨by simp [functionalPenalty_apply, Fin.sum_univ_two, benchmarkIneqConstraint,
      benchmarkRealResidual, xNom],
    by simp [realResidualCost_apply, Fin.sum_univ_two, benchmarkRealResidual, xNom],
    by simp [Fin.sum_univ_two, benchmarkComplexResidual, xNom],
    by norm_num [realResidualCost_apply, Fin.sum_univ_two, benchmarkRealResidual, xInf],
    by rw [complexResidualCost_eq_sum_re_sq_add_im_sq]
       norm_num [Fin.sum_univ_two, benchmarkComplexResidual, sq, xInf], ?_, ?_, ?_, ?_⟩
  · rw [hreal 0]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      residualJacobian_apply, benchmarkRealFDeriv, benchmarkRealResidual, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, xInf]; norm_num
  · rw [hreal 1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      residualJacobian_apply, benchmarkRealFDeriv, benchmarkRealResidual, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, xInf]; norm_num
  · rw [hcomp 0]
    simp only [Fin.sum_univ_two, benchmarkComplexFDeriv, benchmarkComplexResidual,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, EuclideanSpace.coe_proj,
      smul_eq_mul, RCLike.star_def, EuclideanSpace.single, PiLp.single_apply, sq, xInf]; norm_num
  · rw [hcomp 1]
    simp only [Fin.sum_univ_two, benchmarkComplexFDeriv, benchmarkComplexResidual,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, EuclideanSpace.coe_proj,
      smul_eq_mul, RCLike.star_def, EuclideanSpace.single, PiLp.single_apply, sq, xInf]; norm_num

end BenchmarkFin2

end Papers.«arxiv_2507_06883».PowerFlow
