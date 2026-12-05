module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max M. Chumley, Firas A. Khasawneh,
   "Dynamical System Parameter Path Optimization using Persistent Homology", arXiv:2505.00782,
   https://arxiv.org/abs/2505.00782v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Adjoint Sensitivity and Parameter-to-Point-Cloud Pipeline Calculus

This module formalizes Section 2.3 (`\label{sec:parameter_nav}`, Eqs. (2)–(4) and Fig. 3
`\label{fig:par_diff}`) of Max M. Chumley and Firas A. Khasawneh, *Dynamical System Parameter
Path Optimization using Persistent Homology* (`arXiv:2505.00782v1`), under standard Lean axioms.

In Section 2.3, the persistence-optimization pipeline is augmented with the parameter space
$\mathcal{D}$ of a dynamical system $\dot{x} = f(x(t), t, \mu)$ via the trajectory-sampling map
$B' : \mathcal{D} \to \mathcal{M}$, yielding the three-stage differentiable map
$$\mathcal{D} \xrightarrow{B'} \mathcal{M}
  \xrightarrow{B} \mathrm{Pers} \xrightarrow{V} \mathbb{R}.$$
Differentiation through the ODE integrator $B'$ uses the continuous-time adjoint sensitivity
method of Chen et al. (2018).

## Main declarations

- `Papers.arxiv_2505_00782.IsParamODESolutionOn`,
  `Papers.arxiv_2505_00782.picard_eq_of_isParamODESolutionOn`,
  `Papers.arxiv_2505_00782.picard_eq_at_time_of_isParamODESolutionOn`,
  `Papers.arxiv_2505_00782.terminalLoss_eq_picard_integral`: parameterized ODE trajectories and
  the Picard integral loss representation.
- `Papers.arxiv_2505_00782.IsForwardSensitivityOn`,
  `Papers.arxiv_2505_00782.IsForwardSensitivityOn.unique_of_opNorm_le`,
  `Papers.arxiv_2505_00782.norm_forwardSensitivity_le_gronwallBound`: linearized forward
  parameter-variation ODE, Grönwall uniqueness, and forward sensitivity growth bound.
- `Papers.arxiv_2505_00782.IsAdjointSolutionOn`,
  `Papers.arxiv_2505_00782.IsAdjointSolutionOn.unique_of_terminal_eq`,
  `Papers.arxiv_2505_00782.hasDerivAt_inner_adjoint_forwardSensitivity`,
  `Papers.arxiv_2505_00782.inner_terminal_eq_integral_of_adjoint`: Hilbert-space adjoint ODE
  $\dot{a}(t) = -(df_x(t))^* a(t)$, terminal-value uniqueness, and Lagrange duality identity.
- `Papers.arxiv_2505_00782.adjoint_sensitivity_directional_eq_integral`,
  `Papers.arxiv_2505_00782.adjoint_sensitivity_hasGradientAt`,
  `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_eq_integral`,
  `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_eq_neg_backward_integral`,
  `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_eq_neg_forward_integral_of_neg_terminal`:
  continuous-time adjoint sensitivity gradient theorems in forward-limit and Chen et al.
  backward-limit forms.
- `Papers.arxiv_2505_00782.norm_adjoint_le_exp_of_opNorm_le`,
  `Papers.arxiv_2505_00782.norm_adjoint_sensitivity_integral_le`,
  `Papers.arxiv_2505_00782.norm_adjoint_sensitivity_integral_le_exp`: backward exponential
  Grönwall growth of the adjoint state and parameter-gradient amplification bounds.
- `Papers.arxiv_2505_00782.euclideanMatrixCLM`,
  `Papers.arxiv_2505_00782.euclideanMatrixCLM_adjoint_apply`,
  `Papers.arxiv_2505_00782.isAdjointSolutionOn_euclidean_iff_vecMul`,
  `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_euclidean_vecMul`,
  `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_euclidean_neg_backward_vecMul`,
  `Papers.arxiv_2505_00782.not_printed_eq3_forward_sign_scalar_linear`: finite-dimensional
  Euclidean row-vector Jacobian formulas $a(t)^T (\partial f / \partial x)$ and
  $a(t)^T (\partial f / \partial \mu)$, together with a concrete counterexample to the forward-limit
  minus sign.
- `Papers.arxiv_2505_00782.trajectorySampleMap`,
  `Papers.arxiv_2505_00782.cloudPartialGrad`,
  `Papers.arxiv_2505_00782.multiSample_adjoint_hasGradientAt`,
  `Papers.arxiv_2505_00782.multiSample_adjoint_grad_eq_sum_integral`,
  `Papers.arxiv_2505_00782.fullPipeline`,
  `Papers.arxiv_2505_00782.hasFDerivAt_fullPipeline`,
  `Papers.arxiv_2505_00782.hasGradientAt_fullPipeline`,
  `Papers.arxiv_2505_00782.hasGradientAt_fullPipeline_adjoint`,
  `Papers.arxiv_2505_00782.fullPipeline_multiSample_adjoint_hasGradientAt`,
  `Papers.arxiv_2505_00782.eventually_fullPipeline_strict_descent`,
  `Papers.arxiv_2505_00782.exists_pos_step_fullPipeline_lt`,
  `Papers.arxiv_2505_00782.planarForcedSystem_pipeline_benchmark`: multi-sample point-cloud
  adjoint sensitivity, full $V \circ B \circ B'$ chain rule and Hilbert backpropagation, strict
  gradient-descent decrease, and a two-dimensional concrete benchmark.

## Source correspondence

- `Sections/methods.tex`, Section 2.3, lines 38–41, Eq. (2):
  `IsParamODESolutionOn`, `picard_eq_of_isParamODESolutionOn`,
  `picard_eq_at_time_of_isParamODESolutionOn`, `terminalLoss_eq_picard_integral`.
- `Sections/methods.tex`, Section 2.3, lines 42–49, Eqs. (3)–(4):
  `IsForwardSensitivityOn`, `IsAdjointSolutionOn`, `inner_terminal_eq_integral_of_adjoint`,
  `adjoint_sensitivity_directional_eq_integral`, `adjoint_sensitivity_hasGradientAt`,
  `adjoint_sensitivity_grad_eq_integral`, `adjoint_sensitivity_grad_eq_neg_backward_integral`,
  `isAdjointSolutionOn_euclidean_iff_vecMul`, `adjoint_sensitivity_grad_euclidean_vecMul`,
  `adjoint_sensitivity_grad_euclidean_neg_backward_vecMul`.
- `Sections/methods.tex`, Section 2.3, line 50 (parameter-state sensitivity amplification):
  `norm_forwardSensitivity_le_gronwallBound`, `norm_adjoint_le_exp_of_opNorm_le`,
  `norm_adjoint_sensitivity_integral_le`, `norm_adjoint_sensitivity_integral_le_exp`.
- `Sections/methods.tex`, Section 2.3, lines 38, 50–58 and Fig. 3:
  `trajectorySampleMap`, `hasFDerivAt_trajectorySampleMap`, `cloudPartialGrad`,
  `multiSample_adjoint_hasGradientAt`, `multiSample_adjoint_grad_eq_sum_integral`, `fullPipeline`,
  `hasFDerivAt_fullPipeline`, `hasGradientAt_fullPipeline`, `hasGradientAt_fullPipeline_adjoint`,
  `fullPipeline_multiSample_adjoint_hasGradientAt`, `eventually_fullPipeline_strict_descent`,
  `exists_pos_step_fullPipeline_lt`.

## Formalization Notes

In `Sections/methods.tex` (arXiv:2505.00782v1, Section 2.3, line 44, Eq. (3)), the parameter
gradient cited from Chen et al. (2018) is written with forward integration limits as
$$\frac{\partial L}{\partial \mu}
  = -\int_{t_0}^{t_f} a(t)^T \frac{\partial f(x(t), t, \mu)}{\partial \mu}\,dt$$
alongside the adjoint state $a(t) = \partial L / \partial x(t)$ governed by Eq. (4),
$da(t)/dt = -a(t)^T (\partial f/\partial x)$. In Chen et al. (2018), the leading minus sign pairs
with backward integration from $t_f$ to $t_0$:
$$-\int_{t_f}^{t_0} a(t)^T \frac{\partial f}{\partial \mu}\,dt
  = +\int_{t_0}^{t_f} a(t)^T \frac{\partial f}{\partial \mu}\,dt.$$
Under terminal condition $a(t_f) = \nabla L(x(t_f))$ and Eq. (4), the forward-limit integral carries
a plus sign (`adjoint_sensitivity_grad_eq_integral`, `adjoint_sensitivity_grad_euclidean_vecMul`)
and equals the negated backward-limit integral (`adjoint_sensitivity_grad_eq_neg_backward_integral`,
`adjoint_sensitivity_grad_euclidean_neg_backward_vecMul`). Theorem
`not_printed_eq3_forward_sign_scalar_linear` exhibits a smooth scalar constant-velocity system on
`EuclideanSpace ℝ (Fin 1)` over $[0, 1]$ satisfying all standing assumptions where the true
gradient is $+1$ while the negated forward integral evaluates to $-1$.
-/

@[expose] public section

namespace Papers.arxiv_2505_00782

open MeasureTheory Set Filter Matrix InnerProductSpace
open scoped RealInnerProductSpace Topology Gradient

/-! ### Parameterized ODE trajectories and Picard integral representation -/

section ParamODE

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a solution of the parameterized ODE `dx/dt = f (x t) t μ` on `[t₀, t_f]`
if `t₀ ≤ t_f`, `x` is continuous on `[t₀, t_f]`, and `x` has derivative `f (x t) t μ` at every
`t ∈ [t₀, t_f]`. -/
def IsParamODESolutionOn (f : E → ℝ → P → E) (μ : P) (x : ℝ → E) (t₀ t_f : ℝ) : Prop :=
  t₀ ≤ t_f ∧ ContinuousOn x (Icc t₀ t_f) ∧ ∀ t ∈ Icc t₀ t_f, HasDerivAt x (f (x t) t μ) t

/-- Definitional unfolding of `IsParamODESolutionOn`. -/
lemma isParamODESolutionOn_def (f : E → ℝ → P → E) (μ : P) (x : ℝ → E) (t₀ t_f : ℝ) :
    IsParamODESolutionOn f μ x t₀ t_f =
      (t₀ ≤ t_f ∧ ContinuousOn x (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, HasDerivAt x (f (x t) t μ) t) :=
  rfl

/-- Unfolding equivalence for `IsParamODESolutionOn`. -/
@[simp, grind =]
lemma isParamODESolutionOn_iff {f : E → ℝ → P → E} {μ : P} {x : ℝ → E} {t₀ t_f : ℝ} :
    IsParamODESolutionOn f μ x t₀ t_f ↔
      t₀ ≤ t_f ∧ ContinuousOn x (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, HasDerivAt x (f (x t) t μ) t :=
  Iff.rfl

/-- Ordering of endpoints `t₀ ≤ t_f` from `IsParamODESolutionOn`. -/
lemma IsParamODESolutionOn.le {f : E → ℝ → P → E} {μ : P} {x : ℝ → E} {t₀ t_f : ℝ}
    (hx : IsParamODESolutionOn f μ x t₀ t_f) : t₀ ≤ t_f :=
  hx.1

/-- Continuity of `x` on `[t₀, t_f]` from `IsParamODESolutionOn`. -/
lemma IsParamODESolutionOn.continuousOn {f : E → ℝ → P → E} {μ : P} {x : ℝ → E} {t₀ t_f : ℝ}
    (hx : IsParamODESolutionOn f μ x t₀ t_f) : ContinuousOn x (Icc t₀ t_f) :=
  hx.2.1

/-- Pointwise time derivative of `x` on `[t₀, t_f]` from `IsParamODESolutionOn`. -/
lemma IsParamODESolutionOn.hasDerivAt {f : E → ℝ → P → E} {μ : P} {x : ℝ → E} {t₀ t_f t : ℝ}
    (hx : IsParamODESolutionOn f μ x t₀ t_f) (ht : t ∈ Icc t₀ t_f) :
    HasDerivAt x (f (x t) t μ) t :=
  hx.2.2 t ht

/-- Restriction of a parameterized ODE solution on `[t₀, t_f]` to a subinterval `[t₁, t₂]`. -/
theorem IsParamODESolutionOn.mono {f : E → ℝ → P → E} {μ : P} {x : ℝ → E}
    {t₀ t_f t₁ t₂ : ℝ} (hx : IsParamODESolutionOn f μ x t₀ t_f)
    (ht₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ t_f) :
    IsParamODESolutionOn f μ x t₁ t₂ := by
  have hsub : Icc t₁ t₂ ⊆ Icc t₀ t_f := Icc_subset_Icc ht₁ ht₂
  exact ⟨ht₁₂, hx.continuousOn.mono hsub, fun t ht ↦ hx.hasDerivAt (hsub ht)⟩

section Complete

variable [CompleteSpace E]

/-- **Picard integral representation under Bochner integrability.** If `x` solves
`dx/dt = f (x t) t μ` on `[t₀, t_f]` and `t ↦ f (x t) t μ` is interval-integrable on `t₀..t_f`,
then `x t_f = x t₀ + ∫ t in t₀..t_f, f (x t) t μ`. -/
theorem picard_eq_of_isParamODESolutionOn_of_intervalIntegrable
    {f : E → ℝ → P → E} {μ : P} {x : ℝ → E} {t₀ t_f : ℝ}
    (hx : IsParamODESolutionOn f μ x t₀ t_f)
    (hint : IntervalIntegrable (fun t ↦ f (x t) t μ) volume t₀ t_f) :
    x t_f = x t₀ + ∫ t in t₀..t_f, f (x t) t μ := by
  have hftc : ∫ t in t₀..t_f, f (x t) t μ = x t_f - x t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      ((uIcc_of_le hx.le).symm ▸ hx.continuousOn) ?_ hint
    rw [min_eq_left hx.le, max_eq_right hx.le]
    intro t ht
    exact hx.hasDerivAt (Ioo_subset_Icc_self ht.1)
  rw [hftc, add_sub_cancel]

/-- **Picard integral identity.** If `x` solves `dx/dt = f (x t) t μ` on `[t₀, t_f]` and
`t ↦ f (x t) t μ` is continuous on `[t₀, t_f]`, then
`x t_f = x t₀ + ∫ t in t₀..t_f, f (x t) t μ`. -/
theorem picard_eq_of_isParamODESolutionOn {f : E → ℝ → P → E} {μ : P} {x : ℝ → E} {t₀ t_f : ℝ}
    (hx : IsParamODESolutionOn f μ x t₀ t_f)
    (hf : ContinuousOn (fun t ↦ f (x t) t μ) (Icc t₀ t_f)) :
    x t_f = x t₀ + ∫ t in t₀..t_f, f (x t) t μ :=
  picard_eq_of_isParamODESolutionOn_of_intervalIntegrable hx
    ((uIcc_of_le hx.le).symm ▸ hf |>.intervalIntegrable)

/-- **Picard integral identity at intermediate times.** For any `t ∈ [t₀, t_f]`,
`x t = x t₀ + ∫ s in t₀..t, f (x s) s μ`. -/
theorem picard_eq_at_time_of_isParamODESolutionOn {f : E → ℝ → P → E} {μ : P} {x : ℝ → E}
    {t₀ t_f t : ℝ} (hx : IsParamODESolutionOn f μ x t₀ t_f)
    (hf : ContinuousOn (fun s ↦ f (x s) s μ) (Icc t₀ t_f)) (ht : t ∈ Icc t₀ t_f) :
    x t = x t₀ + ∫ s in t₀..t, f (x s) s μ :=
  picard_eq_of_isParamODESolutionOn (hx.mono le_rfl ht.1 ht.2)
    (hf.mono (Icc_subset_Icc_right ht.2))

/-- **Terminal state loss Picard representation.** For any state loss `L : E → ℝ` and any solution
`x` of `dx/dt = f (x t) t μ` on `[t₀, t_f]` with continuous velocity along `x`,
`L (x t_f) = L (x t₀ + ∫ t in t₀..t_f, f (x t) t μ)`. -/
theorem terminalLoss_eq_picard_integral {f : E → ℝ → P → E} {μ : P} {x : ℝ → E} {t₀ t_f : ℝ}
    (L : E → ℝ) (hx : IsParamODESolutionOn f μ x t₀ t_f)
    (hf : ContinuousOn (fun t ↦ f (x t) t μ) (Icc t₀ t_f)) :
    L (x t_f) = L (x t₀ + ∫ t in t₀..t_f, f (x t) t μ) :=
  congrArg L (picard_eq_of_isParamODESolutionOn hx hf)

end Complete

end ParamODE

/-! ### Linearized forward variational ODE and Grönwall sensitivity bounds -/

section ForwardSensitivity

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A curve `s : ℝ → E` solves the linearized forward parameter-sensitivity ODE on `[t₀, t_f]` for
state linearization `df_x : ℝ → E →L[ℝ] E`, parameter linearization `df_μ : ℝ → P →L[ℝ] E`, and
parameter perturbation `δμ : P` (with fixed initial state, so `s t₀ = 0`) if `t₀ ≤ t_f`,
`s t₀ = 0`, `s` is continuous on `[t₀, t_f]`, and `ds/dt = df_x t (s t) + df_μ t δμ` on
`[t₀, t_f]`. -/
def IsForwardSensitivityOn (df_x : ℝ → E →L[ℝ] E) (df_μ : ℝ → P →L[ℝ] E)
    (δμ : P) (s : ℝ → E) (t₀ t_f : ℝ) : Prop :=
  t₀ ≤ t_f ∧ s t₀ = 0 ∧ ContinuousOn s (Icc t₀ t_f) ∧
    ∀ t ∈ Icc t₀ t_f, HasDerivAt s (df_x t (s t) + df_μ t δμ) t

/-- Definitional unfolding of `IsForwardSensitivityOn`. -/
lemma isForwardSensitivityOn_def (df_x : ℝ → E →L[ℝ] E) (df_μ : ℝ → P →L[ℝ] E)
    (δμ : P) (s : ℝ → E) (t₀ t_f : ℝ) :
    IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f =
      (t₀ ≤ t_f ∧ s t₀ = 0 ∧ ContinuousOn s (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, HasDerivAt s (df_x t (s t) + df_μ t δμ) t) :=
  rfl

/-- Unfolding equivalence for `IsForwardSensitivityOn`. -/
@[simp, grind =]
lemma isForwardSensitivityOn_iff {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {δμ : P} {s : ℝ → E} {t₀ t_f : ℝ} :
    IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f ↔
      t₀ ≤ t_f ∧ s t₀ = 0 ∧ ContinuousOn s (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, HasDerivAt s (df_x t (s t) + df_μ t δμ) t :=
  Iff.rfl

/-- Restriction of a forward sensitivity trajectory from `[t₀, t_f]` to `[t₀, τ]` for any sample
time `τ ∈ [t₀, t_f]`. -/
theorem IsForwardSensitivityOn.mono_right {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {δμ : P} {s : ℝ → E} {t₀ t_f τ : ℝ}
    (hs : IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f) (hτ : τ ∈ Icc t₀ t_f) :
    IsForwardSensitivityOn df_x df_μ δμ s t₀ τ := by
  have hsub : Icc t₀ τ ⊆ Icc t₀ t_f := Icc_subset_Icc_right hτ.2
  exact ⟨hτ.1, hs.2.1, hs.2.2.1.mono hsub, fun t ht ↦ hs.2.2.2 t (hsub ht)⟩

/-- Zero perturbation `δμ = 0` admits the identically zero forward sensitivity `s = 0`. -/
theorem IsForwardSensitivityOn.zero (df_x : ℝ → E →L[ℝ] E) (df_μ : ℝ → P →L[ℝ] E)
    {t₀ t_f : ℝ} (hle : t₀ ≤ t_f) :
    IsForwardSensitivityOn df_x df_μ 0 (fun _ ↦ 0) t₀ t_f := by
  refine ⟨hle, rfl, continuousOn_const, fun t _ ↦ ?_⟩
  simpa using hasDerivAt_const t (0 : E)

/-- Additivity of forward sensitivity trajectories with respect to parameter perturbations. -/
theorem IsForwardSensitivityOn.add {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {δμ₁ δμ₂ : P} {s₁ s₂ : ℝ → E} {t₀ t_f : ℝ}
    (hs₁ : IsForwardSensitivityOn df_x df_μ δμ₁ s₁ t₀ t_f)
    (hs₂ : IsForwardSensitivityOn df_x df_μ δμ₂ s₂ t₀ t_f) :
    IsForwardSensitivityOn df_x df_μ (δμ₁ + δμ₂) (fun t ↦ s₁ t + s₂ t) t₀ t_f := by
  refine ⟨hs₁.1, by simp [hs₁.2.1, hs₂.2.1], hs₁.2.2.1.add hs₂.2.2.1, fun t ht ↦ ?_⟩
  convert (hs₁.2.2.2 t ht).add (hs₂.2.2.2 t ht) using 1
  simp only [map_add]
  abel

/-- Scalar homogeneity of forward sensitivity trajectories with respect to parameter
perturbations. -/
theorem IsForwardSensitivityOn.smul {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {δμ : P} {s : ℝ → E} {t₀ t_f : ℝ} (c : ℝ)
    (hs : IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f) :
    IsForwardSensitivityOn df_x df_μ (c • δμ) (fun t ↦ c • s t) t₀ t_f := by
  refine ⟨hs.1, by simp [hs.2.1], hs.2.2.1.const_smul c, fun t ht ↦ ?_⟩
  convert (hs.2.2.2 t ht).const_smul c using 1
  simp only [map_smul, smul_add]

/-- **Grönwall uniqueness of the forward sensitivity trajectory.** If `‖df_x t‖ ≤ K` on
`[t₀, t_f)`, any two forward sensitivity curves for the same perturbation `δμ` coincide on
`[t₀, t_f]`. -/
theorem IsForwardSensitivityOn.unique_of_opNorm_le {df_x : ℝ → E →L[ℝ] E}
    {df_μ : ℝ → P →L[ℝ] E} {δμ : P} {s₁ s₂ : ℝ → E} {t₀ t_f K : ℝ}
    (hs₁ : IsForwardSensitivityOn df_x df_μ δμ s₁ t₀ t_f)
    (hs₂ : IsForwardSensitivityOn df_x df_μ δμ s₂ t₀ t_f)
    (hK : ∀ t ∈ Ico t₀ t_f, ‖df_x t‖ ≤ K) :
    ∀ t ∈ Icc t₀ t_f, s₁ t = s₂ t := by
  intro t ht
  rw [← sub_eq_zero]
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun τ ↦ s₁ τ - s₂ τ) (f' := fun τ ↦ df_x τ (s₁ τ - s₂ τ)) (K := K)
    (hs₁.2.2.1.sub hs₂.2.2.1) ?_ (by simp [hs₁.2.1, hs₂.2.1]) ?_ t ht
  · intro τ hτ
    have hmem : τ ∈ Icc t₀ t_f := Ico_subset_Icc_self hτ
    have hd := ((hs₁.2.2.2 τ hmem).sub (hs₂.2.2.2 τ hmem)).hasDerivWithinAt (s := Ici τ)
    convert hd using 1
    simp only [map_sub]
    abel
  · intro τ hτ
    exact (df_x τ).le_opNorm (s₁ τ - s₂ τ) |>.trans
      (mul_le_mul_of_nonneg_right (hK τ hτ) (norm_nonneg _))

/-- **Forward sensitivity Grönwall growth bound.** If `‖df_x t‖ ≤ K` and `‖df_μ t‖ ≤ M_fμ` on
`[t₀, t_f)`, then the forward state variation `s` satisfies
`‖s t‖ ≤ gronwallBound 0 K (M_fμ * ‖δμ‖) (t - t₀)` for all `t ∈ [t₀, t_f]`. -/
theorem norm_forwardSensitivity_le_gronwallBound {df_x : ℝ → E →L[ℝ] E}
    {df_μ : ℝ → P →L[ℝ] E} {δμ : P} {s : ℝ → E} {t₀ t_f K M_fμ : ℝ}
    (hs : IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f)
    (hK : ∀ t ∈ Ico t₀ t_f, ‖df_x t‖ ≤ K)
    (hM : ∀ t ∈ Ico t₀ t_f, ‖df_μ t‖ ≤ M_fμ) :
    ∀ t ∈ Icc t₀ t_f, ‖s t‖ ≤ gronwallBound 0 K (M_fμ * ‖δμ‖) (t - t₀) := by
  refine norm_le_gronwallBound_of_norm_deriv_right_le hs.2.2.1
    (fun t ht ↦ (hs.2.2.2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [hs.2.1]) ?_
  intro t ht
  calc ‖df_x t (s t) + df_μ t δμ‖
    _ ≤ ‖df_x t (s t)‖ + ‖df_μ t δμ‖ := norm_add_le _ _
    _ ≤ ‖df_x t‖ * ‖s t‖ + ‖df_μ t‖ * ‖δμ‖ :=
      add_le_add ((df_x t).le_opNorm _) ((df_μ t).le_opNorm _)
    _ ≤ K * ‖s t‖ + M_fμ * ‖δμ‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

/-- Constructing `IsForwardSensitivityOn` from a family of parameter Fréchet derivatives
`dx : ℝ → P →L[ℝ] E` of a parameterized flow `x : P → ℝ → E` with fixed initial condition
`x μ' t₀ = x₀`. -/
theorem isForwardSensitivityOn_of_fixed_initial {x : P → ℝ → E} {x₀ : E}
    {dx : ℝ → P →L[ℝ] E} {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {μ δμ : P} {t₀ t_f : ℝ} (hle : t₀ ≤ t_f)
    (hinit : ∀ μ', x μ' t₀ = x₀)
    (hdx_init : HasFDerivAt (fun μ' ↦ x μ' t₀) (dx t₀) μ)
    (hcont : ContinuousOn (fun t ↦ dx t δμ) (Icc t₀ t_f))
    (hderiv : ∀ t ∈ Icc t₀ t_f,
      HasDerivAt (fun τ ↦ dx τ δμ) (df_x t (dx t δμ) + df_μ t δμ) t) :
    IsForwardSensitivityOn df_x df_μ δμ (fun t ↦ dx t δμ) t₀ t_f := by
  have hconst : HasFDerivAt (fun _ : P ↦ x₀) (0 : P →L[ℝ] E) μ := hasFDerivAt_const x₀ μ
  have hdx0_eq : dx t₀ = 0 := by
    have hcongr : (fun μ' ↦ x μ' t₀) = fun _ ↦ x₀ := funext hinit
    exact hdx_init.unique (hcongr ▸ hconst)
  exact ⟨hle, by simp [hdx0_eq], hcont, hderiv⟩

end ForwardSensitivity

/-! ### Adjoint state ODE and backward Grönwall uniqueness -/

section AdjointODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A curve `a : ℝ → E` in a real Hilbert space solves the continuous-time adjoint ODE on
`[t₀, t_f]` associated with state linearization `df_x : ℝ → E →L[ℝ] E` if `t₀ ≤ t_f`, `a` is
continuous on `[t₀, t_f]`, and `da/dt = -(df_x t).adjoint (a t)` at every `t ∈ [t₀, t_f]`. -/
def IsAdjointSolutionOn (df_x : ℝ → E →L[ℝ] E) (a : ℝ → E) (t₀ t_f : ℝ) : Prop :=
  t₀ ≤ t_f ∧ ContinuousOn a (Icc t₀ t_f) ∧
    ∀ t ∈ Icc t₀ t_f, HasDerivAt a (-(df_x t).adjoint (a t)) t

/-- Definitional unfolding of `IsAdjointSolutionOn`. -/
lemma isAdjointSolutionOn_def (df_x : ℝ → E →L[ℝ] E) (a : ℝ → E) (t₀ t_f : ℝ) :
    IsAdjointSolutionOn df_x a t₀ t_f =
      (t₀ ≤ t_f ∧ ContinuousOn a (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, HasDerivAt a (-(df_x t).adjoint (a t)) t) :=
  rfl

/-- Unfolding equivalence for `IsAdjointSolutionOn`. -/
@[simp, grind =]
lemma isAdjointSolutionOn_iff {df_x : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t_f : ℝ} :
    IsAdjointSolutionOn df_x a t₀ t_f ↔
      t₀ ≤ t_f ∧ ContinuousOn a (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, HasDerivAt a (-(df_x t).adjoint (a t)) t :=
  Iff.rfl

/-- Restriction of an adjoint trajectory on `[t₀, t_f]` to a subinterval `[t₁, t₂]`. -/
theorem IsAdjointSolutionOn.mono {df_x : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t_f t₁ t₂ : ℝ}
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (ht₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ t_f) :
    IsAdjointSolutionOn df_x a t₁ t₂ := by
  have hsub : Icc t₁ t₂ ⊆ Icc t₀ t_f := Icc_subset_Icc ht₁ ht₂
  exact ⟨ht₁₂, ha.2.1.mono hsub, fun t ht ↦ ha.2.2 t (hsub ht)⟩

/-- The identically zero curve solves the homogeneous adjoint ODE on `[t₀, t_f]`. -/
theorem IsAdjointSolutionOn.zero (df_x : ℝ → E →L[ℝ] E) {t₀ t_f : ℝ} (hle : t₀ ≤ t_f) :
    IsAdjointSolutionOn df_x (fun _ ↦ 0) t₀ t_f := by
  refine ⟨hle, continuousOn_const, fun t _ ↦ ?_⟩
  simpa using hasDerivAt_const t (0 : E)

/-- Negation of an adjoint solution solves the adjoint ODE. -/
theorem IsAdjointSolutionOn.neg {df_x : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t_f : ℝ}
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) :
    IsAdjointSolutionOn df_x (fun t ↦ -a t) t₀ t_f := by
  refine ⟨ha.1, ha.2.1.neg, fun t ht ↦ ?_⟩
  convert (ha.2.2 t ht).neg using 1
  simp only [map_neg, neg_neg]

/-- Sum of two adjoint solutions solves the adjoint ODE. -/
theorem IsAdjointSolutionOn.add {df_x : ℝ → E →L[ℝ] E} {a₁ a₂ : ℝ → E} {t₀ t_f : ℝ}
    (ha₁ : IsAdjointSolutionOn df_x a₁ t₀ t_f) (ha₂ : IsAdjointSolutionOn df_x a₂ t₀ t_f) :
    IsAdjointSolutionOn df_x (fun t ↦ a₁ t + a₂ t) t₀ t_f := by
  refine ⟨ha₁.1, ha₁.2.1.add ha₂.2.1, fun t ht ↦ ?_⟩
  convert (ha₁.2.2 t ht).add (ha₂.2.2 t ht) using 1
  simp only [map_add, neg_add_rev]
  abel

/-- Scalar multiple of an adjoint solution solves the adjoint ODE. -/
theorem IsAdjointSolutionOn.smul {df_x : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t_f : ℝ} (c : ℝ)
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) :
    IsAdjointSolutionOn df_x (fun t ↦ c • a t) t₀ t_f := by
  refine ⟨ha.1, ha.2.1.const_smul c, fun t ht ↦ ?_⟩
  convert (ha.2.2 t ht).const_smul c using 1
  simp only [map_smul, smul_neg]

private lemma hasDerivAt_timeReversedAdjoint {df_x : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t_f τ : ℝ}
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (hτ : τ ∈ Icc 0 (t_f - t₀)) :
    HasDerivAt (fun s ↦ a (t_f - s)) ((df_x (t_f - τ)).adjoint (a (t_f - τ))) τ := by
  have ht_mem : t_f - τ ∈ Icc t₀ t_f := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hinner : HasDerivAt (fun s : ℝ ↦ t_f - s) (-1 : ℝ) τ := by
    simpa using (hasDerivAt_id τ).const_sub t_f
  simpa [Function.comp_def] using (ha.2.2 (t_f - τ) ht_mem).scomp τ hinner

/-- **Backward exponential Grönwall bound for the adjoint state.** If `a` solves the adjoint ODE on
`[t₀, t_f]` and `‖df_x t‖ ≤ K` on `[t₀, t_f]`, then for every `t ∈ [t₀, t_f]`,
`‖a t‖ ≤ ‖a t_f‖ * Real.exp (K * (t_f - t))`. -/
theorem norm_adjoint_le_exp_of_opNorm_le {df_x : ℝ → E →L[ℝ] E} {a : ℝ → E} {t₀ t_f K : ℝ}
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (hK : ∀ t ∈ Icc t₀ t_f, ‖df_x t‖ ≤ K) :
    ∀ t ∈ Icc t₀ t_f, ‖a t‖ ≤ ‖a t_f‖ * Real.exp (K * (t_f - t)) := by
  let b : ℝ → E := fun τ ↦ a (t_f - τ)
  have hb_cont : ContinuousOn b (Icc 0 (t_f - t₀)) := by
    refine ha.2.1.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro τ hτ
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hb_bound : ∀ τ ∈ Icc 0 (t_f - t₀), ‖b τ‖ ≤ gronwallBound ‖a t_f‖ K 0 (τ - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le hb_cont
      (fun τ hτ ↦ (hasDerivAt_timeReversedAdjoint ha (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (by simp [b]) ?_
    intro τ hτ
    have ht_mem : t_f - τ ∈ Icc t₀ t_f := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    calc ‖(df_x (t_f - τ)).adjoint (b τ)‖
      _ ≤ ‖(df_x (t_f - τ)).adjoint‖ * ‖b τ‖ := ((df_x (t_f - τ)).adjoint).le_opNorm _
      _ = ‖df_x (t_f - τ)‖ * ‖b τ‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ K * ‖b τ‖ + 0 := by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right (hK (t_f - τ) ht_mem) (norm_nonneg _)
  intro t ht
  have hτ_mem : t_f - t ∈ Icc 0 (t_f - t₀) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hstep := hb_bound (t_f - t) hτ_mem
  simpa [b, sub_sub_cancel, gronwallBound_ε0] using hstep

/-- **Uniqueness of the backward terminal-value problem for the adjoint ODE.** Any two adjoint
solutions on `[t₀, t_f]` agreeing at `t_f` coincide throughout `[t₀, t_f]` whenever `‖df_x t‖` is
bounded on `[t₀, t_f]`. -/
theorem IsAdjointSolutionOn.unique_of_terminal_eq {df_x : ℝ → E →L[ℝ] E} {a₁ a₂ : ℝ → E}
    {t₀ t_f K : ℝ} (ha₁ : IsAdjointSolutionOn df_x a₁ t₀ t_f)
    (ha₂ : IsAdjointSolutionOn df_x a₂ t₀ t_f) (hterm : a₁ t_f = a₂ t_f)
    (hK : ∀ t ∈ Icc t₀ t_f, ‖df_x t‖ ≤ K) :
    ∀ t ∈ Icc t₀ t_f, a₁ t = a₂ t := by
  have hdiff : IsAdjointSolutionOn df_x (fun t ↦ a₁ t - a₂ t) t₀ t_f := by
    simpa [sub_eq_add_neg] using ha₁.add ha₂.neg
  intro t ht
  have hle := norm_adjoint_le_exp_of_opNorm_le hdiff hK t ht
  rw [hterm, sub_self, norm_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end AdjointODE

/-! ### Continuous-time adjoint sensitivity theorem and amplification bounds -/

section AdjointSensitivity

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

omit [CompleteSpace P] in
/-- **Instantaneous Lagrange adjoint identity.** Along an adjoint trajectory
`da/dt = -(df_x t).adjoint (a t)` and a forward sensitivity curve
`ds/dt = df_x t (s t) + df_μ t δμ`, the state-Jacobian terms cancel identically and
`d/dt ⟪a t, s t⟫ = ⟪a t, df_μ t δμ⟫`. -/
theorem hasDerivAt_inner_adjoint_forwardSensitivity
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a s : ℝ → E} {δμ : P} {t : ℝ}
    (ha : HasDerivAt a (-(df_x t).adjoint (a t)) t)
    (hs : HasDerivAt s (df_x t (s t) + df_μ t δμ) t) :
    HasDerivAt (fun τ ↦ ⟪a τ, s τ⟫) ⟪a t, df_μ t δμ⟫ t := by
  convert ha.inner ℝ hs using 1
  rw [inner_add_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  ring

private lemma inner_adjoint_eq_toDual_apply
    (df_μ : ℝ → P →L[ℝ] E) (a : ℝ → E) (δμ : P) (t : ℝ) :
    ⟪a t, df_μ t δμ⟫ = (toDual ℝ P δμ) ((df_μ t).adjoint (a t)) := by
  rw [toDual_apply_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

private lemma intervalIntegrable_inner_of_adjoint_integrable
    {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {t₀ t_f : ℝ}
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) (δμ : P) :
    IntervalIntegrable (fun t ↦ ⟪a t, df_μ t δμ⟫) volume t₀ t_f := by
  simp_rw [inner_adjoint_eq_toDual_apply]
  exact ⟨(toDual ℝ P δμ).integrable_comp hint.1, (toDual ℝ P δμ).integrable_comp hint.2⟩

/-- Continuity of `t ↦ (df_μ t).adjoint (a t)` when `df_μ` and `a` are continuous on `s`. -/
theorem continuousOn_adjoint_apply {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {s : Set ℝ}
    (hdf : ContinuousOn df_μ s) (ha : ContinuousOn a s) :
    ContinuousOn (fun t ↦ (df_μ t).adjoint (a t)) s := by
  have hadj : ContinuousOn (fun t ↦ (df_μ t).adjoint) s :=
    (ContinuousLinearMap.adjoint : (P →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] P)).continuous.comp_continuousOn hdf
  exact hadj.clm_apply ha

/-- Interval integrability of `t ↦ (df_μ t).adjoint (a t)` on `t₀..t_f` when `df_μ` and `a` are
continuous on `[t₀, t_f]` (`t₀ ≤ t_f`). -/
theorem intervalIntegrable_adjoint_apply_of_continuousOn
    {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {t₀ t_f : ℝ} (hle : t₀ ≤ t_f)
    (hdf : ContinuousOn df_μ (Icc t₀ t_f)) (ha : ContinuousOn a (Icc t₀ t_f)) :
    IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f :=
  ((uIcc_of_le hle).symm ▸ continuousOn_adjoint_apply hdf ha).intervalIntegrable

/-- **Fundamental adjoint-sensitivity pairing identity.** If `a` solves the adjoint ODE on
`[t₀, t_f]`, `s` solves the forward sensitivity ODE with `s t₀ = 0`, and
`t ↦ (df_μ t).adjoint (a t)` is interval-integrable on `t₀..t_f`, then
`⟪a t_f, s t_f⟫ = ∫ t in t₀..t_f, ⟪a t, df_μ t δμ⟫` and equivalently
`⟪a t_f, s t_f⟫ = ⟪∫ t in t₀..t_f, (df_μ t).adjoint (a t), δμ⟫`. -/
theorem inner_terminal_eq_integral_of_adjoint
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a s : ℝ → E} {δμ : P} {t₀ t_f : ℝ}
    (ha : IsAdjointSolutionOn df_x a t₀ t_f)
    (hs : IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f)
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) :
    ⟪a t_f, s t_f⟫ = ∫ t in t₀..t_f, ⟪a t, df_μ t δμ⟫ ∧
      ⟪a t_f, s t_f⟫ = ⟪∫ t in t₀..t_f, (df_μ t).adjoint (a t), δμ⟫ := by
  have hint_inner := intervalIntegrable_inner_of_adjoint_integrable hint δμ
  have hftc : ∫ t in t₀..t_f, ⟪a t, df_μ t δμ⟫ = ⟪a t_f, s t_f⟫ - ⟪a t₀, s t₀⟫ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      ((uIcc_of_le ha.1).symm ▸ ha.2.1.inner hs.2.2.1) ?_ hint_inner
    rw [min_eq_left ha.1, max_eq_right ha.1]
    intro t ht
    have hmem : t ∈ Icc t₀ t_f := Ioo_subset_Icc_self ht.1
    exact hasDerivAt_inner_adjoint_forwardSensitivity (ha.2.2 t hmem) (hs.2.2.2 t hmem)
  rw [hs.2.1, inner_zero_right, sub_zero] at hftc
  refine ⟨hftc.symm, ?_⟩
  rw [← hftc]
  simp_rw [inner_adjoint_eq_toDual_apply]
  rw [(toDual ℝ P δμ).intervalIntegral_comp_comm hint, toDual_apply_apply, real_inner_comm]

/-- **Directional adjoint sensitivity formula.** Under terminal condition `a t_f = gradL`, the
directional derivative of the terminal loss `μ' ↦ L (x μ' t_f)` at `μ` in direction `δμ` equals the
forward integral `∫ t in t₀..t_f, ⟪a t, df_μ t δμ⟫`. -/
theorem adjoint_sensitivity_directional_eq_integral
    {L : E → ℝ} {gradL : E} {x : P → ℝ → E} {dx_tf : P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a s : ℝ → E} {μ δμ : P} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (ha_tf : a t_f = gradL)
    (hs : IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f) (hs_tf : s t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) :
    fderiv ℝ (fun μ' ↦ L (x μ' t_f)) μ δμ = ∫ t in t₀..t_f, ⟪a t, df_μ t δμ⟫ := by
  have hcomp : HasFDerivAt (fun μ' ↦ L (x μ' t_f)) ((toDual ℝ E gradL).comp dx_tf) μ :=
    hL.hasFDerivAt.comp μ hx
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, toDual_apply_apply, ← ha_tf, ← hs_tf]
  exact (inner_terminal_eq_integral_of_adjoint ha hs hint).1

/-- **Backward-limit directional adjoint sensitivity formula (Chen et al. 2018).** Expressed with
backward integration limits `t_f..t₀`, the directional derivative equals
`-∫ t in t_f..t₀, ⟪a t, df_μ t δμ⟫`. -/
theorem adjoint_sensitivity_directional_eq_neg_backward_integral
    {L : E → ℝ} {gradL : E} {x : P → ℝ → E} {dx_tf : P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a s : ℝ → E} {μ δμ : P} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (ha_tf : a t_f = gradL)
    (hs : IsForwardSensitivityOn df_x df_μ δμ s t₀ t_f) (hs_tf : s t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) :
    fderiv ℝ (fun μ' ↦ L (x μ' t_f)) μ δμ = -∫ t in t_f..t₀, ⟪a t, df_μ t δμ⟫ := by
  rw [intervalIntegral.integral_symm, neg_neg]
  exact adjoint_sensitivity_directional_eq_integral hL hx ha ha_tf hs hs_tf hint

/-- **Continuous-time Adjoint Sensitivity Theorem (`HasGradientAt` form).** If `L` has gradient
`gradL` at `x μ t_f`, `μ' ↦ x μ' t_f` has Fréchet derivative `dx_tf` at `μ` realized by forward
sensitivity curves `s δμ` on `[t₀, t_f]`, and `a` solves the adjoint ODE on `[t₀, t_f]` with
terminal value `a t_f = gradL`, then `μ' ↦ L (x μ' t_f)` has gradient
`∫ t in t₀..t_f, (df_μ t).adjoint (a t)` at `μ`. -/
theorem adjoint_sensitivity_hasGradientAt
    {L : E → ℝ} {gradL : E} {x : P → ℝ → E} {dx_tf : P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {s : P → ℝ → E}
    {μ : P} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (ha_tf : a t_f = gradL)
    (hs : ∀ δμ, IsForwardSensitivityOn df_x df_μ δμ (s δμ) t₀ t_f)
    (hs_tf : ∀ δμ, s δμ t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) :
    HasGradientAt (fun μ' ↦ L (x μ' t_f)) (∫ t in t₀..t_f, (df_μ t).adjoint (a t)) μ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun μ' ↦ L (x μ' t_f)) ((toDual ℝ E gradL).comp dx_tf) μ :=
    hL.hasFDerivAt.comp μ hx
  refine hcomp.congr_fderiv ?_
  ext δμ
  rw [ContinuousLinearMap.comp_apply, toDual_apply_apply, toDual_apply_apply,
    ← ha_tf, ← hs_tf δμ]
  exact (inner_terminal_eq_integral_of_adjoint ha (hs δμ) hint).2

/-- **Continuous-time Adjoint Sensitivity Theorem (forward-limit `gradient` form).** Under
`a t_f = gradL` and the adjoint ODE, the parameter gradient of `μ' ↦ L (x μ' t_f)` at `μ` is
`∫ t in t₀..t_f, (df_μ t).adjoint (a t)`. -/
theorem adjoint_sensitivity_grad_eq_integral
    {L : E → ℝ} {gradL : E} {x : P → ℝ → E} {dx_tf : P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {s : P → ℝ → E}
    {μ : P} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (ha_tf : a t_f = gradL)
    (hs : ∀ δμ, IsForwardSensitivityOn df_x df_μ δμ (s δμ) t₀ t_f)
    (hs_tf : ∀ δμ, s δμ t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) :
    gradient (fun μ' ↦ L (x μ' t_f)) μ = ∫ t in t₀..t_f, (df_μ t).adjoint (a t) :=
  (adjoint_sensitivity_hasGradientAt hL hx ha ha_tf hs hs_tf hint).gradient

/-- **Backward-limit Adjoint Sensitivity Theorem (Chen et al. 2018 convention).** With oriented
backward integration limits from `t_f` down to `t₀` and `a t_f = gradL`, the parameter gradient is
`-∫ t in t_f..t₀, (df_μ t).adjoint (a t)`. -/
theorem adjoint_sensitivity_grad_eq_neg_backward_integral
    {L : E → ℝ} {gradL : E} {x : P → ℝ → E} {dx_tf : P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {s : P → ℝ → E}
    {μ : P} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (ha_tf : a t_f = gradL)
    (hs : ∀ δμ, IsForwardSensitivityOn df_x df_μ δμ (s δμ) t₀ t_f)
    (hs_tf : ∀ δμ, s δμ t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) :
    gradient (fun μ' ↦ L (x μ' t_f)) μ = -∫ t in t_f..t₀, (df_μ t).adjoint (a t) := by
  rw [intervalIntegral.integral_symm, neg_neg]
  exact adjoint_sensitivity_grad_eq_integral hL hx ha ha_tf hs hs_tf hint

/-- **Negated-costate forward-limit convention.** If the adjoint trajectory is initialized with
the negated terminal gradient `a t_f = -gradL`, then the forward-limit integral carries a minus
sign: `gradient (fun μ' ↦ L (x μ' t_f)) μ = -∫ t in t₀..t_f, (df_μ t).adjoint (a t)`. -/
theorem adjoint_sensitivity_grad_eq_neg_forward_integral_of_neg_terminal
    {L : E → ℝ} {gradL : E} {x : P → ℝ → E} {dx_tf : P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {s : P → ℝ → E}
    {μ : P} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (ha_tf : a t_f = -gradL)
    (hs : ∀ δμ, IsForwardSensitivityOn df_x df_μ δμ (s δμ) t₀ t_f)
    (hs_tf : ∀ δμ, s δμ t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a t)) volume t₀ t_f) :
    gradient (fun μ' ↦ L (x μ' t_f)) μ = -∫ t in t₀..t_f, (df_μ t).adjoint (a t) := by
  have ha_neg : IsAdjointSolutionOn df_x (fun t ↦ -a t) t₀ t_f := ha.neg
  have htf_neg : -a t_f = gradL := by rw [ha_tf, neg_neg]
  have hint_neg : IntervalIntegrable (fun t ↦ (df_μ t).adjoint (-a t)) volume t₀ t_f := by
    simp_rw [map_neg]
    exact ⟨hint.1.neg, hint.2.neg⟩
  have hgrad := adjoint_sensitivity_grad_eq_integral hL hx ha_neg htf_neg hs hs_tf hint_neg
  simpa only [map_neg, intervalIntegral.integral_neg] using hgrad

/-- **Parameter-gradient integral norm bound.** If `t₀ ≤ t_f`, `‖a t‖ ≤ M_a`, and
`‖df_μ t‖ ≤ M_fμ` on `[t₀, t_f]`, then
`‖∫ t in t₀..t_f, (df_μ t).adjoint (a t)‖ ≤ (t_f - t₀) * M_a * M_fμ`. -/
theorem norm_adjoint_sensitivity_integral_le
    {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {t₀ t_f M_a M_fμ : ℝ} (hle : t₀ ≤ t_f)
    (ha : ∀ t ∈ Icc t₀ t_f, ‖a t‖ ≤ M_a)
    (hdf : ∀ t ∈ Icc t₀ t_f, ‖df_μ t‖ ≤ M_fμ) :
    ‖∫ t in t₀..t_f, (df_μ t).adjoint (a t)‖ ≤ (t_f - t₀) * M_a * M_fμ := by
  have hMa_nonneg : 0 ≤ M_a := (norm_nonneg (a t₀)).trans (ha t₀ ⟨le_rfl, hle⟩)
  have hbound : ‖∫ t in t₀..t_f, (df_μ t).adjoint (a t)‖ ≤ (M_a * M_fμ) * |t_f - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have hmem : t ∈ Icc t₀ t_f := (uIoc_of_le hle ▸ ht : t ∈ Ioc t₀ t_f) |> Ioc_subset_Icc_self
    calc ‖(df_μ t).adjoint (a t)‖
      _ ≤ ‖(df_μ t).adjoint‖ * ‖a t‖ := ((df_μ t).adjoint).le_opNorm _
      _ = ‖df_μ t‖ * ‖a t‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = ‖a t‖ * ‖df_μ t‖ := mul_comm _ _
      _ ≤ M_a * M_fμ := mul_le_mul (ha t hmem) (hdf t hmem) (norm_nonneg _) hMa_nonneg
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hbound
  linarith

/-- **End-to-end exponential sensitivity amplification bound.** Combining backward Grönwall growth
of `a` (`‖df_x t‖ ≤ K`, `0 ≤ K`) with `‖df_μ t‖ ≤ M_fμ` bounds the parameter gradient norm by
`(t_f - t₀) * (‖a t_f‖ * Real.exp (K * (t_f - t₀))) * M_fμ`. -/
theorem norm_adjoint_sensitivity_integral_le_exp
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E} {a : ℝ → E} {t₀ t_f K M_fμ : ℝ}
    (ha : IsAdjointSolutionOn df_x a t₀ t_f) (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc t₀ t_f, ‖df_x t‖ ≤ K)
    (hdf : ∀ t ∈ Icc t₀ t_f, ‖df_μ t‖ ≤ M_fμ) :
    ‖∫ t in t₀..t_f, (df_μ t).adjoint (a t)‖ ≤
      (t_f - t₀) * (‖a t_f‖ * Real.exp (K * (t_f - t₀))) * M_fμ := by
  refine norm_adjoint_sensitivity_integral_le ha.1 (fun t ht ↦ ?_) hdf
  calc ‖a t‖
    _ ≤ ‖a t_f‖ * Real.exp (K * (t_f - t)) := norm_adjoint_le_exp_of_opNorm_le ha hK t ht
    _ ≤ ‖a t_f‖ * Real.exp (K * (t_f - t₀)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK0

end AdjointSensitivity

/-! ### Finite-dimensional Euclidean Jacobian formulas and forward-sign counterexample -/

section EuclideanSpecialization

/-- Continuous linear map `EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)` induced by an
`n × m` real matrix `M`. -/
noncomputable def euclideanMatrixCLM {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Definitional unfolding of `euclideanMatrixCLM`. -/
lemma euclideanMatrixCLM_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    euclideanMatrixCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap :=
  rfl

/-- Evaluation of `euclideanMatrixCLM M` on `w : EuclideanSpace ℝ (Fin m)` is `M *ᵥ w.ofLp`. -/
@[simp, grind =]
lemma euclideanMatrixCLM_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    euclideanMatrixCLM M w = WithLp.toLp 2 (M *ᵥ w.ofLp) :=
  rfl

/-- **Hilbert-adjoint of a Euclidean matrix equals row-vector multiplication `vᵀ M`.** For any
`M : Matrix (Fin n) (Fin m) ℝ` and `v : EuclideanSpace ℝ (Fin n)`,
`(euclideanMatrixCLM M).adjoint v = WithLp.toLp 2 (v.ofLp ᵥ* M)`. -/
@[simp, grind =]
theorem euclideanMatrixCLM_adjoint_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (euclideanMatrixCLM M).adjoint v = WithLp.toLp 2 (v.ofLp ᵥ* M) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, euclideanMatrixCLM_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, Matrix.vecMul, dotProduct]
  calc ∑ i : Fin n, (∑ j : Fin m, M i j * w.ofLp j) * v.ofLp i
    _ = ∑ i : Fin n, ∑ j : Fin m, (M i j * w.ofLp j) * v.ofLp i := by
      simp_rw [Finset.sum_mul]
    _ = ∑ j : Fin m, ∑ i : Fin n, w.ofLp j * (v.ofLp i * M i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = ∑ j : Fin m, w.ofLp j * ∑ i : Fin n, v.ofLp i * M i j := by
      simp_rw [Finset.mul_sum]

/-- The Hilbert-adjoint of `euclideanMatrixCLM M` is `euclideanMatrixCLM Mᵀ`. -/
theorem euclideanMatrixCLM_adjoint_eq_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    (euclideanMatrixCLM M).adjoint = euclideanMatrixCLM Mᵀ := by
  ext v j
  rw [euclideanMatrixCLM_adjoint_apply, euclideanMatrixCLM_apply, Matrix.mulVec_transpose]

/-- **Euclidean row-vector form of the adjoint ODE.** On `EuclideanSpace ℝ (Fin n)` with state
Jacobian `Jx : ℝ → Matrix (Fin n) (Fin n) ℝ`, `a` satisfies `IsAdjointSolutionOn` iff
`da(t)/dt = -a(t)ᵀ Jx(t)` (`-WithLp.toLp 2 ((a t).ofLp ᵥ* Jx t)`) on `[t₀, t_f]`. -/
theorem isAdjointSolutionOn_euclidean_iff_vecMul {n : ℕ}
    {Jx : ℝ → Matrix (Fin n) (Fin n) ℝ} {a : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t_f : ℝ} :
    IsAdjointSolutionOn (fun t ↦ euclideanMatrixCLM (Jx t)) a t₀ t_f ↔
      t₀ ≤ t_f ∧ ContinuousOn a (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, HasDerivAt a (-WithLp.toLp 2 ((a t).ofLp ᵥ* Jx t)) t := by
  simp only [isAdjointSolutionOn_iff, euclideanMatrixCLM_adjoint_apply]

/-- **Euclidean row-vector Adjoint Sensitivity Theorem (forward limits).** On state space
`EuclideanSpace ℝ (Fin n)` and parameter space `EuclideanSpace ℝ (Fin D)` with Jacobians
`Jx : ℝ → Matrix (Fin n) (Fin n) ℝ` and `Jμ : ℝ → Matrix (Fin n) (Fin D) ℝ`, under
`a t_f = gradL` and `da/dt = -a(t)ᵀ Jx(t)`, the parameter gradient equals
`∫ t in t₀..t_f, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t)`. -/
theorem adjoint_sensitivity_grad_euclidean_vecMul {n D : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} {gradL : EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin D) → ℝ → EuclideanSpace ℝ (Fin n)}
    {dx_tf : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Jx : ℝ → Matrix (Fin n) (Fin n) ℝ} {Jμ : ℝ → Matrix (Fin n) (Fin D) ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : EuclideanSpace ℝ (Fin D) → ℝ → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin D)} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn (fun t ↦ euclideanMatrixCLM (Jx t)) a t₀ t_f)
    (ha_tf : a t_f = gradL)
    (hs : ∀ δμ, IsForwardSensitivityOn (fun t ↦ euclideanMatrixCLM (Jx t))
      (fun t ↦ euclideanMatrixCLM (Jμ t)) δμ (s δμ) t₀ t_f)
    (hs_tf : ∀ δμ, s δμ t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t)) volume t₀ t_f) :
    gradient (fun μ' ↦ L (x μ' t_f)) μ =
      ∫ t in t₀..t_f, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t) := by
  have hint' : IntervalIntegrable
      (fun t ↦ (euclideanMatrixCLM (Jμ t)).adjoint (a t)) volume t₀ t_f := by
    simpa only [euclideanMatrixCLM_adjoint_apply] using hint
  simpa only [euclideanMatrixCLM_adjoint_apply] using
    adjoint_sensitivity_grad_eq_integral hL hx ha ha_tf hs hs_tf hint'

/-- **Euclidean row-vector Adjoint Sensitivity Theorem (backward limits, Chen et al. 2018).** With
oriented backward limits from `t_f` to `t₀`, the parameter gradient equals
`-∫ t in t_f..t₀, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t)`. -/
theorem adjoint_sensitivity_grad_euclidean_neg_backward_vecMul {n D : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} {gradL : EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin D) → ℝ → EuclideanSpace ℝ (Fin n)}
    {dx_tf : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Jx : ℝ → Matrix (Fin n) (Fin n) ℝ} {Jμ : ℝ → Matrix (Fin n) (Fin D) ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : EuclideanSpace ℝ (Fin D) → ℝ → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin D)} {t₀ t_f : ℝ}
    (hL : HasGradientAt L gradL (x μ t_f))
    (hx : HasFDerivAt (fun μ' ↦ x μ' t_f) dx_tf μ)
    (ha : IsAdjointSolutionOn (fun t ↦ euclideanMatrixCLM (Jx t)) a t₀ t_f)
    (ha_tf : a t_f = gradL)
    (hs : ∀ δμ, IsForwardSensitivityOn (fun t ↦ euclideanMatrixCLM (Jx t))
      (fun t ↦ euclideanMatrixCLM (Jμ t)) δμ (s δμ) t₀ t_f)
    (hs_tf : ∀ δμ, s δμ t_f = dx_tf δμ)
    (hint : IntervalIntegrable (fun t ↦ WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t)) volume t₀ t_f) :
    gradient (fun μ' ↦ L (x μ' t_f)) μ =
      -∫ t in t_f..t₀, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t) := by
  rw [intervalIntegral.integral_symm, neg_neg]
  exact adjoint_sensitivity_grad_euclidean_vecMul hL hx ha ha_tf hs hs_tf hint

/-- **Concrete scalar constant-velocity counterexample to the negated forward-limit sign.** On
`EuclideanSpace ℝ (Fin 1)` over `[0, 1]` (`0 < 1`) with smooth dynamics `f x t μ = μ`, initial
state `x μ 0 = 0`, trajectory `x μ t = t • μ`, linear loss `L y = y 0`, state Jacobian `Jx = 0`,
parameter Jacobian `Jμ = 1`, and adjoint solution `a t = single 0 1` satisfying both the adjoint
ODE and terminal condition `a 1 = gradient L (x μ 1)`, the true parameter gradient at every `μ` has
coordinate `+1` (matching `∫ t in 0..1` and `-∫ t in 1..0`), whereas the negated forward integral
`-∫ t in 0..1, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t)` evaluates to `-1 ≠ +1`. -/
theorem not_printed_eq3_forward_sign_scalar_linear
    (μ : EuclideanSpace ℝ (Fin 1)) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ ν ↦ ν
    let x : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun ν t ↦ t • ν
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y.ofLp 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let a : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let Jx : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let Jμ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    (0 : ℝ) < 1 ∧
      IsParamODESolutionOn f μ (x μ) 0 1 ∧
      x μ 0 = 0 ∧
      IsAdjointSolutionOn (fun t ↦ euclideanMatrixCLM (Jx t)) a 0 1 ∧
      a 1 = gradient L (x μ 1) ∧
      (gradient (fun μ' ↦ L (x μ' 1)) μ).ofLp 0 = 1 ∧
      (-∫ t in (0 : ℝ)..1, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t)).ofLp 0 = -1 ∧
      gradient (fun μ' ↦ L (x μ' 1)) μ ≠
        -∫ t in (0 : ℝ)..1, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t) := by
  intro f x L e₀ a Jx Jμ
  have hL_grad : ∀ y : EuclideanSpace ℝ (Fin 1), HasGradientAt L e₀ y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : L = ⇑(toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀) := by
      ext z
      simp [L, e₀, toDual_apply_apply, PiLp.inner_apply]
    rw [heq]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀).hasFDerivAt
  have hx_ode : IsParamODESolutionOn f μ (x μ) 0 1 := by
    refine ⟨zero_le_one, (continuous_id.smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
    simpa [x, f, one_smul] using (hasDerivAt_id t).smul_const μ
  have ha_ode : IsAdjointSolutionOn (fun t ↦ euclideanMatrixCLM (Jx t)) a 0 1 := by
    rw [isAdjointSolutionOn_euclidean_iff_vecMul]
    refine ⟨zero_le_one, continuousOn_const, fun t _ ↦ ?_⟩
    have hzero : -WithLp.toLp 2 ((a t).ofLp ᵥ* Jx t) = 0 := by
      ext i
      simp [Jx]
    rw [hzero]
    exact hasDerivAt_const t e₀
  have hloss_eq : (fun μ' ↦ L (x μ' 1)) = L := by
    ext μ'
    simp [x, L]
  have htrue_grad : gradient (fun μ' ↦ L (x μ' 1)) μ = e₀ := by
    rw [hloss_eq]
    exact (hL_grad μ).gradient
  have hvec : ∀ t : ℝ, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t) = e₀ := by
    intro t
    ext i
    fin_cases i
    simp [a, Jμ, e₀]
  have hint_eval : ∫ t in (0 : ℝ)..1, WithLp.toLp 2 ((a t).ofLp ᵥ* Jμ t) = e₀ := by
    simp_rw [hvec, intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨zero_lt_one, hx_ode, by simp [x], ha_ode, ?_, ?_, ?_, ?_⟩
  · symm
    exact (hL_grad (x μ 1)).gradient
  · rw [htrue_grad]
    simp [e₀]
  · rw [hint_eval]
    simp [e₀]
  · intro hcontra
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hcontra
    rw [htrue_grad, hint_eval] at h0
    simp [e₀] at h0
    linarith

end EuclideanSpecialization

/-! ### Multi-sample point-cloud map `B'` and full `V ∘ B ∘ B'` pipeline -/

section MultiSampleAndPipeline

/-- **Trajectory point-cloud sampling map `B' : P → (Fin N → E)`.** Maps a system parameter `μ`
to the state-space point cloud `(x μ (τ 0), …, x μ (τ (N - 1)))` sampled at times `τ`. -/
def trajectorySampleMap {P E : Type*} (x : P → ℝ → E) {N : ℕ} (τ : Fin N → ℝ) (μ : P) :
    Fin N → E :=
  fun k ↦ x μ (τ k)

/-- Definitional unfolding of `trajectorySampleMap`. -/
lemma trajectorySampleMap_def {P E : Type*} (x : P → ℝ → E) {N : ℕ} (τ : Fin N → ℝ) :
    trajectorySampleMap x τ = fun μ k ↦ x μ (τ k) :=
  rfl

/-- Coordinatewise evaluation of `trajectorySampleMap`. -/
@[simp, grind =]
lemma trajectorySampleMap_apply {P E : Type*} (x : P → ℝ → E) {N : ℕ} (τ : Fin N → ℝ)
    (μ : P) (k : Fin N) :
    trajectorySampleMap x τ μ k = x μ (τ k) :=
  rfl

/-- Fréchet derivative of the sampled point-cloud map `trajectorySampleMap x τ` from the
sample-time parameter derivatives `dx k : P →L[ℝ] E`. -/
theorem hasFDerivAt_trajectorySampleMap {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : P → ℝ → E} {N : ℕ} {τ : Fin N → ℝ} {dx : Fin N → P →L[ℝ] E} {μ : P}
    (hdx : ∀ k, HasFDerivAt (fun μ' ↦ x μ' (τ k)) (dx k) μ) :
    HasFDerivAt (trajectorySampleMap x τ) (ContinuousLinearMap.pi dx) μ :=
  hasFDerivAt_pi.mpr hdx

/-- **Partial Riesz gradient of a point-cloud linear functional at sample index `k`.** Given a
continuous linear functional `dL : (Fin N → E) →L[ℝ] ℝ` on an `N`-point cloud in a real Hilbert
space `E`, `cloudPartialGrad dL k` is the Riesz vector representing the action of `dL` on
perturbations of the `k`-th sample point. -/
noncomputable def cloudPartialGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (dL : (Fin N → E) →L[ℝ] ℝ) (k : Fin N) : E :=
  (toDual ℝ E).symm (dL.comp (.pi (Pi.single k (.id ℝ E))))

/-- Definitional unfolding of `cloudPartialGrad`. -/
lemma cloudPartialGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (dL : (Fin N → E) →L[ℝ] ℝ) (k : Fin N) :
    cloudPartialGrad dL k = (toDual ℝ E).symm (dL.comp (.pi (Pi.single k (.id ℝ E)))) :=
  rfl

/-- Pairing `cloudPartialGrad dL k` with `v : E` evaluates `dL` on the single-point perturbation
`Pi.single k v`. -/
@[simp, grind =]
lemma inner_cloudPartialGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (dL : (Fin N → E) →L[ℝ] ℝ) (k : Fin N) (v : E) :
    ⟪cloudPartialGrad dL k, v⟫ = dL (Pi.single k v) := by
  rw [cloudPartialGrad_def, ← toDual_apply_apply (𝕜 := ℝ),
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
  congr 1
  ext j
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · simp [hjk]

/-- Decomposition of any continuous linear functional `dL : (Fin N → E) →L[ℝ] ℝ` on a sampled point
cloud as `∑ k, ⟪cloudPartialGrad dL k, U k⟫`. -/
theorem clm_apply_eq_sum_inner_cloudPartialGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ}
    (dL : (Fin N → E) →L[ℝ] ℝ) (U : Fin N → E) :
    dL U = ∑ k : Fin N, ⟪cloudPartialGrad dL k, U k⟫ := by
  simp_rw [inner_cloudPartialGrad, ← map_sum]
  congr 1
  exact (Finset.univ_sum_single U).symm

/-- **Multi-sample Adjoint Sensitivity Theorem (`HasGradientAt` form).** When a point-cloud
objective `L_cloud : (Fin N → E) → ℝ` has Fréchet derivative `dL` at `trajectorySampleMap x τ μ`
and each sample `τ k ∈ [t₀, t_f]` has an adjoint state `a k` on `[t₀, τ k]` with terminal value
`a k (τ k) = cloudPartialGrad dL k`, the composite `L_cloud ∘ trajectorySampleMap x τ` has
parameter gradient `∑ k : Fin N, ∫ t in t₀..(τ k), (df_μ t).adjoint (a k t)`. -/
theorem multiSample_adjoint_hasGradientAt
    {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {N : ℕ} {L_cloud : (Fin N → E) → ℝ} {dL : (Fin N → E) →L[ℝ] ℝ}
    {x : P → ℝ → E} {τ : Fin N → ℝ} {dx : Fin N → P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {a : Fin N → ℝ → E} {s : P → ℝ → E} {μ : P} {t₀ t_f : ℝ}
    (hL : HasFDerivAt L_cloud dL (trajectorySampleMap x τ μ))
    (hτ : ∀ k, τ k ∈ Icc t₀ t_f)
    (hx : ∀ k, HasFDerivAt (fun μ' ↦ x μ' (τ k)) (dx k) μ)
    (ha : ∀ k, IsAdjointSolutionOn df_x (a k) t₀ (τ k))
    (ha_term : ∀ k, a k (τ k) = cloudPartialGrad dL k)
    (hs : ∀ δμ, IsForwardSensitivityOn df_x df_μ δμ (s δμ) t₀ t_f)
    (hs_τ : ∀ δμ k, s δμ (τ k) = dx k δμ)
    (hint : ∀ k, IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a k t)) volume t₀ (τ k)) :
    HasGradientAt (L_cloud ∘ trajectorySampleMap x τ)
      (∑ k : Fin N, ∫ t in t₀..(τ k), (df_μ t).adjoint (a k t)) μ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hL.comp μ (hasFDerivAt_trajectorySampleMap hx)
  refine hcomp.congr_fderiv ?_
  ext δμ
  rw [ContinuousLinearMap.comp_apply, clm_apply_eq_sum_inner_cloudPartialGrad,
    toDual_apply_apply, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.pi_apply, ← ha_term k, ← hs_τ δμ k]
  exact (inner_terminal_eq_integral_of_adjoint (ha k) ((hs δμ).mono_right (hτ k)) (hint k)).2

/-- **Multi-sample Adjoint Sensitivity Theorem (`gradient` form).** The gradient of
`L_cloud ∘ trajectorySampleMap x τ` at `μ` equals
`∑ k : Fin N, ∫ t in t₀..(τ k), (df_μ t).adjoint (a k t)`. -/
theorem multiSample_adjoint_grad_eq_sum_integral
    {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {N : ℕ} {L_cloud : (Fin N → E) → ℝ} {dL : (Fin N → E) →L[ℝ] ℝ}
    {x : P → ℝ → E} {τ : Fin N → ℝ} {dx : Fin N → P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {a : Fin N → ℝ → E} {s : P → ℝ → E} {μ : P} {t₀ t_f : ℝ}
    (hL : HasFDerivAt L_cloud dL (trajectorySampleMap x τ μ))
    (hτ : ∀ k, τ k ∈ Icc t₀ t_f)
    (hx : ∀ k, HasFDerivAt (fun μ' ↦ x μ' (τ k)) (dx k) μ)
    (ha : ∀ k, IsAdjointSolutionOn df_x (a k) t₀ (τ k))
    (ha_term : ∀ k, a k (τ k) = cloudPartialGrad dL k)
    (hs : ∀ δμ, IsForwardSensitivityOn df_x df_μ δμ (s δμ) t₀ t_f)
    (hs_τ : ∀ δμ k, s δμ (τ k) = dx k δμ)
    (hint : ∀ k, IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a k t)) volume t₀ (τ k)) :
    gradient (L_cloud ∘ trajectorySampleMap x τ) μ =
      ∑ k : Fin N, ∫ t in t₀..(τ k), (df_μ t).adjoint (a k t) :=
  (multiSample_adjoint_hasGradientAt hL hτ hx ha ha_term hs hs_τ hint).gradient

/-- **Full three-stage parameter-to-persistence loss pipeline `V ∘ B ∘ B'`.** Composes the
parameter-to-point-cloud integrator `B' : P → 𝓜`, the persistence map `B : 𝓜 → Pers`, and the
persistence cost functional `V : Pers → ℝ`. -/
def fullPipeline {P 𝓜 Pers : Type*} (B' : P → 𝓜) (B : 𝓜 → Pers) (V : Pers → ℝ) : P → ℝ :=
  fun μ ↦ V (B (B' μ))

/-- Definitional unfolding of `fullPipeline`. -/
lemma fullPipeline_def {P 𝓜 Pers : Type*} (B' : P → 𝓜) (B : 𝓜 → Pers) (V : Pers → ℝ) :
    fullPipeline B' B V = V ∘ B ∘ B' :=
  rfl

/-- Evaluation of `fullPipeline B' B V` at `μ`. -/
@[simp, grind =]
lemma fullPipeline_apply {P 𝓜 Pers : Type*} (B' : P → 𝓜) (B : 𝓜 → Pers) (V : Pers → ℝ) (μ : P) :
    fullPipeline B' B V μ = V (B (B' μ)) :=
  rfl

/-- **Full Three-Stage Pipeline Chain Rule (`HasFDerivAt`).** If `B'` has Fréchet derivative `dB'`
at `μ`, `B` has Fréchet derivative `dB` at `B' μ`, and `V` has Fréchet derivative `dV` at
`B (B' μ)`, then `fullPipeline B' B V` has Fréchet derivative `dV ∘L dB ∘L dB'` at `μ`. -/
theorem hasFDerivAt_fullPipeline {P 𝓜 Pers : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜]
    [NormedAddCommGroup Pers] [NormedSpace ℝ Pers]
    {B' : P → 𝓜} {B : 𝓜 → Pers} {V : Pers → ℝ}
    {dB' : P →L[ℝ] 𝓜} {dB : 𝓜 →L[ℝ] Pers} {dV : Pers →L[ℝ] ℝ} {μ : P}
    (hB' : HasFDerivAt B' dB' μ)
    (hB : HasFDerivAt B dB (B' μ))
    (hV : HasFDerivAt V dV (B (B' μ))) :
    HasFDerivAt (fullPipeline B' B V) (dV.comp (dB.comp dB')) μ :=
  hV.comp μ (hB.comp μ hB')

/-- **Full Three-Stage Pipeline Riesz Gradient (`HasGradientAt`).** On a real Hilbert parameter
space `P`, `fullPipeline B' B V` has gradient `(toDual ℝ P).symm (dV.comp (dB.comp dB'))` at
`μ`. -/
theorem hasGradientAt_fullPipeline {P 𝓜 Pers : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜]
    [NormedAddCommGroup Pers] [NormedSpace ℝ Pers]
    {B' : P → 𝓜} {B : 𝓜 → Pers} {V : Pers → ℝ}
    {dB' : P →L[ℝ] 𝓜} {dB : 𝓜 →L[ℝ] Pers} {dV : Pers →L[ℝ] ℝ} {μ : P}
    (hB' : HasFDerivAt B' dB' μ)
    (hB : HasFDerivAt B dB (B' μ))
    (hV : HasFDerivAt V dV (B (B' μ))) :
    HasGradientAt (fullPipeline B' B V) ((toDual ℝ P).symm (dV.comp (dB.comp dB'))) μ :=
  (hasFDerivAt_fullPipeline hB' hB hV).hasGradientAt

/-- **Hilbert-Space Backpropagation Formula for `V ∘ B ∘ B'`.** When `P`, `𝓜`, and `Pers` are real
Hilbert spaces and `V` has gradient `gradV` at `B (B' μ)`, the parameter gradient propagates
backward through the adjoints of `dB` and `dB'` as `dB'.adjoint (dB.adjoint gradV)`. -/
theorem hasGradientAt_fullPipeline_adjoint {P 𝓜 Pers : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup 𝓜] [InnerProductSpace ℝ 𝓜] [CompleteSpace 𝓜]
    [NormedAddCommGroup Pers] [InnerProductSpace ℝ Pers] [CompleteSpace Pers]
    {B' : P → 𝓜} {B : 𝓜 → Pers} {V : Pers → ℝ}
    {dB' : P →L[ℝ] 𝓜} {dB : 𝓜 →L[ℝ] Pers} {gradV : Pers} {μ : P}
    (hB' : HasFDerivAt B' dB' μ)
    (hB : HasFDerivAt B dB (B' μ))
    (hV : HasGradientAt V gradV (B (B' μ))) :
    HasGradientAt (fullPipeline B' B V) (dB'.adjoint (dB.adjoint gradV)) μ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_fullPipeline hB' hB hV.hasFDerivAt).congr_fderiv ?_
  ext δμ
  simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- **End-to-End Multi-Sample Adjoint Gradient for `V ∘ B ∘ trajectorySampleMap x τ`.** Combines
persistence-map differentiation `dV ∘L dB` on the sampled state-space point cloud with per-sample
ODE adjoint trajectories `a k` on `[t₀, τ k]`. -/
theorem fullPipeline_multiSample_adjoint_hasGradientAt
    {E P Pers : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Pers] [NormedSpace ℝ Pers]
    {N : ℕ} {B : (Fin N → E) → Pers} {V : Pers → ℝ}
    {dB : (Fin N → E) →L[ℝ] Pers} {dV : Pers →L[ℝ] ℝ}
    {x : P → ℝ → E} {τ : Fin N → ℝ} {dx : Fin N → P →L[ℝ] E}
    {df_x : ℝ → E →L[ℝ] E} {df_μ : ℝ → P →L[ℝ] E}
    {a : Fin N → ℝ → E} {s : P → ℝ → E} {μ : P} {t₀ t_f : ℝ}
    (hB : HasFDerivAt B dB (trajectorySampleMap x τ μ))
    (hV : HasFDerivAt V dV (B (trajectorySampleMap x τ μ)))
    (hτ : ∀ k, τ k ∈ Icc t₀ t_f)
    (hx : ∀ k, HasFDerivAt (fun μ' ↦ x μ' (τ k)) (dx k) μ)
    (ha : ∀ k, IsAdjointSolutionOn df_x (a k) t₀ (τ k))
    (ha_term : ∀ k, a k (τ k) = cloudPartialGrad (dV.comp dB) k)
    (hs : ∀ δμ, IsForwardSensitivityOn df_x df_μ δμ (s δμ) t₀ t_f)
    (hs_τ : ∀ δμ k, s δμ (τ k) = dx k δμ)
    (hint : ∀ k, IntervalIntegrable (fun t ↦ (df_μ t).adjoint (a k t)) volume t₀ (τ k)) :
    HasGradientAt (fullPipeline (trajectorySampleMap x τ) B V)
      (∑ k : Fin N, ∫ t in t₀..(τ k), (df_μ t).adjoint (a k t)) μ :=
  multiSample_adjoint_hasGradientAt (L_cloud := V ∘ B) (hV.comp _ hB)
    hτ hx ha ha_term hs hs_τ hint

private lemma eventually_armijo_descent_of_hasGradientAt
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {J : P → ℝ} {g μ : P} (hJ : HasGradientAt J g μ) (hg : g ≠ 0) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      J (μ - η • g) ≤ J μ - (1 / 2) * η * ‖g‖ ^ 2 ∧ J (μ - η • g) < J μ := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have ho := hasGradientAt_iff_isLittleO_nhds_zero.mp hJ
  have hbound : ∀ᶠ h : P in 𝓝 0, ‖J (μ + h) - J μ - ⟪g, h⟫‖ ≤ (1 / 2 * ‖g‖) * ‖h‖ :=
    ho.def (by positivity)
  have hcont : Continuous (fun η : ℝ ↦ -(η • g)) :=
    (continuous_id.smul continuous_const).neg
  have htend : Tendsto (fun η : ℝ ↦ -(η • g)) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  have hpull : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ‖J (μ + -(η • g)) - J μ - ⟪g, -(η • g)⟫‖ ≤ (1 / 2 * ‖g‖) * ‖-(η • g)‖ :=
    (htend.mono_left nhdsWithin_le_nhds).eventually hbound
  filter_upwards [hpull, self_mem_nhdsWithin] with η hη hη_pos
  change 0 < η at hη_pos
  rw [← sub_eq_add_neg, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    sub_neg_eq_add, Real.norm_eq_abs, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hη_pos] at hη
  have hupper : J (μ - η • g) - J μ + η * ‖g‖ ^ 2 ≤ (1 / 2) * η * ‖g‖ ^ 2 := by
    calc J (μ - η • g) - J μ + η * ‖g‖ ^ 2
      _ ≤ |J (μ - η • g) - J μ + η * ‖g‖ ^ 2| := le_abs_self _
      _ ≤ (1 / 2 * ‖g‖) * (η * ‖g‖) := hη
      _ = (1 / 2) * η * ‖g‖ ^ 2 := by ring
  have harmijo : J (μ - η • g) ≤ J μ - (1 / 2) * η * ‖g‖ ^ 2 := by linarith
  have hpos_decr : 0 < (1 / 2) * η * ‖g‖ ^ 2 := by positivity
  exact ⟨harmijo, by linarith⟩

/-- **Strict descent of `V ∘ B ∘ B'` along small positive gradient-descent steps.** Whenever
`fullPipeline B' B V` is differentiable at `μ` with nonzero gradient
`g = gradient (fullPipeline B' B V) μ ≠ 0`, all sufficiently small positive step sizes `η > 0`
satisfy both the Armijo decrease bound
`fullPipeline B' B V (μ - η • g) ≤ fullPipeline B' B V μ - (1 / 2) * η * ‖g‖ ^ 2` and strict
decrease `fullPipeline B' B V (μ - η • g) < fullPipeline B' B V μ`. -/
theorem eventually_fullPipeline_strict_descent {P 𝓜 Pers : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜]
    [NormedAddCommGroup Pers] [NormedSpace ℝ Pers]
    {B' : P → 𝓜} {B : 𝓜 → Pers} {V : Pers → ℝ}
    {dB' : P →L[ℝ] 𝓜} {dB : 𝓜 →L[ℝ] Pers} {dV : Pers →L[ℝ] ℝ} {μ : P}
    (hB' : HasFDerivAt B' dB' μ)
    (hB : HasFDerivAt B dB (B' μ))
    (hV : HasFDerivAt V dV (B (B' μ)))
    (hgrad_ne : gradient (fullPipeline B' B V) μ ≠ 0) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      fullPipeline B' B V (μ - η • gradient (fullPipeline B' B V) μ) ≤
          fullPipeline B' B V μ - (1 / 2) * η * ‖gradient (fullPipeline B' B V) μ‖ ^ 2 ∧
        fullPipeline B' B V (μ - η • gradient (fullPipeline B' B V) μ) <
          fullPipeline B' B V μ := by
  have hgrad := (hasGradientAt_fullPipeline hB' hB hV).differentiableAt.hasGradientAt
  exact eventually_armijo_descent_of_hasGradientAt hgrad hgrad_ne

/-- **Existence of an explicit positive step interval strictly decreasing `V ∘ B ∘ B'`.** Whenever
`gradient (fullPipeline B' B V) μ ≠ 0`, there exists `η₀ > 0` such that every step size
`η ∈ (0, η₀)` strictly decreases `fullPipeline B' B V`. -/
theorem exists_pos_step_fullPipeline_lt {P 𝓜 Pers : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜]
    [NormedAddCommGroup Pers] [NormedSpace ℝ Pers]
    {B' : P → 𝓜} {B : 𝓜 → Pers} {V : Pers → ℝ}
    {dB' : P →L[ℝ] 𝓜} {dB : 𝓜 →L[ℝ] Pers} {dV : Pers →L[ℝ] ℝ} {μ : P}
    (hB' : HasFDerivAt B' dB' μ)
    (hB : HasFDerivAt B dB (B' μ))
    (hV : HasFDerivAt V dV (B (B' μ)))
    (hgrad_ne : gradient (fullPipeline B' B V) μ ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      fullPipeline B' B V (μ - η • gradient (fullPipeline B' B V) μ) <
        fullPipeline B' B V μ := by
  have hev := eventually_fullPipeline_strict_descent hB' hB hV hgrad_ne
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr_pos, fun η hη ↦ ?_⟩
  have hdist : dist η 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]
    exact hη.2
  exact (hr hdist hη.1).2

end MultiSampleAndPipeline

/-! ### Multi-dimensional joint non-vacuity benchmark -/

section PlanarBenchmark

/-- **Planar multi-parameter joint benchmark for the full `V ∘ B ∘ B'` adjoint pipeline.** On
2D state space `EuclideanSpace ℝ (Fin 2)` and 2D parameter space `EuclideanSpace ℝ (Fin 2)` over
`[0, 2]` with two distinct sample times `τ = ![1, 2]`, parameter-driven dynamics `dx/dt = μ` from
`x₀ = 0`, point-cloud chord map `B X = X 1 - X 0` (measuring the displacement separation between
sample points), and quadratic objective `V z = (1 / 2) * ‖z‖ ^ 2` at any nonzero parameter
`μ ≠ 0`, all hypotheses of `IsParamODESolutionOn`, `IsForwardSensitivityOn`,
`IsAdjointSolutionOn`, `fullPipeline_multiSample_adjoint_hasGradientAt`, and
`exists_pos_step_fullPipeline_lt` hold simultaneously, the multi-sample adjoint gradient equals
`μ ≠ 0`, and gradient descent strictly decreases the composite loss. -/
theorem planarForcedSystem_pipeline_benchmark
    (μ : EuclideanSpace ℝ (Fin 2)) (hμ : μ ≠ 0) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun _ _ ν ↦ ν
    let x : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun ν t ↦ t • ν
    let τ : Fin 2 → ℝ := ![1, 2]
    let B : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun X ↦ X 1 - X 0
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let a : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun k _ ↦ if k = 0 then -μ else μ
    IsParamODESolutionOn f μ (x μ) 0 2 ∧
      (∀ k, IsAdjointSolutionOn
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        (a k) 0 (τ k)) ∧
      gradient (fullPipeline (trajectorySampleMap x τ) B V) μ = μ ∧
      gradient (fullPipeline (trajectorySampleMap x τ) B V) μ ≠ 0 ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
        fullPipeline (trajectorySampleMap x τ) B V (μ - η • μ) <
          fullPipeline (trajectorySampleMap x τ) B V μ := by
  intro f x τ B V a
  have hx_ode : IsParamODESolutionOn f μ (x μ) 0 2 := by
    refine ⟨by norm_num, (continuous_id.smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
    simpa [x, f, one_smul] using (hasDerivAt_id t).smul_const μ
  have hτ_mem : ∀ k : Fin 2, τ k ∈ Icc (0 : ℝ) 2 := by
    intro k
    fin_cases k <;> simp [τ]
  have ha_ode : ∀ k : Fin 2, IsAdjointSolutionOn
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (a k) 0 (τ k) := by
    intro k
    refine ⟨(hτ_mem k).1, continuousOn_const, fun t _ ↦ ?_⟩
    simpa using hasDerivAt_const t (a k 0)
  let dx : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ τ k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hx_fderiv : ∀ k : Fin 2, HasFDerivAt (fun μ' ↦ x μ' (τ k)) (dx k) μ := by
    intro k
    exact (hasFDerivAt_id μ).const_smul (τ k)
  let dB : (Fin 2 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) 1 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) 0
  have hB_fderiv : HasFDerivAt B dB (trajectorySampleMap x τ μ) := by
    change HasFDerivAt (fun X : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ dB X)
      dB (trajectorySampleMap x τ μ)
    exact dB.hasFDerivAt
  have hB_eval : B (trajectorySampleMap x τ μ) = μ := by
    simp [B, trajectorySampleMap, x, τ, two_smul]
  have hV_fderiv : HasFDerivAt V (toDual ℝ (EuclideanSpace ℝ (Fin 2)) μ)
      (B (trajectorySampleMap x τ μ)) := by
    rw [hB_eval]
    have hsq := (hasStrictFDerivAt_norm_sq μ).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine hsq.congr_fderiv ?_
    ext v
    simp [toDual_apply_apply, innerSL_apply_apply]
  have ha_term : ∀ k : Fin 2,
      a k (τ k) = cloudPartialGrad ((toDual ℝ (EuclideanSpace ℝ (Fin 2)) μ).comp dB) k := by
    intro k
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_cloudPartialGrad]
    fin_cases k
    · simp [a, dB, toDual_apply_apply]
    · simp [a, dB, toDual_apply_apply]
  have hs_fwd : ∀ δμ : EuclideanSpace ℝ (Fin 2), IsForwardSensitivityOn
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      δμ (fun t ↦ t • δμ) 0 2 := by
    intro δμ
    refine ⟨by norm_num, by simp, (continuous_id.smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
    simpa [one_smul] using (hasDerivAt_id t).smul_const δμ
  have hs_τ : ∀ (δμ : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), (τ k) • δμ = dx k δμ := by
    intro δμ k
    simp [dx]
  have hint : ∀ k : Fin 2, IntervalIntegrable
      (fun t ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).adjoint (a k t))
      volume 0 (τ k) := by
    intro k
    have hc : (fun t ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).adjoint (a k t)) =
        fun _ ↦ a k 0 := by
      ext t i
      simp [a, ContinuousLinearMap.adjoint_id]
    rw [hc]
    exact intervalIntegrable_const
  have hgrad_at := fullPipeline_multiSample_adjoint_hasGradientAt
    hB_fderiv hV_fderiv hτ_mem hx_fderiv ha_ode ha_term hs_fwd hs_τ hint
  have hsum_eq : (∑ k : Fin 2, ∫ t in (0 : ℝ)..(τ k),
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).adjoint (a k t)) = μ := by
    rw [Fin.sum_univ_two]
    simp [a, τ, ContinuousLinearMap.adjoint_id, two_smul]
  rw [hsum_eq] at hgrad_at
  have hgrad_eq : gradient (fullPipeline (trajectorySampleMap x τ) B V) μ = μ :=
    hgrad_at.gradient
  have hgrad_ne : gradient (fullPipeline (trajectorySampleMap x τ) B V) μ ≠ 0 := by
    rwa [hgrad_eq]
  obtain ⟨η₀, hη₀_pos, hdesc⟩ := exists_pos_step_fullPipeline_lt
    (hasFDerivAt_trajectorySampleMap hx_fderiv) hB_fderiv hV_fderiv hgrad_ne
  rw [hgrad_eq] at hdesc
  exact ⟨hx_ode, ha_ode, hgrad_eq, hgrad_ne, η₀, hη₀_pos, hdesc⟩

end PlanarBenchmark

end Papers.arxiv_2505_00782
