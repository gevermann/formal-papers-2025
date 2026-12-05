module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhak Song, Beomhan Baek, Kwangjun Ahn,
   Chulhee Yun, "Through the River: Understanding the Benefit of Schedule-Free Methods for
   Language Model Training", arXiv:2507.09846 (v4), https://arxiv.org/abs/2507.09846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_09846.Reformulation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient

/-!
# Central Flow Analysis and Edge-of-Stability Variance Dynamics

Discrete `SF-ScalarAdam` momentum reformulation, second-order Hadamard gradient expansion along a
top Hessian eigenvector, stable-flow and central-flow differential equations, and Edge-of-Stability
(`EoS`) oscillation variance formulas for `SF-GD` and `SF-ScalarAdam` from `arXiv:2507.09846v4`,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.09846».sfScalarAdamX`, `Papers.«arxiv-2507.09846».sfScalarAdamY`,
  `Papers.«arxiv-2507.09846».sfScalarAdamZ`, `Papers.«arxiv-2507.09846».sfScalarAdamNu`,
  `Papers.«arxiv-2507.09846».sfScalarAdamMomentum`: coupled 1-indexed `SF-ScalarAdam` sequences
  and their momentum reformulation (`sfScalarAdamMomentum_recurrence`,
  `sfScalarAdamY_succ_eq_momentum`).
- `Papers.«arxiv-2507.09846».fderiv_hessianOperator_self_eq_gradient_sharpness`,
  `Papers.«arxiv-2507.09846».gradient_taylor_along_eigenvector`,
  `Papers.«arxiv-2507.09846».gradient_taylor_along_eigenvector_isBigO`: first variation of sharpness
  and second-order Taylor expansions of $\nabla f(\bar{\mathbf{y}} + \rho \mathbf{u})$ with
  $o(\rho^2)$
  and $\mathcal{O}(\rho^3)$ remainders, plus moment identities
  `integral_gradient_secondOrder_approx` and `integral_norm_sq_gradient_firstOrder_approx`.
- `Papers.«arxiv-2507.09846».sfGDCentralFlowSigmaSq`,
  `Papers.«arxiv-2507.09846».sfGD_hasDerivAt_sharpness_eq_zero_iff`,
  `Papers.«arxiv-2507.09846».sfScalarAdamSigmaSqGeneral`,
  `Papers.«arxiv-2507.09846».sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff_general`,
  `Papers.«arxiv-2507.09846».sfScalarAdamSigmaSq`,
  `Papers.«arxiv-2507.09846».sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff`,
  `Papers.«arxiv-2507.09846».sfScalarAdamSigmaSq_antitone_beta1`,
  `Papers.«arxiv-2507.09846».sfScalarAdamSigmaSq_strictAnti_beta1`,
  `Papers.«arxiv-2507.09846».sfScalarAdamSigmaSq_strictAnti_beta1_of_grad_ne_zero`,
  `Papers.«arxiv-2507.09846».exists_smooth_centralFlow_eos_witness`,
  `Papers.«arxiv-2507.09846».exists_smooth_centralFlow_curve_witness`: equilibrium variance
  formulas, $\beta_1$-monotonicity, and smooth $\mathbb{R}^2$ witnesses along `SF-GD` and
  `SF-ScalarAdam` central flows.

## Source correspondence

- `main.tex` lines 432–456 and
  `appendix.tex` lines 379–486 (`\label{appendix:central_flow}`):
  reformulated discrete updates, Hadamard/Taylor gradient expansion, stable and central flows,
  equilibrium $\sigma^2$ formulas for `SF-GD` and `SF-ScalarAdam`, and monotonicity in $\beta_1$.
-/

public section

namespace Papers.arxiv_2507_09846

open Filter Topology MeasureTheory
open scoped InnerProductSpace Gradient ContDiff

/-! ### Discrete `SF-GD` and `SF-ScalarAdam` Momentum Dynamics -/

section DiscreteDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Momentum sequence $\mathbf{m}_t = \gamma^{-1}(\mathbf{x}_t - \mathbf{z}_{t+1})$ ($t \ge 1$,
$\mathbf{m}_0 = 0$) of `SF-GD` with $c_t = 1/t$. -/
noncomputable def sfGDMomentum (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) : E :=
  sfMomentum (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t
theorem sfGDMomentum_def (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) :
    sfGDMomentum f β γ x₁ t = sfMomentum (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t := by rfl

@[simp] theorem sfGDMomentum_zero (f : E → ℝ) (β γ : ℝ) (x₁ : E) : sfGDMomentum f β γ x₁ 0 = 0 :=
  sfMomentum_zero _ β γ vanillaWeight x₁

/-- Momentum recurrence $\mathbf{m}_t = (1 - c_t)\mathbf{m}_{t-1} + \nabla f(\mathbf{y}_t)$ for
`SF-GD` ($t \ge 1$, $\gamma \neq 0$). -/
theorem sfGDMomentum_recurrence (f : E → ℝ) (β : ℝ) {γ : ℝ} (x₁ : E) (hγ : γ ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) : sfGDMomentum f β γ x₁ t =
      (1 - vanillaWeight t) • sfGDMomentum f β γ x₁ (t - 1) + ∇ f (sfGDY f β γ x₁ t) := by
  rw [sfGDMomentum_def, sfGDMomentum_def, sfGDY_def]
  exact sfMomentum_recurrence (fun _ y ↦ ∇ f y) β vanillaWeight x₁ hγ ht

/-- Reformulated `SF-GD` update $\mathbf{y}_{t+1} = \mathbf{y}_t - \gamma (\beta c_{t+1}
\mathbf{m}_t + (1 - \beta)\nabla f(\mathbf{y}_t))$ for $t \ge 1$ when $\gamma \neq 0$. -/
theorem sfGDY_succ_eq_momentum (f : E → ℝ) (β : ℝ) {γ : ℝ} (x₁ : E) (hγ : γ ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) : sfGDY f β γ x₁ (t + 1) =
      sfGDY f β γ x₁ t - γ • ((β * vanillaWeight (t + 1)) • sfGDMomentum f β γ x₁ t +
        (1 - β) • ∇ f (sfGDY f β γ x₁ t)) := by
  rw [sfGDY_def, sfGDY_def, sfGDMomentum_def]
  exact sfY_succ_eq_momentum (fun _ y ↦ ∇ f y) β vanillaWeight x₁ hγ ht

private noncomputable def sfScalarAdamIter (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    (ν₀ : ℝ) : ℕ → E × E × ℝ
  | 0 => (x₁, x₁, ν₀)
  | 1 => (x₁, x₁, β₂ * ν₀ + (1 - β₂) * ‖∇ f ((1 - β₁) • x₁ + β₁ • x₁)‖ ^ 2)
  | t + 2 =>
    let p := sfScalarAdamIter f β₁ β₂ γ c x₁ ν₀ (t + 1)
    let z' := p.2.1 - γ • ((Real.sqrt p.2.2)⁻¹ • ∇ f ((1 - β₁) • p.2.1 + β₁ • p.1))
    let x' := (1 - c (t + 2)) • p.1 + c (t + 2) • z'
    (x', z', β₂ * p.2.2 + (1 - β₂) * ‖∇ f ((1 - β₁) • z' + β₁ • x')‖ ^ 2)

/-- Averaged iterate sequence $\mathbf{x}_t$ of 1-indexed `SF-ScalarAdam`. -/
noncomputable def sfScalarAdamX (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : E := (sfScalarAdamIter f β₁ β₂ γ c x₁ ν₀ t).1

/-- Base iterate sequence $\mathbf{z}_t$ of 1-indexed `SF-ScalarAdam`. -/
noncomputable def sfScalarAdamZ (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : E := (sfScalarAdamIter f β₁ β₂ γ c x₁ ν₀ t).2.1

/-- Second-moment sequence $\nu_t$ of 1-indexed `SF-ScalarAdam`. -/
noncomputable def sfScalarAdamNu (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : ℝ := (sfScalarAdamIter f β₁ β₂ γ c x₁ ν₀ t).2.2

/-- Interpolation sequence $\mathbf{y}_t = (1 - \beta_1)\mathbf{z}_t + \beta_1 \mathbf{x}_t$ of
`SF-ScalarAdam`. -/
noncomputable def sfScalarAdamY (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : E :=
  (1 - β₁) • sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ t + β₁ • sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ t
theorem sfScalarAdamY_def (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ) (t : ℕ) :
    sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t = (1 - β₁) • sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ t +
      β₁ • sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ t := by rfl

@[simp] theorem sfScalarAdamNu_zero (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ) :
    sfScalarAdamNu f β₁ β₂ γ c x₁ ν₀ 0 = ν₀ := by rfl
@[simp] theorem sfScalarAdamX_one (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ) :
    sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ 1 = x₁ := by rfl
@[simp] theorem sfScalarAdamZ_one (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ) :
    sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ 1 = x₁ := by rfl
@[simp] theorem sfScalarAdamY_one (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ) :
    sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ 1 = x₁ := by
  rw [sfScalarAdamY_def, sfScalarAdamZ_one, sfScalarAdamX_one, ← add_smul, sub_add_cancel, one_smul]

/-- Second-moment update $\nu_t = \beta_2 \nu_{t-1} + (1 - \beta_2)\|\nabla f(\mathbf{y}_t)\|^2$
for $t \ge 1$. -/
theorem sfScalarAdamNu_recurrence (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    {t : ℕ} (ht : 1 ≤ t) : sfScalarAdamNu f β₁ β₂ γ c x₁ ν₀ t =
      β₂ * sfScalarAdamNu f β₁ β₂ γ c x₁ ν₀ (t - 1) +
        (1 - β₂) * ‖∇ f (sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t)‖ ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rcases k with _ | m <;> rfl

/-- Base iterate update $\mathbf{z}_{t+1} = \mathbf{z}_t - \gamma (\sqrt{\nu_t})^{-1}
\nabla f(\mathbf{y}_t)$ for $t \ge 1$. -/
theorem sfScalarAdamZ_succ (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    {t : ℕ} (ht : 1 ≤ t) : sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ (t + 1) =
      sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ t - γ • ((Real.sqrt (sfScalarAdamNu f β₁ β₂ γ c x₁ ν₀ t))⁻¹ •
        ∇ f (sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

/-- Averaged iterate update $\mathbf{x}_{t+1} = (1 - c_{t+1})\mathbf{x}_t
+ c_{t+1}\mathbf{z}_{t+1}$ for $t \ge 1$. -/
theorem sfScalarAdamX_succ (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    {t : ℕ} (ht : 1 ≤ t) : sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ (t + 1) =
      (1 - c (t + 1)) • sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ t +
        c (t + 1) • sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ (t + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

/-- Momentum sequence $\mathbf{m}_t = \gamma^{-1}(\mathbf{x}_t - \mathbf{z}_{t+1})$ ($t \ge 1$,
$\mathbf{m}_0 = 0$) of `SF-ScalarAdam`. -/
noncomputable def sfScalarAdamMomentum (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : E :=
  if t = 0 then 0
  else γ⁻¹ • (sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ t - sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ (t + 1))
theorem sfScalarAdamMomentum_def (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : sfScalarAdamMomentum f β₁ β₂ γ c x₁ ν₀ t = if t = 0 then 0 else
      γ⁻¹ • (sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ t - sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ (t + 1)) := by rfl
@[simp] theorem sfScalarAdamMomentum_zero (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ) :
    sfScalarAdamMomentum f β₁ β₂ γ c x₁ ν₀ 0 = 0 := by simp [sfScalarAdamMomentum_def]

private noncomputable def sfScalarAdamStepSeq (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    (ν₀ : ℝ) (t : ℕ) : E :=
  (Real.sqrt (sfScalarAdamNu f β₁ β₂ γ c x₁ ν₀ t))⁻¹ • ∇ f (sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t)

private lemma sfScalarAdam_eq_sfSeq (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : sfScalarAdamX f β₁ β₂ γ c x₁ ν₀ t =
        sfSeqX (sfScalarAdamStepSeq f β₁ β₂ γ c x₁ ν₀) β₁ γ c x₁ t ∧
      sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ t =
        sfSeqZ (sfScalarAdamStepSeq f β₁ β₂ γ c x₁ ν₀) β₁ γ c x₁ t := by
  induction t with
  | zero => rw [sfSeqX_def, sfSeqZ_def, sfX_zero, sfZ_zero]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    rcases m with _ | k
    · simp
    · have hk : 1 ≤ k + 1 := by omega
      have hz' : sfScalarAdamZ f β₁ β₂ γ c x₁ ν₀ (k + 2) =
          sfSeqZ (sfScalarAdamStepSeq f β₁ β₂ γ c x₁ ν₀) β₁ γ c x₁ (k + 2) := by
        rw [sfScalarAdamZ_succ f β₁ β₂ γ c x₁ ν₀ hk, sfSeqZ_succ _ β₁ γ c x₁ hk, ih.2]; rfl
      exact ⟨by rw [sfScalarAdamX_succ f β₁ β₂ γ c x₁ ν₀ hk, sfSeqX_succ _ β₁ γ c x₁ hk, ih.1, hz'],
        hz'⟩

private lemma sfScalarAdamY_eq_sfSeqY (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (ν₀ : ℝ)
    (t : ℕ) : sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t =
      sfSeqY (sfScalarAdamStepSeq f β₁ β₂ γ c x₁ ν₀) β₁ γ c x₁ t := by
  obtain ⟨hx, hz⟩ := sfScalarAdam_eq_sfSeq f β₁ β₂ γ c x₁ ν₀ t
  rw [sfScalarAdamY_def, sfSeqY_apply, hx, hz]

private lemma sfScalarAdamMomentum_eq_sfSeqMomentum (f : E → ℝ) (β₁ β₂ γ : ℝ) (c : ℕ → ℝ)
    (x₁ : E) (ν₀ : ℝ) (t : ℕ) : sfScalarAdamMomentum f β₁ β₂ γ c x₁ ν₀ t =
      sfSeqMomentum (sfScalarAdamStepSeq f β₁ β₂ γ c x₁ ν₀) β₁ γ c x₁ t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · simp only [sfScalarAdamMomentum_def, ht0, ↓reduceIte,
      sfSeqMomentum_of_one_le _ β₁ γ c x₁ (Nat.one_le_iff_ne_zero.mpr ht0),
      (sfScalarAdam_eq_sfSeq f β₁ β₂ γ c x₁ ν₀ t).1,
      (sfScalarAdam_eq_sfSeq f β₁ β₂ γ c x₁ ν₀ (t + 1)).2]

/-- Reformulated momentum recurrence
$\mathbf{m}_t = (1 - c_t)\mathbf{m}_{t-1} + (\sqrt{\nu_t})^{-1}\nabla f(\mathbf{y}_t)$ for
`SF-ScalarAdam` ($t \ge 1$, $\gamma \neq 0$). -/
theorem sfScalarAdamMomentum_recurrence (f : E → ℝ) (β₁ β₂ : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    (ν₀ : ℝ) (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) : sfScalarAdamMomentum f β₁ β₂ γ c x₁ ν₀ t =
      (1 - c t) • sfScalarAdamMomentum f β₁ β₂ γ c x₁ ν₀ (t - 1) +
        (Real.sqrt (sfScalarAdamNu f β₁ β₂ γ c x₁ ν₀ t))⁻¹ •
          ∇ f (sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t) := by
  rw [sfScalarAdamMomentum_eq_sfSeqMomentum, sfScalarAdamMomentum_eq_sfSeqMomentum]
  exact sfSeqMomentum_recurrence (sfScalarAdamStepSeq f β₁ β₂ γ c x₁ ν₀) β₁ c x₁ hγ ht

/-- Reformulated iterate recurrence
$\mathbf{y}_{t+1} = \mathbf{y}_t - \gamma (\beta_1 c_{t+1}\mathbf{m}_t
+ (1 - \beta_1)(\sqrt{\nu_t})^{-1}\nabla f(\mathbf{y}_t))$ for `SF-ScalarAdam` ($t \ge 1$,
$\gamma \neq 0$). -/
theorem sfScalarAdamY_succ_eq_momentum (f : E → ℝ) (β₁ β₂ : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    (ν₀ : ℝ) (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) : sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ (t + 1) =
      sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t -
        γ • ((β₁ * c (t + 1)) • sfScalarAdamMomentum f β₁ β₂ γ c x₁ ν₀ t +
          (1 - β₁) • ((Real.sqrt (sfScalarAdamNu f β₁ β₂ γ c x₁ ν₀ t))⁻¹ •
            ∇ f (sfScalarAdamY f β₁ β₂ γ c x₁ ν₀ t))) := by
  rw [sfScalarAdamY_eq_sfSeqY _ _ _ _ _ _ _ (t + 1), sfScalarAdamMomentum_eq_sfSeqMomentum]
  nth_rw 1 [sfScalarAdamY_eq_sfSeqY]
  exact sfSeqY_succ_eq_momentum (sfScalarAdamStepSeq f β₁ β₂ γ c x₁ ν₀) β₁ c x₁ hγ ht

end DiscreteDynamics

/-! ### Hadamard Second-Order Gradient Expansion & Polynomial Moment Expectations -/

section HadamardExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma hasDerivAt_comp_ray [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {g' : E →L[ℝ] F} {x v : E} (hg : HasFDerivAt g g' x) :
    HasDerivAt (fun τ : ℝ ↦ g (x + τ • v)) (g' v) 0 := by
  have hray : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg' : HasFDerivAt g g' (x + (0 : ℝ) • v) := by simpa using hg
  exact hg'.comp_hasDerivAt 0 hray

omit [CompleteSpace E] in
/-- Differentiating a locally unit-norm vector field $\mathbf{u}$ at $\bar{\mathbf{y}}$ yields a
derivative orthogonal to $\mathbf{u}(\bar{\mathbf{y}})$. -/
theorem inner_fderiv_unit_eq_zero {u : E → E} {yBar : E}
    (hu : DifferentiableAt ℝ u yBar) (hu_unit : ∀ᶠ y in 𝓝 yBar, ‖u y‖ = 1) (h : E) :
    ⟪fderiv ℝ u yBar h, u yBar⟫_ℝ = 0 := by
  have hu_ray := hasDerivAt_comp_ray (v := h) hu.hasFDerivAt
  have hinner : HasDerivAt (fun τ : ℝ ↦ ⟪u (yBar + τ • h), u (yBar + τ • h)⟫_ℝ)
      (⟪u yBar, fderiv ℝ u yBar h⟫_ℝ + ⟪fderiv ℝ u yBar h, u yBar⟫_ℝ) 0 := by
    simpa using hu_ray.inner ℝ hu_ray
  have hev : (fun τ : ℝ ↦ ⟪u (yBar + τ • h), u (yBar + τ • h)⟫_ℝ) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ yBar + τ • h) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hu' : ∀ᶠ y in 𝓝 (yBar + (0 : ℝ) • h), ‖u y‖ = 1 := by simpa using hu_unit
    filter_upwards [hcont.tendsto hu'] with τ hτ
    rw [real_inner_self_eq_norm_sq, hτ, one_pow]
  have hzero := hinner.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
  rw [real_inner_comm _ (u yBar)] at hzero; linarith

private lemma fderiv_hessianOperator_comm {f : E → ℝ} {yBar : E}
    (hf : ContDiffAt ℝ 3 f yBar) (v a : E) :
    fderiv ℝ (TauCeti.hessianOperator f) yBar v a =
      fderiv ℝ (TauCeti.hessianOperator f) yBar a v := by
  have hDf : ContDiffAt ℝ 2 (fderiv ℝ f) yBar := hf.fderiv_right (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) yBar :=
    (hDf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hH : DifferentiableAt ℝ (TauCeti.hessianOperator f) yBar :=
    (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  apply ext_inner_right ℝ; intro w
  have key : ∀ z b : E, ⟪fderiv ℝ (TauCeti.hessianOperator f) yBar z b, w⟫_ℝ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) yBar z b w := fun z b ↦ by
    have hH_ray : HasDerivAt (fun τ : ℝ ↦ TauCeti.hessianOperator f (yBar + τ • z) b)
        (fderiv ℝ (TauCeti.hessianOperator f) yBar z b) 0 := by
      simpa using (hasDerivAt_comp_ray (v := z) hH.hasFDerivAt).clm_apply (hasDerivAt_const 0 b)
    have hlhs : HasDerivAt (fun τ : ℝ ↦ ⟪TauCeti.hessianOperator f (yBar + τ • z) b, w⟫_ℝ)
        ⟪fderiv ℝ (TauCeti.hessianOperator f) yBar z b, w⟫_ℝ 0 := by
      simpa using hH_ray.inner ℝ (hasDerivAt_const (0 : ℝ) w)
    have h1 := (hasDerivAt_comp_ray (v := z) hD2.hasFDerivAt).clm_apply (hasDerivAt_const 0 b)
    have hrhs : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ (fderiv ℝ f) (yBar + τ • z) b w)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) yBar z b w) 0 := by
      simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simp only [TauCeti.inner_hessianOperator_left] at hlhs; exact hlhs.unique hrhs
  rw [key v a, key a v]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hDf.isSymmSndFDerivAt (by norm_num) v a)

private lemma isSelfAdjoint_fderiv_hessianOperator {f : E → ℝ} {yBar : E}
    (hf : ContDiffAt ℝ 3 f yBar) (v : E) :
    IsSelfAdjoint (fderiv ℝ (TauCeti.hessianOperator f) yBar v) := by
  rw [hf.fderiv_hessianOperator_apply v]
  exact ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply
    contDiffAt_const).isSelfAdjoint_hessianOperator

/-- Hadamard / Hellmann–Feynman first-variation identity: along a differentiable local unit
eigenpair $(S, \mathbf{u})$ of the Hessian of a $C^3$ function $f$ near $\bar{\mathbf{y}}$,
$D(\nabla^2 f)(\bar{\mathbf{y}})[\mathbf{u}(\bar{\mathbf{y}}), \mathbf{u}(\bar{\mathbf{y}})]
= \nabla S(\bar{\mathbf{y}})$. -/
theorem fderiv_hessianOperator_self_eq_gradient_sharpness {f S : E → ℝ} {u : E → E} {yBar : E}
    (hf : ContDiffAt ℝ 3 f yBar) (hS : DifferentiableAt ℝ S yBar)
    (hu : DifferentiableAt ℝ u yBar) (hu_unit : ∀ᶠ y in 𝓝 yBar, ‖u y‖ = 1)
    (heig : ∀ᶠ y in 𝓝 yBar, TauCeti.hessianOperator f y (u y) = S y • u y) :
    fderiv ℝ (TauCeti.hessianOperator f) yBar (u yBar) (u yBar) = ∇ S yBar := by
  have heig0 : TauCeti.hessianOperator f yBar (u yBar) = S yBar • u yBar := heig.self_of_nhds
  have hH_diff : DifferentiableAt ℝ (TauCeti.hessianOperator f) yBar :=
    (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hH_sa : IsSelfAdjoint (TauCeti.hessianOperator f yBar) :=
    (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSelfAdjoint_hessianOperator
  apply ext_inner_right ℝ; intro h
  have hS_ray : HasDerivAt (fun τ : ℝ ↦ S (yBar + τ • h)) ⟪∇ S yBar, h⟫_ℝ 0 := by
    have hr := hasDerivAt_comp_ray (v := h) hS.hasFDerivAt
    rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hr
  have hu_ray := hasDerivAt_comp_ray (v := h) hu.hasFDerivAt
  have hHU_ray : HasDerivAt
      (fun τ : ℝ ↦ TauCeti.hessianOperator f (yBar + τ • h) (u (yBar + τ • h)))
      (fderiv ℝ (TauCeti.hessianOperator f) yBar h (u yBar) +
        TauCeti.hessianOperator f yBar (fderiv ℝ u yBar h)) 0 := by
    simpa using (hasDerivAt_comp_ray (v := h) hH_diff.hasFDerivAt).clm_apply hu_ray
  have hquad_ray : HasDerivAt (fun τ : ℝ ↦
        ⟪u (yBar + τ • h), TauCeti.hessianOperator f (yBar + τ • h) (u (yBar + τ • h))⟫_ℝ)
      (⟪u yBar, fderiv ℝ (TauCeti.hessianOperator f) yBar h (u yBar) +
          TauCeti.hessianOperator f yBar (fderiv ℝ u yBar h)⟫_ℝ +
        ⟪fderiv ℝ u yBar h, TauCeti.hessianOperator f yBar (u yBar)⟫_ℝ) 0 := by
    simpa using hu_ray.inner ℝ hHU_ray
  have hev_eq : (fun τ : ℝ ↦ S (yBar + τ • h)) =ᶠ[𝓝 0] fun τ : ℝ ↦
      ⟪u (yBar + τ • h), TauCeti.hessianOperator f (yBar + τ • h) (u (yBar + τ • h))⟫_ℝ := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ yBar + τ • h) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hboth : ∀ᶠ y in 𝓝 (yBar + (0 : ℝ) • h),
        ‖u y‖ = 1 ∧ TauCeti.hessianOperator f y (u y) = S y • u y := by
      simpa using hu_unit.and heig
    filter_upwards [hcont.tendsto hboth] with τ hτ
    rw [hτ.2, inner_smul_right, real_inner_self_eq_norm_sq, hτ.1, one_pow, mul_one]
  have hderiv_eq := (hquad_ray.congr_of_eventuallyEq hev_eq).unique hS_ray
  have horth : ⟪fderiv ℝ u yBar h, u yBar⟫_ℝ = 0 := inner_fderiv_unit_eq_zero hu hu_unit h
  have ht1 : ⟪fderiv ℝ u yBar h, TauCeti.hessianOperator f yBar (u yBar)⟫_ℝ = 0 := by
    rw [heig0, inner_smul_right, horth, mul_zero]
  have ht2 : ⟪u yBar, TauCeti.hessianOperator f yBar (fderiv ℝ u yBar h)⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hH_sa.adjoint_eq, heig0, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_comm, horth, mul_zero]
  have ht3 : ⟪u yBar, fderiv ℝ (TauCeti.hessianOperator f) yBar h (u yBar)⟫_ℝ =
      ⟪fderiv ℝ (TauCeti.hessianOperator f) yBar (u yBar) (u yBar), h⟫_ℝ := by
    rw [real_inner_comm, fderiv_hessianOperator_comm hf h (u yBar), real_inner_comm,
      ← ContinuousLinearMap.adjoint_inner_left,
      (isSelfAdjoint_fderiv_hessianOperator hf (u yBar)).adjoint_eq]
  rw [inner_add_right, ht1, ht2, ht3, add_zero, add_zero] at hderiv_eq
  exact hderiv_eq

omit [CompleteSpace E] in
private lemma taylor_two_isLittleO_at_zero {g : ℝ → E} (hg : ContDiffAt ℝ 2 g 0) :
    (fun ρ : ℝ ↦ g ρ - (g 0 + ρ • deriv g 0 + ((1 / 2 : ℝ) * ρ ^ 2) • deriv (deriv g) 0)) =o[𝓝 0]
      fun ρ : ℝ ↦ ρ ^ 2 := by
  obtain ⟨U, hUo, h0U, hgU⟩ := hg.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hgU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hgU.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at hlo
  have hpoly : ∀ ρ : ℝ, taylorWithinEval g 2 (Metric.ball 0 δ) 0 ρ =
      g 0 + ρ • deriv g 0 + ((1 / 2 : ℝ) * ρ ^ 2) • deriv (deriv g) 0 := fun ρ ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hg.of_le (by norm_num)) (Metric.mem_ball_self hδ),
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hg.of_le (by norm_num)) (Metric.mem_ball_self hδ),
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        hg (Metric.mem_ball_self hδ)]
    have hf0 : (((Nat.factorial 0 : ℝ))⁻¹ * (ρ - 0) ^ 0) = 1 := by simp [Nat.factorial]
    have hf1 : (((Nat.factorial 1 : ℝ))⁻¹ * (ρ - 0) ^ 1) = ρ := by simp [Nat.factorial]
    have hf2 : (((Nat.factorial 2 : ℝ))⁻¹ * (ρ - 0) ^ 2) = (1 / 2 : ℝ) * ρ ^ 2 := by
      simp [Nat.factorial]
    rw [hf0, hf1, hf2, one_smul, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [hpoly, sub_zero] using hlo

/-- Second-order Taylor expansion of $\nabla f(\bar{\mathbf{y}} + \rho \mathbf{u})$ around
$\rho = 0$ along a differentiable local unit Hessian eigenpair $(S, \mathbf{u})$. -/
theorem gradient_taylor_along_eigenvector {f S : E → ℝ} {u : E → E} {yBar : E}
    (hf : ContDiffAt ℝ 3 f yBar) (hS : DifferentiableAt ℝ S yBar)
    (hu : DifferentiableAt ℝ u yBar) (hu_unit : ∀ᶠ y in 𝓝 yBar, ‖u y‖ = 1)
    (heig : ∀ᶠ y in 𝓝 yBar, TauCeti.hessianOperator f y (u y) = S y • u y) :
    (fun ρ : ℝ ↦ ∇ f (yBar + ρ • u yBar) -
      (∇ f yBar + (ρ * S yBar) • u yBar + ((1 / 2 : ℝ) * ρ ^ 2) • ∇ S yBar)) =o[𝓝 0]
        fun ρ : ℝ ↦ ρ ^ 2 := by
  let φ : ℝ → E := fun ρ ↦ yBar + ρ • u yBar
  let g : ℝ → E := fun ρ ↦ ∇ f (φ ρ)
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ0 : φ 0 = yBar := by simp [φ]
  have hg_c2 : ContDiffAt ℝ 2 g 0 := by
    have hgrad_c2 : ContDiffAt ℝ 2 (∇ f) (φ 0) := by
      simpa [hφ0] using hf.gradient_right (m := 2) (by norm_num)
    exact hgrad_c2.comp 0 (hφ_smooth.contDiffAt.of_le (by simp))
  have hf_ev_c2 : ∀ᶠ y in 𝓝 (φ 0), ContDiffAt ℝ 2 f y := by
    rw [hφ0]; obtain ⟨U, hUo, hyU, hfU⟩ := hf.contDiffOn' le_rfl (by simp)
    simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfU
    filter_upwards [hUo.mem_nhds hyU] with y hy
    exact (hfU.contDiffAt (hUo.mem_nhds hy)).of_le (by norm_num)
  have hφ_deriv : ∀ ρ : ℝ, HasDerivAt φ (u yBar) ρ := fun ρ ↦ by
    simpa [φ] using ((hasDerivAt_id ρ).smul_const (u yBar)).const_add yBar
  have hg_deriv_ev : deriv g =ᶠ[𝓝 0] fun ρ ↦ TauCeti.hessianOperator f (φ ρ) (u yBar) := by
    filter_upwards [(hφ_deriv 0).continuousAt.tendsto hf_ev_c2] with ρ hρ
    exact (hρ.hasDerivAt_gradient_comp (hφ_deriv ρ)).deriv
  have hg0 : g 0 = ∇ f yBar := by simp [g, φ]
  have hdg0 : deriv g 0 = S yBar • u yBar := by
    rw [hg_deriv_ev.self_of_nhds]; dsimp only; rw [hφ0, heig.self_of_nhds]
  have hddg0 : deriv (deriv g) 0 = ∇ S yBar := by
    have hH_diff : DifferentiableAt ℝ (TauCeti.hessianOperator f) yBar :=
      (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hHφu : HasDerivAt (fun ρ : ℝ ↦ TauCeti.hessianOperator f (φ ρ) (u yBar))
        (fderiv ℝ (TauCeti.hessianOperator f) yBar (u yBar) (u yBar)) 0 := by
      simpa [φ] using (hasDerivAt_comp_ray (v := u yBar) hH_diff.hasFDerivAt).clm_apply
        (hasDerivAt_const (0 : ℝ) (u yBar))
    rw [(hHφu.congr_of_eventuallyEq hg_deriv_ev).deriv]
    exact fderiv_hessianOperator_self_eq_gradient_sharpness hf hS hu hu_unit heig
  simpa only [g, φ, hg0, hdg0, hddg0, smul_smul] using taylor_two_isLittleO_at_zero hg_c2

omit [CompleteSpace E] in
private lemma taylor_three_isBigO_at_zero {g : ℝ → E} (hg : ContDiffAt ℝ 3 g 0) :
    (fun ρ : ℝ ↦ g ρ - (g 0 + ρ • deriv g 0 + ((1 / 2 : ℝ) * ρ ^ 2) • deriv (deriv g) 0))
      =O[𝓝 0] fun ρ : ℝ ↦ ρ ^ 3 := by
  obtain ⟨U, hUo, h0U, hgU⟩ := hg.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hgU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hgU.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at hlo
  have hpoly : ∀ ρ : ℝ, taylorWithinEval g 3 (Metric.ball 0 δ) 0 ρ =
      g 0 + ρ • deriv g 0 + ((1 / 2 : ℝ) * ρ ^ 2) • deriv (deriv g) 0 +
        ((1 / 6 : ℝ) * ρ ^ 3) • iteratedDeriv 3 g 0 := fun ρ ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hg.of_le (by norm_num)) (Metric.mem_ball_self hδ),
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hg.of_le (by norm_num)) (Metric.mem_ball_self hδ),
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hg.of_le (by norm_num)) (Metric.mem_ball_self hδ),
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        hg (Metric.mem_ball_self hδ)]
    have hf0 : (((Nat.factorial 0 : ℝ))⁻¹ * (ρ - 0) ^ 0) = 1 := by simp [Nat.factorial]
    have hf1 : (((Nat.factorial 1 : ℝ))⁻¹ * (ρ - 0) ^ 1) = ρ := by simp [Nat.factorial]
    have hf2 : (((Nat.factorial 2 : ℝ))⁻¹ * (ρ - 0) ^ 2) = (1 / 2 : ℝ) * ρ ^ 2 := by
      simp [Nat.factorial]
    have hf3 : (((Nat.factorial 3 : ℝ))⁻¹ * (ρ - 0) ^ 3) = (1 / 6 : ℝ) * ρ ^ 3 := by
      simp [Nat.factorial]
    rw [hf0, hf1, hf2, hf3, one_smul, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
  have hbo : (fun ρ : ℝ ↦ g ρ -
      (g 0 + ρ • deriv g 0 + ((1 / 2 : ℝ) * ρ ^ 2) • deriv (deriv g) 0 +
        ((1 / 6 : ℝ) * ρ ^ 3) • iteratedDeriv 3 g 0)) =O[𝓝 0] fun ρ : ℝ ↦ ρ ^ 3 := by
    simpa only [hpoly, sub_zero] using hlo.isBigO
  have hrem : (fun ρ : ℝ ↦ ((1 / 6 : ℝ) * ρ ^ 3) • iteratedDeriv 3 g 0) =O[𝓝 0]
      fun ρ : ℝ ↦ ρ ^ 3 := by
    refine Asymptotics.isBigO_iff.mpr ⟨(1 / 6 : ℝ) * ‖iteratedDeriv 3 g 0‖,
      Filter.Eventually.of_forall fun ρ ↦ ?_⟩
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num)]
    ring_nf; rfl
  have hsum := hbo.add hrem
  have hcancel : ∀ a b c : E, a - (b + c) + c = a - b := fun a b c ↦ by abel
  simpa only [hcancel] using hsum

/-- Second-order Taylor expansion of $\nabla f(\bar{\mathbf{y}} + \rho \mathbf{u})$ around
$\rho = 0$ with $\mathcal{O}(\rho^3)$ remainder along a differentiable local unit Hessian eigenpair
$(S, \mathbf{u})$. -/
theorem gradient_taylor_along_eigenvector_isBigO {f S : E → ℝ} {u : E → E} {yBar : E}
    (hf : ContDiffAt ℝ 4 f yBar) (hS : DifferentiableAt ℝ S yBar)
    (hu : DifferentiableAt ℝ u yBar) (hu_unit : ∀ᶠ y in 𝓝 yBar, ‖u y‖ = 1)
    (heig : ∀ᶠ y in 𝓝 yBar, TauCeti.hessianOperator f y (u y) = S y • u y) :
    (fun ρ : ℝ ↦ ∇ f (yBar + ρ • u yBar) -
      (∇ f yBar + (ρ * S yBar) • u yBar + ((1 / 2 : ℝ) * ρ ^ 2) • ∇ S yBar)) =O[𝓝 0]
        fun ρ : ℝ ↦ ρ ^ 3 := by
  let φ : ℝ → E := fun ρ ↦ yBar + ρ • u yBar
  let g : ℝ → E := fun ρ ↦ ∇ f (φ ρ)
  have hf3 : ContDiffAt ℝ 3 f yBar := hf.of_le (by norm_num)
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ0 : φ 0 = yBar := by simp [φ]
  have hg_c3 : ContDiffAt ℝ 3 g 0 := by
    have hgrad_c3 : ContDiffAt ℝ 3 (∇ f) (φ 0) := by
      simpa [hφ0] using hf.gradient_right (m := 3) (by norm_num)
    exact hgrad_c3.comp 0 (hφ_smooth.contDiffAt.of_le (by simp))
  have hf_ev_c2 : ∀ᶠ y in 𝓝 (φ 0), ContDiffAt ℝ 2 f y := by
    rw [hφ0]; obtain ⟨U, hUo, hyU, hfU⟩ := hf3.contDiffOn' le_rfl (by simp)
    simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfU
    filter_upwards [hUo.mem_nhds hyU] with y hy
    exact (hfU.contDiffAt (hUo.mem_nhds hy)).of_le (by norm_num)
  have hφ_deriv : ∀ ρ : ℝ, HasDerivAt φ (u yBar) ρ := fun ρ ↦ by
    simpa [φ] using ((hasDerivAt_id ρ).smul_const (u yBar)).const_add yBar
  have hg_deriv_ev : deriv g =ᶠ[𝓝 0] fun ρ ↦ TauCeti.hessianOperator f (φ ρ) (u yBar) := by
    filter_upwards [(hφ_deriv 0).continuousAt.tendsto hf_ev_c2] with ρ hρ
    exact (hρ.hasDerivAt_gradient_comp (hφ_deriv ρ)).deriv
  have hg0 : g 0 = ∇ f yBar := by simp [g, φ]
  have hdg0 : deriv g 0 = S yBar • u yBar := by
    rw [hg_deriv_ev.self_of_nhds]; dsimp only; rw [hφ0, heig.self_of_nhds]
  have hddg0 : deriv (deriv g) 0 = ∇ S yBar := by
    have hH_diff : DifferentiableAt ℝ (TauCeti.hessianOperator f) yBar :=
      (hf3.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hHφu : HasDerivAt (fun ρ : ℝ ↦ TauCeti.hessianOperator f (φ ρ) (u yBar))
        (fderiv ℝ (TauCeti.hessianOperator f) yBar (u yBar) (u yBar)) 0 := by
      simpa [φ] using (hasDerivAt_comp_ray (v := u yBar) hH_diff.hasFDerivAt).clm_apply
        (hasDerivAt_const (0 : ℝ) (u yBar))
    rw [(hHφu.congr_of_eventuallyEq hg_deriv_ev).deriv]
    exact fderiv_hessianOperator_self_eq_gradient_sharpness hf3 hS hu hu_unit heig
  simpa only [g, φ, hg0, hdg0, hddg0, smul_smul] using taylor_three_isBigO_at_zero hg_c3

/-- Expectation of the second-order Hadamard gradient approximation over a mean-zero $L^2$ scalar
perturbation $\rho$ on a probability space. -/
theorem integral_gradient_secondOrder_approx {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f S : E → ℝ) (u : E → E) (yBar : E)
    {ρ : Ω → ℝ} (hρ : MemLp ρ 2 μ) (hmean : ∫ s, ρ s ∂μ = 0) :
    ∫ s, (∇ f yBar + (ρ s * S yBar) • u yBar + ((1 / 2 : ℝ) * (ρ s) ^ 2) • ∇ S yBar) ∂μ =
      ∇ f yBar + ((1 / 2 : ℝ) * ∫ s, (ρ s) ^ 2 ∂μ) • ∇ S yBar := by
  have hρ1 : Integrable ρ μ := memLp_one_iff_integrable.mp (hρ.mono_exponent one_le_two)
  have hi1 : Integrable (fun _ : Ω ↦ ∇ f yBar) μ := integrable_const _
  have hi2 : Integrable (fun s : Ω ↦ (ρ s * S yBar) • u yBar) μ :=
    (hρ1.mul_const (S yBar)).smul_const (u yBar)
  have hi12 : Integrable (fun s : Ω ↦ ∇ f yBar + (ρ s * S yBar) • u yBar) μ := hi1.add hi2
  have hi3 : Integrable (fun s : Ω ↦ ((1 / 2 : ℝ) * (ρ s) ^ 2) • ∇ S yBar) μ :=
    (hρ.integrable_sq.const_mul (1 / 2 : ℝ)).smul_const (∇ S yBar)
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const, probReal_univ, one_smul,
    integral_smul_const, integral_mul_const, hmean, zero_mul, zero_smul, add_zero,
    integral_smul_const, integral_const_mul]

/-- Expectation of the squared norm of the first-order gradient approximation
$\nabla f(\bar{\mathbf{y}}) + \rho S(\bar{\mathbf{y}})\mathbf{u}$ when $\|\mathbf{u}\| = 1$ and
$\mathbb{E}[\rho] = 0$. -/
theorem integral_norm_sq_gradient_firstOrder_approx {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f S : E → ℝ) {u : E → E} {yBar : E}
    (hu_unit : ‖u yBar‖ = 1) {ρ : Ω → ℝ} (hρ : MemLp ρ 2 μ) (hmean : ∫ s, ρ s ∂μ = 0) :
    ∫ s, ‖∇ f yBar + (ρ s * S yBar) • u yBar‖ ^ 2 ∂μ =
      ‖∇ f yBar‖ ^ 2 + (∫ s, (ρ s) ^ 2 ∂μ) * (S yBar) ^ 2 := by
  have hρ1 : Integrable ρ μ := memLp_one_iff_integrable.mp (hρ.mono_exponent one_le_two)
  have hexpand : ∀ s : Ω, ‖∇ f yBar + (ρ s * S yBar) • u yBar‖ ^ 2 =
      ‖∇ f yBar‖ ^ 2 + (2 * S yBar * ⟪∇ f yBar, u yBar⟫_ℝ) * ρ s + (S yBar) ^ 2 * (ρ s) ^ 2 := by
    intro s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu_unit, mul_one, sq_abs]
    ring
  simp_rw [hexpand]
  have hi1 : Integrable (fun _ : Ω ↦ ‖∇ f yBar‖ ^ 2) μ := integrable_const _
  have hi2 : Integrable (fun s : Ω ↦ (2 * S yBar * ⟪∇ f yBar, u yBar⟫_ℝ) * ρ s) μ :=
    hρ1.const_mul _
  have hi12 : Integrable
      (fun s : Ω ↦ ‖∇ f yBar‖ ^ 2 + (2 * S yBar * ⟪∇ f yBar, u yBar⟫_ℝ) * ρ s) μ := hi1.add hi2
  have hi3 : Integrable (fun s : Ω ↦ (S yBar) ^ 2 * (ρ s) ^ 2) μ := hρ.integrable_sq.const_mul _
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul,
    mul_comm ((S yBar) ^ 2)]

end HadamardExpansion

/-! ### Stable Flow, Central Flow ODEs, and Equilibrium Variance Formulas -/

section CentralFlowDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `SF-GD` stable-flow iterate velocity. -/
noncomputable def sfGDStableFlowY (f : E → ℝ) (β γ : ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) : E :=
  -(γ * (1 - β)) • ∇ f y - (γ * β * c (t + 1)) • m
theorem sfGDStableFlowY_def (f : E → ℝ) (β γ : ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) :
    sfGDStableFlowY f β γ c t y m = -(γ * (1 - β)) • ∇ f y - (γ * β * c (t + 1)) • m := by rfl

/-- `SF-GD` stable-flow momentum velocity. -/
noncomputable def sfGDStableFlowM (f : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) : E :=
  (1 / (1 - c t)) • (∇ f y - c t • m)
theorem sfGDStableFlowM_def (f : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) :
    sfGDStableFlowM f c t y m = (1 / (1 - c t)) • (∇ f y - c t • m) := by rfl

/-- Finite-time `SF-GD` central-flow iterate velocity retaining $-\gamma \beta c(t+1)\mathbf{m}$. -/
noncomputable def sfGDCentralFlowY (f S : E → ℝ) (β γ : ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E)
    (σSq : ℝ) : E :=
  -(γ * (1 - β)) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) - (γ * β * c (t + 1)) • m
theorem sfGDCentralFlowY_def (f S : E → ℝ) (β γ : ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) (σSq : ℝ) :
    sfGDCentralFlowY f S β γ c t y m σSq =
      -(γ * (1 - β)) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) - (γ * β * c (t + 1)) • m := by rfl

/-- Finite-time `SF-GD` central-flow momentum velocity. -/
noncomputable def sfGDCentralFlowM (f S : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) (σSq : ℝ) : E :=
  (1 / (1 - c t)) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y - c t • m)
theorem sfGDCentralFlowM_def (f S : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) (σSq : ℝ) :
    sfGDCentralFlowM f S c t y m σSq =
      (1 / (1 - c t)) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y - c t • m) := by rfl

/-- Asymptotic ($c \equiv 0$) `SF-GD` central-flow velocity. -/
noncomputable def sfGDCentralFlowAsymptoticY (f S : E → ℝ) (β γ σSq : ℝ) (y : E) : E :=
  -(γ * (1 - β)) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y)
theorem sfGDCentralFlowAsymptoticY_def (f S : E → ℝ) (β γ σSq : ℝ) (y : E) :
    sfGDCentralFlowAsymptoticY f S β γ σSq y =
      -(γ * (1 - β)) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) := by rfl

@[simp] theorem sfGDCentralFlowY_zero_c (f S : E → ℝ) (β γ t : ℝ) (y m : E) (σSq : ℝ) :
    sfGDCentralFlowY f S β γ (fun _ ↦ 0) t y m σSq = sfGDCentralFlowAsymptoticY f S β γ σSq y := by
  simp [sfGDCentralFlowY_def, sfGDCentralFlowAsymptoticY_def]

/-- `SF-ScalarAdam` stable-flow iterate velocity. -/
noncomputable def sfScalarAdamStableFlowY (f : E → ℝ) (β₁ γ : ℝ) (c : ℝ → ℝ) (t : ℝ)
    (y m : E) (ν : ℝ) : E :=
  -((γ * (1 - β₁)) / Real.sqrt ν) • ∇ f y - (γ * β₁ * c (t + 1)) • m
theorem sfScalarAdamStableFlowY_def (f : E → ℝ) (β₁ γ : ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E)
    (ν : ℝ) : sfScalarAdamStableFlowY f β₁ γ c t y m ν =
      -((γ * (1 - β₁)) / Real.sqrt ν) • ∇ f y - (γ * β₁ * c (t + 1)) • m := by rfl

/-- `SF-ScalarAdam` stable-flow momentum velocity. -/
noncomputable def sfScalarAdamStableFlowM (f : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) (ν : ℝ) : E :=
  (1 / (1 - c t)) • ((Real.sqrt ν)⁻¹ • ∇ f y - c t • m)
theorem sfScalarAdamStableFlowM_def (f : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) (ν : ℝ) :
    sfScalarAdamStableFlowM f c t y m ν =
      (1 / (1 - c t)) • ((Real.sqrt ν)⁻¹ • ∇ f y - c t • m) := by rfl

/-- `SF-ScalarAdam` stable-flow second-moment velocity. -/
noncomputable def sfScalarAdamStableFlowNu (f : E → ℝ) (β₂ : ℝ) (y : E) (ν : ℝ) : ℝ :=
  ((1 - β₂) / β₂) * (‖∇ f y‖ ^ 2 - ν)
theorem sfScalarAdamStableFlowNu_def (f : E → ℝ) (β₂ : ℝ) (y : E) (ν : ℝ) :
    sfScalarAdamStableFlowNu f β₂ y ν = ((1 - β₂) / β₂) * (‖∇ f y‖ ^ 2 - ν) := by rfl

/-- Finite-time `SF-ScalarAdam` central-flow iterate velocity with schedule term. -/
noncomputable def sfScalarAdamCentralFlowFullY (f S : E → ℝ) (β₁ γ : ℝ) (c : ℝ → ℝ) (t : ℝ)
    (y m : E) (ν σSq : ℝ) : E :=
  -((γ * (1 - β₁)) / Real.sqrt ν) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) -
    (γ * β₁ * c (t + 1)) • m
theorem sfScalarAdamCentralFlowFullY_def (f S : E → ℝ) (β₁ γ : ℝ) (c : ℝ → ℝ) (t : ℝ)
    (y m : E) (ν σSq : ℝ) : sfScalarAdamCentralFlowFullY f S β₁ γ c t y m ν σSq =
      -((γ * (1 - β₁)) / Real.sqrt ν) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) -
        (γ * β₁ * c (t + 1)) • m := by rfl

/-- Finite-time `SF-ScalarAdam` central-flow momentum velocity. -/
noncomputable def sfScalarAdamCentralFlowM (f S : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E)
    (ν σSq : ℝ) : E :=
  (1 / (1 - c t)) • ((Real.sqrt ν)⁻¹ • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) - c t • m)
theorem sfScalarAdamCentralFlowM_def (f S : E → ℝ) (c : ℝ → ℝ) (t : ℝ) (y m : E) (ν σSq : ℝ) :
    sfScalarAdamCentralFlowM f S c t y m ν σSq =
      (1 / (1 - c t)) • ((Real.sqrt ν)⁻¹ • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) - c t • m) := by
  rfl

/-- Asymptotic ($c \equiv 0$) `SF-ScalarAdam` central-flow iterate velocity. -/
noncomputable def sfScalarAdamCentralFlowY (f S : E → ℝ) (β₁ γ : ℝ) (y : E) (ν σSq : ℝ) : E :=
  -((γ * (1 - β₁)) / Real.sqrt ν) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y)
theorem sfScalarAdamCentralFlowY_def (f S : E → ℝ) (β₁ γ : ℝ) (y : E) (ν σSq : ℝ) :
    sfScalarAdamCentralFlowY f S β₁ γ y ν σSq =
      -((γ * (1 - β₁)) / Real.sqrt ν) • (∇ f y + ((1 / 2 : ℝ) * σSq) • ∇ S y) := by rfl

/-- `SF-ScalarAdam` central-flow second-moment velocity. -/
noncomputable def sfScalarAdamCentralFlowNu (f S : E → ℝ) (β₂ : ℝ) (y : E) (ν σSq : ℝ) : ℝ :=
  ((1 - β₂) / β₂) * (‖∇ f y‖ ^ 2 + σSq * (S y) ^ 2 - ν)
theorem sfScalarAdamCentralFlowNu_def (f S : E → ℝ) (β₂ : ℝ) (y : E) (ν σSq : ℝ) :
    sfScalarAdamCentralFlowNu f S β₂ y ν σSq =
      ((1 - β₂) / β₂) * (‖∇ f y‖ ^ 2 + σSq * (S y) ^ 2 - ν) := by rfl

@[simp] theorem sfScalarAdamCentralFlowFullY_zero_c (f S : E → ℝ) (β₁ γ t : ℝ) (y m : E)
    (ν σSq : ℝ) : sfScalarAdamCentralFlowFullY f S β₁ γ (fun _ ↦ 0) t y m ν σSq =
      sfScalarAdamCentralFlowY f S β₁ γ y ν σSq := by
  simp [sfScalarAdamCentralFlowFullY_def, sfScalarAdamCentralFlowY_def]

/-- Equilibrium oscillation variance $\sigma^2(\mathbf{y})
= 2\langle \nabla S(\mathbf{y}), -\nabla f(\mathbf{y})\rangle / \|\nabla S(\mathbf{y})\|^2$ for
asymptotic `SF-GD` central flow. -/
noncomputable def sfGDCentralFlowSigmaSq (f S : E → ℝ) (y : E) : ℝ :=
  (2 * ⟪∇ S y, -∇ f y⟫_ℝ) / ‖∇ S y‖ ^ 2
theorem sfGDCentralFlowSigmaSq_def (f S : E → ℝ) (y : E) :
    sfGDCentralFlowSigmaSq f S y = (2 * ⟪∇ S y, -∇ f y⟫_ℝ) / ‖∇ S y‖ ^ 2 := by rfl

/-- Along asymptotic `SF-GD` central flow with $\gamma \neq 0$, $\beta \neq 1$, and
$\nabla S(\mathbf{y}(t)) \neq 0$, sharpness $S \circ \mathbf{y}$ is stationary at $t$ iff
$\sigma^2 = \mathrm{sfGDCentralFlowSigmaSq}(f, S, \mathbf{y}(t))$. -/
theorem sfGD_hasDerivAt_sharpness_eq_zero_iff {f S : E → ℝ} {y : ℝ → E} {β γ σSq t : ℝ}
    (hy : HasDerivAt y (sfGDCentralFlowAsymptoticY f S β γ σSq (y t)) t)
    (hS : DifferentiableAt ℝ S (y t)) (hγ : γ ≠ 0) (hβ : β ≠ 1) (hgradS : ∇ S (y t) ≠ 0) :
    HasDerivAt (S ∘ y) 0 t ↔ σSq = sfGDCentralFlowSigmaSq f S (y t) := by
  have hchain : HasDerivAt (S ∘ y)
      (-(γ * (1 - β)) * (⟪∇ S (y t), ∇ f (y t)⟫_ℝ + (1 / 2 : ℝ) * σSq * ‖∇ S (y t)‖ ^ 2)) t := by
    have hraw := hS.hasFDerivAt.comp_hasDerivAt t hy
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hraw
    simpa [sfGDCentralFlowAsymptoticY_def, inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, mul_add, mul_assoc] using hraw
  have hfac : -(γ * (1 - β)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hγ (sub_ne_zero.mpr hβ.symm))
  have hnorm : ‖∇ S (y t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgradS)
  constructor
  · intro h0
    have hinner := (mul_eq_zero.mp (hchain.unique h0)).resolve_left hfac
    rw [sfGDCentralFlowSigmaSq_def, inner_neg_right, eq_div_iff hnorm]; linarith
  · rintro rfl
    have heq : -(γ * (1 - β)) * (⟪∇ S (y t), ∇ f (y t)⟫_ℝ +
        (1 / 2 : ℝ) * sfGDCentralFlowSigmaSq f S (y t) * ‖∇ S (y t)‖ ^ 2) = 0 := by
      rw [sfGDCentralFlowSigmaSq_def, inner_neg_right]; field_simp [hnorm]; ring
    rwa [heq] at hchain

/-- Pre-substitution equilibrium variance keeping $S(\mathbf{y})/\sqrt{\nu}$ stationary along
asymptotic `SF-ScalarAdam` central flow. -/
noncomputable def sfScalarAdamSigmaSqGeneral (f S : E → ℝ) (β₁ β₂ γ : ℝ) (y : E) (ν : ℝ) : ℝ :=
  (⟪∇ S y, -∇ f y⟫_ℝ + ((1 - β₂) / (2 * (1 - β₁) * β₂ * γ)) *
      (S y * Real.sqrt ν - (1 / Real.sqrt ν) * S y * ‖∇ f y‖ ^ 2)) /
    ((1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
      ((1 - β₂) / (2 * (1 - β₁) * β₂ * γ)) * ((S y) ^ 3 / Real.sqrt ν))
theorem sfScalarAdamSigmaSqGeneral_def (f S : E → ℝ) (β₁ β₂ γ : ℝ) (y : E) (ν : ℝ) :
    sfScalarAdamSigmaSqGeneral f S β₁ β₂ γ y ν =
      (⟪∇ S y, -∇ f y⟫_ℝ + ((1 - β₂) / (2 * (1 - β₁) * β₂ * γ)) *
          (S y * Real.sqrt ν - (1 / Real.sqrt ν) * S y * ‖∇ f y‖ ^ 2)) /
        ((1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
          ((1 - β₂) / (2 * (1 - β₁) * β₂ * γ)) * ((S y) ^ 3 / Real.sqrt ν)) := by rfl

/-- Edge-of-Stability equilibrium variance $\sigma^2(\mathbf{y}; \beta_1, \beta_2, \gamma)$ for
`SF-ScalarAdam` after substituting $S(\mathbf{y}) / \sqrt{\nu} = 2 / ((1 - \beta_1)\gamma)$. -/
noncomputable def sfScalarAdamSigmaSq (f S : E → ℝ) (β₁ β₂ γ : ℝ) (y : E) : ℝ :=
  (⟪∇ S y, -∇ f y⟫_ℝ +
      ((1 - β₂) / β₂) * ((1 / 4 : ℝ) * (S y) ^ 2 - ‖∇ f y‖ ^ 2 / ((1 - β₁) ^ 2 * γ ^ 2))) /
    ((1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 + ((1 - β₂) / ((1 - β₁) ^ 2 * β₂ * γ ^ 2)) * (S y) ^ 2)
theorem sfScalarAdamSigmaSq_def (f S : E → ℝ) (β₁ β₂ γ : ℝ) (y : E) :
    sfScalarAdamSigmaSq f S β₁ β₂ γ y =
      (⟪∇ S y, -∇ f y⟫_ℝ +
          ((1 - β₂) / β₂) * ((1 / 4 : ℝ) * (S y) ^ 2 - ‖∇ f y‖ ^ 2 / ((1 - β₁) ^ 2 * γ ^ 2))) /
        ((1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
          ((1 - β₂) / ((1 - β₁) ^ 2 * β₂ * γ ^ 2)) * (S y) ^ 2) := by rfl

/-- Under $S(\mathbf{y})/\sqrt{\nu} = 2/((1 - \beta_1)\gamma)$ with $\nu > 0$, $\beta_1 < 1$,
$\beta_2 \neq 0$, and $\gamma > 0$, `sfScalarAdamSigmaSqGeneral` equals `sfScalarAdamSigmaSq`. -/
theorem sfScalarAdamSigmaSqGeneral_eq_of_eos (f S : E → ℝ) {β₁ β₂ γ : ℝ} (y : E) {ν : ℝ}
    (hν : 0 < ν) (hβ₁ : β₁ < 1) (hβ₂ : β₂ ≠ 0) (hγ : 0 < γ)
    (heos : S y / Real.sqrt ν = 2 / ((1 - β₁) * γ)) :
    sfScalarAdamSigmaSqGeneral f S β₁ β₂ γ y ν = sfScalarAdamSigmaSq f S β₁ β₂ γ y := by
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁
  have hS_eq : S y = 2 * Real.sqrt ν / ((1 - β₁) * γ) := by
    rw [div_eq_iff hsν.ne'] at heos; rw [heos]; ring
  have hS_pos : 0 < S y := by rw [hS_eq]; positivity
  have hsqrt_eq : Real.sqrt ν = (1 - β₁) * γ * S y / 2 := by
    rw [hS_eq]; field_simp [h1β₁.ne', hγ.ne']
  rw [sfScalarAdamSigmaSqGeneral_def, sfScalarAdamSigmaSq_def, hsqrt_eq]
  congr 1
  · congr 1; field_simp [h1β₁.ne', hβ₂, hγ.ne', hS_pos.ne']; ring
  · congr 1; field_simp [h1β₁.ne', hβ₂, hγ.ne', hS_pos.ne']

/-- Pre-substitution stationarity equivalence along asymptotic `SF-ScalarAdam` central flow:
for $\nu(t) > 0$, $S(\mathbf{y}(t)) > 0$, $\beta_1 < 1$, $0 < \beta_2 < 1$, and $\gamma > 0$,
preconditioned sharpness $S(\mathbf{y})/\sqrt{\nu}$ is stationary at $t$ iff
$\sigma^2 = \mathrm{sfScalarAdamSigmaSqGeneral}(f, S, \beta_1, \beta_2, \gamma, \mathbf{y}(t),
\nu(t))$. -/
theorem sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff_general {f S : E → ℝ} {y : ℝ → E}
    {ν : ℝ → ℝ} {β₁ β₂ γ σSq t : ℝ}
    (hy : HasDerivAt y (sfScalarAdamCentralFlowY f S β₁ γ (y t) (ν t) σSq) t)
    (hν : HasDerivAt ν (sfScalarAdamCentralFlowNu f S β₂ (y t) (ν t) σSq) t)
    (hS : DifferentiableAt ℝ S (y t)) (hν_pos : 0 < ν t) (hS_pos : 0 < S (y t))
    (hβ₁ : β₁ < 1) (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1) (hγ : 0 < γ) :
    HasDerivAt (fun τ ↦ S (y τ) / Real.sqrt (ν τ)) 0 t ↔
      σSq = sfScalarAdamSigmaSqGeneral f S β₁ β₂ γ (y t) (ν t) := by
  have hsν : 0 < Real.sqrt (ν t) := Real.sqrt_pos.mpr hν_pos
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hSy : HasDerivAt (fun τ ↦ S (y τ))
      ⟪∇ S (y t), sfScalarAdamCentralFlowY f S β₁ γ (y t) (ν t) σSq⟫_ℝ t := by
    have hraw := hS.hasFDerivAt.comp_hasDerivAt t hy
    rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hraw
  have hquot : HasDerivAt (fun τ ↦ S (y τ) / Real.sqrt (ν τ)) _ t :=
    hSy.div (hν.sqrt hν_pos.ne') hsν.ne'
  let N : ℝ := ⟪∇ S (y t), -∇ f (y t)⟫_ℝ + ((1 - β₂) / (2 * (1 - β₁) * β₂ * γ)) *
    (S (y t) * Real.sqrt (ν t) - (1 / Real.sqrt (ν t)) * S (y t) * ‖∇ f (y t)‖ ^ 2)
  let D : ℝ := (1 / 2 : ℝ) * ‖∇ S (y t)‖ ^ 2 +
    ((1 - β₂) / (2 * (1 - β₁) * β₂ * γ)) * ((S (y t)) ^ 3 / Real.sqrt (ν t))
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hν_sq : (Real.sqrt (ν t)) ^ 2 = ν t := Real.sq_sqrt hν_pos.le
  have hderiv_rewrite :
      ((⟪∇ S (y t), sfScalarAdamCentralFlowY f S β₁ γ (y t) (ν t) σSq⟫_ℝ * Real.sqrt (ν t) -
          S (y t) * (sfScalarAdamCentralFlowNu f S β₂ (y t) (ν t) σSq / (2 * Real.sqrt (ν t)))) /
        (Real.sqrt (ν t)) ^ 2) = ((γ * (1 - β₁)) / ν t) * (N - σSq * D) := by
    rw [sfScalarAdamCentralFlowY_def, sfScalarAdamCentralFlowNu_def, inner_smul_right,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [N, D]; rw [inner_neg_right]
    set s := Real.sqrt (ν t)
    have hνs : ν t = s ^ 2 := hν_sq.symm
    rw [hνs]; field_simp [h1β₁.ne', hβ₂₀.ne', hγ.ne', hsν.ne']; ring
  rw [hderiv_rewrite] at hquot
  have hscale_pos : 0 < (γ * (1 - β₁)) / ν t := by positivity
  have hsigma_eq : sfScalarAdamSigmaSqGeneral f S β₁ β₂ γ (y t) (ν t) = N / D := by
    rw [sfScalarAdamSigmaSqGeneral_def]
  constructor
  · intro h0
    have hND : N - σSq * D = 0 := (mul_eq_zero.mp (hquot.unique h0)).resolve_left hscale_pos.ne'
    rw [hsigma_eq, eq_div_iff hD_pos.ne']; linarith
  · rintro rfl
    have heq : ((γ * (1 - β₁)) / ν t) *
        (N - sfScalarAdamSigmaSqGeneral f S β₁ β₂ γ (y t) (ν t) * D) = 0 := by
      rw [hsigma_eq, div_mul_cancel₀ N hD_pos.ne', sub_self, mul_zero]
    rwa [heq] at hquot

/-- Along asymptotic `SF-ScalarAdam` central flow at the EoS threshold
$S(\mathbf{y}(t))/\sqrt{\nu(t)} = 2/((1 - \beta_1)\gamma)$ with $\nu(t) > 0$, $\beta_1 < 1$,
$0 < \beta_2 < 1$, and $\gamma > 0$, preconditioned sharpness $S(\mathbf{y})/\sqrt{\nu}$ is
stationary at $t$ iff $\sigma^2 = \mathrm{sfScalarAdamSigmaSq}(f, S, \beta_1, \beta_2, \gamma,
\mathbf{y}(t))$. -/
theorem sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff {f S : E → ℝ} {y : ℝ → E}
    {ν : ℝ → ℝ} {β₁ β₂ γ σSq t : ℝ}
    (hy : HasDerivAt y (sfScalarAdamCentralFlowY f S β₁ γ (y t) (ν t) σSq) t)
    (hν : HasDerivAt ν (sfScalarAdamCentralFlowNu f S β₂ (y t) (ν t) σSq) t)
    (hS : DifferentiableAt ℝ S (y t)) (hν_pos : 0 < ν t) (hβ₁ : β₁ < 1)
    (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1) (hγ : 0 < γ)
    (heos : S (y t) / Real.sqrt (ν t) = 2 / ((1 - β₁) * γ)) :
    HasDerivAt (fun τ ↦ S (y τ) / Real.sqrt (ν τ)) 0 t ↔
      σSq = sfScalarAdamSigmaSq f S β₁ β₂ γ (y t) := by
  have hsν : 0 < Real.sqrt (ν t) := Real.sqrt_pos.mpr hν_pos
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁
  have hS_pos : 0 < S (y t) := (div_pos_iff_of_pos_right hsν).mp (by rw [heos]; positivity)
  rw [sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff_general hy hν hS hν_pos hS_pos hβ₁
      hβ₂₀ hβ₂₁ hγ,
    sfScalarAdamSigmaSqGeneral_eq_of_eos f S (y t) hν_pos hβ₁ hβ₂₀.ne' hγ heos]

private lemma frac_sub_frac_eq {a b c d u v : ℝ} (hu : c + d * u ≠ 0) (hv : c + d * v ≠ 0) :
    (a - b * u) / (c + d * u) - (a - b * v) / (c + d * v) =
      ((d * ((a - b * u) / (c + d * u)) + b) * (v - u)) / (c + d * v) := by
  set q := (a - b * u) / (c + d * u)
  have ha : a = q * (c + d * u) + b * u := by linarith [div_mul_cancel₀ (a - b * u) hu]
  rw [ha, eq_div_iff hv, sub_mul, div_mul_cancel₀ _ hv]; ring

private lemma sfScalarAdamSigmaSq_sub_eq (f S : E → ℝ) {β₁ β₁' β₂ γ : ℝ} (y : E)
    (hβ₁ : β₁ < 1) (hβ₁' : β₁' < 1) (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1) (hγ : 0 < γ)
    (hS : 0 < S y) :
    sfScalarAdamSigmaSq f S β₁ β₂ γ y - sfScalarAdamSigmaSq f S β₁' β₂ γ y =
      ((((1 - β₂) / β₂) * (S y) ^ 2 * sfScalarAdamSigmaSq f S β₁ β₂ γ y +
          ((1 - β₂) / β₂) * ‖∇ f y‖ ^ 2) *
        (1 / ((1 - β₁') ^ 2 * γ ^ 2) - 1 / ((1 - β₁) ^ 2 * γ ^ 2))) /
      ((1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
        ((1 - β₂) / β₂) * (S y) ^ 2 * (1 / ((1 - β₁') ^ 2 * γ ^ 2))) := by
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁
  have h1β₁' : 0 < 1 - β₁' := sub_pos.mpr hβ₁'
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hform : ∀ b : ℝ, sfScalarAdamSigmaSq f S b β₂ γ y =
      (⟪∇ S y, -∇ f y⟫_ℝ + ((1 - β₂) / β₂) * ((1 / 4 : ℝ) * (S y) ^ 2) -
        ((1 - β₂) / β₂) * ‖∇ f y‖ ^ 2 * (1 / ((1 - b) ^ 2 * γ ^ 2))) /
      ((1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
        ((1 - β₂) / β₂) * (S y) ^ 2 * (1 / ((1 - b) ^ 2 * γ ^ 2))) := fun b ↦ by
    rw [sfScalarAdamSigmaSq_def]; congr 1 <;> · simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hM : (0 : ℝ) < (1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
      ((1 - β₂) / β₂) * (S y) ^ 2 * (1 / ((1 - β₁) ^ 2 * γ ^ 2)) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hM' : (0 : ℝ) < (1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
      ((1 - β₂) / β₂) * (S y) ^ 2 * (1 / ((1 - β₁') ^ 2 * γ ^ 2)) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  rw [hform β₁, hform β₁']
  exact frac_sub_frac_eq hM.ne' hM'.ne'

/-- Monotone suppression of the `SF-ScalarAdam` EoS oscillation variance in $\beta_1$: whenever
$0 < \beta_2 < 1$, $\gamma > 0$, $S(\mathbf{y}) > 0$, $\beta_1 \le \beta_1' < 1$, and
$\sigma^2(\mathbf{y}; \beta_1, \beta_2, \gamma) \ge 0$, increasing $\beta_1$ does not increase
$\sigma^2$. -/
theorem sfScalarAdamSigmaSq_antitone_beta1 (f S : E → ℝ) {β₁ β₁' β₂ γ : ℝ} (y : E)
    (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1) (hγ : 0 < γ) (hS : 0 < S y)
    (hβ₁_le : β₁ ≤ β₁') (hβ₁' : β₁' < 1)
    (hσ_nn : 0 ≤ sfScalarAdamSigmaSq f S β₁ β₂ γ y) :
    sfScalarAdamSigmaSq f S β₁' β₂ γ y ≤ sfScalarAdamSigmaSq f S β₁ β₂ γ y := by
  have h1β₁' : 0 < 1 - β₁' := sub_pos.mpr hβ₁'
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hsub := sfScalarAdamSigmaSq_sub_eq f S y (lt_of_le_of_lt hβ₁_le hβ₁') hβ₁' hβ₂₀ hβ₂₁ hγ hS
  have hξ_le : 1 / ((1 - β₁) ^ 2 * γ ^ 2) ≤ 1 / ((1 - β₁') ^ 2 * γ ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity); gcongr
  have hden_pos : 0 < (1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
      ((1 - β₂) / β₂) * (S y) ^ 2 * (1 / ((1 - β₁') ^ 2 * γ ^ 2)) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hdiff_nn : 0 ≤ sfScalarAdamSigmaSq f S β₁ β₂ γ y - sfScalarAdamSigmaSq f S β₁' β₂ γ y := by
    rw [hsub]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hξ_le)) hden_pos.le
  linarith

/-- Strict suppression of the `SF-ScalarAdam` EoS oscillation variance in $\beta_1$: whenever
$0 < \beta_2 < 1$, $\gamma > 0$, $S(\mathbf{y}) > 0$, $\beta_1 < \beta_1' < 1$, and
$\sigma^2(\mathbf{y}; \beta_1, \beta_2, \gamma) > 0$, increasing $\beta_1$ strictly decreases
$\sigma^2$. -/
theorem sfScalarAdamSigmaSq_strictAnti_beta1 (f S : E → ℝ) {β₁ β₁' β₂ γ : ℝ} (y : E)
    (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1) (hγ : 0 < γ) (hS : 0 < S y)
    (hβ₁_lt : β₁ < β₁') (hβ₁' : β₁' < 1)
    (hσ_pos : 0 < sfScalarAdamSigmaSq f S β₁ β₂ γ y) :
    sfScalarAdamSigmaSq f S β₁' β₂ γ y < sfScalarAdamSigmaSq f S β₁ β₂ γ y := by
  have h1β₁' : 0 < 1 - β₁' := sub_pos.mpr hβ₁'
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hsub := sfScalarAdamSigmaSq_sub_eq f S y (lt_trans hβ₁_lt hβ₁') hβ₁' hβ₂₀ hβ₂₁ hγ hS
  have hξ_lt : 1 / ((1 - β₁) ^ 2 * γ ^ 2) < 1 / ((1 - β₁') ^ 2 * γ ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) h1β₁'.le (by norm_num))
      (by positivity)
  have hden_pos : 0 < (1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
      ((1 - β₂) / β₂) * (S y) ^ 2 * (1 / ((1 - β₁') ^ 2 * γ ^ 2)) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hcoef_pos : 0 < ((1 - β₂) / β₂) * (S y) ^ 2 * sfScalarAdamSigmaSq f S β₁ β₂ γ y +
      ((1 - β₂) / β₂) * ‖∇ f y‖ ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hdiff_pos : 0 < sfScalarAdamSigmaSq f S β₁ β₂ γ y - sfScalarAdamSigmaSq f S β₁' β₂ γ y := by
    rw [hsub]; exact div_pos (mul_pos hcoef_pos (sub_pos.mpr hξ_lt)) hden_pos
  linarith

/-- Strict suppression of the `SF-ScalarAdam` EoS oscillation variance in $\beta_1$ under
non-negative variance and nonzero objective gradient $\nabla f(\mathbf{y}) \neq 0$. -/
theorem sfScalarAdamSigmaSq_strictAnti_beta1_of_grad_ne_zero (f S : E → ℝ) {β₁ β₁' β₂ γ : ℝ}
    (y : E) (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1) (hγ : 0 < γ) (hS : 0 < S y)
    (hβ₁_lt : β₁ < β₁') (hβ₁' : β₁' < 1)
    (hσ_nn : 0 ≤ sfScalarAdamSigmaSq f S β₁ β₂ γ y) (hgrad : ∇ f y ≠ 0) :
    sfScalarAdamSigmaSq f S β₁' β₂ γ y < sfScalarAdamSigmaSq f S β₁ β₂ γ y := by
  have h1β₁' : 0 < 1 - β₁' := sub_pos.mpr hβ₁'
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hgn : 0 < ‖∇ f y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hgrad) 2
  have hsub := sfScalarAdamSigmaSq_sub_eq f S y (lt_trans hβ₁_lt hβ₁') hβ₁' hβ₂₀ hβ₂₁ hγ hS
  have hξ_lt : 1 / ((1 - β₁) ^ 2 * γ ^ 2) < 1 / ((1 - β₁') ^ 2 * γ ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) h1β₁'.le (by norm_num))
      (by positivity)
  have hden_pos : 0 < (1 / 2 : ℝ) * ‖∇ S y‖ ^ 2 +
      ((1 - β₂) / β₂) * (S y) ^ 2 * (1 / ((1 - β₁') ^ 2 * γ ^ 2)) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hcoef_pos : 0 < ((1 - β₂) / β₂) * (S y) ^ 2 * sfScalarAdamSigmaSq f S β₁ β₂ γ y +
      ((1 - β₂) / β₂) * ‖∇ f y‖ ^ 2 := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hdiff_pos : 0 < sfScalarAdamSigmaSq f S β₁ β₂ γ y - sfScalarAdamSigmaSq f S β₁' β₂ γ y := by
    rw [hsub]; exact div_pos (mul_pos hcoef_pos (sub_pos.mpr hξ_lt)) hden_pos
  linarith

end CentralFlowDynamics

/-! ### Concrete Non-Degenerate Intended-Domain Sanity Witness on $\mathbb{R}^2$ -/

section SanityWitness

private noncomputable def cubicChannelObjective (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 6 : ℝ) * (w 0) ^ 3 - 9 * w 0 + (1 / 2 : ℝ) * (w 1) ^ 2

private lemma toDual_vec2 (a b : ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[a, b] =
      a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext h; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

private lemma hasGradientAt_cubicChannelObjective (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt cubicChannelObjective !₂[(1 / 2 : ℝ) * (w 0) ^ 2 - 9, w 1] w := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_vec2]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)
  refine ((((hp0.pow 3).const_mul (1 / 6 : ℝ)).sub (hp0.const_mul 9)).add
    ((hp1.pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext h; simp; ring

private lemma hessianOperator_cubicChannelObjective (w v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator cubicChannelObjective w v = !₂[w 0 * v 0, v 1] := by
  have hgrad_eq : ∇ cubicChannelObjective =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((1 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ 2 - 9) •
          (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) +
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) •
          (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) := by
    ext x i; rw [(hasGradientAt_cubicChannelObjective x).gradient]; fin_cases i <;> simp
  have hd0 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)).pow 2
    |>.const_mul (1 / 2 : ℝ)).sub_const 9 |>.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
  have hd1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)).smul_const
    (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  rw [← TauCeti.fderiv_gradient, hgrad_eq, (hd0.add hd1).fderiv]
  ext i; fin_cases i
  · simp; ring
  · simp

/-- Non-degenerate smooth witness on $\mathbb{R}^2$ simultaneously inhabiting the local unit
top-eigenpair Hadamard hypotheses (including the Rayleigh upper bound certifying that $S$ is the
largest Hessian eigenvalue near $\bar{\mathbf{y}}$), positive sharpness, nonzero sharpness and
objective gradients, positive `SF-GD` and `SF-ScalarAdam` equilibrium variances, and strict
decrease of `sfScalarAdamSigmaSq` as $\beta_1$ increases from $0$ to $1/2$. -/
theorem exists_smooth_centralFlow_eos_witness :
    ∃ (f S : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (yBar : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ u ∧ (∀ y, ‖u y‖ = 1) ∧
      (∀ᶠ y in 𝓝 yBar, (∀ v, ⟪v, TauCeti.hessianOperator f y v⟫_ℝ ≤ S y * ‖v‖ ^ 2) ∧
        TauCeti.hessianOperator f y (u y) = S y • u y) ∧
      0 < S yBar ∧ ∇ S yBar ≠ 0 ∧ ∇ f yBar ≠ 0 ∧
      0 < sfGDCentralFlowSigmaSq f S yBar ∧
      0 < sfScalarAdamSigmaSq f S (1 / 2) (1 / 2) 1 yBar ∧
      sfScalarAdamSigmaSq f S (1 / 2) (1 / 2) 1 yBar <
        sfScalarAdamSigmaSq f S 0 (1 / 2) 1 yBar := by
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
  let yBar : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  have hp0 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hgS : ∇ S yBar = !₂[1, 0] := by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt, toDual_vec2]
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := yBar)
  have hgf : ∇ cubicChannelObjective yBar = !₂[-1, 0] := by
    rw [(hasGradientAt_cubicChannelObjective yBar).gradient]
    ext i; fin_cases i
    · simp [yBar]; norm_num
    · simp [yBar]
  have hpos0 : 0 < sfScalarAdamSigmaSq cubicChannelObjective S 0 (1 / 2) 1 yBar := by
    rw [sfScalarAdamSigmaSq_def, hgS, hgf]
    simp only [S, yBar, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply]
    norm_num
  refine ⟨cubicChannelObjective, S, u, yBar,
    ((contDiff_const.mul (hp0.pow 3)).sub (contDiff_const.mul hp0)).add
      (contDiff_const.mul (hp1.pow 2)),
    hp0, contDiff_const, ?_, ?_, by simp [S, yBar], ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | 1 < w 0} :=
      isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    filter_upwards [hopen.mem_nhds (by simp [yBar] : (1 : ℝ) < yBar 0)] with w hw
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [hessianOperator_cubicChannelObjective, ← real_inner_self_eq_norm_sq]
      simp only [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      have hw1 : (1 : ℝ) ≤ w 0 := le_of_lt hw
      nlinarith [sq_nonneg (v 1)]
    · rw [hessianOperator_cubicChannelObjective]; ext i; fin_cases i <;> simp [u, S]
  · rw [hgS]; intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at this
  · rw [hgf]; intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at this
  · rw [sfGDCentralFlowSigmaSq_def, hgS, hgf]
    simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq, dotProduct,
      Fin.sum_univ_two]
  · rw [sfScalarAdamSigmaSq_def, hgS, hgf]
    simp only [S, yBar, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply]
    norm_num
  · exact sfScalarAdamSigmaSq_strictAnti_beta1 cubicChannelObjective S yBar
      (by norm_num) (by norm_num) (by norm_num) (by simp [S, yBar]) (by norm_num) (by norm_num)
      hpos0

/-- Non-degenerate smooth curve witness on $\mathbb{R}^2$ at $t = 0$ simultaneously inhabiting
the asymptotic `SF-GD` central flow, the pre-substitution and EoS `SF-ScalarAdam` central flows,
the Edge-of-Stability threshold $S(\mathbf{y}(0)) / \sqrt{\nu(0)} = 2 / ((1 - \beta_1)\gamma)$,
and exact stationarity of both $S \circ \mathbf{y}_{\mathrm{GD}}$ and
$S(\mathbf{y}_{\mathrm{Adam}}) / \sqrt{\nu}$ at $t = 0$. -/
theorem exists_smooth_centralFlow_curve_witness :
    ∃ (f S : EuclideanSpace ℝ (Fin 2) → ℝ)
      (yGD yAdam : ℝ → EuclideanSpace ℝ (Fin 2))
      (ν : ℝ → ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ S ∧
      ContDiff ℝ ∞ yGD ∧ ContDiff ℝ ∞ yAdam ∧ ContDiff ℝ ∞ ν ∧
      yGD 0 = !₂[4, 0] ∧ yAdam 0 = !₂[4, 0] ∧ ν 0 = 1 ∧
      0 < ν 0 ∧ 0 < S (yAdam 0) ∧ DifferentiableAt ℝ S (yGD 0) ∧
      DifferentiableAt ℝ S (yAdam 0) ∧ ∇ S (yGD 0) ≠ 0 ∧ ∇ f (yGD 0) ≠ 0 ∧
      S (yAdam 0) / Real.sqrt (ν 0) = 2 / ((1 - (1 / 2 : ℝ)) * 1) ∧
      0 < sfGDCentralFlowSigmaSq f S (yGD 0) ∧
      0 < sfScalarAdamSigmaSq f S (1 / 2) (1 / 2) 1 (yAdam 0) ∧
      HasDerivAt yGD
        (sfGDCentralFlowAsymptoticY f S (1 / 2) 1 (sfGDCentralFlowSigmaSq f S (yGD 0)) (yGD 0))
        0 ∧
      HasDerivAt yAdam
        (sfScalarAdamCentralFlowY f S (1 / 2) 1 (yAdam 0) (ν 0)
          (sfScalarAdamSigmaSqGeneral f S (1 / 2) (1 / 2) 1 (yAdam 0) (ν 0))) 0 ∧
      HasDerivAt ν
        (sfScalarAdamCentralFlowNu f S (1 / 2) (yAdam 0) (ν 0)
          (sfScalarAdamSigmaSqGeneral f S (1 / 2) (1 / 2) 1 (yAdam 0) (ν 0))) 0 ∧
      HasDerivAt yAdam
        (sfScalarAdamCentralFlowY f S (1 / 2) 1 (yAdam 0) (ν 0)
          (sfScalarAdamSigmaSq f S (1 / 2) (1 / 2) 1 (yAdam 0))) 0 ∧
      HasDerivAt ν
        (sfScalarAdamCentralFlowNu f S (1 / 2) (yAdam 0) (ν 0)
          (sfScalarAdamSigmaSq f S (1 / 2) (1 / 2) 1 (yAdam 0))) 0 ∧
      HasDerivAt (S ∘ yGD) 0 0 ∧
      HasDerivAt (fun τ ↦ S (yAdam τ) / Real.sqrt (ν τ)) 0 0 := by
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0
  let yBar : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let vAdam : EuclideanSpace ℝ (Fin 2) := !₂[64 / 129, 0]
  let yGD : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ yBar
  let yAdam : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ yBar + τ • vAdam
  let ν : ℝ → ℝ := fun τ ↦ 1 + (32 / 129 : ℝ) * τ
  have hp0 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hf_smooth : ContDiff ℝ ∞ cubicChannelObjective :=
    ((contDiff_const.mul (hp0.pow 3)).sub (contDiff_const.mul hp0)).add
      (contDiff_const.mul (hp1.pow 2))
  have hyGD_smooth : ContDiff ℝ ∞ yGD := contDiff_const
  have hyAdam_smooth : ContDiff ℝ ∞ yAdam := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hν_smooth : ContDiff ℝ ∞ ν := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hyGD0 : yGD 0 = !₂[4, 0] := rfl
  have hyAdam0 : yAdam 0 = !₂[4, 0] := by simp [yAdam, yBar]
  have hν0 : ν 0 = 1 := by simp [ν]
  have hν_pos : 0 < ν 0 := by rw [hν0]; norm_num
  have hS_pos : 0 < S (yAdam 0) := by rw [hyAdam0]; simp [S]
  have hS_diff0 : DifferentiableAt ℝ S (yGD 0) := hp0.differentiable (by simp) _
  have hS_diff1 : DifferentiableAt ℝ S (yAdam 0) := hp0.differentiable (by simp) _
  have heos : S (yAdam 0) / Real.sqrt (ν 0) = 2 / ((1 - (1 / 2 : ℝ)) * 1) := by
    rw [hyAdam0, hν0]; simp [S]; norm_num
  have hgS : ∇ S yBar = !₂[1, 0] := by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt, toDual_vec2]
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := yBar)
  have hgf : ∇ cubicChannelObjective yBar = !₂[-1, 0] := by
    rw [(hasGradientAt_cubicChannelObjective yBar).gradient]
    ext i; fin_cases i
    · simp [yBar]; norm_num
    · simp [yBar]
  have hgradS : ∇ S (yGD 0) ≠ 0 := by
    rw [hyGD0, hgS]; intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at this
  have hgradf : ∇ cubicChannelObjective (yGD 0) ≠ 0 := by
    rw [hyGD0, hgf]; intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at this
  have hσGD_eq : sfGDCentralFlowSigmaSq cubicChannelObjective S yBar = 2 := by
    rw [sfGDCentralFlowSigmaSq_def, hgS, hgf]
    simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq, dotProduct,
      Fin.sum_univ_two]
  have hσAdam_eq :
      sfScalarAdamSigmaSq cubicChannelObjective S (1 / 2) (1 / 2) 1 yBar = 2 / 129 := by
    rw [sfScalarAdamSigmaSq_def, hgS, hgf]
    simp only [S, yBar, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply]
    norm_num
  have hσAdamGen_eq :
      sfScalarAdamSigmaSqGeneral cubicChannelObjective S (1 / 2) (1 / 2) 1 yBar 1 = 2 / 129 := by
    rw [sfScalarAdamSigmaSqGeneral_eq_of_eos cubicChannelObjective S yBar one_pos (by norm_num)
      (by norm_num) one_pos (by simpa [hyAdam0, hν0] using heos), hσAdam_eq]
  have hσGD_pos : 0 < sfGDCentralFlowSigmaSq cubicChannelObjective S (yGD 0) := by
    rw [hyGD0, hσGD_eq]; norm_num
  have hσAdam_pos :
      0 < sfScalarAdamSigmaSq cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0) := by
    rw [hyAdam0, hσAdam_eq]; norm_num
  have hyGD_ode : HasDerivAt yGD
      (sfGDCentralFlowAsymptoticY cubicChannelObjective S (1 / 2) 1
        (sfGDCentralFlowSigmaSq cubicChannelObjective S (yGD 0)) (yGD 0)) 0 := by
    have hvel : sfGDCentralFlowAsymptoticY cubicChannelObjective S (1 / 2) 1
        (sfGDCentralFlowSigmaSq cubicChannelObjective S (yGD 0)) (yGD 0) = 0 := by
      rw [hyGD0, hσGD_eq, sfGDCentralFlowAsymptoticY_def, hgS, hgf]
      ext i; fin_cases i <;> simp
    rw [hvel]; exact hasDerivAt_const (0 : ℝ) yBar
  have hyAdam_deriv : HasDerivAt yAdam vAdam 0 := by
    simpa [yAdam] using ((hasDerivAt_id (0 : ℝ)).smul_const vAdam).const_add yBar
  have hν_deriv : HasDerivAt ν (32 / 129 : ℝ) 0 := by
    simpa [ν] using ((hasDerivAt_id (0 : ℝ)).const_mul (32 / 129 : ℝ)).const_add (1 : ℝ)
  have hvAdam_eq : sfScalarAdamCentralFlowY cubicChannelObjective S (1 / 2) 1 (yAdam 0) (ν 0)
      (sfScalarAdamSigmaSq cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0)) = vAdam := by
    rw [hyAdam0, hν0, hσAdam_eq, sfScalarAdamCentralFlowY_def, hgS, hgf]
    ext i; fin_cases i
    · simp [vAdam]; norm_num
    · simp [vAdam]
  have hdν_eq : sfScalarAdamCentralFlowNu cubicChannelObjective S (1 / 2) (yAdam 0) (ν 0)
      (sfScalarAdamSigmaSq cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0)) = 32 / 129 := by
    rw [hyAdam0, hν0, hσAdam_eq, sfScalarAdamCentralFlowNu_def, hgf]
    simp [S, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hσ_bridge :
      sfScalarAdamSigmaSqGeneral cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0) (ν 0) =
        sfScalarAdamSigmaSq cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0) := by
    rw [hyAdam0, hν0, hσAdamGen_eq, hσAdam_eq]
  have hyAdam_eos : HasDerivAt yAdam
      (sfScalarAdamCentralFlowY cubicChannelObjective S (1 / 2) 1 (yAdam 0) (ν 0)
        (sfScalarAdamSigmaSq cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0))) 0 :=
    hvAdam_eq ▸ hyAdam_deriv
  have hν_eos : HasDerivAt ν
      (sfScalarAdamCentralFlowNu cubicChannelObjective S (1 / 2) (yAdam 0) (ν 0)
        (sfScalarAdamSigmaSq cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0))) 0 :=
    hdν_eq ▸ hν_deriv
  have hyAdam_gen : HasDerivAt yAdam
      (sfScalarAdamCentralFlowY cubicChannelObjective S (1 / 2) 1 (yAdam 0) (ν 0)
        (sfScalarAdamSigmaSqGeneral cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0) (ν 0)))
      0 :=
    hσ_bridge ▸ hyAdam_eos
  have hν_gen : HasDerivAt ν
      (sfScalarAdamCentralFlowNu cubicChannelObjective S (1 / 2) (yAdam 0) (ν 0)
        (sfScalarAdamSigmaSqGeneral cubicChannelObjective S (1 / 2) (1 / 2) 1 (yAdam 0) (ν 0)))
      0 :=
    hσ_bridge ▸ hν_eos
  have hstat_GD : HasDerivAt (S ∘ yGD) 0 0 :=
    (sfGD_hasDerivAt_sharpness_eq_zero_iff hyGD_ode hS_diff0 (by norm_num) (by norm_num)
      hgradS).mpr rfl
  have hstat_Adam : HasDerivAt (fun τ ↦ S (yAdam τ) / Real.sqrt (ν τ)) 0 0 :=
    (sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff hyAdam_eos hν_eos hS_diff1 hν_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) heos).mpr rfl
  exact ⟨cubicChannelObjective, S, yGD, yAdam, ν, hf_smooth, hp0, hyGD_smooth, hyAdam_smooth,
    hν_smooth, hyGD0, hyAdam0, hν0, hν_pos, hS_pos, hS_diff0, hS_diff1, hgradS, hgradf, heos,
    hσGD_pos, hσAdam_pos, hyGD_ode, hyAdam_gen, hν_gen, hyAdam_eos, hν_eos, hstat_GD, hstat_Adam⟩

end SanityWitness

end Papers.arxiv_2507_09846
