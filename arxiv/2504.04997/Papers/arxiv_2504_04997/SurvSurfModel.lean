module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer, Kinga
   Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H. F. Rudd, Carola-Bibiane
   Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural network for
   first-hitting time prediction of intermittently observed discrete and continuous sequential
   events", arXiv:2504.04997, https://arxiv.org/abs/2504.04997v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yichen Kelly Chen, Sören Dittmer,
Kinga Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H.F. Rudd,
Carola-Bibiane Schönlieb, James Jones, Michael Roberts, "SurvSurf: a partially monotonic neural
network for first-hitting time prediction of intermittently observed discrete and continuous
sequential events", arXiv:2504.04997 (v1), https://arxiv.org/abs/2504.04997v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2504_04997/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# SurvSurf Partially Monotonic Neural Network Architecture

This module formalizes the SurvSurf partially monotonic neural network architecture from
Section 3.1 (`\label{sec:proposed_model_spec}`, Equation `\label{eq:z_k_full}`) of
`arXiv:2504.04997v1`, proved under standard Lean axioms.

Given a vector of input features $z_0 \in \mathbb{R}^{d_0}$, monitoring time $t \in \mathbb{R}$,
and severity grade $g \in \mathbb{R}$, the $k$-th layer of the SurvSurf network evaluates
$$z_k(t, g, z_{k-1}, z_0) =
  \sigma_k^{\mathrm{layer}}(\alpha_k t + \gamma_k \diamond h_k(t, g) +
    A_k z_{k-1} + f_k(z_0) + \beta_k),$$
where $\sigma_k^{\mathrm{layer}} = \tanh$ for hidden layers ($k < k_{\max}$) and the identity $I$
for the output layer ($k = k_{\max}$). Here
$$h_k(t, g) =
  \bigl[\sigma^{\mathrm{sigm}}(M_k^{\mathrm{time}} t + c_k^{\mathrm{time}}) -
    \sigma^{\mathrm{sigm}}(c_k^{\mathrm{time}})\bigr] \diamond
  \sigma^{\mathrm{sigm}}(-M_k^{\mathrm{grade}} g + c_k^{\mathrm{grade}})$$
is the time-grade interaction term using Mathlib's `Real.sigmoid`, and
$$f_k(z_0) = \sigma^{\mathrm{HardSigm}}(C_k f_{k-1}(z_0) + B_k z_0 + c_k^{z_0}) - 0.5$$
with $f_0(z_0) = 0$ is the unconstrained covariate feature branch. The predicted cumulative
incidence function is
$$\widehat{\mathrm{CIF}}(t, g, z_0) =
  \tanh\bigl(z_{k_{\max}}(t, g, z_0) - z_{k_{\max}}(0, g, z_0)\bigr).$$

The architecture enforces the structural distinction between hidden layers ($\tanh$) and the final
output layer ($I$) at the type level via `SurvSurfHiddenStack` and `SurvSurfNetwork`.

## Main declarations

* `Papers.arxiv_2504_04997.hardSigmoid`,
  `Papers.arxiv_2504_04997.hardSigmoid_sub_half_bounds`: The hard-sigmoid activation
  $\sigma^{\mathrm{HardSigm}}(u) = \max(0, \min(1, (u + 3)/6))$ and the $[-0.5, 0.5]$ bounds of
  $\sigma^{\mathrm{HardSigm}}(u) - 0.5$.
* `Papers.arxiv_2504_04997.survSurfH`, `Papers.arxiv_2504_04997.survSurfH_zero_time`,
  `Papers.arxiv_2504_04997.survSurfH_nonneg`, `Papers.arxiv_2504_04997.survSurfH_pos`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfH_time`,
  `Papers.arxiv_2504_04997.survSurfH_mono_time`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfH_grade`,
  `Papers.arxiv_2504_04997.survSurfHDerivGrade_neg`,
  `Papers.arxiv_2504_04997.survSurfH_anti_grade`: The time-grade interaction function
  $h_k(t, g)$, its exact partial derivatives, monotonicity in $t$, and antitonicity in $g$.
* `Papers.arxiv_2504_04997.SurvSurfLayerParams`,
  `Papers.arxiv_2504_04997.SurvSurfLayerParams.IsNonneg`,
  `Papers.arxiv_2504_04997.survSurfFeatureStep`,
  `Papers.arxiv_2504_04997.survSurfPreActivation`,
  `Papers.arxiv_2504_04997.survSurfHiddenLayerEval`,
  `Papers.arxiv_2504_04997.survSurfOutputLayerEval`: Single-layer parameters, non-negativity
  constraints, feature branch step $f_k(z_0)$, pre-activation $u_k$, and structural hidden
  ($\tanh$) and output ($I$) layer evaluations.
* `Papers.arxiv_2504_04997.SurvSurfHiddenStack`,
  `Papers.arxiv_2504_04997.SurvSurfNetwork`,
  `Papers.arxiv_2504_04997.survSurfRawOutput`,
  `Papers.arxiv_2504_04997.survSurfCenteredOutput`,
  `Papers.arxiv_2504_04997.survSurfCIF`: Arbitrary-depth hidden layer stack, complete SurvSurf
  network with scalar identity output layer, raw output $M_{\mathrm{raw}}$, baseline-centered
  output $M$, and predicted cumulative incidence function $\widehat{\mathrm{CIF}}$.

## Source correspondence

* `text/method.tex` (Section 3.1 `\label{sec:proposed_model_spec}`, lines 13–52, Eq.
  `\label{eq:z_k_full}`): Layer equation $z_k(t, g, z_{k-1}, z_0)$, structural activation
  $\sigma_k^{\mathrm{layer}} \in \{\tanh, I\}$, time-grade interaction $h_k(t, g)$, feature branch
  $f_k(z_0)$, non-negativity constraints, and $\widehat{\mathrm{CIF}}(t, g, z_0)$ ↔
  `hardSigmoid`, `survSurfH`, `SurvSurfLayerParams`, `SurvSurfLayerParams.IsNonneg`,
  `survSurfFeatureStep`, `survSurfPreActivation`, `survSurfHiddenLayerEval`,
  `survSurfOutputLayerEval`, `SurvSurfHiddenStack`, `SurvSurfNetwork`, `survSurfRawOutput`,
  `survSurfCenteredOutput`, `survSurfCIF`.
* `text/proof__layer_spec_monotone.tex` (Appendix A `\label{secA1}`, lines 9–16): Properties
  $h_k(0, g) = 0$, $h_k(t \ge 0, g) \ge 0$, time monotonicity, and grade antitonicity of
  $h_k(t, g)$ ↔ `survSurfH_zero_time`, `survSurfH_nonneg`, `survSurfH_pos`,
  `deriv_survSurfH_time_nonneg`, `survSurfH_mono_time`, `deriv_survSurfH_grade_nonpos`,
  `survSurfHDerivGrade_neg`, `survSurfH_anti_grade`.
-/

public section

namespace Papers.arxiv_2504_04997

/-! ### Hard-Sigmoid Activation -/

/-- The piecewise-linear hard-sigmoid activation function
$\sigma^{\mathrm{HardSigm}}(u) = \max(0, \min(1, (u + 3) / 6))$ used in the unconstrained feature
branch $f_k(z_0)$ of SurvSurf. -/
noncomputable def hardSigmoid (u : ℝ) : ℝ := max 0 (min 1 ((u + 3) / 6))

/-- Definitional unfolding of `hardSigmoid`. -/
theorem hardSigmoid_def (u : ℝ) : hardSigmoid u = max 0 (min 1 ((u + 3) / 6)) := by rfl

/-- The hard-sigmoid activation $\sigma^{\mathrm{HardSigm}}(u)$ is non-negative for all
$u \in \mathbb{R}$. -/
theorem hardSigmoid_nonneg (u : ℝ) : 0 ≤ hardSigmoid u := le_max_left 0 _

/-- The hard-sigmoid activation $\sigma^{\mathrm{HardSigm}}(u)$ is bounded above by $1$ for all
$u \in \mathbb{R}$. -/
theorem hardSigmoid_le_one (u : ℝ) : hardSigmoid u ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

/-- The centered hard-sigmoid transformation $\sigma^{\mathrm{HardSigm}}(u) - 0.5$ used in
$f_k(z_0)$ takes values in $[-0.5, 0.5]$ for all $u \in \mathbb{R}$. -/
theorem hardSigmoid_sub_half_bounds (u : ℝ) :
    -0.5 ≤ hardSigmoid u - 0.5 ∧ hardSigmoid u - 0.5 ≤ 0.5 :=
  ⟨by linarith [hardSigmoid_nonneg u], by linarith [hardSigmoid_le_one u]⟩

/-! ### Time-Grade Interaction Function $h_k(t, g)$ -/

/-- Coordinate `i` of the SurvSurf time-grade interaction function
$h_k(t, g) = [\sigma^{\mathrm{sigm}}(M_k^{\mathrm{time}} t + c_k^{\mathrm{time}}) -
\sigma^{\mathrm{sigm}}(c_k^{\mathrm{time}})] \diamond
\sigma^{\mathrm{sigm}}(-M_k^{\mathrm{grade}} g + c_k^{\mathrm{grade}})$. -/
noncomputable def survSurfH {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) : ℝ :=
  (Real.sigmoid (mTime i * t + cTime i) - Real.sigmoid (cTime i)) *
    Real.sigmoid (-mGrade i * g + cGrade i)

/-- Definitional unfolding of `survSurfH`. -/
theorem survSurfH_def {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ) (i : Fin d) :
    survSurfH mTime cTime mGrade cGrade t g i =
      (Real.sigmoid (mTime i * t + cTime i) - Real.sigmoid (cTime i)) *
        Real.sigmoid (-mGrade i * g + cGrade i) := by rfl

/-- At $t = 0$, the time-grade interaction term vanishes identically for every severity grade $g$
and coordinate $i$: $h_k(0, g)_i = 0$. -/
@[simp]
theorem survSurfH_zero_time {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (g : ℝ) (i : Fin d) :
    survSurfH mTime cTime mGrade cGrade 0 g i = 0 := by
  simp [survSurfH_def]

/-- For $t \ge 0$ and non-negative time slope $M_{k,i}^{\mathrm{time}} \ge 0$, the time-grade
interaction term satisfies $h_k(t, g)_i \ge 0$. -/
theorem survSurfH_nonneg {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (g : ℝ) (i : Fin d) (hmT : 0 ≤ mTime i) :
    0 ≤ survSurfH mTime cTime mGrade cGrade t g i := by
  rw [survSurfH_def]
  have hle : cTime i ≤ mTime i * t + cTime i := by linarith [mul_nonneg hmT ht]
  exact mul_nonneg (sub_nonneg.mpr (Real.sigmoid_monotone hle))
    (le_of_lt (Real.sigmoid_pos _))

/-- For $t > 0$ and strictly positive time slope $M_{k,i}^{\mathrm{time}} > 0$, the time-grade
interaction term is strictly positive: $h_k(t, g)_i > 0$. -/
theorem survSurfH_pos {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) {t : ℝ} (ht : 0 < t)
    (g : ℝ) (i : Fin d) (hmT : 0 < mTime i) :
    0 < survSurfH mTime cTime mGrade cGrade t g i := by
  rw [survSurfH_def]
  have hlt : cTime i < mTime i * t + cTime i := by linarith [mul_pos hmT ht]
  exact mul_pos (sub_pos.mpr (Real.sigmoid_strictMono hlt)) (Real.sigmoid_pos _)

/-- Exact partial derivative $\frac{\partial h_{k,i}}{\partial t}(t, g)$ of the time-grade
interaction term with respect to time $t$. -/
noncomputable def survSurfHDerivTime {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) : ℝ :=
  (Real.sigmoid (mTime i * t + cTime i) *
      (1 - Real.sigmoid (mTime i * t + cTime i)) * mTime i) *
    Real.sigmoid (-mGrade i * g + cGrade i)

/-- Definitional unfolding of `survSurfHDerivTime`. -/
theorem survSurfHDerivTime_def {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) :
    survSurfHDerivTime mTime cTime mGrade cGrade t g i =
      (Real.sigmoid (mTime i * t + cTime i) *
          (1 - Real.sigmoid (mTime i * t + cTime i)) * mTime i) *
        Real.sigmoid (-mGrade i * g + cGrade i) := by rfl

/-- The time-grade interaction coordinate $t \mapsto h_k(t, g)_i$ has derivative
`survSurfHDerivTime mTime cTime mGrade cGrade t g i` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_survSurfH_time {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) :
    HasDerivAt (fun τ ↦ survSurfH mTime cTime mGrade cGrade τ g i)
      (survSurfHDerivTime mTime cTime mGrade cGrade t g i) t := by
  have hid : HasDerivAt (fun τ : ℝ ↦ mTime i * τ) (mTime i * 1) t :=
    (hasDerivAt_id' t).const_mul (mTime i)
  rw [mul_one] at hid
  have hsig := HasDerivAt.comp t (Real.hasDerivAt_sigmoid (mTime i * t + cTime i))
    (hid.add_const (cTime i))
  exact (hsig.sub_const (Real.sigmoid (cTime i))).mul_const
    (Real.sigmoid (-mGrade i * g + cGrade i))

/-- Explicit formula for the time derivative of $h_k(t, g)_i$. -/
theorem deriv_survSurfH_time {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ) (i : Fin d) :
    deriv (fun τ ↦ survSurfH mTime cTime mGrade cGrade τ g i) t =
      survSurfHDerivTime mTime cTime mGrade cGrade t g i :=
  (hasDerivAt_survSurfH_time mTime cTime mGrade cGrade t g i).deriv

/-- When $M_{k,i}^{\mathrm{time}} \ge 0$, `survSurfHDerivTime` is non-negative for all
$t, g \in \mathbb{R}$. -/
theorem survSurfHDerivTime_nonneg {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) (hmT : 0 ≤ mTime i) :
    0 ≤ survSurfHDerivTime mTime cTime mGrade cGrade t g i := by
  rw [survSurfHDerivTime_def]
  have hs1 : 0 < Real.sigmoid (mTime i * t + cTime i) := Real.sigmoid_pos _
  have hs2 : 0 < 1 - Real.sigmoid (mTime i * t + cTime i) :=
    sub_pos.mpr (Real.sigmoid_lt_one _)
  have hs3 : 0 < Real.sigmoid (-mGrade i * g + cGrade i) := Real.sigmoid_pos _
  positivity

/-- When $M_{k,i}^{\mathrm{time}} \ge 0$, the partial derivative
$\frac{\partial h_{k,i}}{\partial t}(t, g)$ is non-negative for all $t, g \in \mathbb{R}$. -/
theorem deriv_survSurfH_time_nonneg {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) (hmT : 0 ≤ mTime i) :
    0 ≤ deriv (fun τ ↦ survSurfH mTime cTime mGrade cGrade τ g i) t := by
  rw [deriv_survSurfH_time]
  exact survSurfHDerivTime_nonneg mTime cTime mGrade cGrade t g i hmT

/-- When $M_{k,i}^{\mathrm{time}} \ge 0$, the time-grade interaction coordinate
$t \mapsto h_k(t, g)_i$ is monotone non-decreasing in time $t$. -/
theorem survSurfH_mono_time {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (g : ℝ)
    (i : Fin d) (hmT : 0 ≤ mTime i) :
    Monotone (fun τ ↦ survSurfH mTime cTime mGrade cGrade τ g i) :=
  monotone_of_deriv_nonneg
    (fun τ ↦ (hasDerivAt_survSurfH_time mTime cTime mGrade cGrade τ g i).differentiableAt)
    (fun τ ↦ deriv_survSurfH_time_nonneg mTime cTime mGrade cGrade τ g i hmT)

/-- Exact partial derivative $\frac{\partial h_{k,i}}{\partial g}(t, g)$ of the time-grade
interaction term with respect to severity grade $g$. -/
noncomputable def survSurfHDerivGrade {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) : ℝ :=
  (Real.sigmoid (mTime i * t + cTime i) - Real.sigmoid (cTime i)) *
    (Real.sigmoid (-mGrade i * g + cGrade i) *
      (1 - Real.sigmoid (-mGrade i * g + cGrade i)) * (-mGrade i))

/-- Definitional unfolding of `survSurfHDerivGrade`. -/
theorem survSurfHDerivGrade_def {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) :
    survSurfHDerivGrade mTime cTime mGrade cGrade t g i =
      (Real.sigmoid (mTime i * t + cTime i) - Real.sigmoid (cTime i)) *
        (Real.sigmoid (-mGrade i * g + cGrade i) *
          (1 - Real.sigmoid (-mGrade i * g + cGrade i)) * (-mGrade i)) := by rfl

/-- The time-grade interaction coordinate $g \mapsto h_k(t, g)_i$ has derivative
`survSurfHDerivGrade mTime cTime mGrade cGrade t g i` at every $g \in \mathbb{R}$. -/
theorem hasDerivAt_survSurfH_grade {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) :
    HasDerivAt (fun γ ↦ survSurfH mTime cTime mGrade cGrade t γ i)
      (survSurfHDerivGrade mTime cTime mGrade cGrade t g i) g := by
  have hid : HasDerivAt (fun γ : ℝ ↦ -mGrade i * γ) (-mGrade i * 1) g :=
    (hasDerivAt_id' g).const_mul (-mGrade i)
  rw [mul_one] at hid
  have hsig := HasDerivAt.comp g (Real.hasDerivAt_sigmoid (-mGrade i * g + cGrade i))
    (hid.add_const (cGrade i))
  exact hsig.const_mul (Real.sigmoid (mTime i * t + cTime i) - Real.sigmoid (cTime i))

/-- Explicit formula for the grade derivative of $h_k(t, g)_i$. -/
theorem deriv_survSurfH_grade {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) (t g : ℝ)
    (i : Fin d) :
    deriv (fun γ ↦ survSurfH mTime cTime mGrade cGrade t γ i) g =
      survSurfHDerivGrade mTime cTime mGrade cGrade t g i :=
  (hasDerivAt_survSurfH_grade mTime cTime mGrade cGrade t g i).deriv

/-- For $t \ge 0$, $M_{k,i}^{\mathrm{time}} \ge 0$, and $M_{k,i}^{\mathrm{grade}} \ge 0$,
`survSurfHDerivGrade` is non-positive for all $g \in \mathbb{R}$. -/
theorem survSurfHDerivGrade_nonpos {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (g : ℝ) (i : Fin d) (hmT : 0 ≤ mTime i) (hmG : 0 ≤ mGrade i) :
    survSurfHDerivGrade mTime cTime mGrade cGrade t g i ≤ 0 := by
  rw [survSurfHDerivGrade_def]
  have hle : cTime i ≤ mTime i * t + cTime i := by linarith [mul_nonneg hmT ht]
  have hsub : 0 ≤ Real.sigmoid (mTime i * t + cTime i) - Real.sigmoid (cTime i) :=
    sub_nonneg.mpr (Real.sigmoid_monotone hle)
  have hs1 : 0 < Real.sigmoid (-mGrade i * g + cGrade i) := Real.sigmoid_pos _
  have hs2 : 0 < 1 - Real.sigmoid (-mGrade i * g + cGrade i) :=
    sub_pos.mpr (Real.sigmoid_lt_one _)
  exact mul_nonpos_of_nonneg_of_nonpos hsub
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hs1) (le_of_lt hs2))
      (neg_nonpos.mpr hmG))

/-- For $t > 0$, $M_{k,i}^{\mathrm{time}} > 0$, and $M_{k,i}^{\mathrm{grade}} > 0$,
`survSurfHDerivGrade` is strictly negative for all $g \in \mathbb{R}$. -/
theorem survSurfHDerivGrade_neg {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) {t : ℝ}
    (ht : 0 < t) (g : ℝ) (i : Fin d) (hmT : 0 < mTime i) (hmG : 0 < mGrade i) :
    survSurfHDerivGrade mTime cTime mGrade cGrade t g i < 0 := by
  rw [survSurfHDerivGrade_def]
  have hlt : cTime i < mTime i * t + cTime i := by linarith [mul_pos hmT ht]
  have hsub : 0 < Real.sigmoid (mTime i * t + cTime i) - Real.sigmoid (cTime i) :=
    sub_pos.mpr (Real.sigmoid_strictMono hlt)
  have hs1 : 0 < Real.sigmoid (-mGrade i * g + cGrade i) := Real.sigmoid_pos _
  have hs2 : 0 < 1 - Real.sigmoid (-mGrade i * g + cGrade i) :=
    sub_pos.mpr (Real.sigmoid_lt_one _)
  exact mul_neg_of_pos_of_neg hsub
    (mul_neg_of_pos_of_neg (mul_pos hs1 hs2) (neg_lt_zero.mpr hmG))

/-- For $t \ge 0$, $M_{k,i}^{\mathrm{time}} \ge 0$, and $M_{k,i}^{\mathrm{grade}} \ge 0$, the
partial derivative $\frac{\partial h_{k,i}}{\partial g}(t, g)$ is non-positive for all
$g \in \mathbb{R}$. -/
theorem deriv_survSurfH_grade_nonpos {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (g : ℝ) (i : Fin d) (hmT : 0 ≤ mTime i) (hmG : 0 ≤ mGrade i) :
    deriv (fun γ ↦ survSurfH mTime cTime mGrade cGrade t γ i) g ≤ 0 := by
  rw [deriv_survSurfH_grade]
  exact survSurfHDerivGrade_nonpos mTime cTime mGrade cGrade ht g i hmT hmG

/-- For $t \ge 0$, $M_{k,i}^{\mathrm{time}} \ge 0$, and $M_{k,i}^{\mathrm{grade}} \ge 0$, the
time-grade interaction coordinate $g \mapsto h_k(t, g)_i$ is antitone (monotonically
non-increasing) in severity grade $g$. -/
theorem survSurfH_anti_grade {d : ℕ} (mTime cTime mGrade cGrade : Fin d → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin d) (hmT : 0 ≤ mTime i) (hmG : 0 ≤ mGrade i) :
    Antitone (fun γ ↦ survSurfH mTime cTime mGrade cGrade t γ i) :=
  antitone_of_deriv_nonpos
    (fun γ ↦ (hasDerivAt_survSurfH_grade mTime cTime mGrade cGrade t γ i).differentiableAt)
    (fun γ ↦ deriv_survSurfH_grade_nonpos mTime cTime mGrade cGrade ht γ i hmT hmG)

/-! ### Single-Layer Parameters and Structural Evaluations -/

/-- Parameter bundle for a single layer $k$ of the SurvSurf neural network mapping previous layer
width `dPrev` and initial feature dimension `d0` to current layer width `dCurr`. -/
@[ext]
structure SurvSurfLayerParams (dPrev dCurr d0 : ℕ) where
  /-- Direct linear time-slope vector $\alpha_k \in \mathbb{R}^{d_k}$. -/
  alpha : Fin dCurr → ℝ
  /-- Hadamard weight vector $\gamma_k \in \mathbb{R}^{d_k}$ scaling the time-grade interaction
  term $h_k(t, g)$. -/
  gamma : Fin dCurr → ℝ
  /-- Time-slope vector $M_k^{\mathrm{time}} \in \mathbb{R}^{d_k}$ inside $h_k(t, g)$. -/
  mTime : Fin dCurr → ℝ
  /-- Time-intercept vector $c_k^{\mathrm{time}} \in \mathbb{R}^{d_k}$ inside $h_k(t, g)$. -/
  cTime : Fin dCurr → ℝ
  /-- Grade-slope vector $M_k^{\mathrm{grade}} \in \mathbb{R}^{d_k}$ inside $h_k(t, g)$. -/
  mGrade : Fin dCurr → ℝ
  /-- Grade-intercept vector $c_k^{\mathrm{grade}} \in \mathbb{R}^{d_k}$ inside $h_k(t, g)$. -/
  cGrade : Fin dCurr → ℝ
  /-- Recurrent monotonic-branch weight matrix $A_k \in \mathbb{R}^{d_k \times d_{k-1}}$ applied
  to the previous layer output $z_{k-1}$. -/
  weightA : Matrix (Fin dCurr) (Fin dPrev) ℝ
  /-- Layer bias vector $\beta_k \in \mathbb{R}^{d_k}$. -/
  beta : Fin dCurr → ℝ
  /-- Unconstrained feature-branch weight matrix $C_k \in \mathbb{R}^{d_k \times d_{k-1}}$ applied
  to $f_{k-1}(z_0)$. -/
  weightC : Matrix (Fin dCurr) (Fin dPrev) ℝ
  /-- Skip-connection feature weight matrix $B_k \in \mathbb{R}^{d_k \times d_0}$ applied to the
  input features $z_0$. -/
  weightB : Matrix (Fin dCurr) (Fin d0) ℝ
  /-- Feature-branch bias vector $c_k^{z_0} \in \mathbb{R}^{d_k}$. -/
  cZ0 : Fin dCurr → ℝ

/-- Default zero-initialized layer parameters for `SurvSurfLayerParams`. -/
instance instInhabitedSurvSurfLayerParams (dPrev dCurr d0 : ℕ) :
    Inhabited (SurvSurfLayerParams dPrev dCurr d0) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Entrywise non-negativity constraints on a SurvSurf layer:
$\alpha_k \ge 0$, $\gamma_k \ge 0$, $M_k^{\mathrm{time}} \ge 0$, $M_k^{\mathrm{grade}} \ge 0$,
and $A_k \ge 0$, while $c_k^{\mathrm{time}}, c_k^{\mathrm{grade}}, \beta_k, C_k, B_k, c_k^{z_0}$
remain unconstrained in sign. -/
def SurvSurfLayerParams.IsNonneg {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) : Prop :=
  (∀ i, 0 ≤ L.alpha i) ∧
    (∀ i, 0 ≤ L.gamma i) ∧
    (∀ i, 0 ≤ L.mTime i) ∧
    (∀ i, 0 ≤ L.mGrade i) ∧
    (∀ i j, 0 ≤ L.weightA i j)

/-- Characterization of `SurvSurfLayerParams.IsNonneg`. -/
@[simp]
theorem SurvSurfLayerParams.isNonneg_iff {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) :
    L.IsNonneg ↔
      (∀ i, 0 ≤ L.alpha i) ∧
        (∀ i, 0 ≤ L.gamma i) ∧
        (∀ i, 0 ≤ L.mTime i) ∧
        (∀ i, 0 ≤ L.mGrade i) ∧
        (∀ i j, 0 ≤ L.weightA i j) :=
  Iff.rfl

/-- One step of the unconstrained covariate feature branch
$f_k(z_0) = \sigma^{\mathrm{HardSigm}}(C_k f_{k-1}(z_0) + B_k z_0 + c_k^{z_0}) - 0.5$. -/
noncomputable def survSurfFeatureStep {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (fPrev : Fin dPrev → ℝ) (z0 : Fin d0 → ℝ) :
    Fin dCurr → ℝ :=
  fun i ↦
    hardSigmoid
      (∑ j : Fin dPrev, L.weightC i j * fPrev j +
        ∑ j : Fin d0, L.weightB i j * z0 j + L.cZ0 i) - 0.5

/-- Coordinatewise evaluation of `survSurfFeatureStep`. -/
@[simp, grind =]
theorem survSurfFeatureStep_apply {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (fPrev : Fin dPrev → ℝ) (z0 : Fin d0 → ℝ)
    (i : Fin dCurr) :
    survSurfFeatureStep L fPrev z0 i =
      hardSigmoid
        (∑ j : Fin dPrev, L.weightC i j * fPrev j +
          ∑ j : Fin d0, L.weightB i j * z0 j + L.cZ0 i) - 0.5 :=
  by rfl

/-- Every coordinate of the feature branch output $f_k(z_0)$ lies in $[-0.5, 0.5]$. -/
theorem survSurfFeatureStep_bounds {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (fPrev : Fin dPrev → ℝ) (z0 : Fin d0 → ℝ)
    (i : Fin dCurr) :
    -0.5 ≤ survSurfFeatureStep L fPrev z0 i ∧ survSurfFeatureStep L fPrev z0 i ≤ 0.5 :=
  hardSigmoid_sub_half_bounds _

/-- Coordinate `i` of the layer pre-activation
$u_k(t, g, z_{k-1}, z_0) = \alpha_k t + \gamma_k \diamond h_k(t, g) + A_k z_{k-1} +
f_k(z_0) + \beta_k$. -/
noncomputable def survSurfPreActivation {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (t g : ℝ) (zPrev fPrev : Fin dPrev → ℝ)
    (z0 : Fin d0 → ℝ) (i : Fin dCurr) : ℝ :=
  L.alpha i * t +
    L.gamma i * survSurfH L.mTime L.cTime L.mGrade L.cGrade t g i +
    ∑ j : Fin dPrev, L.weightA i j * zPrev j +
    survSurfFeatureStep L fPrev z0 i +
    L.beta i

/-- Definitional unfolding of `survSurfPreActivation`. -/
theorem survSurfPreActivation_def {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (t g : ℝ) (zPrev fPrev : Fin dPrev → ℝ)
    (z0 : Fin d0 → ℝ) (i : Fin dCurr) :
    survSurfPreActivation L t g zPrev fPrev z0 i =
      L.alpha i * t +
        L.gamma i * survSurfH L.mTime L.cTime L.mGrade L.cGrade t g i +
        ∑ j : Fin dPrev, L.weightA i j * zPrev j +
        survSurfFeatureStep L fPrev z0 i +
        L.beta i :=
  by rfl

/-- Evaluation of a hidden layer ($k < k_{\max}$) of the SurvSurf neural network, applying the
hyperbolic tangent activation $\tanh$ coordinatewise to the pre-activation $u_k$. -/
noncomputable def survSurfHiddenLayerEval {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (t g : ℝ) (zPrev fPrev : Fin dPrev → ℝ)
    (z0 : Fin d0 → ℝ) : Fin dCurr → ℝ :=
  fun i ↦ Real.tanh (survSurfPreActivation L t g zPrev fPrev z0 i)

/-- Coordinatewise evaluation of a hidden SurvSurf layer. -/
@[simp, grind =]
theorem survSurfHiddenLayerEval_apply {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (t g : ℝ) (zPrev fPrev : Fin dPrev → ℝ)
    (z0 : Fin d0 → ℝ) (i : Fin dCurr) :
    survSurfHiddenLayerEval L t g zPrev fPrev z0 i =
      Real.tanh (survSurfPreActivation L t g zPrev fPrev z0 i) :=
  by rfl

/-- Evaluation of the final output layer ($k = k_{\max}$) of the SurvSurf neural network, applying
the identity activation $I$ to the pre-activation $u_{k_{\max}}$. -/
noncomputable def survSurfOutputLayerEval {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (t g : ℝ) (zPrev fPrev : Fin dPrev → ℝ)
    (z0 : Fin d0 → ℝ) : Fin dCurr → ℝ :=
  fun i ↦ survSurfPreActivation L t g zPrev fPrev z0 i

/-- Coordinatewise evaluation of the final SurvSurf output layer. -/
@[simp, grind =]
theorem survSurfOutputLayerEval_apply {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0) (t g : ℝ) (zPrev fPrev : Fin dPrev → ℝ)
    (z0 : Fin d0 → ℝ) (i : Fin dCurr) :
    survSurfOutputLayerEval L t g zPrev fPrev z0 i =
      survSurfPreActivation L t g zPrev fPrev z0 i :=
  by rfl

/-! ### Hidden Layer Stack and Complete SurvSurf Network -/

/-- An arbitrary-depth stack of hidden SurvSurf layers (each using $\tanh$) mapping input feature
dimension `d0` to hidden output width `dOut`. The empty stack `nil` corresponds to zero hidden
layers ($k_{\max} = 1$). -/
inductive SurvSurfHiddenStack (d0 : ℕ) : ℕ → Type
  /-- Empty hidden stack representing the raw input features $z_0$ and $f_0(z_0) = 0$. -/
  | nil : SurvSurfHiddenStack d0 d0
  /-- Appends a hidden $\tanh$ layer of width `dCurr` on top of a hidden stack of width `dPrev`. -/
  | snoc {dPrev dCurr : ℕ} (prev : SurvSurfHiddenStack d0 dPrev)
      (layer : SurvSurfLayerParams dPrev dCurr d0) : SurvSurfHiddenStack d0 dCurr

/-- The number of hidden layers in a `SurvSurfHiddenStack`. -/
def SurvSurfHiddenStack.depth {d0 dOut : ℕ} : SurvSurfHiddenStack d0 dOut → ℕ
  | .nil => 0
  | .snoc prev _ => prev.depth + 1

/-- An empty hidden stack has depth $0$. -/
@[simp]
theorem SurvSurfHiddenStack.depth_nil {d0 : ℕ} :
    (SurvSurfHiddenStack.nil : SurvSurfHiddenStack d0 d0).depth = 0 :=
  by rfl

/-- Appending a hidden layer increases the hidden stack depth by $1$. -/
@[simp]
theorem SurvSurfHiddenStack.depth_snoc {d0 dPrev dCurr : ℕ}
    (prev : SurvSurfHiddenStack d0 dPrev) (L : SurvSurfLayerParams dPrev dCurr d0) :
    (SurvSurfHiddenStack.snoc prev L).depth = prev.depth + 1 :=
  by rfl

/-- Predicate stating that every hidden layer in a `SurvSurfHiddenStack` satisfies the SurvSurf
non-negativity constraints `SurvSurfLayerParams.IsNonneg`. -/
def SurvSurfHiddenStack.IsNonneg {d0 dOut : ℕ} : SurvSurfHiddenStack d0 dOut → Prop
  | .nil => True
  | .snoc prev L => prev.IsNonneg ∧ L.IsNonneg

/-- The empty hidden stack vacuously satisfies the non-negativity constraints. -/
@[simp]
theorem SurvSurfHiddenStack.isNonneg_nil {d0 : ℕ} :
    (SurvSurfHiddenStack.nil : SurvSurfHiddenStack d0 d0).IsNonneg :=
  trivial

/-- A non-empty hidden stack is non-negative iff its prefix and top layer are non-negative. -/
@[simp]
theorem SurvSurfHiddenStack.isNonneg_snoc {d0 dPrev dCurr : ℕ}
    (prev : SurvSurfHiddenStack d0 dPrev) (L : SurvSurfLayerParams dPrev dCurr d0) :
    (SurvSurfHiddenStack.snoc prev L).IsNonneg ↔ prev.IsNonneg ∧ L.IsNonneg :=
  Iff.rfl

/-- Recursive evaluation of the feature branch $f_k(z_0)$ across a `SurvSurfHiddenStack`, starting
from the base case $f_0(z_0) = 0$. -/
noncomputable def survSurfHiddenFeature {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (z0 : Fin d0 → ℝ) : Fin dOut → ℝ :=
  match stack with
  | .nil => fun _ ↦ 0
  | .snoc prev L => survSurfFeatureStep L (survSurfHiddenFeature prev z0) z0

/-- Feature branch evaluation on the empty hidden stack vanishes identically ($f_0(z_0) = 0$). -/
@[simp]
theorem survSurfHiddenFeature_nil {d0 : ℕ} (z0 : Fin d0 → ℝ) (i : Fin d0) :
    survSurfHiddenFeature (SurvSurfHiddenStack.nil : SurvSurfHiddenStack d0 d0) z0 i = 0 :=
  by rfl

/-- Feature branch evaluation on a `snoc` hidden stack applies `survSurfFeatureStep`. -/
@[simp]
theorem survSurfHiddenFeature_snoc {d0 dPrev dCurr : ℕ}
    (prev : SurvSurfHiddenStack d0 dPrev) (L : SurvSurfLayerParams dPrev dCurr d0)
    (z0 : Fin d0 → ℝ) :
    survSurfHiddenFeature (.snoc prev L) z0 =
      survSurfFeatureStep L (survSurfHiddenFeature prev z0) z0 :=
  by rfl

/-- Recursive evaluation of the hidden layer outputs $z_k(t, g, z_{k-1}, z_0)$ across a
`SurvSurfHiddenStack`, starting from $z_0$ at depth $0$. -/
noncomputable def survSurfHiddenEval {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (t g : ℝ) (z0 : Fin d0 → ℝ) : Fin dOut → ℝ :=
  match stack with
  | .nil => z0
  | .snoc prev L =>
      survSurfHiddenLayerEval L t g
        (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0

/-- Evaluation of the empty hidden stack returns the input feature vector $z_0$. -/
@[simp]
theorem survSurfHiddenEval_nil {d0 : ℕ} (t g : ℝ) (z0 : Fin d0 → ℝ) :
    survSurfHiddenEval (SurvSurfHiddenStack.nil : SurvSurfHiddenStack d0 d0) t g z0 = z0 :=
  by rfl

/-- Evaluation of a `snoc` hidden stack applies `survSurfHiddenLayerEval` to the previous hidden
output and feature vector. -/
@[simp]
theorem survSurfHiddenEval_snoc {d0 dPrev dCurr : ℕ}
    (prev : SurvSurfHiddenStack d0 dPrev) (L : SurvSurfLayerParams dPrev dCurr d0)
    (t g : ℝ) (z0 : Fin d0 → ℝ) :
    survSurfHiddenEval (.snoc prev L) t g z0 =
      survSurfHiddenLayerEval L t g
        (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0 :=
  by rfl

/-- A complete multi-layer SurvSurf neural network with input feature dimension `d0`, consisting of
a stack of hidden $\tanh$ layers of output width `dHidden` followed by a final scalar output layer
($k = k_{\max}$) using the identity activation $I$. -/
structure SurvSurfNetwork (d0 : ℕ) where
  /-- Width of the last hidden layer (equal to `d0` when there are no hidden layers). -/
  dHidden : ℕ
  /-- Stack of hidden $\tanh$ layers mapping `d0` input features to `dHidden` units. -/
  hidden : SurvSurfHiddenStack d0 dHidden
  /-- Final scalar output layer mapping `dHidden` hidden units to width $1$ via the identity
  activation. -/
  outLayer : SurvSurfLayerParams dHidden 1 d0

/-- Default single-layer zero-initialized instance of `SurvSurfNetwork`. -/
instance instInhabitedSurvSurfNetwork (d0 : ℕ) : Inhabited (SurvSurfNetwork d0) :=
  ⟨⟨d0, .nil, default⟩⟩

/-- Total number of layers $k_{\max} \ge 1$ in a `SurvSurfNetwork` (hidden layers plus the output
layer). -/
def SurvSurfNetwork.depth {d0 : ℕ} (net : SurvSurfNetwork d0) : ℕ :=
  net.hidden.depth + 1

/-- Definitional unfolding of `SurvSurfNetwork.depth`. -/
theorem SurvSurfNetwork.depth_def {d0 : ℕ} (net : SurvSurfNetwork d0) :
    net.depth = net.hidden.depth + 1 :=
  by rfl

/-- Every `SurvSurfNetwork` has depth at least $1$. -/
theorem SurvSurfNetwork.depth_pos {d0 : ℕ} (net : SurvSurfNetwork d0) : 0 < net.depth :=
  Nat.succ_pos _

/-- Non-negativity constraint predicate for a `SurvSurfNetwork`, requiring every hidden layer and
the final output layer to satisfy `SurvSurfLayerParams.IsNonneg`. -/
def SurvSurfNetwork.IsNonneg {d0 : ℕ} (net : SurvSurfNetwork d0) : Prop :=
  net.hidden.IsNonneg ∧ net.outLayer.IsNonneg

/-- Characterization of `SurvSurfNetwork.IsNonneg`. -/
@[simp]
theorem SurvSurfNetwork.isNonneg_iff {d0 : ℕ} (net : SurvSurfNetwork d0) :
    net.IsNonneg ↔ net.hidden.IsNonneg ∧ net.outLayer.IsNonneg :=
  Iff.rfl

/-- Raw scalar output $M_{\mathrm{raw}}(t, g, z_0) = z_{k_{\max}}(t, g, z_0)$ of a SurvSurf
network before baseline subtraction. -/
noncomputable def survSurfRawOutput {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) : ℝ :=
  survSurfOutputLayerEval net.outLayer t g
    (survSurfHiddenEval net.hidden t g z0) (survSurfHiddenFeature net.hidden z0) z0 0

/-- Definitional unfolding of `survSurfRawOutput`. -/
theorem survSurfRawOutput_def {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    survSurfRawOutput net t g z0 =
      survSurfOutputLayerEval net.outLayer t g
        (survSurfHiddenEval net.hidden t g z0) (survSurfHiddenFeature net.hidden z0) z0 0 :=
  by rfl

/-- Baseline-centered network output
$M(t, g, z_0) = M_{\mathrm{raw}}(t, g, z_0) - M_{\mathrm{raw}}(0, g, z_0)$ of a SurvSurf
network. -/
noncomputable def survSurfCenteredOutput {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) : ℝ :=
  survSurfRawOutput net t g z0 - survSurfRawOutput net 0 g z0

/-- Definitional unfolding of `survSurfCenteredOutput`. -/
theorem survSurfCenteredOutput_def {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    survSurfCenteredOutput net t g z0 =
      survSurfRawOutput net t g z0 - survSurfRawOutput net 0 g z0 :=
  by rfl

/-- At $t = 0$, the baseline-centered network output vanishes identically:
$M(0, g, z_0) = 0$. -/
@[simp]
theorem survSurfCenteredOutput_zero_time {d0 : ℕ} (net : SurvSurfNetwork d0) (g : ℝ)
    (z0 : Fin d0 → ℝ) :
    survSurfCenteredOutput net 0 g z0 = 0 :=
  sub_self (survSurfRawOutput net 0 g z0)

/-- The predicted cumulative incidence function
$\widehat{\mathrm{CIF}}(t, g, z_0) = \tanh(M(t, g, z_0)) =
\tanh(z_{k_{\max}}(t, g, z_0) - z_{k_{\max}}(0, g, z_0))$ output by the SurvSurf model. -/
noncomputable def survSurfCIF {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) : ℝ :=
  Real.tanh (survSurfCenteredOutput net t g z0)

/-- Definitional unfolding of `survSurfCIF`. -/
theorem survSurfCIF_def {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ) (z0 : Fin d0 → ℝ) :
    survSurfCIF net t g z0 = Real.tanh (survSurfCenteredOutput net t g z0) :=
  by rfl

/-- At $t = 0$, the predicted cumulative incidence function vanishes identically for every severity
grade $g$ and feature vector $z_0$: $\widehat{\mathrm{CIF}}(0, g, z_0) = 0$. -/
@[simp]
theorem survSurfCIF_zero_time {d0 : ℕ} (net : SurvSurfNetwork d0) (g : ℝ) (z0 : Fin d0 → ℝ) :
    survSurfCIF net 0 g z0 = 0 := by
  simp [survSurfCIF_def]

end Papers.arxiv_2504_04997
