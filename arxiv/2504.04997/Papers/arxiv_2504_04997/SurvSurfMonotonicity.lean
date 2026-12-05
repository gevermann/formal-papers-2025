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

public import Papers.arxiv_2504_04997.SurvSurfModel
public import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# SurvSurf Monotonicity Proofs and Concrete 4-Layer Benchmark Architectures

This module formalizes all four monotonicity theorems from Appendix A
(`\label{secA1}`, Theorems
`\label{sec:proof_simplify_gradient}`, and the combined guarantee) as well as the concrete 4-layer
benchmark architectures from Section 3.4 (`text/method.tex`, line 107) of `arXiv:2504.04997v1`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04997.survSurfHiddenBaseline`,
  `Papers.arxiv_2504_04997.survSurfHiddenEval_zero_eq_baseline`,
  `Papers.arxiv_2504_04997.survSurfRawOutput_zero_eq_baseline`,
  `Papers.arxiv_2504_04997.survSurfRawOutput_zero_eq_of_grade`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfRawOutput_baseline_time`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfRawOutput_baseline_grade`,
  `Papers.arxiv_2504_04997.deriv_survSurfCenteredOutput_time_eq`,
  `Papers.arxiv_2504_04997.deriv_survSurfCenteredOutput_grade_eq`: Grade-invariance of the
  $t = 0$ baseline and equality of partial derivatives
  $\frac{\partial M}{\partial t} = \frac{\partial M_{\mathrm{raw}}}{\partial t}$ and
  $\frac{\partial M}{\partial g} = \frac{\partial M_{\mathrm{raw}}}{\partial g}$.
* `Papers.arxiv_2504_04997.survSurfHiddenDerivTime`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfHiddenEval_time`,
  `Papers.arxiv_2504_04997.survSurfHiddenDerivTime_nonneg`,
  `Papers.arxiv_2504_04997.survSurfRawDerivTime`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfRawOutput_time`,
  `Papers.arxiv_2504_04997.survSurfRawDerivTime_nonneg`,
  `Papers.arxiv_2504_04997.deriv_survSurfRawOutput_time_nonneg`,
  `Papers.arxiv_2504_04997.survSurfRawOutput_mono_time`: Layerwise chain-rule time derivative
  and monotonicity $\frac{\partial M_{\mathrm{raw}}}{\partial t} \ge 0$.
* `Papers.arxiv_2504_04997.survSurfHiddenDerivGrade`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfHiddenEval_grade`,
  `Papers.arxiv_2504_04997.survSurfHiddenDerivGrade_nonpos`,
  `Papers.arxiv_2504_04997.survSurfRawDerivGrade`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfRawOutput_grade`,
  `Papers.arxiv_2504_04997.survSurfRawDerivGrade_nonpos`,
  `Papers.arxiv_2504_04997.deriv_survSurfRawOutput_grade_nonpos`,
  `Papers.arxiv_2504_04997.survSurfRawOutput_anti_grade`: Layerwise chain-rule grade derivative
  and antitonicity $\frac{\partial M_{\mathrm{raw}}}{\partial g} \le 0$ for $t \ge 0$.
* `Papers.arxiv_2504_04997.deriv_survSurfCenteredOutput_time_nonneg_and_grade_nonpos`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfCIF_time`,
  `Papers.arxiv_2504_04997.hasDerivAt_survSurfCIF_grade`,
  `Papers.arxiv_2504_04997.deriv_survSurfCIF_time_nonneg`,
  `Papers.arxiv_2504_04997.deriv_survSurfCIF_grade_nonpos`,
  `Papers.arxiv_2504_04997.survSurfCIF_nonneg`,
  `Papers.arxiv_2504_04997.survSurfCIF_lt_one`,
  `Papers.arxiv_2504_04997.survSurfCIF_mono_time`,
  `Papers.arxiv_2504_04997.survSurfCIF_anti_grade`,
  `Papers.arxiv_2504_04997.survSurfCIF_pos_of_outLayer_alpha_pos`,
  `Papers.arxiv_2504_04997.survSurfCIF_strictAnti_grade_of_outLayer_pos`: Combined partial
  derivative signs, $[0, 1)$ range bounds, monotonicity, and strict monotonicity / non-vacuity
  guarantees for $M$ and $\widehat{\mathrm{CIF}}$.
* `Papers.arxiv_2504_04997.survSurfFourLayerNetwork`,
  `Papers.arxiv_2504_04997.survSurfUnitLayer`,
  `Papers.arxiv_2504_04997.survSurfSimFourLayerNet`,
  `Papers.arxiv_2504_04997.survSurfRealWorldFourLayerNet`,
  `Papers.arxiv_2504_04997.survSurfSimFourLayerNet_cif_guarantees`,
  `Papers.arxiv_2504_04997.survSurfRealWorldFourLayerNet_cif_guarantees`: Concrete 4-layer
  benchmark networks for `Sim-Main`/`Sim-LackProg` (32 predictors, 3×32 hidden units) and
  `RW-TRAE`/`RW-Property` (52 predictors, 3×64 hidden units).

## Source correspondence

* `text/proof__layer_spec_monotone.tex` (Appendix A,
  lines 19–39): $\frac{\partial M}{\partial t} = \frac{\partial M_{\mathrm{raw}}}{\partial t}$ and
  $\frac{\partial M}{\partial g} = \frac{\partial M_{\mathrm{raw}}}{\partial g}$ ↔
  `survSurfHiddenBaseline`, `survSurfHiddenEval_zero_eq_baseline`,
  `survSurfRawOutput_zero_eq_baseline`, `survSurfRawOutput_zero_eq_of_grade`,
  `hasDerivAt_survSurfRawOutput_baseline_time`, `hasDerivAt_survSurfRawOutput_baseline_grade`,
  `deriv_survSurfCenteredOutput_time_eq`, `deriv_survSurfCenteredOutput_grade_eq`.
* `text/proof__layer_spec_monotone.tex` (Appendix A, lines 44–62):
  Monotonicity in $t$ ($\frac{\partial M_{\mathrm{raw}}}{\partial t} \ge 0$) ↔
  `survSurfHiddenDerivTime`, `hasDerivAt_survSurfHiddenEval_time`,
  `survSurfHiddenDerivTime_nonneg`, `survSurfRawDerivTime`, `hasDerivAt_survSurfRawOutput_time`,
  `survSurfRawDerivTime_nonneg`, `deriv_survSurfRawOutput_time_nonneg`,
  `survSurfRawOutput_mono_time`.
* `text/proof__layer_spec_monotone.tex` (Appendix A, lines 66–86):
  Antitonicity in $g$ ($\frac{\partial M_{\mathrm{raw}}}{\partial g} \le 0$ for $t \ge 0$) ↔
  `survSurfHiddenDerivGrade`, `hasDerivAt_survSurfHiddenEval_grade`,
  `survSurfHiddenDerivGrade_nonpos`, `survSurfRawDerivGrade`, `hasDerivAt_survSurfRawOutput_grade`,
  `survSurfRawDerivGrade_nonpos`, `deriv_survSurfRawOutput_grade_nonpos`,
  `survSurfRawOutput_anti_grade`.
* `text/proof__layer_spec_monotone.tex` (Appendix A, lines 95–99) and `text/method.tex`
  (Section 3.1, lines 49–52): Combined monotonicity and $[0, 1)$ bounds of $M$ and
  $\widehat{\mathrm{CIF}}$ ↔ `deriv_survSurfCenteredOutput_time_nonneg_and_grade_nonpos`,
  `deriv_survSurfCIF_time_nonneg`, `deriv_survSurfCIF_grade_nonpos`, `survSurfCIF_nonneg`,
  `survSurfCIF_lt_one`, `survSurfCIF_mono_time`, `survSurfCIF_anti_grade`.
* `text/method.tex` (Section 3.4, line 107): Concrete 4-layer benchmark architectures ↔
  `survSurfFourLayerNetwork`, `survSurfUnitLayer`, `survSurfSimFourLayerNet`,
  `survSurfRealWorldFourLayerNet`, `survSurfSimFourLayerNet_cif_guarantees`,
  `survSurfRealWorldFourLayerNet_cif_guarantees`.

## Exposition notes

* In Appendix A (`text/proof__layer_spec_monotone.tex`, lines 60 and 84), the prose mentions
  "$g > 0$" among the conditions for $\frac{\partial z_1}{\partial t} \ge 0$ and
  $\frac{\partial z_1}{\partial g} \le 0$, whereas the factor
  $\sigma^{\mathrm{sigm}}(-M_k^{\mathrm{grade}} g + c_k^{\mathrm{grade}})$ is strictly positive and
  has non-positive $g$-derivative for every $g \in \mathbb{R}$; hence all monotonicity guarantees
  hold for arbitrary $g \in \mathbb{R}$.
* In Appendix A (`text/proof__layer_spec_monotone.tex`, line 78), the displayed equation for $z_1$
  omits the $+ A_1 z_0$ term present in Equation (1) and line 54, and line 82 writes $\gamma_k$ in
  place of $\gamma_1$ in the formula for $\frac{\partial z_1}{\partial g}$. Because $A_1 z_0$ is
  independent of $g$, its partial derivative with respect to $g$ is zero and the derivative formula
  with $\gamma_1$ holds for the complete layer specification.
* In Appendix A (`text/proof__layer_spec_monotone.tex`, line 97), the final proof cites `Lemma M1`
  (`\hyperref[sec:lemma_M1]{Lemma M1}`), which refers to the first theorem of Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_04997

/-! ### Baseline Invariance at $t = 0$ and Partial Derivative Simplification -/

/-- The explicit $(t, g)$-independent baseline evaluation across a `SurvSurfHiddenStack` at
$t = 0$, starting from $z_0$ at depth $0$ and applying
$z_k(0) = \tanh(A_k z_{k-1}(0) + f_k(z_0) + \beta_k)$ at each hidden layer. -/
noncomputable def survSurfHiddenBaseline {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (z0 : Fin d0 → ℝ) : Fin dOut → ℝ :=
  match stack with
  | .nil => z0
  | .snoc prev L =>
      fun i ↦
        Real.tanh
          (∑ j, L.weightA i j * survSurfHiddenBaseline prev z0 j +
            survSurfFeatureStep L (survSurfHiddenFeature prev z0) z0 i + L.beta i)

/-- The baseline evaluation of the empty hidden stack returns $z_0$. -/
@[simp]
theorem survSurfHiddenBaseline_nil {d0 : ℕ} (z0 : Fin d0 → ℝ) :
    survSurfHiddenBaseline (SurvSurfHiddenStack.nil : SurvSurfHiddenStack d0 d0) z0 = z0 :=
  by rfl

/-- Coordinatewise baseline evaluation on a `snoc` hidden stack. -/
@[simp]
theorem survSurfHiddenBaseline_snoc {d0 dPrev dCurr : ℕ}
    (prev : SurvSurfHiddenStack d0 dPrev) (L : SurvSurfLayerParams dPrev dCurr d0)
    (z0 : Fin d0 → ℝ) (i : Fin dCurr) :
    survSurfHiddenBaseline (.snoc prev L) z0 i =
      Real.tanh
        (∑ j, L.weightA i j * survSurfHiddenBaseline prev z0 j +
          survSurfFeatureStep L (survSurfHiddenFeature prev z0) z0 i + L.beta i) :=
  by rfl

/-- At $t = 0$, the evaluation of any `SurvSurfHiddenStack` reduces by induction across layers to
the $(t, g)$-independent baseline `survSurfHiddenBaseline`. -/
theorem survSurfHiddenEval_zero_eq_baseline {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (g : ℝ) (z0 : Fin d0 → ℝ) :
    survSurfHiddenEval stack 0 g z0 = survSurfHiddenBaseline stack z0 := by
  induction stack with
  | nil => simp
  | snoc prev L ih =>
      ext i
      simp [survSurfPreActivation_def, ih]

/-- The $(t, g)$-independent raw baseline output $M_{\mathrm{raw}}(0, g, z_0)$ of a SurvSurf
network. -/
noncomputable def survSurfRawBaseline {d0 : ℕ} (net : SurvSurfNetwork d0)
    (z0 : Fin d0 → ℝ) : ℝ :=
  ∑ j, net.outLayer.weightA 0 j * survSurfHiddenBaseline net.hidden z0 j +
    survSurfFeatureStep net.outLayer (survSurfHiddenFeature net.hidden z0) z0 0 +
    net.outLayer.beta 0

/-- Definitional unfolding of `survSurfRawBaseline`. -/
theorem survSurfRawBaseline_def {d0 : ℕ} (net : SurvSurfNetwork d0) (z0 : Fin d0 → ℝ) :
    survSurfRawBaseline net z0 =
      ∑ j, net.outLayer.weightA 0 j * survSurfHiddenBaseline net.hidden z0 j +
        survSurfFeatureStep net.outLayer (survSurfHiddenFeature net.hidden z0) z0 0 +
        net.outLayer.beta 0 :=
  by rfl

/-- At $t = 0$, the raw output $M_{\mathrm{raw}}(0, g, z_0)$ equals the $(t, g)$-independent
baseline `survSurfRawBaseline net z0`. -/
theorem survSurfRawOutput_zero_eq_baseline {d0 : ℕ} (net : SurvSurfNetwork d0) (g : ℝ)
    (z0 : Fin d0 → ℝ) :
    survSurfRawOutput net 0 g z0 = survSurfRawBaseline net z0 := by
  rw [survSurfRawOutput_def, survSurfOutputLayerEval_apply, survSurfPreActivation_def,
    survSurfHiddenEval_zero_eq_baseline, survSurfRawBaseline_def]
  simp

/-- At $t = 0$, the raw network output $M_{\mathrm{raw}}(0, g, z_0)$ is independent of the severity
grade $g$: $M_{\mathrm{raw}}(0, g_1, z_0) = M_{\mathrm{raw}}(0, g_2, z_0)$. -/
theorem survSurfRawOutput_zero_eq_of_grade {d0 : ℕ} (net : SurvSurfNetwork d0) (g₁ g₂ : ℝ)
    (z0 : Fin d0 → ℝ) :
    survSurfRawOutput net 0 g₁ z0 = survSurfRawOutput net 0 g₂ z0 := by
  rw [survSurfRawOutput_zero_eq_baseline net g₁ z0,
    survSurfRawOutput_zero_eq_baseline net g₂ z0]

/-- Because $M_{\mathrm{raw}}(0, g, z_0)$ is constant in $t$, the partial derivative with respect
to $t$ of the baseline term $(t \mapsto M_{\mathrm{raw}}(0, g, z_0))$ vanishes everywhere. -/
theorem hasDerivAt_survSurfRawOutput_baseline_time {d0 : ℕ} (net : SurvSurfNetwork d0)
    (t g : ℝ) (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun _ : ℝ ↦ survSurfRawOutput net 0 g z0) 0 t :=
  hasDerivAt_const t (survSurfRawOutput net 0 g z0)

/-- Because $M_{\mathrm{raw}}(0, g, z_0)$ is constant in $g$, the partial derivative with respect
to $g$ of the baseline term $(g \mapsto M_{\mathrm{raw}}(0, g, z_0))$ vanishes everywhere. -/
theorem hasDerivAt_survSurfRawOutput_baseline_grade {d0 : ℕ} (net : SurvSurfNetwork d0)
    (g : ℝ) (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun γ : ℝ ↦ survSurfRawOutput net 0 γ z0) 0 g := by
  have hfun :
      (fun γ : ℝ ↦ survSurfRawOutput net 0 γ z0) =
        fun _ : ℝ ↦ survSurfRawBaseline net z0 := by
    ext γ
    exact survSurfRawOutput_zero_eq_baseline net γ z0
  rw [hfun]
  exact hasDerivAt_const g (survSurfRawBaseline net z0)

/-- The time partial derivative of the baseline-centered network output $M(t, g, z_0)$ equals the
time partial derivative of the raw output $M_{\mathrm{raw}}(t, g, z_0)$:
$\frac{\partial M}{\partial t} = \frac{\partial M_{\mathrm{raw}}}{\partial t}$. -/
theorem deriv_survSurfCenteredOutput_time_eq {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    deriv (fun τ ↦ survSurfCenteredOutput net τ g z0) t =
      deriv (fun τ ↦ survSurfRawOutput net τ g z0) t := by
  have hfun :
      (fun τ ↦ survSurfCenteredOutput net τ g z0) =
        fun τ ↦ survSurfRawOutput net τ g z0 - survSurfRawOutput net 0 g z0 := by
    ext τ
    exact survSurfCenteredOutput_def net τ g z0
  rw [hfun]
  exact deriv_sub_const (survSurfRawOutput net 0 g z0)

/-- The grade partial derivative of the baseline-centered network output $M(t, g, z_0)$ equals the
grade partial derivative of the raw output $M_{\mathrm{raw}}(t, g, z_0)$:
$\frac{\partial M}{\partial g} = \frac{\partial M_{\mathrm{raw}}}{\partial g}$. -/
theorem deriv_survSurfCenteredOutput_grade_eq {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    deriv (fun γ ↦ survSurfCenteredOutput net t γ z0) g =
      deriv (fun γ ↦ survSurfRawOutput net t γ z0) g := by
  have hfun :
      (fun γ ↦ survSurfCenteredOutput net t γ z0) =
        fun γ ↦ survSurfRawOutput net t γ z0 - survSurfRawBaseline net z0 := by
    ext γ
    rw [survSurfCenteredOutput_def, survSurfRawOutput_zero_eq_baseline]
  rw [hfun]
  exact deriv_sub_const (survSurfRawBaseline net z0)

/-! ### Layerwise Chain-Rule Monotonicity in Time $t$ -/

private theorem hasDerivAt_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {x : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, f' i) x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
      have h0 : (fun y : ℝ ↦ ∑ i ∈ (∅ : Finset ι), f i y) = fun _ ↦ 0 := by
        ext y
        exact Finset.sum_empty
      rw [h0, Finset.sum_empty]
      exact hasDerivAt_const x 0
  | insert a s ha ih =>
      have h1 :
          (fun y : ℝ ↦ ∑ i ∈ insert a s, f i y) =
            fun y ↦ f a y + ∑ i ∈ s, f i y := by
        ext y
        exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha]
      exact (hf a).add ih

/-- Recursive formula for the partial derivative $\frac{\partial z_k}{\partial t}(t, g, z_0)$
across a `SurvSurfHiddenStack` obtained by the chain rule:
$\frac{\partial z_k}{\partial t} = \mathrm{sech}^2(u_k) \cdot
(\alpha_k + \gamma_k \diamond \frac{\partial h_k}{\partial t} +
A_k \frac{\partial z_{k-1}}{\partial t})$, with $\frac{\partial z_0}{\partial t} = 0$. -/
noncomputable def survSurfHiddenDerivTime {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (t g : ℝ) (z0 : Fin d0 → ℝ) : Fin dOut → ℝ :=
  match stack with
  | .nil => fun _ ↦ 0
  | .snoc prev L =>
      fun i ↦
        Real.sech
          (survSurfPreActivation L t g
            (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0 i) ^ 2 *
          (L.alpha i +
            L.gamma i * survSurfHDerivTime L.mTime L.cTime L.mGrade L.cGrade t g i +
            ∑ j, L.weightA i j * survSurfHiddenDerivTime prev t g z0 j)

/-- The time derivative of the empty hidden stack vanishes identically. -/
@[simp]
theorem survSurfHiddenDerivTime_nil {d0 : ℕ} (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin d0) :
    survSurfHiddenDerivTime (SurvSurfHiddenStack.nil : SurvSurfHiddenStack d0 d0) t g z0 i = 0 :=
  by rfl

/-- Coordinatewise time derivative recursion on a `snoc` hidden stack. -/
@[simp]
theorem survSurfHiddenDerivTime_snoc {d0 dPrev dCurr : ℕ}
    (prev : SurvSurfHiddenStack d0 dPrev) (L : SurvSurfLayerParams dPrev dCurr d0)
    (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin dCurr) :
    survSurfHiddenDerivTime (.snoc prev L) t g z0 i =
      Real.sech
        (survSurfPreActivation L t g
          (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0 i) ^ 2 *
        (L.alpha i +
          L.gamma i * survSurfHDerivTime L.mTime L.cTime L.mGrade L.cGrade t g i +
          ∑ j, L.weightA i j * survSurfHiddenDerivTime prev t g z0 j) :=
  by rfl

private theorem hasDerivAt_preActivation_time {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0)
    {zPrev : ℝ → Fin dPrev → ℝ} {zPrev' : Fin dPrev → ℝ}
    (fPrev : Fin dPrev → ℝ) (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin dCurr)
    (hz : ∀ j, HasDerivAt (fun τ ↦ zPrev τ j) (zPrev' j) t) :
    HasDerivAt (fun τ ↦ survSurfPreActivation L τ g (zPrev τ) fPrev z0 i)
      (L.alpha i +
        L.gamma i * survSurfHDerivTime L.mTime L.cTime L.mGrade L.cGrade t g i +
        ∑ j, L.weightA i j * zPrev' j) t := by
  have hfun :
      (fun τ ↦ survSurfPreActivation L τ g (zPrev τ) fPrev z0 i) =
        fun τ ↦
          L.alpha i * τ +
            L.gamma i * survSurfH L.mTime L.cTime L.mGrade L.cGrade τ g i +
            ∑ j : Fin dPrev, L.weightA i j * zPrev τ j +
            survSurfFeatureStep L fPrev z0 i + L.beta i := by
    ext τ
    exact survSurfPreActivation_def L τ g (zPrev τ) fPrev z0 i
  rw [hfun]
  have hα : HasDerivAt (fun τ : ℝ ↦ L.alpha i * τ) (L.alpha i * 1) t :=
    (hasDerivAt_id' t).const_mul (L.alpha i)
  rw [mul_one] at hα
  have hh :
      HasDerivAt (fun τ : ℝ ↦ L.gamma i * survSurfH L.mTime L.cTime L.mGrade L.cGrade τ g i)
        (L.gamma i * survSurfHDerivTime L.mTime L.cTime L.mGrade L.cGrade t g i) t :=
    (hasDerivAt_survSurfH_time L.mTime L.cTime L.mGrade L.cGrade t g i).const_mul (L.gamma i)
  have hsum :
      HasDerivAt (fun τ : ℝ ↦ ∑ j : Fin dPrev, L.weightA i j * zPrev τ j)
        (∑ j : Fin dPrev, L.weightA i j * zPrev' j) t :=
    hasDerivAt_sum_univ (fun j ↦ (hz j).const_mul (L.weightA i j))
  exact (((hα.add hh).add hsum).add_const _).add_const _

/-- Every coordinate `i` of a `SurvSurfHiddenStack` output $z_k(t, g, z_0)_i$ is differentiable in
time $t$ with derivative given by the chain-rule recursion `survSurfHiddenDerivTime`. -/
theorem hasDerivAt_survSurfHiddenEval_time {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin dOut) :
    HasDerivAt (fun τ ↦ survSurfHiddenEval stack τ g z0 i)
      (survSurfHiddenDerivTime stack t g z0 i) t := by
  induction stack with
  | nil =>
      simpa only [survSurfHiddenEval_nil, survSurfHiddenDerivTime_nil] using
        hasDerivAt_const t (z0 i)
  | snoc prev L ih =>
      have hpre := hasDerivAt_preActivation_time L (survSurfHiddenFeature prev z0) t g z0 i ih
      simpa only [survSurfHiddenEval_snoc, survSurfHiddenLayerEval_apply,
        survSurfHiddenDerivTime_snoc] using hpre.tanh

/-- By induction across hidden layers, when every hidden layer satisfies
`SurvSurfLayerParams.IsNonneg`, the chain-rule time derivative `survSurfHiddenDerivTime` is
non-negative at every coordinate. -/
theorem survSurfHiddenDerivTime_nonneg {d0 dOut : ℕ} {stack : SurvSurfHiddenStack d0 dOut}
    (hstack : stack.IsNonneg) (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin dOut) :
    0 ≤ survSurfHiddenDerivTime stack t g z0 i := by
  induction stack with
  | nil =>
      exact le_refl 0
  | snoc prev L ih =>
      rw [SurvSurfHiddenStack.isNonneg_snoc, SurvSurfLayerParams.isNonneg_iff] at hstack
      rcases hstack with ⟨hprev, hα, hγ, hmT, _, hA⟩
      rw [survSurfHiddenDerivTime_snoc]
      have hact : 0 < Real.sech
          (survSurfPreActivation L t g
            (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0 i) ^ 2 :=
        Real.sech_sq_pos _
      have hh : 0 ≤ survSurfHDerivTime L.mTime L.cTime L.mGrade L.cGrade t g i :=
        survSurfHDerivTime_nonneg L.mTime L.cTime L.mGrade L.cGrade t g i (hmT i)
      have hsum : 0 ≤ ∑ j, L.weightA i j * survSurfHiddenDerivTime prev t g z0 j :=
        Finset.sum_nonneg (fun j _ ↦ mul_nonneg (hA i j) (ih hprev j))
      exact mul_nonneg (le_of_lt hact)
        (add_nonneg (add_nonneg (hα i) (mul_nonneg (hγ i) hh)) hsum)

/-- Exact chain-rule partial derivative $\frac{\partial M_{\mathrm{raw}}}{\partial t}(t, g, z_0)$
of the raw scalar network output with respect to time $t$. -/
noncomputable def survSurfRawDerivTime {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) : ℝ :=
  net.outLayer.alpha 0 +
    net.outLayer.gamma 0 *
      survSurfHDerivTime net.outLayer.mTime net.outLayer.cTime
        net.outLayer.mGrade net.outLayer.cGrade t g 0 +
    ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivTime net.hidden t g z0 j

/-- Definitional unfolding of `survSurfRawDerivTime`. -/
theorem survSurfRawDerivTime_def {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    survSurfRawDerivTime net t g z0 =
      net.outLayer.alpha 0 +
        net.outLayer.gamma 0 *
          survSurfHDerivTime net.outLayer.mTime net.outLayer.cTime
            net.outLayer.mGrade net.outLayer.cGrade t g 0 +
        ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivTime net.hidden t g z0 j :=
  by rfl

/-- The raw network output $t \mapsto M_{\mathrm{raw}}(t, g, z_0)$ has derivative
`survSurfRawDerivTime net t g z0` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_survSurfRawOutput_time {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun τ ↦ survSurfRawOutput net τ g z0)
      (survSurfRawDerivTime net t g z0) t := by
  have hfun :
      (fun τ ↦ survSurfRawOutput net τ g z0) =
        fun τ ↦
          survSurfPreActivation net.outLayer τ g
            (survSurfHiddenEval net.hidden τ g z0) (survSurfHiddenFeature net.hidden z0) z0 0 := by
    ext τ
    rw [survSurfRawOutput_def, survSurfOutputLayerEval_apply]
  rw [hfun, survSurfRawDerivTime_def]
  exact hasDerivAt_preActivation_time net.outLayer (survSurfHiddenFeature net.hidden z0) t g z0 0
    (fun j ↦ hasDerivAt_survSurfHiddenEval_time net.hidden t g z0 j)

/-- For any SurvSurf network satisfying `net.IsNonneg`, the raw time derivative
`survSurfRawDerivTime` is non-negative everywhere. -/
theorem survSurfRawDerivTime_nonneg {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    (t g : ℝ) (z0 : Fin d0 → ℝ) :
    0 ≤ survSurfRawDerivTime net t g z0 := by
  rw [SurvSurfNetwork.isNonneg_iff, SurvSurfLayerParams.isNonneg_iff] at hnet
  rcases hnet with ⟨hhidden, hα, hγ, hmT, _, hA⟩
  rw [survSurfRawDerivTime_def]
  have hh :
      0 ≤ survSurfHDerivTime net.outLayer.mTime net.outLayer.cTime
        net.outLayer.mGrade net.outLayer.cGrade t g 0 :=
    survSurfHDerivTime_nonneg _ _ _ _ t g 0 (hmT 0)
  have hsum :
      0 ≤ ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivTime net.hidden t g z0 j :=
    Finset.sum_nonneg (fun j _ ↦
      mul_nonneg (hA 0 j) (survSurfHiddenDerivTime_nonneg hhidden t g z0 j))
  exact add_nonneg (add_nonneg (hα 0) (mul_nonneg (hγ 0) hh)) hsum

/-- For any SurvSurf network satisfying the non-negativity constraints `net.IsNonneg`, the raw
network output satisfies $\frac{\partial M_{\mathrm{raw}}}{\partial t}(t, g, z_0) \ge 0$ for all
$t, g \in \mathbb{R}$ and $z_0 \in \mathbb{R}^{d_0}$. -/
theorem deriv_survSurfRawOutput_time_nonneg {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) (t g : ℝ) (z0 : Fin d0 → ℝ) :
    0 ≤ deriv (fun τ ↦ survSurfRawOutput net τ g z0) t := by
  rw [(hasDerivAt_survSurfRawOutput_time net t g z0).deriv]
  exact survSurfRawDerivTime_nonneg hnet t g z0

/-- For any SurvSurf network satisfying `net.IsNonneg`, the raw network output
$t \mapsto M_{\mathrm{raw}}(t, g, z_0)$ is monotone non-decreasing in time $t$. -/
theorem survSurfRawOutput_mono_time {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    (g : ℝ) (z0 : Fin d0 → ℝ) :
    Monotone (fun τ ↦ survSurfRawOutput net τ g z0) :=
  monotone_of_deriv_nonneg
    (fun τ ↦ (hasDerivAt_survSurfRawOutput_time net τ g z0).differentiableAt)
    (fun τ ↦ deriv_survSurfRawOutput_time_nonneg hnet τ g z0)

/-! ### Layerwise Chain-Rule Antitonicity in Severity Grade $g$ -/

/-- Recursive formula for the partial derivative $\frac{\partial z_k}{\partial g}(t, g, z_0)$
across a `SurvSurfHiddenStack` obtained by the chain rule:
$\frac{\partial z_k}{\partial g} = \mathrm{sech}^2(u_k) \cdot
(\gamma_k \diamond \frac{\partial h_k}{\partial g} +
A_k \frac{\partial z_{k-1}}{\partial g})$, with $\frac{\partial z_0}{\partial g} = 0$. -/
noncomputable def survSurfHiddenDerivGrade {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (t g : ℝ) (z0 : Fin d0 → ℝ) : Fin dOut → ℝ :=
  match stack with
  | .nil => fun _ ↦ 0
  | .snoc prev L =>
      fun i ↦
        Real.sech
          (survSurfPreActivation L t g
            (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0 i) ^ 2 *
          (L.gamma i * survSurfHDerivGrade L.mTime L.cTime L.mGrade L.cGrade t g i +
            ∑ j, L.weightA i j * survSurfHiddenDerivGrade prev t g z0 j)

/-- The grade derivative of the empty hidden stack vanishes identically. -/
@[simp]
theorem survSurfHiddenDerivGrade_nil {d0 : ℕ} (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin d0) :
    survSurfHiddenDerivGrade (SurvSurfHiddenStack.nil : SurvSurfHiddenStack d0 d0) t g z0 i = 0 :=
  by rfl

/-- Coordinatewise grade derivative recursion on a `snoc` hidden stack. -/
@[simp]
theorem survSurfHiddenDerivGrade_snoc {d0 dPrev dCurr : ℕ}
    (prev : SurvSurfHiddenStack d0 dPrev) (L : SurvSurfLayerParams dPrev dCurr d0)
    (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin dCurr) :
    survSurfHiddenDerivGrade (.snoc prev L) t g z0 i =
      Real.sech
        (survSurfPreActivation L t g
          (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0 i) ^ 2 *
        (L.gamma i * survSurfHDerivGrade L.mTime L.cTime L.mGrade L.cGrade t g i +
          ∑ j, L.weightA i j * survSurfHiddenDerivGrade prev t g z0 j) :=
  by rfl

private theorem hasDerivAt_preActivation_grade {dPrev dCurr d0 : ℕ}
    (L : SurvSurfLayerParams dPrev dCurr d0)
    {zPrev : ℝ → Fin dPrev → ℝ} {zPrev' : Fin dPrev → ℝ}
    (fPrev : Fin dPrev → ℝ) (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin dCurr)
    (hz : ∀ j, HasDerivAt (fun γ ↦ zPrev γ j) (zPrev' j) g) :
    HasDerivAt (fun γ ↦ survSurfPreActivation L t γ (zPrev γ) fPrev z0 i)
      (L.gamma i * survSurfHDerivGrade L.mTime L.cTime L.mGrade L.cGrade t g i +
        ∑ j, L.weightA i j * zPrev' j) g := by
  have hfun :
      (fun γ ↦ survSurfPreActivation L t γ (zPrev γ) fPrev z0 i) =
        fun γ ↦
          L.alpha i * t +
            L.gamma i * survSurfH L.mTime L.cTime L.mGrade L.cGrade t γ i +
            ∑ j : Fin dPrev, L.weightA i j * zPrev γ j +
            survSurfFeatureStep L fPrev z0 i + L.beta i := by
    ext γ
    exact survSurfPreActivation_def L t γ (zPrev γ) fPrev z0 i
  rw [hfun]
  have hh :
      HasDerivAt (fun γ : ℝ ↦ L.gamma i * survSurfH L.mTime L.cTime L.mGrade L.cGrade t γ i)
        (L.gamma i * survSurfHDerivGrade L.mTime L.cTime L.mGrade L.cGrade t g i) g :=
    (hasDerivAt_survSurfH_grade L.mTime L.cTime L.mGrade L.cGrade t g i).const_mul (L.gamma i)
  have hsum :
      HasDerivAt (fun γ : ℝ ↦ ∑ j : Fin dPrev, L.weightA i j * zPrev γ j)
        (∑ j : Fin dPrev, L.weightA i j * zPrev' j) g :=
    hasDerivAt_sum_univ (fun j ↦ (hz j).const_mul (L.weightA i j))
  exact ((((hh.const_add (L.alpha i * t)).add hsum).add_const _).add_const _)

/-- Every coordinate `i` of a `SurvSurfHiddenStack` output $z_k(t, g, z_0)_i$ is differentiable in
severity grade $g$ with derivative given by the chain-rule recursion
`survSurfHiddenDerivGrade`. -/
theorem hasDerivAt_survSurfHiddenEval_grade {d0 dOut : ℕ} (stack : SurvSurfHiddenStack d0 dOut)
    (t g : ℝ) (z0 : Fin d0 → ℝ) (i : Fin dOut) :
    HasDerivAt (fun γ ↦ survSurfHiddenEval stack t γ z0 i)
      (survSurfHiddenDerivGrade stack t g z0 i) g := by
  induction stack with
  | nil =>
      simpa only [survSurfHiddenEval_nil, survSurfHiddenDerivGrade_nil] using
        hasDerivAt_const g (z0 i)
  | snoc prev L ih =>
      have hpre := hasDerivAt_preActivation_grade L (survSurfHiddenFeature prev z0) t g z0 i ih
      simpa only [survSurfHiddenEval_snoc, survSurfHiddenLayerEval_apply,
        survSurfHiddenDerivGrade_snoc] using hpre.tanh

/-- By induction across hidden layers, when every hidden layer satisfies
`SurvSurfLayerParams.IsNonneg` and $t \ge 0$, the chain-rule grade derivative
`survSurfHiddenDerivGrade` is non-positive at every coordinate. -/
theorem survSurfHiddenDerivGrade_nonpos {d0 dOut : ℕ} {stack : SurvSurfHiddenStack d0 dOut}
    (hstack : stack.IsNonneg) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) (z0 : Fin d0 → ℝ)
    (i : Fin dOut) :
    survSurfHiddenDerivGrade stack t g z0 i ≤ 0 := by
  induction stack with
  | nil =>
      exact le_refl 0
  | snoc prev L ih =>
      rw [SurvSurfHiddenStack.isNonneg_snoc, SurvSurfLayerParams.isNonneg_iff] at hstack
      rcases hstack with ⟨hprev, _, hγ, hmT, hmG, hA⟩
      rw [survSurfHiddenDerivGrade_snoc]
      have hact : 0 < Real.sech
          (survSurfPreActivation L t g
            (survSurfHiddenEval prev t g z0) (survSurfHiddenFeature prev z0) z0 i) ^ 2 :=
        Real.sech_sq_pos _
      have hh : survSurfHDerivGrade L.mTime L.cTime L.mGrade L.cGrade t g i ≤ 0 :=
        survSurfHDerivGrade_nonpos L.mTime L.cTime L.mGrade L.cGrade ht g i (hmT i) (hmG i)
      have hsum : ∑ j, L.weightA i j * survSurfHiddenDerivGrade prev t g z0 j ≤ 0 :=
        Finset.sum_nonpos (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hA i j) (ih hprev j))
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hact)
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hγ i) hh) hsum)

/-- Exact chain-rule partial derivative $\frac{\partial M_{\mathrm{raw}}}{\partial g}(t, g, z_0)$
of the raw scalar network output with respect to severity grade $g$. -/
noncomputable def survSurfRawDerivGrade {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) : ℝ :=
  net.outLayer.gamma 0 *
    survSurfHDerivGrade net.outLayer.mTime net.outLayer.cTime
      net.outLayer.mGrade net.outLayer.cGrade t g 0 +
    ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivGrade net.hidden t g z0 j

/-- Definitional unfolding of `survSurfRawDerivGrade`. -/
theorem survSurfRawDerivGrade_def {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    survSurfRawDerivGrade net t g z0 =
      net.outLayer.gamma 0 *
        survSurfHDerivGrade net.outLayer.mTime net.outLayer.cTime
          net.outLayer.mGrade net.outLayer.cGrade t g 0 +
        ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivGrade net.hidden t g z0 j :=
  by rfl

/-- The raw network output $g \mapsto M_{\mathrm{raw}}(t, g, z_0)$ has derivative
`survSurfRawDerivGrade net t g z0` at every $g \in \mathbb{R}$. -/
theorem hasDerivAt_survSurfRawOutput_grade {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun γ ↦ survSurfRawOutput net t γ z0)
      (survSurfRawDerivGrade net t g z0) g := by
  have hfun :
      (fun γ ↦ survSurfRawOutput net t γ z0) =
        fun γ ↦
          survSurfPreActivation net.outLayer t γ
            (survSurfHiddenEval net.hidden t γ z0) (survSurfHiddenFeature net.hidden z0) z0 0 := by
    ext γ
    rw [survSurfRawOutput_def, survSurfOutputLayerEval_apply]
  rw [hfun, survSurfRawDerivGrade_def]
  exact hasDerivAt_preActivation_grade net.outLayer (survSurfHiddenFeature net.hidden z0) t g z0 0
    (fun j ↦ hasDerivAt_survSurfHiddenEval_grade net.hidden t g z0 j)

/-- For any SurvSurf network satisfying `net.IsNonneg` and any monitoring time $t \ge 0$, the raw
grade derivative `survSurfRawDerivGrade` is non-positive everywhere. -/
theorem survSurfRawDerivGrade_nonpos {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    {t : ℝ} (ht : 0 ≤ t) (g : ℝ) (z0 : Fin d0 → ℝ) :
    survSurfRawDerivGrade net t g z0 ≤ 0 := by
  rw [SurvSurfNetwork.isNonneg_iff, SurvSurfLayerParams.isNonneg_iff] at hnet
  rcases hnet with ⟨hhidden, _, hγ, hmT, hmG, hA⟩
  rw [survSurfRawDerivGrade_def]
  have hh :
      survSurfHDerivGrade net.outLayer.mTime net.outLayer.cTime
        net.outLayer.mGrade net.outLayer.cGrade t g 0 ≤ 0 :=
    survSurfHDerivGrade_nonpos _ _ _ _ ht g 0 (hmT 0) (hmG 0)
  have hsum :
      ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivGrade net.hidden t g z0 j ≤ 0 :=
    Finset.sum_nonpos (fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hA 0 j) (survSurfHiddenDerivGrade_nonpos hhidden ht g z0 j))
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hγ 0) hh) hsum

/-- For any SurvSurf network satisfying the non-negativity constraints `net.IsNonneg` and any
monitoring time $t \ge 0$, the raw network output satisfies
$\frac{\partial M_{\mathrm{raw}}}{\partial g}(t, g, z_0) \le 0$ for all $g \in \mathbb{R}$ and
$z_0 \in \mathbb{R}^{d_0}$. -/
theorem deriv_survSurfRawOutput_grade_nonpos {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) (z0 : Fin d0 → ℝ) :
    deriv (fun γ ↦ survSurfRawOutput net t γ z0) g ≤ 0 := by
  rw [(hasDerivAt_survSurfRawOutput_grade net t g z0).deriv]
  exact survSurfRawDerivGrade_nonpos hnet ht g z0

/-- For any SurvSurf network satisfying `net.IsNonneg` and any monitoring time $t \ge 0$, the raw
network output $g \mapsto M_{\mathrm{raw}}(t, g, z_0)$ is antitone (monotonically non-increasing)
in the severity grade $g$. -/
theorem survSurfRawOutput_anti_grade {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    {t : ℝ} (ht : 0 ≤ t) (z0 : Fin d0 → ℝ) :
    Antitone (fun γ ↦ survSurfRawOutput net t γ z0) :=
  antitone_of_deriv_nonpos
    (fun γ ↦ (hasDerivAt_survSurfRawOutput_grade net t γ z0).differentiableAt)
    (fun γ ↦ deriv_survSurfRawOutput_grade_nonpos hnet ht γ z0)

/-! ### Combined Monotonicity Guarantees for $M$ and $\widehat{\mathrm{CIF}}$ -/

/-- The baseline-centered network output $t \mapsto M(t, g, z_0)$ has derivative
`survSurfRawDerivTime net t g z0` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_survSurfCenteredOutput_time {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun τ ↦ survSurfCenteredOutput net τ g z0)
      (survSurfRawDerivTime net t g z0) t := by
  have hfun :
      (fun τ ↦ survSurfCenteredOutput net τ g z0) =
        fun τ ↦ survSurfRawOutput net τ g z0 - survSurfRawOutput net 0 g z0 := by
    ext τ
    exact survSurfCenteredOutput_def net τ g z0
  rw [hfun]
  exact (hasDerivAt_survSurfRawOutput_time net t g z0).sub_const (survSurfRawOutput net 0 g z0)

/-- The baseline-centered network output $g \mapsto M(t, g, z_0)$ has derivative
`survSurfRawDerivGrade net t g z0` at every $g \in \mathbb{R}$. -/
theorem hasDerivAt_survSurfCenteredOutput_grade {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun γ ↦ survSurfCenteredOutput net t γ z0)
      (survSurfRawDerivGrade net t g z0) g := by
  have hfun :
      (fun γ ↦ survSurfCenteredOutput net t γ z0) =
        fun γ ↦ survSurfRawOutput net t γ z0 - survSurfRawBaseline net z0 := by
    ext γ
    rw [survSurfCenteredOutput_def, survSurfRawOutput_zero_eq_baseline]
  rw [hfun]
  exact (hasDerivAt_survSurfRawOutput_grade net t g z0).sub_const (survSurfRawBaseline net z0)

/-- For any non-negative SurvSurf network, the time partial derivative of the baseline-centered
output satisfies $\frac{\partial M}{\partial t}(t, g, z_0) \ge 0$. -/
theorem deriv_survSurfCenteredOutput_time_nonneg {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) (t g : ℝ) (z0 : Fin d0 → ℝ) :
    0 ≤ deriv (fun τ ↦ survSurfCenteredOutput net τ g z0) t := by
  rw [deriv_survSurfCenteredOutput_time_eq]
  exact deriv_survSurfRawOutput_time_nonneg hnet t g z0

/-- For any non-negative SurvSurf network and $t \ge 0$, the grade partial derivative of the
baseline-centered output satisfies $\frac{\partial M}{\partial g}(t, g, z_0) \le 0$. -/
theorem deriv_survSurfCenteredOutput_grade_nonpos {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) (z0 : Fin d0 → ℝ) :
    deriv (fun γ ↦ survSurfCenteredOutput net t γ z0) g ≤ 0 := by
  rw [deriv_survSurfCenteredOutput_grade_eq]
  exact deriv_survSurfRawOutput_grade_nonpos hnet ht g z0

/-- For any SurvSurf network satisfying `net.IsNonneg` and any monitoring time $t \ge 0$, the
baseline-centered network output $M(t, g, z_0)$ simultaneously satisfies
$\frac{\partial M}{\partial t}(t, g, z_0) \ge 0$ and
$\frac{\partial M}{\partial g}(t, g, z_0) \le 0$. -/
theorem deriv_survSurfCenteredOutput_time_nonneg_and_grade_nonpos {d0 : ℕ}
    {net : SurvSurfNetwork d0} (hnet : net.IsNonneg) {t : ℝ} (ht : 0 ≤ t) (g : ℝ)
    (z0 : Fin d0 → ℝ) :
    0 ≤ deriv (fun τ ↦ survSurfCenteredOutput net τ g z0) t ∧
      deriv (fun γ ↦ survSurfCenteredOutput net t γ z0) g ≤ 0 :=
  ⟨deriv_survSurfCenteredOutput_time_nonneg hnet t g z0,
    deriv_survSurfCenteredOutput_grade_nonpos hnet ht g z0⟩

/-- For any non-negative SurvSurf network, the baseline-centered output
$t \mapsto M(t, g, z_0)$ is monotone non-decreasing in time $t$. -/
theorem survSurfCenteredOutput_mono_time {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) (g : ℝ) (z0 : Fin d0 → ℝ) :
    Monotone (fun τ ↦ survSurfCenteredOutput net τ g z0) := by
  intro t₁ t₂ ht
  dsimp only
  rw [survSurfCenteredOutput_def, survSurfCenteredOutput_def]
  exact sub_le_sub_right (survSurfRawOutput_mono_time hnet g z0 ht) _

/-- For any non-negative SurvSurf network and $t \ge 0$, the baseline-centered output is
non-negative: $M(t, g, z_0) \ge 0$. -/
theorem survSurfCenteredOutput_nonneg {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) (z0 : Fin d0 → ℝ) :
    0 ≤ survSurfCenteredOutput net t g z0 := by
  rw [← survSurfCenteredOutput_zero_time net g z0]
  exact survSurfCenteredOutput_mono_time hnet g z0 ht

/-- For any non-negative SurvSurf network and $t \ge 0$, the baseline-centered output
$g \mapsto M(t, g, z_0)$ is antitone in the severity grade $g$. -/
theorem survSurfCenteredOutput_anti_grade {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) {t : ℝ} (ht : 0 ≤ t) (z0 : Fin d0 → ℝ) :
    Antitone (fun γ ↦ survSurfCenteredOutput net t γ z0) := by
  intro g₁ g₂ hg
  dsimp only
  rw [survSurfCenteredOutput_def, survSurfCenteredOutput_def,
    survSurfRawOutput_zero_eq_of_grade net g₂ g₁ z0]
  exact sub_le_sub_right (survSurfRawOutput_anti_grade hnet ht z0 hg) _

/-- The predicted cumulative incidence function $t \mapsto \widehat{\mathrm{CIF}}(t, g, z_0)$ is
differentiable in time $t$ with derivative
$\mathrm{sech}^2(M(t, g, z_0)) \cdot \frac{\partial M}{\partial t}(t, g, z_0)$. -/
theorem hasDerivAt_survSurfCIF_time {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun τ ↦ survSurfCIF net τ g z0)
      (Real.sech (survSurfCenteredOutput net t g z0) ^ 2 *
        survSurfRawDerivTime net t g z0) t := by
  have hfun :
      (fun τ ↦ survSurfCIF net τ g z0) =
        fun τ ↦ Real.tanh (survSurfCenteredOutput net τ g z0) := by
    ext τ
    exact survSurfCIF_def net τ g z0
  rw [hfun]
  exact (hasDerivAt_survSurfCenteredOutput_time net t g z0).tanh

/-- The predicted cumulative incidence function $g \mapsto \widehat{\mathrm{CIF}}(t, g, z_0)$ is
differentiable in severity grade $g$ with derivative
$\mathrm{sech}^2(M(t, g, z_0)) \cdot \frac{\partial M}{\partial g}(t, g, z_0)$. -/
theorem hasDerivAt_survSurfCIF_grade {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ)
    (z0 : Fin d0 → ℝ) :
    HasDerivAt (fun γ ↦ survSurfCIF net t γ z0)
      (Real.sech (survSurfCenteredOutput net t g z0) ^ 2 *
        survSurfRawDerivGrade net t g z0) g := by
  have hfun :
      (fun γ ↦ survSurfCIF net t γ z0) =
        fun γ ↦ Real.tanh (survSurfCenteredOutput net t γ z0) := by
    ext γ
    exact survSurfCIF_def net t γ z0
  rw [hfun]
  exact (hasDerivAt_survSurfCenteredOutput_grade net t g z0).tanh

/-- For any non-negative SurvSurf network, the time partial derivative of the predicted cumulative
incidence function is non-negative:
$\frac{\partial \widehat{\mathrm{CIF}}}{\partial t}(t, g, z_0) \ge 0$. -/
theorem deriv_survSurfCIF_time_nonneg {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    (t g : ℝ) (z0 : Fin d0 → ℝ) :
    0 ≤ deriv (fun τ ↦ survSurfCIF net τ g z0) t := by
  rw [(hasDerivAt_survSurfCIF_time net t g z0).deriv]
  exact mul_nonneg (le_of_lt (Real.sech_sq_pos _)) (survSurfRawDerivTime_nonneg hnet t g z0)

/-- For any non-negative SurvSurf network and $t \ge 0$, the grade partial derivative of the
predicted cumulative incidence function is non-positive:
$\frac{\partial \widehat{\mathrm{CIF}}}{\partial g}(t, g, z_0) \le 0$. -/
theorem deriv_survSurfCIF_grade_nonpos {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    {t : ℝ} (ht : 0 ≤ t) (g : ℝ) (z0 : Fin d0 → ℝ) :
    deriv (fun γ ↦ survSurfCIF net t γ z0) g ≤ 0 := by
  rw [(hasDerivAt_survSurfCIF_grade net t g z0).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.sech_sq_pos _))
    (survSurfRawDerivGrade_nonpos hnet ht g z0)

/-- For any non-negative SurvSurf network and $t \ge 0$, the predicted cumulative incidence
function is non-negative: $0 \le \widehat{\mathrm{CIF}}(t, g, z_0)$. -/
theorem survSurfCIF_nonneg {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    {t : ℝ} (ht : 0 ≤ t) (g : ℝ) (z0 : Fin d0 → ℝ) :
    0 ≤ survSurfCIF net t g z0 := by
  rw [survSurfCIF_def]
  exact Real.tanh_nonneg_iff.mpr (survSurfCenteredOutput_nonneg hnet ht g z0)

/-- For every monitoring time $t \in \mathbb{R}$, severity grade $g \in \mathbb{R}$, and feature
vector $z_0 \in \mathbb{R}^{d_0}$, the predicted cumulative incidence function is strictly less
than $1$: $\widehat{\mathrm{CIF}}(t, g, z_0) < 1$. -/
theorem survSurfCIF_lt_one {d0 : ℕ} (net : SurvSurfNetwork d0) (t g : ℝ) (z0 : Fin d0 → ℝ) :
    survSurfCIF net t g z0 < 1 := by
  rw [survSurfCIF_def]
  exact (Real.tanh_mem_Ioo _).2

/-- For any non-negative SurvSurf network, the predicted cumulative incidence function
$t \mapsto \widehat{\mathrm{CIF}}(t, g, z_0)$ is monotonically non-decreasing in time $t$. -/
theorem survSurfCIF_mono_time {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    (g : ℝ) (z0 : Fin d0 → ℝ) :
    Monotone (fun τ ↦ survSurfCIF net τ g z0) := by
  intro t₁ t₂ ht
  dsimp only
  rw [survSurfCIF_def, survSurfCIF_def]
  exact Real.monotone_tanh (survSurfCenteredOutput_mono_time hnet g z0 ht)

/-- For any non-negative SurvSurf network and monitoring time $t \ge 0$, the predicted cumulative
incidence function $g \mapsto \widehat{\mathrm{CIF}}(t, g, z_0)$ is antitone (monotonically
non-increasing) in the severity grade $g$. -/
theorem survSurfCIF_anti_grade {d0 : ℕ} {net : SurvSurfNetwork d0} (hnet : net.IsNonneg)
    {t : ℝ} (ht : 0 ≤ t) (z0 : Fin d0 → ℝ) :
    Antitone (fun γ ↦ survSurfCIF net t γ z0) := by
  intro g₁ g₂ hg
  dsimp only
  rw [survSurfCIF_def, survSurfCIF_def]
  exact Real.monotone_tanh (survSurfCenteredOutput_anti_grade hnet ht z0 hg)

/-! ### Strict Monotonicity and Non-Vacuity Guarantees -/

/-- Whenever a non-negative SurvSurf network has a strictly positive direct time slope
$\alpha_{k_{\max}, 0} > 0$ in its output layer, its time derivative is strictly positive
everywhere, so $0 < \widehat{\mathrm{CIF}}(t, g, z_0) < 1$ for all $t > 0$. -/
theorem survSurfCIF_pos_of_outLayer_alpha_pos {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) (hα : 0 < net.outLayer.alpha 0) {t : ℝ} (ht : 0 < t)
    (g : ℝ) (z0 : Fin d0 → ℝ) :
    0 < survSurfCIF net t g z0 ∧ survSurfCIF net t g z0 < 1 := by
  have hderiv_pos : ∀ τ : ℝ, 0 < deriv (fun s ↦ survSurfRawOutput net s g z0) τ := by
    intro τ
    rw [(hasDerivAt_survSurfRawOutput_time net τ g z0).deriv, survSurfRawDerivTime_def]
    rw [SurvSurfNetwork.isNonneg_iff, SurvSurfLayerParams.isNonneg_iff] at hnet
    rcases hnet with ⟨hhidden, _, hγ, hmT, _, hA⟩
    have hh :
        0 ≤ survSurfHDerivTime net.outLayer.mTime net.outLayer.cTime
          net.outLayer.mGrade net.outLayer.cGrade τ g 0 :=
      survSurfHDerivTime_nonneg _ _ _ _ τ g 0 (hmT 0)
    have hsum :
        0 ≤ ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivTime net.hidden τ g z0 j :=
      Finset.sum_nonneg (fun j _ ↦
        mul_nonneg (hA 0 j) (survSurfHiddenDerivTime_nonneg hhidden τ g z0 j))
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hα (mul_nonneg (hγ 0) hh)) hsum
  have hstrict : StrictMono (fun s ↦ survSurfRawOutput net s g z0) :=
    strictMono_of_deriv_pos hderiv_pos
  have hM : 0 < survSurfCenteredOutput net t g z0 := by
    rw [survSurfCenteredOutput_def]
    exact sub_pos.mpr (hstrict ht)
  refine ⟨?_, survSurfCIF_lt_one net t g z0⟩
  rw [survSurfCIF_def]
  exact Real.tanh_pos_of_pos hM

/-- Whenever a non-negative SurvSurf network has strictly positive output-layer interaction
parameters $\gamma_{k_{\max}, 0} > 0$, $M_{k_{\max}, 0}^{\mathrm{time}} > 0$, and
$M_{k_{\max}, 0}^{\mathrm{grade}} > 0$, the predicted cumulative incidence function
$g \mapsto \widehat{\mathrm{CIF}}(t, g, z_0)$ is strictly antitone for every $t > 0$. -/
theorem survSurfCIF_strictAnti_grade_of_outLayer_pos {d0 : ℕ} {net : SurvSurfNetwork d0}
    (hnet : net.IsNonneg) (hγ : 0 < net.outLayer.gamma 0)
    (hmT : 0 < net.outLayer.mTime 0) (hmG : 0 < net.outLayer.mGrade 0)
    {t : ℝ} (ht : 0 < t) (z0 : Fin d0 → ℝ) :
    StrictAnti (fun γ ↦ survSurfCIF net t γ z0) := by
  have hderiv_neg : ∀ γ : ℝ, deriv (fun s ↦ survSurfCenteredOutput net t s z0) γ < 0 := by
    intro γ
    rw [(hasDerivAt_survSurfCenteredOutput_grade net t γ z0).deriv, survSurfRawDerivGrade_def]
    rw [SurvSurfNetwork.isNonneg_iff, SurvSurfLayerParams.isNonneg_iff] at hnet
    rcases hnet with ⟨hhidden, _, _, _, _, hA⟩
    have hh :
        survSurfHDerivGrade net.outLayer.mTime net.outLayer.cTime
          net.outLayer.mGrade net.outLayer.cGrade t γ 0 < 0 :=
      survSurfHDerivGrade_neg _ _ _ _ ht γ 0 hmT hmG
    have hsum :
        ∑ j, net.outLayer.weightA 0 j * survSurfHiddenDerivGrade net.hidden t γ z0 j ≤ 0 :=
      Finset.sum_nonpos (fun j _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hA 0 j)
          (survSurfHiddenDerivGrade_nonpos hhidden (le_of_lt ht) γ z0 j))
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hγ hh) hsum
  have hstrictM : StrictAnti (fun s ↦ survSurfCenteredOutput net t s z0) :=
    strictAnti_of_deriv_neg hderiv_neg
  intro g₁ g₂ hg
  dsimp only
  rw [survSurfCIF_def, survSurfCIF_def]
  exact Real.strictMono_tanh (hstrictM hg)

/-! ### Concrete 4-Layer Benchmark SurvSurf Architectures -/

/-- Constructs a 4-layer SurvSurf network ($d_0 \xrightarrow{\tanh} d_{\mathrm{hidden}}
\xrightarrow{\tanh} d_{\mathrm{hidden}} \xrightarrow{\tanh} d_{\mathrm{hidden}}
\xrightarrow{I} 1$) from three hidden layers `L1`, `L2`, `L3` of width `dHidden` and a final
scalar identity output layer `L4`. -/
def survSurfFourLayerNetwork {d0 dHidden : ℕ}
    (L1 : SurvSurfLayerParams d0 dHidden d0)
    (L2 L3 : SurvSurfLayerParams dHidden dHidden d0)
    (L4 : SurvSurfLayerParams dHidden 1 d0) : SurvSurfNetwork d0 :=
  ⟨dHidden, .snoc (.snoc (.snoc .nil L1) L2) L3, L4⟩

/-- Every network constructed by `survSurfFourLayerNetwork` has depth $4$. -/
@[simp]
theorem survSurfFourLayerNetwork_depth {d0 dHidden : ℕ}
    (L1 : SurvSurfLayerParams d0 dHidden d0)
    (L2 L3 : SurvSurfLayerParams dHidden dHidden d0)
    (L4 : SurvSurfLayerParams dHidden 1 d0) :
    (survSurfFourLayerNetwork L1 L2 L3 L4).depth = 4 := by
  simp [survSurfFourLayerNetwork, SurvSurfNetwork.depth_def]

/-- Canonical non-degenerate SurvSurf layer with unit positive weights $\alpha_k = 1$,
$\gamma_k = 1$, $M_k^{\mathrm{time}} = 1$, $M_k^{\mathrm{grade}} = 1$, and $A_k = 1$. -/
def survSurfUnitLayer (dPrev dCurr d0 : ℕ) : SurvSurfLayerParams dPrev dCurr d0 where
  alpha := fun _ ↦ 1
  gamma := fun _ ↦ 1
  mTime := fun _ ↦ 1
  cTime := fun _ ↦ 0
  mGrade := fun _ ↦ 1
  cGrade := fun _ ↦ 0
  weightA := fun _ _ ↦ 1
  beta := fun _ ↦ 0
  weightC := fun _ _ ↦ 1
  weightB := fun _ _ ↦ 1
  cZ0 := fun _ ↦ 0

/-- The canonical unit layer `survSurfUnitLayer` satisfies the SurvSurf non-negativity
constraints `SurvSurfLayerParams.IsNonneg`. -/
theorem survSurfUnitLayer_isNonneg (dPrev dCurr d0 : ℕ) :
    (survSurfUnitLayer dPrev dCurr d0).IsNonneg := by
  rw [SurvSurfLayerParams.isNonneg_iff]
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
    fun _ ↦ zero_le_one, fun _ _ ↦ zero_le_one⟩

/-- Concrete 4-layer SurvSurf network with 32 input predictors and 32 units in each hidden layer
($32 \xrightarrow{\tanh} 32 \xrightarrow{\tanh} 32 \xrightarrow{\tanh} 32 \xrightarrow{I} 1$),
matching the `Sim-Main` and `Sim-LackProg` architecture specification. -/
def survSurfSimFourLayerNet : SurvSurfNetwork 32 :=
  survSurfFourLayerNetwork
    (survSurfUnitLayer 32 32 32)
    (survSurfUnitLayer 32 32 32)
    (survSurfUnitLayer 32 32 32)
    (survSurfUnitLayer 32 1 32)

/-- The simulated-benchmark 4-layer network `survSurfSimFourLayerNet` has depth $4$. -/
@[simp]
theorem survSurfSimFourLayerNet_depth : survSurfSimFourLayerNet.depth = 4 :=
  survSurfFourLayerNetwork_depth _ _ _ _

/-- The simulated-benchmark 4-layer network `survSurfSimFourLayerNet` satisfies all SurvSurf
non-negativity constraints. -/
theorem survSurfSimFourLayerNet_isNonneg : survSurfSimFourLayerNet.IsNonneg := by
  simp only [survSurfSimFourLayerNet, survSurfFourLayerNetwork, SurvSurfNetwork.isNonneg_iff,
    SurvSurfHiddenStack.isNonneg_snoc, SurvSurfHiddenStack.isNonneg_nil,
    survSurfUnitLayer_isNonneg, and_self]

/-- Concrete 4-layer SurvSurf network with 52 input predictors and 64 units in each hidden layer
($52 \xrightarrow{\tanh} 64 \xrightarrow{\tanh} 64 \xrightarrow{\tanh} 64 \xrightarrow{I} 1$),
matching the `RW-TRAE` and `RW-Property` real-world benchmark architecture specification. -/
def survSurfRealWorldFourLayerNet : SurvSurfNetwork 52 :=
  survSurfFourLayerNetwork
    (survSurfUnitLayer 52 64 52)
    (survSurfUnitLayer 64 64 52)
    (survSurfUnitLayer 64 64 52)
    (survSurfUnitLayer 64 1 52)

/-- The real-world-benchmark 4-layer network `survSurfRealWorldFourLayerNet` has depth $4$. -/
@[simp]
theorem survSurfRealWorldFourLayerNet_depth : survSurfRealWorldFourLayerNet.depth = 4 :=
  survSurfFourLayerNetwork_depth _ _ _ _

/-- The real-world-benchmark 4-layer network `survSurfRealWorldFourLayerNet` satisfies all SurvSurf
non-negativity constraints. -/
theorem survSurfRealWorldFourLayerNet_isNonneg : survSurfRealWorldFourLayerNet.IsNonneg := by
  simp only [survSurfRealWorldFourLayerNet, survSurfFourLayerNetwork, SurvSurfNetwork.isNonneg_iff,
    SurvSurfHiddenStack.isNonneg_snoc, SurvSurfHiddenStack.isNonneg_nil,
    survSurfUnitLayer_isNonneg, and_self]

/-- Full monotonicity, baseline, strict positivity, and strict grade antitonicity guarantees for
the 4-layer 32-predictor, 32-hidden-unit benchmark SurvSurf network `survSurfSimFourLayerNet`. -/
theorem survSurfSimFourLayerNet_cif_guarantees (g : ℝ) (z0 : Fin 32 → ℝ) :
    survSurfSimFourLayerNet.depth = 4 ∧
      survSurfCIF survSurfSimFourLayerNet 0 g z0 = 0 ∧
      Monotone (fun τ ↦ survSurfCIF survSurfSimFourLayerNet τ g z0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → Antitone (fun γ ↦ survSurfCIF survSurfSimFourLayerNet t γ z0)) ∧
      (∀ ⦃t : ℝ⦄, 0 < t →
        0 < survSurfCIF survSurfSimFourLayerNet t g z0 ∧
          survSurfCIF survSurfSimFourLayerNet t g z0 < 1) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → StrictAnti (fun γ ↦ survSurfCIF survSurfSimFourLayerNet t γ z0)) := by
  refine ⟨survSurfSimFourLayerNet_depth, survSurfCIF_zero_time _ g z0,
    survSurfCIF_mono_time survSurfSimFourLayerNet_isNonneg g z0,
    fun _ ht ↦ survSurfCIF_anti_grade survSurfSimFourLayerNet_isNonneg ht z0,
    fun _ ht ↦ survSurfCIF_pos_of_outLayer_alpha_pos survSurfSimFourLayerNet_isNonneg
      zero_lt_one ht g z0,
    fun _ ht ↦ survSurfCIF_strictAnti_grade_of_outLayer_pos survSurfSimFourLayerNet_isNonneg
      zero_lt_one zero_lt_one zero_lt_one ht z0⟩

/-- Full monotonicity, baseline, strict positivity, and strict grade antitonicity guarantees for
the 4-layer 52-predictor, 64-hidden-unit benchmark SurvSurf network
`survSurfRealWorldFourLayerNet`. -/
theorem survSurfRealWorldFourLayerNet_cif_guarantees (g : ℝ) (z0 : Fin 52 → ℝ) :
    survSurfRealWorldFourLayerNet.depth = 4 ∧
      survSurfCIF survSurfRealWorldFourLayerNet 0 g z0 = 0 ∧
      Monotone (fun τ ↦ survSurfCIF survSurfRealWorldFourLayerNet τ g z0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → Antitone (fun γ ↦ survSurfCIF survSurfRealWorldFourLayerNet t γ z0)) ∧
      (∀ ⦃t : ℝ⦄, 0 < t →
        0 < survSurfCIF survSurfRealWorldFourLayerNet t g z0 ∧
          survSurfCIF survSurfRealWorldFourLayerNet t g z0 < 1) ∧
      (∀ ⦃t : ℝ⦄, 0 < t →
        StrictAnti (fun γ ↦ survSurfCIF survSurfRealWorldFourLayerNet t γ z0)) := by
  refine ⟨survSurfRealWorldFourLayerNet_depth, survSurfCIF_zero_time _ g z0,
    survSurfCIF_mono_time survSurfRealWorldFourLayerNet_isNonneg g z0,
    fun _ ht ↦ survSurfCIF_anti_grade survSurfRealWorldFourLayerNet_isNonneg ht z0,
    fun _ ht ↦ survSurfCIF_pos_of_outLayer_alpha_pos survSurfRealWorldFourLayerNet_isNonneg
      zero_lt_one ht g z0,
    fun _ ht ↦ survSurfCIF_strictAnti_grade_of_outLayer_pos survSurfRealWorldFourLayerNet_isNonneg
      zero_lt_one zero_lt_one zero_lt_one ht z0⟩

end Papers.arxiv_2504_04997
