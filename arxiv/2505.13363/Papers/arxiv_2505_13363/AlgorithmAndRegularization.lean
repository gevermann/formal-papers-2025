module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf
   Metzler, Diego Krapf, "Heterogeneous diffusion in an harmonic potential: the role of the
   interpretation", arXiv:2505.13363 (v1), https://arxiv.org/abs/2505.13363. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_13363.ConstantTemperatureOU
public import Papers.arxiv_2505_13363.GeneralHeterogeneousOU

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalised Heun Scheme and Smooth Diffusivity Regularization

Formalizes Appendix B (`\label{ap:mHeun}`, lines 806–850, Eqs. (B.1)–(B.5)) and Appendix C
(`\label{ap:continuity}`, lines 855–902, Eqs. (C.1)–(C.3)) of `arXiv:2505.13363v1` under
standard Lean axioms.

## Main declarations

- `eulerPredictorStep`, `standardHeunStep`, `generalisedHeunStep`, `hanggiKlimontovichStep`:
  one-step updates of the Euler predictor (Eq. (B.2), `\label{eq:euler}`), standard Stratonovich
  Heun scheme (Eq. (B.3)), $\alpha$-parametrised generalised Heun predictor–corrector scheme
  (Eq. (B.4)), and Hänggi–Klimontovich predictor–corrector scheme (Eq. (B.5)).
- `generalisedHeunStep_zero`, `generalisedHeunStep_half`, `generalisedHeunStep_one`,
  `generalisedHeunStep_eq_affine`, `generalisedHeunStep_const_coeff`: exact algebraic reductions at
  $\alpha = 0$ (Itô), $\alpha = 1/2$ (Stratonovich), $\alpha = 1$ (Hänggi–Klimontovich), affine
  interpolation between Itô and Hänggi–Klimontovich steps, and $\alpha$-independence for constant
  coefficients.
- `generalisedHeunTrajectory`, `generalisedHeunTrajectory_zero_alpha`,
  `generalisedHeunTrajectory_half_alpha`, `generalisedHeunTrajectory_one_alpha`: iterated $n$-step
  trajectory $X_0, X_1, \dots, X_n$ driven by noise increments $\xi_i$ on $t_i = t_0 + i\,\Delta t$,
  reducing pathwise at $\alpha \in \{0, 1/2, 1\}$ to the Euler, standard Heun, and
  Hänggi–Klimontovich trajectories.
- `heavisideStep`, `logisticStep`, `smoothDiffusivity`: Heaviside step function $U(x)$, logistic
  regularization $\mathcal{U}(x) = (1 + \exp(-kx))^{-1}$ (Eq. (C.2)), and smooth diffusivity
  $D(x) = (D_+ - D_-)\mathcal{U}(x) + D_-$ (Eq. (C.3), `\label{eq:cont_D}`).
- `piecewiseDiffusivity_eq_heaviside`, `logisticStep_pos`, `logisticStep_lt_one`,
  `logisticStep_zero`, `smoothDiffusivity_pos`, `contDiff_smoothDiffusivity`,
  `tendsto_logisticStep_pos`, `tendsto_logisticStep_neg`, `tendsto_smoothDiffusivity_pos`,
  `tendsto_smoothDiffusivity_neg`: Heaviside identity for `piecewiseDiffusivity`, strict positivity,
  $C^\infty$ smoothness, and sharp-interface convergence as $k \to \infty$.
- `continuous_generalHeteroStationaryPdf_smooth`,
  `continuous_constTempGeneralStationaryPdf_smooth`, `piecewiseStationaryDensity_jump_at_zero`:
  global continuity of `generalHeteroStationaryPdf` and `constTempGeneralStationaryPdf` for the
  smooth logistic diffusivity $D(x)$, contrasted with the interface jump for
  `piecewiseDiffusivity` whenever $\alpha \neq 1$ and $D_- \neq D_+$.

## Source correspondence

- `adrian_ou.tex` Appendix B (lines 806–850): `\label{ap:mHeun}`, `\label{eq:euler}`.
- `adrian_ou.tex` Appendix C (lines 855–902): `\label{ap:continuity}`, `\label{eq:cont_D}`.
-/

@[expose] public section

namespace Papers.arxiv_2505_13363

noncomputable section

open Filter Topology MeasureTheory

/-! ### Appendix B: Generalised Heun Predictor–Corrector Scheme -/

/-- Euler predictor step $\overline{X}_{i+1} = X_i + f(X_i, t_i)\Delta t + g(X_i, t_i)\xi_i$
for an SDE $dX(t) = f[X(t), t]\,dt + g[X(t), t]\,dB(t)$ (Eq. (B.2), `\label{eq:euler}`). -/
def eulerPredictorStep (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) : ℝ :=
  x + f x t * dt + g x t * ξ

lemma eulerPredictorStep_def (f g : ℝ → ℝ → ℝ) :
    eulerPredictorStep f g = fun dt x t ξ ↦ x + f x t * dt + g x t * ξ :=
  rfl

@[simp]
lemma eulerPredictorStep_apply (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) :
    eulerPredictorStep f g dt x t ξ = x + f x t * dt + g x t * ξ :=
  rfl

/-- Standard Heun predictor–corrector step for the Stratonovich ($\alpha = 1/2$) interpretation
(Eq. (B.3), lines 825–828). -/
def standardHeunStep (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) : ℝ :=
  let xPred := eulerPredictorStep f g dt x t ξ
  x + (1 / 2) * (f x t + f xPred (t + dt)) * dt +
    (1 / 2) * (g x t + g xPred (t + dt)) * ξ

lemma standardHeunStep_def (f g : ℝ → ℝ → ℝ) :
    standardHeunStep f g = fun dt x t ξ ↦
      let xPred := eulerPredictorStep f g dt x t ξ
      x + (1 / 2) * (f x t + f xPred (t + dt)) * dt +
        (1 / 2) * (g x t + g xPred (t + dt)) * ξ :=
  rfl

@[simp]
lemma standardHeunStep_apply (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) :
    standardHeunStep f g dt x t ξ =
      let xPred := eulerPredictorStep f g dt x t ξ
      x + (1 / 2) * (f x t + f xPred (t + dt)) * dt +
        (1 / 2) * (g x t + g xPred (t + dt)) * ξ :=
  rfl

/-- Modified (generalised) Heun predictor–corrector step parametrised by the stochastic
interpretation weight $\alpha \in [0, 1]$ (Eq. (B.4), lines 837–840). -/
def generalisedHeunStep (f g : ℝ → ℝ → ℝ) (α dt x t ξ : ℝ) : ℝ :=
  let xPred := eulerPredictorStep f g dt x t ξ
  x + (f x t + α * (f xPred (t + dt) - f x t)) * dt +
    (g x t + α * (g xPred (t + dt) - g x t)) * ξ

lemma generalisedHeunStep_def (f g : ℝ → ℝ → ℝ) :
    generalisedHeunStep f g = fun α dt x t ξ ↦
      let xPred := eulerPredictorStep f g dt x t ξ
      x + (f x t + α * (f xPred (t + dt) - f x t)) * dt +
        (g x t + α * (g xPred (t + dt) - g x t)) * ξ :=
  rfl

@[simp]
lemma generalisedHeunStep_apply (f g : ℝ → ℝ → ℝ) (α dt x t ξ : ℝ) :
    generalisedHeunStep f g α dt x t ξ =
      let xPred := eulerPredictorStep f g dt x t ξ
      x + (f x t + α * (f xPred (t + dt) - f x t)) * dt +
        (g x t + α * (g xPred (t + dt) - g x t)) * ξ :=
  rfl

/-- Hänggi–Klimontovich ($\alpha = 1$) predictor–corrector step evaluating drift and noise at the
Euler predictor $\overline{X}_{i+1}$ (Eq. (B.5), lines 847–849). -/
def hanggiKlimontovichStep (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) : ℝ :=
  let xPred := eulerPredictorStep f g dt x t ξ
  x + f xPred (t + dt) * dt + g xPred (t + dt) * ξ

lemma hanggiKlimontovichStep_def (f g : ℝ → ℝ → ℝ) :
    hanggiKlimontovichStep f g = fun dt x t ξ ↦
      let xPred := eulerPredictorStep f g dt x t ξ
      x + f xPred (t + dt) * dt + g xPred (t + dt) * ξ :=
  rfl

@[simp]
lemma hanggiKlimontovichStep_apply (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) :
    hanggiKlimontovichStep f g dt x t ξ =
      let xPred := eulerPredictorStep f g dt x t ξ
      x + f xPred (t + dt) * dt + g xPred (t + dt) * ξ :=
  rfl

/-- At $\alpha = 0$ (Itô interpretation), the generalised Heun step reduces to the standard Euler
predictor scheme (Appendix B, lines 842–844). -/
theorem generalisedHeunStep_zero (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) :
    generalisedHeunStep f g 0 dt x t ξ = eulerPredictorStep f g dt x t ξ := by
  simp

/-- At $\alpha = 1/2$ (Stratonovich interpretation), the generalised Heun step reduces to the
standard Heun algorithm (Appendix B, lines 844–845). -/
theorem generalisedHeunStep_half (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) :
    generalisedHeunStep f g (1 / 2) dt x t ξ = standardHeunStep f g dt x t ξ := by
  rw [generalisedHeunStep_apply, standardHeunStep_apply]
  ring

/-- At $\alpha = 1$ (Hänggi–Klimontovich interpretation), the generalised Heun step reduces to the
post-point predictor–corrector update (Eq. (B.5), lines 845–849). -/
theorem generalisedHeunStep_one (f g : ℝ → ℝ → ℝ) (dt x t ξ : ℝ) :
    generalisedHeunStep f g 1 dt x t ξ = hanggiKlimontovichStep f g dt x t ξ := by
  rw [generalisedHeunStep_apply, hanggiKlimontovichStep_apply]
  ring

/-- For every $\alpha \in \mathbb{R}$, the generalised Heun step is the affine combination
$(1 - \alpha)\,\mathrm{Euler} + \alpha\,\mathrm{HK}$ of the Itô and Hänggi–Klimontovich steps. -/
theorem generalisedHeunStep_eq_affine (f g : ℝ → ℝ → ℝ) (α dt x t ξ : ℝ) :
    generalisedHeunStep f g α dt x t ξ =
      (1 - α) * eulerPredictorStep f g dt x t ξ +
        α * hanggiKlimontovichStep f g dt x t ξ := by
  rw [generalisedHeunStep_apply, hanggiKlimontovichStep_apply, eulerPredictorStep_apply]
  ring

/-- When the drift $f(x, t) \equiv f_0$ and noise amplitude $g(x, t) \equiv g_0$ are constant, the
generalised Heun step coincides with the exact Euler increment $x + f_0\,\Delta t + g_0\,\xi$ and
is independent of the interpretation parameter $\alpha$. -/
theorem generalisedHeunStep_const_coeff (f₀ g₀ α dt x t ξ : ℝ) :
    generalisedHeunStep (fun _ _ ↦ f₀) (fun _ _ ↦ g₀) α dt x t ξ =
      x + f₀ * dt + g₀ * ξ := by
  rw [generalisedHeunStep_apply]
  ring

/-- Independence of `generalisedHeunStep` from $\alpha_1, \alpha_2$ for constant coefficients. -/
theorem generalisedHeunStep_const_coeff_independent (f₀ g₀ α₁ α₂ dt x t ξ : ℝ) :
    generalisedHeunStep (fun _ _ ↦ f₀) (fun _ _ ↦ g₀) α₁ dt x t ξ =
      generalisedHeunStep (fun _ _ ↦ f₀) (fun _ _ ↦ g₀) α₂ dt x t ξ := by
  rw [generalisedHeunStep_const_coeff, generalisedHeunStep_const_coeff]

/-- Iterated $n$-step discrete trajectory $X_n$ generated by the generalised Heun scheme starting at
$(x_0, t_0)$ on time grid $t_i = t_0 + i\,\Delta t$ with noise sequence $\xi : \mathbb{N} \to
\mathbb{R}$ (Appendix B, lines 821–841). -/
def generalisedHeunTrajectory (f g : ℝ → ℝ → ℝ) (α dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    generalisedHeunStep f g α dt (generalisedHeunTrajectory f g α dt x₀ t₀ ξ n)
      (t₀ + (n : ℝ) * dt) (ξ n)

@[simp]
lemma generalisedHeunTrajectory_zero (f g : ℝ → ℝ → ℝ) (α dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) :
    generalisedHeunTrajectory f g α dt x₀ t₀ ξ 0 = x₀ :=
  rfl

@[simp]
lemma generalisedHeunTrajectory_succ (f g : ℝ → ℝ → ℝ) (α dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    generalisedHeunTrajectory f g α dt x₀ t₀ ξ (n + 1) =
      generalisedHeunStep f g α dt (generalisedHeunTrajectory f g α dt x₀ t₀ ξ n)
        (t₀ + (n : ℝ) * dt) (ξ n) :=
  rfl

/-- Iterated $n$-step Euler trajectory ($\alpha = 0$). -/
def eulerTrajectory (f g : ℝ → ℝ → ℝ) (dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    eulerPredictorStep f g dt (eulerTrajectory f g dt x₀ t₀ ξ n) (t₀ + (n : ℝ) * dt) (ξ n)

/-- Iterated $n$-step standard Heun trajectory ($\alpha = 1/2$). -/
def standardHeunTrajectory (f g : ℝ → ℝ → ℝ) (dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    standardHeunStep f g dt (standardHeunTrajectory f g dt x₀ t₀ ξ n) (t₀ + (n : ℝ) * dt) (ξ n)

/-- Iterated $n$-step Hänggi–Klimontovich trajectory ($\alpha = 1$). -/
def hanggiKlimontovichTrajectory (f g : ℝ → ℝ → ℝ) (dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    hanggiKlimontovichStep f g dt (hanggiKlimontovichTrajectory f g dt x₀ t₀ ξ n)
      (t₀ + (n : ℝ) * dt) (ξ n)

/-- At $\alpha = 0$, the $n$-step generalised Heun trajectory coincides for all $n \in \mathbb{N}$
with the Euler trajectory (Appendix B, lines 842–844). -/
theorem generalisedHeunTrajectory_zero_alpha (f g : ℝ → ℝ → ℝ) (dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) :
    ∀ n, generalisedHeunTrajectory f g 0 dt x₀ t₀ ξ n = eulerTrajectory f g dt x₀ t₀ ξ n
  | 0 => rfl
  | n + 1 => by
    rw [generalisedHeunTrajectory_succ, generalisedHeunTrajectory_zero_alpha f g dt x₀ t₀ ξ n,
      generalisedHeunStep_zero]
    rfl

/-- At $\alpha = 1/2$, the $n$-step generalised Heun trajectory coincides for all $n \in \mathbb{N}$
with the standard Stratonovich Heun trajectory (Appendix B, lines 844–845). -/
theorem generalisedHeunTrajectory_half_alpha (f g : ℝ → ℝ → ℝ) (dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) :
    ∀ n, generalisedHeunTrajectory f g (1 / 2) dt x₀ t₀ ξ n =
      standardHeunTrajectory f g dt x₀ t₀ ξ n
  | 0 => rfl
  | n + 1 => by
    rw [generalisedHeunTrajectory_succ, generalisedHeunTrajectory_half_alpha f g dt x₀ t₀ ξ n,
      generalisedHeunStep_half]
    rfl

/-- At $\alpha = 1$, the $n$-step generalised Heun trajectory coincides for all $n \in \mathbb{N}$
with the Hänggi–Klimontovich trajectory (Appendix B, lines 845–849). -/
theorem generalisedHeunTrajectory_one_alpha (f g : ℝ → ℝ → ℝ) (dt x₀ t₀ : ℝ) (ξ : ℕ → ℝ) :
    ∀ n, generalisedHeunTrajectory f g 1 dt x₀ t₀ ξ n =
      hanggiKlimontovichTrajectory f g dt x₀ t₀ ξ n
  | 0 => rfl
  | n + 1 => by
    rw [generalisedHeunTrajectory_succ, generalisedHeunTrajectory_one_alpha f g dt x₀ t₀ ξ n,
      generalisedHeunStep_one]
    rfl

/-! ### Appendix C: Smooth Logistic Diffusivity Regularization -/

/-- Heaviside step function $U(x) = \mathbf{1}_{x \ge 0}$ used in Eq. (C.1) (line 875). -/
def heavisideStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

lemma heavisideStep_def : heavisideStep = fun x ↦ if 0 ≤ x then 1 else 0 :=
  rfl

@[simp]
lemma heavisideStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideStep x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

@[simp]
lemma heavisideStep_of_neg {x : ℝ} (hx : x < 0) : heavisideStep x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hx h)

lemma heavisideStep_nonneg (x : ℝ) : 0 ≤ heavisideStep x := by
  by_cases hx : 0 ≤ x
  · rw [heavisideStep_of_nonneg hx]
    norm_num
  · rw [heavisideStep_of_neg (lt_of_not_ge hx)]

lemma heavisideStep_le_one (x : ℝ) : heavisideStep x ≤ 1 := by
  by_cases hx : 0 ≤ x
  · rw [heavisideStep_of_nonneg hx]
  · rw [heavisideStep_of_neg (lt_of_not_ge hx)]
    norm_num

/-- Equivalence of $(D_+ - D_-)U(x) + D_-$ with the canonical `piecewiseDiffusivity DMinus DPlus x`
from Section 4 (Eq. (C.1), line 875). -/
theorem piecewiseDiffusivity_eq_heaviside (DMinus DPlus x : ℝ) :
    (DPlus - DMinus) * heavisideStep x + DMinus = piecewiseDiffusivity DMinus DPlus x := by
  by_cases hx : 0 ≤ x
  · rw [heavisideStep_of_nonneg hx, piecewiseDiffusivity_of_nonneg hx]
    ring
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [heavisideStep_of_neg hx', piecewiseDiffusivity_of_neg hx']
    ring

/-- Smooth logistic approximation $\mathcal{U}(x) = (1 + \exp(-kx))^{-1}$ to the Heaviside step
function with steepness parameter $k > 0$ (Eq. (C.2), line 880). -/
def logisticStep (k x : ℝ) : ℝ :=
  (1 + Real.exp (-k * x))⁻¹

lemma logisticStep_def (k : ℝ) : logisticStep k = fun x ↦ (1 + Real.exp (-k * x))⁻¹ :=
  rfl

@[simp]
lemma logisticStep_apply (k x : ℝ) : logisticStep k x = (1 + Real.exp (-k * x))⁻¹ :=
  rfl

/-- Strict positivity $0 < \mathcal{U}(x)$ for all $k, x \in \mathbb{R}$. -/
theorem logisticStep_pos (k x : ℝ) : 0 < logisticStep k x := by
  rw [logisticStep_apply]
  positivity

/-- Strict upper bound $\mathcal{U}(x) < 1$ for all $k, x \in \mathbb{R}$. -/
theorem logisticStep_lt_one (k x : ℝ) : logisticStep k x < 1 := by
  rw [logisticStep_apply]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos _))

/-- Midpoint value $\mathcal{U}(0) = 1/2$ for all $k \in \mathbb{R}$. -/
theorem logisticStep_zero (k : ℝ) : logisticStep k 0 = 1 / 2 := by
  rw [logisticStep_apply, mul_zero, Real.exp_zero]
  norm_num

/-- Odd symmetry $\mathcal{U}(-x) = 1 - \mathcal{U}(x)$ around $1/2$. -/
theorem logisticStep_neg (k x : ℝ) : logisticStep k (-x) = 1 - logisticStep k x := by
  rw [logisticStep_apply, logisticStep_apply]
  have h1 : 1 + Real.exp (-k * -x) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-k * x) ≠ 0 := by positivity
  have hexp : Real.exp (k * x) * Real.exp (-(k * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [h1, h2]
  linarith

/-- Smooth logistic diffusivity $D(x) = (D_+ - D_-)\mathcal{U}(x) + D_-$ interpolating smoothly
between $D_-$ as $x \to -\infty$ and $D_+$ as $x \to +\infty$ (Eq. (C.3), `\label{eq:cont_D}`). -/
def smoothDiffusivity (DMinus DPlus k x : ℝ) : ℝ :=
  (DPlus - DMinus) * logisticStep k x + DMinus

lemma smoothDiffusivity_def (DMinus DPlus k : ℝ) :
    smoothDiffusivity DMinus DPlus k = fun x ↦ (DPlus - DMinus) * logisticStep k x + DMinus :=
  rfl

@[simp]
lemma smoothDiffusivity_apply (DMinus DPlus k x : ℝ) :
    smoothDiffusivity DMinus DPlus k x = (DPlus - DMinus) * logisticStep k x + DMinus :=
  rfl

/-- Strict positivity $0 < D(x)$ everywhere on $\mathbb{R}$ whenever $0 < D_-$ and $0 < D_+$. -/
theorem smoothDiffusivity_pos {DMinus DPlus : ℝ} (hMinus : 0 < DMinus) (hPlus : 0 < DPlus)
    (k x : ℝ) : 0 < smoothDiffusivity DMinus DPlus k x := by
  have hu0 : 0 < logisticStep k x := logisticStep_pos k x
  have hu1 : logisticStep k x < 1 := logisticStep_lt_one k x
  rw [smoothDiffusivity_apply]
  nlinarith

/-- Interface midpoint value $D(0) = (D_- + D_+)/2$. -/
theorem smoothDiffusivity_zero (DMinus DPlus k : ℝ) :
    smoothDiffusivity DMinus DPlus k 0 = (DMinus + DPlus) / 2 := by
  rw [smoothDiffusivity_apply, logisticStep_zero]
  ring

/-- The logistic step function $x \mapsto \mathcal{U}(x)$ is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_logisticStep (k : ℝ) : ContDiff ℝ ⊤ (logisticStep k) := by
  rw [logisticStep_def]
  have hden : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + Real.exp (-k * x)) :=
    contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact hden.inv fun x ↦ by positivity

/-- The regularized diffusivity $x \mapsto D(x)$ in Eq. (C.3) is $C^\infty$ smooth on $\mathbb{R}$
for every $D_-, D_+, k \in \mathbb{R}$. -/
theorem contDiff_smoothDiffusivity (DMinus DPlus k : ℝ) :
    ContDiff ℝ ⊤ (smoothDiffusivity DMinus DPlus k) := by
  rw [smoothDiffusivity_def]
  exact (contDiff_const.mul (contDiff_logisticStep k)).add contDiff_const

/-- Pointwise convergence $\mathcal{U}(x) \to 1$ as $k \to \infty$ for $x > 0$ (line 882). -/
theorem tendsto_logisticStep_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k ↦ logisticStep k x) atTop (𝓝 1) := by
  have hmul : Tendsto (fun k : ℝ ↦ k * x) atTop atTop :=
    Filter.tendsto_id.atTop_mul_const hx
  have hneg : Tendsto (fun k : ℝ ↦ -k * x) atTop atBot := by
    convert tendsto_neg_atTop_atBot.comp hmul using 1
    ext k
    dsimp [Function.comp]
    ring
  have hexp : Tendsto (fun k : ℝ ↦ Real.exp (-k * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hden : Tendsto (fun k : ℝ ↦ 1 + Real.exp (-k * x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp
  simpa [logisticStep_apply] using hden.inv₀ one_ne_zero

/-- Pointwise convergence $\mathcal{U}(x) \to 0$ as $k \to \infty$ for $x < 0$ (line 882). -/
theorem tendsto_logisticStep_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun k ↦ logisticStep k x) atTop (𝓝 0) := by
  have hmul : Tendsto (fun k : ℝ ↦ -k * x) atTop atTop := by
    convert Filter.tendsto_id.atTop_mul_const (neg_pos.mpr hx) using 1
    ext k
    dsimp [id]
    ring
  have hexp : Tendsto (fun k : ℝ ↦ Real.exp (-k * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hmul
  have hden : Tendsto (fun k : ℝ ↦ 1 + Real.exp (-k * x)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 hexp
  exact (tendsto_inv_atTop_zero.comp hden).congr (fun k ↦ by simp [logisticStep_apply])

/-- Convergence of the smooth diffusivity $D(x) \to D_+$ as $k \to \infty$ for $x > 0$,
matching `piecewiseDiffusivity DMinus DPlus x` on $x > 0$ (Appendix C, line 882). -/
theorem tendsto_smoothDiffusivity_pos (DMinus DPlus : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k ↦ smoothDiffusivity DMinus DPlus k x) atTop
      (𝓝 (piecewiseDiffusivity DMinus DPlus x)) := by
  rw [piecewiseDiffusivity_of_nonneg hx.le]
  have h := ((tendsto_const_nhds (x := DPlus - DMinus)).mul (tendsto_logisticStep_pos hx)).add
    (tendsto_const_nhds (x := DMinus))
  have hlim : (DPlus - DMinus) * 1 + DMinus = DPlus := by ring
  rw [hlim] at h
  simpa [smoothDiffusivity_apply] using h

/-- Convergence of the smooth diffusivity $D(x) \to D_-$ as $k \to \infty$ for $x < 0$,
matching `piecewiseDiffusivity DMinus DPlus x` on $x < 0$ (Appendix C, line 882). -/
theorem tendsto_smoothDiffusivity_neg (DMinus DPlus : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (fun k ↦ smoothDiffusivity DMinus DPlus k x) atTop
      (𝓝 (piecewiseDiffusivity DMinus DPlus x)) := by
  rw [piecewiseDiffusivity_of_neg hx]
  have h := ((tendsto_const_nhds (x := DPlus - DMinus)).mul (tendsto_logisticStep_neg hx)).add
    (tendsto_const_nhds (x := DMinus))
  have hlim : (DPlus - DMinus) * 0 + DMinus = DMinus := by ring
  rw [hlim] at h
  simpa [smoothDiffusivity_apply] using h

/-- Global continuity of the constant-$\tau$ general stationary density
`generalHeteroStationaryPdf` (Eq. (15)) when $D(x)$ is the smooth logistic diffusivity of Eq. (C.3)
with $D_-, D_+ > 0$ (Appendix C, lines 895–898). -/
theorem continuous_generalHeteroStationaryPdf_smooth
    {DMinus DPlus : ℝ} (hMinus : 0 < DMinus) (hPlus : 0 < DPlus) (k τ α N : ℝ) :
    Continuous (generalHeteroStationaryPdf (smoothDiffusivity DMinus DPlus k) τ α N) := by
  rw [generalHeteroStationaryPdf_def]
  have hD : Continuous (smoothDiffusivity DMinus DPlus k) :=
    (contDiff_smoothDiffusivity DMinus DPlus k).continuous
  have hpow : Continuous (fun x ↦ (smoothDiffusivity DMinus DPlus k x) ^ (α - 1)) :=
    hD.rpow_const fun x ↦ Or.inl (smoothDiffusivity_pos hMinus hPlus k x).ne'
  have hquot : Continuous (fun u ↦ u / smoothDiffusivity DMinus DPlus k u) :=
    continuous_id.div hD fun u ↦ (smoothDiffusivity_pos hMinus hPlus k u).ne'
  have hint : Continuous (fun x ↦ ∫ u in (0 : ℝ)..x, u / smoothDiffusivity DMinus DPlus k u) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hquot.intervalIntegrable a b) 0
  have hexp : Continuous (fun x ↦
      Real.exp (-(1 / τ) * ∫ u in (0 : ℝ)..x, u / smoothDiffusivity DMinus DPlus k u)) :=
    Real.continuous_exp.comp (continuous_const.mul hint)
  exact (continuous_const.mul hpow).mul hexp

/-- Global continuity of the constant-temperature general stationary density
`constTempGeneralStationaryPdf` (Eq. (29)) when $D(x)$ is the smooth logistic diffusivity of
Eq. (C.3) with $D_-, D_+ > 0$ (Appendix C, lines 870–871 & 895–898). -/
theorem continuous_constTempGeneralStationaryPdf_smooth
    {DMinus DPlus : ℝ} (hMinus : 0 < DMinus) (hPlus : 0 < DPlus) (kStep kPot kBT α M : ℝ) :
    Continuous
      (constTempGeneralStationaryPdf (smoothDiffusivity DMinus DPlus kStep) kPot kBT α M) := by
  rw [constTempGeneralStationaryPdf_def]
  have hD : Continuous (smoothDiffusivity DMinus DPlus kStep) :=
    (contDiff_smoothDiffusivity DMinus DPlus kStep).continuous
  have hpow : Continuous (fun x ↦ (smoothDiffusivity DMinus DPlus kStep x) ^ (α - 1)) :=
    hD.rpow_const fun x ↦ Or.inl (smoothDiffusivity_pos hMinus hPlus kStep x).ne'
  have hexp : Continuous (fun x : ℝ ↦ Real.exp (-(kPot * x ^ 2) / (2 * kBT))) :=
    Real.continuous_exp.comp
      (((continuous_const.mul (continuous_pow 2)).neg).div_const (2 * kBT))
  exact (continuous_const.mul hpow).mul hexp

/-- Contrast with the sharp interface: for `piecewiseDiffusivity`, the right- and left-hand
stationary density limits $\mathcal{N} D_+^{\alpha - 1}$ and $\mathcal{N} D_-^{\alpha - 1}$ at
$x = 0$ disagree whenever $\mathcal{N} \neq 0$, $\alpha \neq 1$, and $0 < D_- \neq D_+ > 0$. -/
theorem piecewiseStationaryDensity_jump_at_zero
    {DMinus DPlus α N : ℝ} (hMinus : 0 < DMinus) (hPlus : 0 < DPlus)
    (hNe : DMinus ≠ DPlus) (hα : α ≠ 1) (hN : N ≠ 0) :
    N * DPlus ^ (α - 1) ≠ N * DMinus ^ (α - 1) := by
  intro heq
  have hpow : DPlus ^ (α - 1) = DMinus ^ (α - 1) := mul_left_cancel₀ hN heq
  have hexp : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hbase := (Real.rpow_left_inj hPlus.le hMinus.le hexp).mp hpow
  exact hNe hbase.symm

end

end Papers.arxiv_2505_13363
