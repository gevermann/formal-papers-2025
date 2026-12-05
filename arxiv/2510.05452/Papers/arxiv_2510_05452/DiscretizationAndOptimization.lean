module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Plumridge, Cory Hauck, Steffen
   Schotthofer, "Data-Driven Filtering of the Spherical Harmonics Method", arXiv:2510.05452,
   https://arxiv.org/abs/2510.05452. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2510_05452.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order

/-!
# Space-Time Discretization and PDE-Constrained Optimization for Data-Driven $FP_N$

This module formalizes the PDE-constrained optimization objective, discretize-then-optimize
sensitivity analysis, validation error metrics, and 2D space-time finite-volume / Heun Runge–Kutta
discretization of Benjamin Plumridge, Cory Hauck, and Steffen Schotthofer, *Data-Driven Filtering
of the Spherical Harmonics Method* (`arXiv:2510.05452v1`, Sections 3.0–3.2, Section 4, and
Appendix B.3):

* **$L^2$ concentration discrepancy and Fréchet derivative** (Section 3.0 and Section 3.2):
  `concentrationDiscrepancy` ($j(a; b) = \frac{1}{4\pi}\|a - b\|_{L^2}^2$), integral formula,
  continuous linear functional `concentrationDiscrepancyDeriv`, exact Fréchet derivative
  `hasFDerivAt_concentrationDiscrepancy`, `concentrationDiscrepancyDeriv_apply_integral` (Eq. (21)),
  and directional derivative `hasDerivAt_concentrationDiscrepancy_line`.
* **Continuous, discrete, and empirical batch objectives, SGD, and chain rule** (Sections 3.0–3.2):
  `contExpectedObjective` (`\label{eq:cont-objective}`), `discExpectedObjective`
  (`\label{eq:closed_objective_disc}`), `batchDiscObjective`
  (`\label{eq:closed_objective_disc_batch}`), `sgdUpdate` (`\label{eq_sgd}`), and the exact Fréchet
  and Hilbert-gradient chain rules `hasFDerivAt_batchDiscObjective` and
  `inner_gradient_batchDiscObjective` (`\label{dJbar-dw}`).
* **Validation relative $L^2$ error and filter improvement ratios** (Section 4):
  `relL2Error` ($e_N, e_N^{\mathrm{nn}}, e_N^{\mathrm{const}}$) and `filterErrorRatio`
  ($r_N^{\mathrm{nn}}, r_N^{\mathrm{const}}$), with `filterErrorRatio_lt_one_iff`.
* **Spectral matrix absolute value** (Appendix B.3):
  `symmMatrixAbs` ($|\tilde{\mathbf{A}}^{(m)}| = \mathbf{V}^{(m)} |\bm{\Lambda}^{(m)}|
  (\mathbf{V}^{(m)})^\top$), proving symmetry, positive semidefiniteness,
  `symmMatrixAbs_mul_self` ($|\mathbf{A}|^2 = \mathbf{A}^2$), and basis-independence across any
  orthogonal diagonalization (`symmMatrixAbs_eq_of_orthogonal_diag`).
* **2D rectangular mesh and invertible linear cell reconstruction** (Section 3.1 & Appendix B.3):
  `RectGrid2D`, continuous linear piecewise-constant reconstruction `cellReconstruction`
  ($\mathcal{E}$), exact $L^2(D)$ norm identity `norm_sq_cellReconstruction`, cell-average left
  inverse `setIntegral_cellReconstruction_cellRect`, injectivity `cellReconstruction_injective`, and
  linear equivalence onto its range `cellReconstructionLinearEquiv`.
* **Second-order MUSCL `minmod` finite-volume spatial discretization** (Appendix B.3):
  periodic mesh indexing `periodicShiftEquiv`, `fvSlopeX`, `fvSlopeY`, interface reconstructions
  `fvInterfaceXMinus`, `fvInterfaceXPlus`, `fvInterfaceYMinus`, `fvInterfaceYPlus`, upwind numerical
  fluxes `fvNumFluxX`, `fvNumFluxY`, `fvFluxDiv` with exact expanded stencil identity
  `fvFluxDiv_eq_stencil` (`\label{eq:fv}`) and discrete conservation `sum_fvFluxDiv_eq_zero`,
  `fvSpatialOp`, `fvFeatureMatrix`, and `fvDataDrivenOp` (`\label{eq:fv_vec}`).
* **Heun RK2 time integration and recursive parameter sensitivity** (Section 3.2 & Appendix B.3):
  `heunFPNStage1`, `heunFPNStage2`, `heunFPNStep` (`\label{eq:Heun}`), bridge theorems
  `heunFPNStep_eq_heunStep` and `heunFPNStep_eq_heunTableau_explicitStep`, multi-step rollout
  `discreteTrajectory` (`\label{eq:time_stepper}`), recursive Fréchet derivative
  `hasFDerivAt_discreteTrajectory`, discrete concentration extraction `discreteConcentrationCLM` and
  `discConcentrationOp` (`\label{eq:disc_solution_operator}`, Eq. (22)), and end-to-end batch
  sensitivity `hasFDerivAt_batchDiscObjective_trajectory`.

## Main declarations

* `Papers.«arxiv-2510.05452».concentrationDiscrepancy`,
  `Papers.«arxiv-2510.05452».concentrationDiscrepancyDeriv`,
  `Papers.«arxiv-2510.05452».hasFDerivAt_concentrationDiscrepancy`,
  `Papers.«arxiv-2510.05452».concentrationDiscrepancyDeriv_apply_integral`,
  `Papers.«arxiv-2510.05452».hasDerivAt_concentrationDiscrepancy_line`
* `Papers.«arxiv-2510.05452».contExpectedObjective`,
  `Papers.«arxiv-2510.05452».discExpectedObjective`,
  `Papers.«arxiv-2510.05452».batchDiscObjective`,
  `Papers.«arxiv-2510.05452».sgdUpdate`,
  `Papers.«arxiv-2510.05452».hasFDerivAt_batchDiscObjective`
* `Papers.«arxiv-2510.05452».relL2Error`, `Papers.«arxiv-2510.05452».filterErrorRatio`,
  `Papers.«arxiv-2510.05452».filterErrorRatio_lt_one_iff`
* `Papers.«arxiv-2510.05452».symmMatrixAbs`,
  `Papers.«arxiv-2510.05452».posSemidef_symmMatrixAbs`,
  `Papers.«arxiv-2510.05452».symmMatrixAbs_mul_self`,
  `Papers.«arxiv-2510.05452».symmMatrixAbs_eq_of_orthogonal_diag`
* `Papers.«arxiv-2510.05452».RectGrid2D`,
  `Papers.«arxiv-2510.05452».cellReconstruction`,
  `Papers.«arxiv-2510.05452».norm_sq_cellReconstruction`,
  `Papers.«arxiv-2510.05452».cellReconstruction_injective`
* `Papers.«arxiv-2510.05452».fvFluxDiv`, `Papers.«arxiv-2510.05452».fvFluxDiv_eq_stencil`,
  `Papers.«arxiv-2510.05452».sum_fvFluxDiv_eq_zero`, `Papers.«arxiv-2510.05452».fvSpatialOp`,
  `Papers.«arxiv-2510.05452».fvDataDrivenOp`
* `Papers.«arxiv-2510.05452».heunFPNStep`, `Papers.«arxiv-2510.05452».heunFPNStep_eq_heunStep`,
  `Papers.«arxiv-2510.05452».discreteTrajectory`,
  `Papers.«arxiv-2510.05452».hasFDerivAt_discreteTrajectory`,
  `Papers.«arxiv-2510.05452».discConcentrationOp`,
  `Papers.«arxiv-2510.05452».hasFDerivAt_discConcentrationOp`,
  `Papers.«arxiv-2510.05452».hasFDerivAt_batchDiscObjective_trajectory`

## Source correspondence

* `NN_FPN.tex` (`arXiv:2510.05452v1`), Sections 3.0–3.2
  (`\label{eq:cont-objective}`, `\label{eq:time_stepper}`, `\label{eq:disc_solution_operator}`,
  `\label{eq:closed_objective_disc}`, `\label{eq:closed_objective_disc_batch}`, `\label{eq_sgd}`,
  `\label{dJbar-dw}`, Eqs. (21)–(22)), Section 4 (Eqs. (39)–(40)), and Appendix B.3
  (`\label{sec:space-time-disc}`, `\label{eq:fv}`, `\label{eq:fv_vec}`, `\label{eq:Heun}`,
  Eqs. (56)–(57)).

In Appendix B.3 (`\label{eq:fv}`), typographical interface indices `i - i/2` and `j - i/2` and the
duplicated `-` superscript in the definition of $\mathbf{v}_{i,j+1/2}^+$ are written with their
intended `i - 1/2`, `j - 1/2`, and `+` labels; in `\label{eq:Heun}` (Eq. (91c)), the Shu–Osher
convex combination $\frac{1}{2}(\vec{\mathbf{v}}^k + \vec{\mathbf{v}}^{(2)})$ is used in place of
the printed $\frac{1}{2}(\vec{\mathbf{v}}^{(1)} + \vec{\mathbf{v}}^{(2)})$ so that the step
coincides with Heun's second-order Runge–Kutta method.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05452

open MeasureTheory Metric Set Real Filter NumericalAnalysis.FiniteVolume
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace Topology Gradient

/-! ### Section 3.0 & 3.2: $L^2$ concentration discrepancy and Fréchet derivative -/

section ConcentrationDiscrepancy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Quadratic $L^2$ concentration discrepancy
$j(a; b) = \frac{1}{4\pi} \|a - b\|_{L^2(\mu)}^2$ (`NN_FPN.tex`, Section 3.0, lines 378–380). -/
def concentrationDiscrepancy (a b : Lp ℝ 2 μ) : ℝ :=
  (1 / (4 * π)) * ‖a - b‖ ^ 2

lemma concentrationDiscrepancy_def (a b : Lp ℝ 2 μ) :
    concentrationDiscrepancy a b = (1 / (4 * π)) * ‖a - b‖ ^ 2 := by rfl

@[simp, grind =]
theorem concentrationDiscrepancy_self (a : Lp ℝ 2 μ) :
    concentrationDiscrepancy a a = 0 := by
  rw [concentrationDiscrepancy_def, sub_self, norm_zero, sq, mul_zero, mul_zero]

/-- Non-negativity $0 \le j(a; b)$ of the concentration discrepancy. -/
theorem concentrationDiscrepancy_nonneg (a b : Lp ℝ 2 μ) :
    0 ≤ concentrationDiscrepancy a b := by
  rw [concentrationDiscrepancy_def]
  positivity

/-- Symmetry $j(a; b) = j(b; a)$ of the concentration discrepancy. -/
theorem concentrationDiscrepancy_comm (a b : Lp ℝ 2 μ) :
    concentrationDiscrepancy a b = concentrationDiscrepancy b a := by
  rw [concentrationDiscrepancy_def, concentrationDiscrepancy_def, norm_sub_rev]

/-- Definiteness $j(a; b) = 0 \iff a = b$ in $L^2(\mu)$. -/
@[simp, grind =]
theorem concentrationDiscrepancy_eq_zero_iff (a b : Lp ℝ 2 μ) :
    concentrationDiscrepancy a b = 0 ↔ a = b := by
  have hpi : (1 / (4 * π) : ℝ) ≠ 0 := by positivity
  rw [concentrationDiscrepancy_def, mul_eq_zero, or_iff_right hpi, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

/-- Integral representation $j(a; b) = \frac{1}{4\pi} \int (a(x) - b(x))^2 \, d\mu(x)$. -/
theorem concentrationDiscrepancy_eq_integral (a b : Lp ℝ 2 μ) :
    concentrationDiscrepancy a b = (1 / (4 * π)) * ∫ x, (a x - b x) ^ 2 ∂μ := by
  rw [concentrationDiscrepancy_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae ((Lp.coeFn_sub a b).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]

/-- Continuous linear Fréchet derivative functional
$Dj(a; b) = \frac{1}{2\pi} \langle a - b, \cdot \rangle_{L^2(\mu)}$
(`NN_FPN.tex`, Section 3.2, Eq. (21)). -/
def concentrationDiscrepancyDeriv (a b : Lp ℝ 2 μ) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  (1 / (2 * π)) • innerSL ℝ (a - b)

lemma concentrationDiscrepancyDeriv_def (a b : Lp ℝ 2 μ) :
    concentrationDiscrepancyDeriv a b = (1 / (2 * π)) • innerSL ℝ (a - b) := by rfl

@[simp, grind =]
theorem concentrationDiscrepancyDeriv_apply (a b c : Lp ℝ 2 μ) :
    concentrationDiscrepancyDeriv a b c = (1 / (2 * π)) * ⟪a - b, c⟫ := by
  rw [concentrationDiscrepancyDeriv_def, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul]

/-- Integral formula for the Fréchet derivative action (Eq. (21) of `NN_FPN.tex`):
$Dj(a; b)[c] = \frac{1}{2\pi} \int (a(x) - b(x)) c(x) \, d\mu(x)$. -/
theorem concentrationDiscrepancyDeriv_apply_integral (a b c : Lp ℝ 2 μ) :
    concentrationDiscrepancyDeriv a b c = (1 / (2 * π)) * ∫ x, (a x - b x) * c x ∂μ := by
  rw [concentrationDiscrepancyDeriv_apply, L2.inner_def]
  congr 1
  refine integral_congr_ae ((Lp.coeFn_sub a b).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Exact Fréchet differentiability of $u \mapsto j(u; b)$ at $a \in L^2(\mu)$ with derivative
`concentrationDiscrepancyDeriv a b`. -/
theorem hasFDerivAt_concentrationDiscrepancy (a b : Lp ℝ 2 μ) :
    HasFDerivAt (fun u ↦ concentrationDiscrepancy u b) (concentrationDiscrepancyDeriv a b) a := by
  have hnorm : HasFDerivAt (fun u : Lp ℝ 2 μ ↦ ‖u - b‖ ^ 2)
      (2 • (innerSL ℝ (a - b)).comp (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ))) a :=
    ((hasFDerivAt_id a).sub_const b).norm_sq
  have hmul : HasFDerivAt (fun u ↦ concentrationDiscrepancy u b)
      ((1 / (4 * π) : ℝ) •
        (2 • (innerSL ℝ (a - b)).comp (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)))) a :=
    hnorm.const_smul (1 / (4 * π) : ℝ)
  have heq : (1 / (4 * π) : ℝ) •
      (2 • (innerSL ℝ (a - b)).comp (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ))) =
      concentrationDiscrepancyDeriv a b := by
    ext c
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_id,
      innerSL_apply_apply, smul_eq_mul, concentrationDiscrepancyDeriv_apply]
    ring
  rwa [heq] at hmul

/-- Directional line derivative of $\varepsilon \mapsto j(a + \varepsilon c; b)$ at
$\varepsilon = 0$ (Eq. (21) of `NN_FPN.tex`):
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} j(a + \varepsilon c; b) =
\frac{1}{2\pi} \int (a(x) - b(x)) c(x) \, d\mu(x)$. -/
theorem hasDerivAt_concentrationDiscrepancy_line (a b c : Lp ℝ 2 μ) :
    HasDerivAt (fun ε : ℝ ↦ concentrationDiscrepancy (a + ε • c) b)
      ((1 / (2 * π)) * ∫ x, (a x - b x) * c x ∂μ) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ a + ε • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add a
  have hcomp : HasDerivAt
      ((fun u ↦ concentrationDiscrepancy u b) ∘ fun ε : ℝ ↦ a + ε • c)
      (concentrationDiscrepancyDeriv (a + (0 : ℝ) • c) b c) 0 :=
    (hasFDerivAt_concentrationDiscrepancy (a + (0 : ℝ) • c) b).comp_hasDerivAt 0 hline
  have hval : concentrationDiscrepancyDeriv (a + (0 : ℝ) • c) b c =
      (1 / (2 * π)) * ∫ x, (a x - b x) * c x ∂μ := by
    rw [zero_smul, add_zero, concentrationDiscrepancyDeriv_apply_integral]
  rwa [hval] at hcomp

/-- Right-hand limit of $\frac{d}{d\varepsilon} j(a + \varepsilon c; b)$ as $\varepsilon \to 0^+$
matching $\lim_{\varepsilon \to 0^+} \frac{d}{d\varepsilon} j(a + \varepsilon c; b)$ in Eq. (21). -/
theorem tendsto_deriv_concentrationDiscrepancy_line_nhdsGT (a b c : Lp ℝ 2 μ) :
    Tendsto (deriv (fun ε : ℝ ↦ concentrationDiscrepancy (a + ε • c) b)) (𝓝[>] 0)
      (𝓝 ((1 / (2 * π)) * ∫ x, (a x - b x) * c x ∂μ)) := by
  have hderiv : deriv (fun τ : ℝ ↦ concentrationDiscrepancy (a + τ • c) b) =
      fun ε : ℝ ↦ (1 / (2 * π)) * ⟪a + ε • c - b, c⟫ := by
    ext ε
    have hline : HasDerivAt (fun τ : ℝ ↦ a + τ • c) c ε := by
      simpa using ((hasDerivAt_id ε).smul_const c).const_add a
    have hcomp : HasDerivAt
        ((fun u ↦ concentrationDiscrepancy u b) ∘ fun τ : ℝ ↦ a + τ • c)
        (concentrationDiscrepancyDeriv (a + ε • c) b c) ε :=
      (hasFDerivAt_concentrationDiscrepancy (a + ε • c) b).comp_hasDerivAt ε hline
    exact hcomp.deriv.trans (concentrationDiscrepancyDeriv_apply (a + ε • c) b c)
  have h0 : (1 / (2 * π)) * ⟪a + (0 : ℝ) • c - b, c⟫ =
      (1 / (2 * π)) * ∫ x, (a x - b x) * c x ∂μ := by
    rw [zero_smul, add_zero, ← concentrationDiscrepancyDeriv_apply,
      concentrationDiscrepancyDeriv_apply_integral]
  rw [hderiv, ← h0]
  have hcont : Continuous (fun ε : ℝ ↦ (1 / (2 * π)) * ⟪a + ε • c - b, c⟫) := by fun_prop
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end ConcentrationDiscrepancy

/-! ### Sections 3.0–3.2 & Section 4: Objectives, SGD, chain rule, and validation metrics -/

section OptimizationAndMetrics

variable {Γ α CellSpace W : Type*} [MeasurableSpace Γ] [MeasurableSpace α] {μ : Measure α}

/-- Continuous PDE-constrained expected training objective
$J(\bm{w}) = \mathbb{E}_\gamma [j(\Phi^\gamma(\bm{w}); \phi^\gamma)]$
(`\label{eq:cont-objective}`, Eq. (16) of `NN_FPN.tex`). -/
def contExpectedObjective (ℙ : Measure Γ)
    (Φ : Γ → W → Lp ℝ 2 μ) (φRef : Γ → Lp ℝ 2 μ) (w : W) : ℝ :=
  ∫ γ, concentrationDiscrepancy (Φ γ w) (φRef γ) ∂ℙ

lemma contExpectedObjective_def (ℙ : Measure Γ)
    (Φ : Γ → W → Lp ℝ 2 μ) (φRef : Γ → Lp ℝ 2 μ) (w : W) :
    contExpectedObjective ℙ Φ φRef w = ∫ γ, concentrationDiscrepancy (Φ γ w) (φRef γ) ∂ℙ := by rfl

/-- Non-negativity $0 \le J(\bm{w})$ of the expected continuous objective. -/
theorem contExpectedObjective_nonneg (ℙ : Measure Γ)
    (Φ : Γ → W → Lp ℝ 2 μ) (φRef : Γ → Lp ℝ 2 μ) (w : W) :
    0 ≤ contExpectedObjective ℙ Φ φRef w :=
  integral_nonneg fun γ ↦ concentrationDiscrepancy_nonneg (Φ γ w) (φRef γ)

/-- Under integrability, $J(\bm{w}) = 0$ iff $\Phi^\gamma(\bm{w}) = \phi^\gamma$ for
$\mathbb{P}$-a.e. realization $\gamma$. -/
theorem contExpectedObjective_eq_zero_iff {ℙ : Measure Γ}
    {Φ : Γ → W → Lp ℝ 2 μ} {φRef : Γ → Lp ℝ 2 μ} {w : W}
    (hint : Integrable (fun γ ↦ concentrationDiscrepancy (Φ γ w) (φRef γ)) ℙ) :
    contExpectedObjective ℙ Φ φRef w = 0 ↔ ∀ᵐ γ ∂ℙ, Φ γ w = φRef γ := by
  rw [contExpectedObjective_def,
    integral_eq_zero_iff_of_nonneg (fun γ ↦ concentrationDiscrepancy_nonneg (Φ γ w) (φRef γ)) hint]
  exact eventually_congr
    (ae_of_all _ fun γ ↦ concentrationDiscrepancy_eq_zero_iff (Φ γ w) (φRef γ))

/-- Discrete reconstructed expected training objective
$\bar{J}(\bm{w}) = \mathbb{E}_\gamma [j(\mathcal{E}\vec{\Phi}^\gamma(\bm{w});
\mathcal{E}\vec{\phi}^{\gamma, K})]$ (`\label{eq:closed_objective_disc}`, Eq. (19) of
`NN_FPN.tex`). -/
def discExpectedObjective [SeminormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    (ℙ : Measure Γ) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    (vecΦ : Γ → W → CellSpace) (vecφRef : Γ → CellSpace) (w : W) : ℝ :=
  ∫ γ, concentrationDiscrepancy (ℰ (vecΦ γ w)) (ℰ (vecφRef γ)) ∂ℙ

lemma discExpectedObjective_def [SeminormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    (ℙ : Measure Γ) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    (vecΦ : Γ → W → CellSpace) (vecφRef : Γ → CellSpace) (w : W) :
    discExpectedObjective ℙ ℰ vecΦ vecφRef w =
      ∫ γ, concentrationDiscrepancy (ℰ (vecΦ γ w)) (ℰ (vecφRef γ)) ∂ℙ := by rfl

/-- Equivalence of the two forms in Eq. (19) under $\bar{\Phi}^\gamma(\bm{w}) =
\mathcal{E}\vec{\Phi}^\gamma(\bm{w})$ and
$\bar{\phi}^\gamma = \mathcal{E}\vec{\phi}^{\gamma, K}$. -/
theorem discExpectedObjective_eq_contExpectedObjective
    [SeminormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    (ℙ : Measure Γ) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    (vecΦ : Γ → W → CellSpace) (vecφRef : Γ → CellSpace) (w : W) :
    discExpectedObjective ℙ ℰ vecΦ vecφRef w =
      contExpectedObjective ℙ (fun γ w' ↦ ℰ (vecΦ γ w')) (fun γ ↦ ℰ (vecφRef γ)) w := by rfl

/-- Empirical mini-batch discrete objective
$\bar{J}^B(\bm{w}) = \frac{1}{|B|} \sum_{\gamma_b \in B} j(\mathcal{E}\vec{\Phi}^{\gamma_b}(\bm{w});
\mathcal{E}\vec{\phi}^{\gamma_b})$ (`\label{eq:closed_objective_disc_batch}`, Eq. (20) of
`NN_FPN.tex`). -/
def batchDiscObjective {Γ : Type*} [SeminormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    (B : Finset Γ) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    (vecΦ : Γ → W → CellSpace) (φRef : Γ → CellSpace) (w : W) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ b ∈ B, concentrationDiscrepancy (ℰ (vecΦ b w)) (ℰ (φRef b))

lemma batchDiscObjective_def {Γ : Type*}
    [SeminormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    (B : Finset Γ) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    (vecΦ : Γ → W → CellSpace) (φRef : Γ → CellSpace) (w : W) :
    batchDiscObjective B ℰ vecΦ φRef w =
      (B.card : ℝ)⁻¹ * ∑ b ∈ B, concentrationDiscrepancy (ℰ (vecΦ b w)) (ℰ (φRef b)) := by rfl

/-- Non-negativity $0 \le \bar{J}^B(\bm{w})$ of the empirical batch objective. -/
theorem batchDiscObjective_nonneg {Γ : Type*}
    [SeminormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    (B : Finset Γ) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    (vecΦ : Γ → W → CellSpace) (φRef : Γ → CellSpace) (w : W) :
    0 ≤ batchDiscObjective B ℰ vecΦ φRef w := by
  rw [batchDiscObjective_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B.card))
    (Finset.sum_nonneg fun b _ ↦ concentrationDiscrepancy_nonneg _ _)

/-- On any nonempty batch $B$, $\bar{J}^B(\bm{w}) = 0$ iff $\mathcal{E}\vec{\Phi}^b(\bm{w}) =
\mathcal{E}\vec{\phi}^b$ for all $b \in B$. -/
theorem batchDiscObjective_eq_zero_iff {Γ : Type*}
    [SeminormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    {B : Finset Γ} (hB : B.Nonempty) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    (vecΦ : Γ → W → CellSpace) (φRef : Γ → CellSpace) (w : W) :
    batchDiscObjective B ℰ vecΦ φRef w = 0 ↔ ∀ b ∈ B, ℰ (vecΦ b w) = ℰ (φRef b) := by
  have hcard : (B.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hB.card_pos.ne')
  rw [batchDiscObjective_def, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ concentrationDiscrepancy_nonneg _ _]
  exact forall₂_congr fun b _ ↦ concentrationDiscrepancy_eq_zero_iff _ _

/-- Exact Fréchet chain rule for the mini-batch discrete objective (`\label{dJbar-dw}`,
`NN_FPN.tex`, lines 440–450): on any nonempty finite batch $B$,
$D\bar{J}^B(\bm{w}) = \frac{1}{|B|} \sum_{b \in B} Dj(\mathcal{E}\vec{\Phi}^b(\bm{w});
\mathcal{E}\vec{\phi}^b) \circ \mathcal{E} \circ D\vec{\Phi}^b(\bm{w})$. -/
theorem hasFDerivAt_batchDiscObjective {Γ : Type*}
    [NormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : Finset Γ} (hB : B.Nonempty) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    {vecΦ : Γ → W → CellSpace} {DvecΦ : Γ → W →L[ℝ] CellSpace}
    (φRef : Γ → CellSpace) {w : W}
    (hΦ : ∀ b ∈ B, HasFDerivAt (vecΦ b) (DvecΦ b) w) :
    HasFDerivAt (batchDiscObjective B ℰ vecΦ φRef)
      ((B.card : ℝ)⁻¹ • ∑ b ∈ B,
        (concentrationDiscrepancyDeriv (ℰ (vecΦ b w)) (ℰ (φRef b))).comp
          (ℰ.comp (DvecΦ b))) w := by
  have hterm : ∀ b, HasFDerivAt (vecΦ b) (DvecΦ b) w →
      HasFDerivAt (fun w' ↦ concentrationDiscrepancy (ℰ (vecΦ b w')) (ℰ (φRef b)))
        ((concentrationDiscrepancyDeriv (ℰ (vecΦ b w)) (ℰ (φRef b))).comp
          (ℰ.comp (DvecΦ b))) w := fun b hb ↦ by
    have h1 : HasFDerivAt (ℰ ∘ vecΦ b) (ℰ.comp (DvecΦ b)) w := ℰ.hasFDerivAt.comp w hb
    have h2 : HasFDerivAt
        ((fun u ↦ concentrationDiscrepancy u (ℰ (φRef b))) ∘ (ℰ ∘ vecΦ b))
        ((concentrationDiscrepancyDeriv (ℰ (vecΦ b w)) (ℰ (φRef b))).comp
          (ℰ.comp (DvecΦ b))) w :=
      (hasFDerivAt_concentrationDiscrepancy (ℰ (vecΦ b w)) (ℰ (φRef b))).comp w h1
    exact h2
  have hsum : HasFDerivAt
      (fun w' ↦ ∑ b ∈ B, concentrationDiscrepancy (ℰ (vecΦ b w')) (ℰ (φRef b)))
      (∑ b ∈ B, (concentrationDiscrepancyDeriv (ℰ (vecΦ b w)) (ℰ (φRef b))).comp
        (ℰ.comp (DvecΦ b))) w := by
    induction hB using Finset.Nonempty.cons_induction with
    | singleton a =>
        have ha := hterm a (hΦ a (Finset.mem_singleton_self a))
        have hfun : (fun w' ↦ ∑ b ∈ ({a} : Finset Γ),
            concentrationDiscrepancy (ℰ (vecΦ b w')) (ℰ (φRef b))) =
          fun w' ↦ concentrationDiscrepancy (ℰ (vecΦ a w')) (ℰ (φRef a)) := by
          ext w'; simp
        rw [hfun, Finset.sum_singleton]
        exact ha
    | cons a s ha _ ih =>
        have hfun : (fun w' ↦ ∑ b ∈ Finset.cons a s ha,
            concentrationDiscrepancy (ℰ (vecΦ b w')) (ℰ (φRef b))) =
          fun w' ↦ concentrationDiscrepancy (ℰ (vecΦ a w')) (ℰ (φRef a)) +
            ∑ b ∈ s, concentrationDiscrepancy (ℰ (vecΦ b w')) (ℰ (φRef b)) := by
          ext w'; exact Finset.sum_cons ha
        rw [hfun, Finset.sum_cons ha]
        exact (hterm a (hΦ a (Finset.mem_cons_self a s))).add
          (ih fun b hb ↦ hΦ b (Finset.mem_cons_of_mem hb))
  exact hsum.const_smul (B.card : ℝ)⁻¹

/-- Gradient descent parameter update $\bm{w}^{\ell + 1} = \bm{w}^\ell - \lambda \nabla_{\bm{w}}
\bar{J}^B(\bm{w}^\ell)$ on a real Hilbert parameter space `W` (`\label{eq_sgd}`, `NN_FPN.tex`,
line 433). -/
def sgdUpdate [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (lr : ℝ) (obj : W → ℝ) (w : W) : W :=
  w - lr • gradient obj w

lemma sgdUpdate_def [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (lr : ℝ) (obj : W → ℝ) (w : W) :
    sgdUpdate lr obj w = w - lr • gradient obj w := by rfl

@[simp, grind =]
theorem sgdUpdate_zero_lr [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (obj : W → ℝ) (w : W) :
    sgdUpdate 0 obj w = w := by
  rw [sgdUpdate_def, zero_smul, sub_zero]

/-- Hilbert-space Riesz transpose characterization $\langle \nabla_{\bm{w}} \bar{J}^B(\bm{w}),
\delta\bm{w} \rangle = D\bar{J}^B(\bm{w})[\delta\bm{w}]$ (`NN_FPN.tex`, line 437). -/
theorem inner_gradient_batchDiscObjective {Γ : Type*}
    [NormedAddCommGroup CellSpace] [NormedSpace ℝ CellSpace]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {B : Finset Γ} (hB : B.Nonempty) (ℰ : CellSpace →L[ℝ] Lp ℝ 2 μ)
    {vecΦ : Γ → W → CellSpace} {DvecΦ : Γ → W →L[ℝ] CellSpace}
    (φRef : Γ → CellSpace) {w : W}
    (hΦ : ∀ b ∈ B, HasFDerivAt (vecΦ b) (DvecΦ b) w) (dw : W) :
    ⟪gradient (batchDiscObjective B ℰ vecΦ φRef) w, dw⟫ =
      (B.card : ℝ)⁻¹ * ∑ b ∈ B,
        concentrationDiscrepancyDeriv (ℰ (vecΦ b w)) (ℰ (φRef b)) (ℰ (DvecΦ b dw)) := by
  have hf := hasFDerivAt_batchDiscObjective hB ℰ φRef hΦ
  have hgrad := hf.hasGradientAt.gradient
  calc ⟪gradient (batchDiscObjective B ℰ vecΦ φRef) w, dw⟫
      = (InnerProductSpace.toDual ℝ W (gradient (batchDiscObjective B ℰ vecΦ φRef) w)) dw := by
          rw [InnerProductSpace.toDual_apply_apply]
    _ = ((B.card : ℝ)⁻¹ • ∑ b ∈ B,
          (concentrationDiscrepancyDeriv (ℰ (vecΦ b w)) (ℰ (φRef b))).comp
            (ℰ.comp (DvecΦ b))) dw := by
          rw [hgrad, (InnerProductSpace.toDual ℝ W).apply_symm_apply]
    _ = (B.card : ℝ)⁻¹ * ∑ b ∈ B,
          concentrationDiscrepancyDeriv (ℰ (vecΦ b w)) (ℰ (φRef b)) (ℰ (DvecΦ b dw)) := by
          simp [smul_eq_mul]

/-- Relative $L^2$ concentration error $e_N = \|\phi_{\mathrm{approx}} - \phi\|_{L^2} /
\|\phi\|_{L^2}$ (`NN_FPN.tex`, Section 4, Eq. (39)). -/
def relL2Error (φApprox φRef : Lp ℝ 2 μ) : ℝ :=
  ‖φApprox - φRef‖ / ‖φRef‖

lemma relL2Error_def (φApprox φRef : Lp ℝ 2 μ) :
    relL2Error φApprox φRef = ‖φApprox - φRef‖ / ‖φRef‖ := by rfl

/-- Non-negativity of the relative $L^2$ error. -/
theorem relL2Error_nonneg (φApprox φRef : Lp ℝ 2 μ) :
    0 ≤ relL2Error φApprox φRef :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For any nonzero reference field $\|\phi\| \ne 0$, $e_N = 0 \iff \phi_{\mathrm{approx}} =
\phi$. -/
theorem relL2Error_eq_zero_iff {φApprox φRef : Lp ℝ 2 μ} (hRef : ‖φRef‖ ≠ 0) :
    relL2Error φApprox φRef = 0 ↔ φApprox = φRef := by
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left hRef, norm_eq_zero, sub_eq_zero]

/-- Exact relationship between squared relative $L^2$ error $e_N^2$ and the training discrepancy
$j(\phi_{\mathrm{approx}}; \phi)$. -/
theorem sq_relL2Error_eq_concentrationDiscrepancy (φApprox φRef : Lp ℝ 2 μ) :
    relL2Error φApprox φRef ^ 2 =
      4 * π * concentrationDiscrepancy φApprox φRef / ‖φRef‖ ^ 2 := by
  rw [relL2Error_def, div_pow, concentrationDiscrepancy_def]
  field_simp [Real.pi_ne_zero]

/-- Filter relative-error improvement ratio $r_N = e_N^{\mathrm{FP_N}} / e_N^{\mathrm{P_N}}$
(`NN_FPN.tex`, Section 4, Eq. (40), covering both $r_N^{\mathrm{nn}}$ and
$r_N^{\mathrm{const}}$). -/
def filterErrorRatio (φFPN φPN φRef : Lp ℝ 2 μ) : ℝ :=
  relL2Error φFPN φRef / relL2Error φPN φRef

lemma filterErrorRatio_def (φFPN φPN φRef : Lp ℝ 2 μ) :
    filterErrorRatio φFPN φPN φRef = relL2Error φFPN φRef / relL2Error φPN φRef := by rfl

/-- Cancellation of $\|\phi\|_{L^2}$ in $r_N$ when $\|\phi\|_{L^2} \ne 0$. -/
theorem filterErrorRatio_eq_norm_div_norm {φFPN φPN φRef : Lp ℝ 2 μ} (hRef : ‖φRef‖ ≠ 0) :
    filterErrorRatio φFPN φPN φRef = ‖φFPN - φRef‖ / ‖φPN - φRef‖ := by
  rw [filterErrorRatio_def, relL2Error_def, relL2Error_def, div_div_div_cancel_right₀ hRef]

/-- Strict improvement characterization: for $\|\phi\|_{L^2} \ne 0$ and $\phi_{P_N} \ne \phi$,
$r_N < 1 \iff \|\phi_{FP_N} - \phi\|_{L^2} < \|\phi_{P_N} - \phi\|_{L^2}$
(`NN_FPN.tex`, Section 4, lines 712–717). -/
theorem filterErrorRatio_lt_one_iff {φFPN φPN φRef : Lp ℝ 2 μ}
    (hRef : ‖φRef‖ ≠ 0) (hPN : φPN ≠ φRef) :
    filterErrorRatio φFPN φPN φRef < 1 ↔ ‖φFPN - φRef‖ < ‖φPN - φRef‖ := by
  rw [filterErrorRatio_eq_norm_div_norm hRef,
    div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hPN))]

end OptimizationAndMetrics

/-! ### Appendix B.3: Spectral matrix absolute value $|\tilde{\mathbf{A}}^{(m)}|$ -/

section SpectralMatrixAbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posSemidef_mul_diagonal_mul_transpose (M : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (M * Matrix.diagonal d * Mᵀ).PosSemidef := by
  let S : Matrix ι ι ℝ := M * Matrix.diagonal fun i ↦ Real.sqrt (d i)
  have hSS : S * Sᵀ = M * Matrix.diagonal d * Mᵀ := by
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hsq : (fun i ↦ Real.sqrt (d i) * Real.sqrt (d i)) = d := by
      ext i; exact Real.mul_self_sqrt (hd i)
    rw [hsq, ← Matrix.mul_assoc]
  rw [← hSS]
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self Sᵀ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd

private lemma orthogonal_conj_mul {M : Matrix ι ι ℝ} (hM : Mᵀ * M = 1) (d₁ d₂ : ι → ℝ) :
    (M * Matrix.diagonal d₁ * Mᵀ) * (M * Matrix.diagonal d₂ * Mᵀ) =
      M * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Mᵀ := by
  calc (M * Matrix.diagonal d₁ * Mᵀ) * (M * Matrix.diagonal d₂ * Mᵀ)
      = M * Matrix.diagonal d₁ * ((Mᵀ * M) * (Matrix.diagonal d₂ * Mᵀ)) := by
          simp only [Matrix.mul_assoc]
    _ = M * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Mᵀ := by
          rw [hM, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = M * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Mᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

/-- Spectral matrix absolute value
$|\mathbf{A}| = \mathbf{V} |\bm{\Lambda}| \mathbf{V}^\top$ of a real symmetric (`IsHermitian`)
matrix $\mathbf{A}$ (`NN_FPN.tex`, Appendix B.3, lines 1755–1769). -/
def symmMatrixAbs (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : Matrix ι ι ℝ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ |hA.eigenvalues i|) *
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

lemma symmMatrixAbs_def (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    symmMatrixAbs A hA =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ |hA.eigenvalues i|) *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by rfl

/-- Positive semidefiniteness of $|\mathbf{A}|$. -/
theorem posSemidef_symmMatrixAbs (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (symmMatrixAbs A hA).PosSemidef :=
  posSemidef_mul_diagonal_mul_transpose _ fun i ↦ abs_nonneg (hA.eigenvalues i)

/-- Symmetry (`IsHermitian`) of $|\mathbf{A}|$. -/
theorem isHermitian_symmMatrixAbs (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (symmMatrixAbs A hA).IsHermitian :=
  (posSemidef_symmMatrixAbs A hA).isHermitian

@[simp, grind =]
theorem transpose_symmMatrixAbs (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (symmMatrixAbs A hA)ᵀ = symmMatrixAbs A hA := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    isHermitian_symmMatrixAbs A hA

/-- Spectral square identity $|\mathbf{A}|^2 = \mathbf{A}^2$. -/
theorem symmMatrixAbs_mul_self (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    symmMatrixAbs A hA * symmMatrixAbs A hA = A * A := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      show (RCLike.ofReal ∘ hA.eigenvalues) = hA.eigenvalues from rfl] at h
  rw [symmMatrixAbs_def, orthogonal_conj_mul hUTU]
  conv_rhs => rw [hspec, orthogonal_conj_mul hUTU]
  rw [show (fun i ↦ |hA.eigenvalues i| * |hA.eigenvalues i|) =
      fun i ↦ hA.eigenvalues i * hA.eigenvalues i from
    funext fun i ↦ abs_mul_abs_self (hA.eigenvalues i)]

/-- Orthogonal-basis independence of `symmMatrixAbs`: for ANY orthogonal matrix
$\mathbf{V} \in \mathrm{O}(\iota)$ and real eigenvalues $\bm{\Lambda} : \iota \to \mathbb{R}$
satisfying $\mathbf{A} = \mathbf{V} \, \mathrm{diag}(\bm{\Lambda}) \, \mathbf{V}^\top$,
$\mathbf{V} \, \mathrm{diag}(|\bm{\Lambda}|) \, \mathbf{V}^\top = |\mathbf{A}|$
(`NN_FPN.tex`, Appendix B.3, lines 1757–1769). -/
theorem symmMatrixAbs_eq_of_orthogonal_diag {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (V : Matrix.orthogonalGroup ι ℝ) (Λ : ι → ℝ)
    (hdecomp : A = V.1 * Matrix.diagonal Λ * V.1ᵀ) :
    V.1 * Matrix.diagonal (fun i ↦ |Λ i|) * V.1ᵀ = symmMatrixAbs A hA := by
  set B : Matrix ι ι ℝ := V.1 * Matrix.diagonal (fun i ↦ |Λ i|) * V.1ᵀ
  have hB_psd : B.PosSemidef := posSemidef_mul_diagonal_mul_transpose V.1 fun i ↦ abs_nonneg (Λ i)
  have hVTV : V.1ᵀ * V.1 = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp V.2
  have hB_sq : B ^ 2 = (symmMatrixAbs A hA) ^ 2 := by
    rw [sq, sq, symmMatrixAbs_mul_self A hA, hdecomp,
      orthogonal_conj_mul hVTV, orthogonal_conj_mul hVTV,
      show (fun i ↦ |Λ i| * |Λ i|) = fun i ↦ Λ i * Λ i from
        funext fun i ↦ abs_mul_abs_self (Λ i)]
  exact (CFC.sq_eq_sq_iff B (symmMatrixAbs A hA)
    (Matrix.nonneg_iff_posSemidef.mpr hB_psd)
    (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_symmMatrixAbs A hA))).mp hB_sq

/-- On any positive semidefinite matrix, `symmMatrixAbs A hA = A`. -/
theorem symmMatrixAbs_eq_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    symmMatrixAbs A hA.isHermitian = A := by
  have hsq : (symmMatrixAbs A hA.isHermitian) ^ 2 = A ^ 2 := by
    rw [sq, sq, symmMatrixAbs_mul_self]
  exact (CFC.sq_eq_sq_iff (symmMatrixAbs A hA.isHermitian) A
    (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_symmMatrixAbs A hA.isHermitian))
    (Matrix.nonneg_iff_posSemidef.mpr hA)).mp hsq

end SpectralMatrixAbs

/-! ### Appendix B.3 & Section 3.1: 2D mesh and invertible cell reconstruction $\mathcal{E}$ -/

section CellReconstruction

/-- Uniform 2D rectangular mesh dividing $D = (0, L_x) \times (0, L_y)$ into $N_x \times N_y$
open rectangular cells $C_{i,j} = (x_{i-1/2}, x_{i+1/2}) \times (y_{j-1/2}, y_{j+1/2})$ of size
$\Delta x = L_x / N_x$ and $\Delta y = L_y / N_y$ (`NN_FPN.tex`, Appendix B.3, line 1752). -/
@[ext]
structure RectGrid2D where
  /-- Number of mesh cells along the $x$-axis. -/
  N_x : ℕ
  /-- Number of mesh cells along the $y$-axis. -/
  N_y : ℕ
  /-- Horizontal domain length $L_x > 0$. -/
  L_x : ℝ
  /-- Vertical domain length $L_y > 0$. -/
  L_y : ℝ
  /-- Positive cell count along $x$. -/
  hNx : 0 < N_x
  /-- Positive cell count along $y$. -/
  hNy : 0 < N_y
  /-- Positive horizontal domain length. -/
  hLx : 0 < L_x
  /-- Positive vertical domain length. -/
  hLy : 0 < L_y

/-- Concrete non-degenerate square mesh constructor on $(0, L)^2$ with $N_x \times N_y$ cells. -/
def squareRectGrid2D (N_x N_y : ℕ) (L : ℝ)
    (hNx : 0 < N_x) (hNy : 0 < N_y) (hL : 0 < L) : RectGrid2D :=
  ⟨N_x, N_y, L, L, hNx, hNy, hL, hL⟩

/-- Horizontal cell width $\Delta x = L_x / N_x$. -/
def RectGrid2D.dx (G : RectGrid2D) : ℝ := G.L_x / (G.N_x : ℝ)

/-- Vertical cell width $\Delta y = L_y / N_y$. -/
def RectGrid2D.dy (G : RectGrid2D) : ℝ := G.L_y / (G.N_y : ℝ)

/-- Strict positivity $0 < \Delta x$ of the horizontal mesh spacing. -/
theorem RectGrid2D.dx_pos (G : RectGrid2D) : 0 < G.dx :=
  div_pos G.hLx (Nat.cast_pos.mpr G.hNx)

/-- Strict positivity $0 < \Delta y$ of the vertical mesh spacing. -/
theorem RectGrid2D.dy_pos (G : RectGrid2D) : 0 < G.dy :=
  div_pos G.hLy (Nat.cast_pos.mpr G.hNy)

/-- Open rectangular spatial domain $D = (0, L_x) \times (0, L_y) \subseteq \mathbb{R}^2$. -/
def RectGrid2D.domain (G : RectGrid2D) : Set (ℝ × ℝ) :=
  Set.Ioo 0 G.L_x ×ˢ Set.Ioo 0 G.L_y

/-- Cell center $\bm{x}_{i,j} = ((i + 1/2)\Delta x, (j + 1/2)\Delta y) \in D$. -/
def RectGrid2D.cellCenter (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) : ℝ × ℝ :=
  (((i.1 : ℝ) + 1 / 2) * G.dx, ((j.1 : ℝ) + 1 / 2) * G.dy)

/-- Open mesh cell
$C_{i,j} = (i \Delta x, (i + 1)\Delta x) \times (j \Delta y, (j + 1)\Delta y)$. -/
def RectGrid2D.cellRect (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) : Set (ℝ × ℝ) :=
  Set.Ioo ((i.1 : ℝ) * G.dx) (((i.1 : ℝ) + 1) * G.dx) ×ˢ
    Set.Ioo ((j.1 : ℝ) * G.dy) (((j.1 : ℝ) + 1) * G.dy)

/-- Measurability of each open rectangular cell $C_{i,j}$. -/
theorem RectGrid2D.measurableSet_cellRect (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) :
    MeasurableSet (G.cellRect i j) :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- Every cell center $\bm{x}_{i,j}$ belongs to its cell $C_{i,j}$. -/
theorem RectGrid2D.cellCenter_mem_cellRect (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) :
    G.cellCenter i j ∈ G.cellRect i j := by
  simp only [RectGrid2D.cellCenter, RectGrid2D.cellRect, Set.mem_prod, Set.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [G.dx_pos, G.dy_pos]

/-- Every mesh cell $C_{i,j}$ is contained in $D = (0, L_x) \times (0, L_y)$. -/
theorem RectGrid2D.cellRect_subset_domain (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) :
    G.cellRect i j ⊆ G.domain := by
  intro p hp
  have hi_le : ((i.1 : ℝ) + 1) * G.dx ≤ G.L_x := by
    have h1 : ((i.1 : ℝ) + 1) ≤ (G.N_x : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    have hNx0 : (G.N_x : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.hNx).ne'
    calc ((i.1 : ℝ) + 1) * G.dx ≤ (G.N_x : ℝ) * (G.L_x / (G.N_x : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 G.dx_pos.le
      _ = G.L_x := mul_div_cancel₀ G.L_x hNx0
  have hj_le : ((j.1 : ℝ) + 1) * G.dy ≤ G.L_y := by
    have h1 : ((j.1 : ℝ) + 1) ≤ (G.N_y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hNy0 : (G.N_y : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.hNy).ne'
    calc ((j.1 : ℝ) + 1) * G.dy ≤ (G.N_y : ℝ) * (G.L_y / (G.N_y : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 G.dy_pos.le
      _ = G.L_y := mul_div_cancel₀ G.L_y hNy0
  exact ⟨⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) G.dx_pos.le) hp.1.1,
      lt_of_lt_of_le hp.1.2 hi_le⟩,
    ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) G.dy_pos.le) hp.2.1,
      lt_of_lt_of_le hp.2.2 hj_le⟩⟩

/-- Distinct mesh cells $C_{i,j}$ and $C_{i',j'}$ are disjoint. -/
theorem RectGrid2D.disjoint_cellRect (G : RectGrid2D) {i i' : Fin G.N_x} {j j' : Fin G.N_y}
    (hne : (i, j) ≠ (i', j')) : Disjoint (G.cellRect i j) (G.cellRect i' j') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := fun h ↦ hne (congrArg (Prod.mk i) h)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : ((j.1 : ℝ) + 1) ≤ (j'.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hp.2.2, hp'.2.1, mul_le_mul_of_nonneg_right hle G.dy_pos.le]
    · have hle : ((j'.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hp'.2.2, hp.2.1, mul_le_mul_of_nonneg_right hle G.dy_pos.le]
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : ((i.1 : ℝ) + 1) ≤ (i'.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hp.1.2, hp'.1.1, mul_le_mul_of_nonneg_right hle G.dx_pos.le]
    · have hle : ((i'.1 : ℝ) + 1) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hp'.1.2, hp.1.1, mul_le_mul_of_nonneg_right hle G.dx_pos.le]

/-- Exact Lebesgue measure $\mathrm{vol}(C_{i,j}) = \Delta x \, \Delta y$ on $D$. -/
theorem RectGrid2D.volume_restrict_cellRect (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) :
    (volume.restrict G.domain) (G.cellRect i j) = ENNReal.ofReal (G.dx * G.dy) := by
  rw [Measure.restrict_apply (G.measurableSet_cellRect i j),
    Set.inter_eq_left.mpr (G.cellRect_subset_domain i j), RectGrid2D.cellRect,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have hx : ((i.1 : ℝ) + 1) * G.dx - (i.1 : ℝ) * G.dx = G.dx := by ring
  have hy : ((j.1 : ℝ) + 1) * G.dy - (j.1 : ℝ) * G.dy = G.dy := by ring
  rw [hx, hy, ← ENNReal.ofReal_mul G.dx_pos.le]

private lemma RectGrid2D.measure_cellRect_ne_top (G : RectGrid2D)
    (i : Fin G.N_x) (j : Fin G.N_y) :
    (volume.restrict G.domain) (G.cellRect i j) ≠ ∞ := by
  rw [G.volume_restrict_cellRect i j]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Lebesgue area $\mu_{\mathrm{real}}(C_{i,j}) = \Delta x \, \Delta y$ on $D$. -/
theorem RectGrid2D.measureReal_restrict_cellRect (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) :
    (volume.restrict G.domain).real (G.cellRect i j) = G.dx * G.dy := by
  rw [measureReal_def, G.volume_restrict_cellRect i j,
    ENNReal.toReal_ofReal (mul_pos G.dx_pos G.dy_pos).le]

private def RectGrid2D.cellBasisLp (G : RectGrid2D) (i : Fin G.N_x) (j : Fin G.N_y) :
    Lp ℝ 2 (volume.restrict G.domain) :=
  indicatorConstLp 2 (G.measurableSet_cellRect i j) (G.measure_cellRect_ne_top i j) (1 : ℝ)

private lemma RectGrid2D.inner_cellBasisLp (G : RectGrid2D)
    (i i' : Fin G.N_x) (j j' : Fin G.N_y) :
    ⟪G.cellBasisLp i j, G.cellBasisLp i' j'⟫ =
      if (i, j) = (i', j') then G.dx * G.dy else 0 := by
  rw [RectGrid2D.cellBasisLp, RectGrid2D.cellBasisLp,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one
      (G.measurableSet_cellRect i j) (G.measurableSet_cellRect i' j')
      (G.measure_cellRect_ne_top i j) (G.measure_cellRect_ne_top i' j')]
  by_cases heq : (i, j) = (i', j')
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    simp [G.measureReal_restrict_cellRect i j]
  · simp [heq, (G.disjoint_cellRect heq).inter_eq]

private def evalCellCLM (N_x N_y : ℕ) (i : Fin N_x) (j : Fin N_y) :
    (Fin N_x → Fin N_y → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N_y ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N_x ↦ Fin N_y → ℝ) i)

/-- Continuous linear piecewise-constant cell reconstruction operator
$\mathcal{E} : (\mathrm{Fin}\,N_x \to \mathrm{Fin}\,N_y \to \mathbb{R}) \to_L L^2(D)$
mapping cell averages $u_{i,j}$ to $\sum_{i,j} u_{i,j} \mathbf{1}_{C_{i,j}}$
(`NN_FPN.tex`, Section 3.1 line 404 and Appendix B.3 line 1752). -/
def cellReconstruction (G : RectGrid2D) :
    (Fin G.N_x → Fin G.N_y → ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict G.domain) :=
  ∑ i : Fin G.N_x, ∑ j : Fin G.N_y,
    (evalCellCLM G.N_x G.N_y i j).smulRight (G.cellBasisLp i j)

private lemma cellReconstruction_eq_sum (G : RectGrid2D) (u : Fin G.N_x → Fin G.N_y → ℝ) :
    cellReconstruction G u = ∑ i : Fin G.N_x, ∑ j : Fin G.N_y, u i j • G.cellBasisLp i j := by
  simp [cellReconstruction, evalCellCLM]

private lemma lp_coeFn_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simpa using hx
  | insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hadd.trans (by rw [Pi.add_apply, hsum])

/-- Pointwise a.e. formula for `cellReconstruction G u` on $D$. -/
theorem cellReconstruction_coeFn_ae (G : RectGrid2D) (u : Fin G.N_x → Fin G.N_y → ℝ) :
    ∀ᵐ p ∂(volume.restrict G.domain),
      cellReconstruction G u p =
        ∑ i : Fin G.N_x, ∑ j : Fin G.N_y, (G.cellRect i j).indicator (fun _ ↦ u i j) p := by
  rw [cellReconstruction_eq_sum]
  have h1 : ∀ i : Fin G.N_x, ∀ j : Fin G.N_y,
      ∀ᵐ p ∂(volume.restrict G.domain),
        (u i j • G.cellBasisLp i j) p = (G.cellRect i j).indicator (fun _ ↦ u i j) p := by
    intro i j
    filter_upwards [Lp.coeFn_smul (u i j) (G.cellBasisLp i j),
      indicatorConstLp_coeFn (p := 2) (hs := G.measurableSet_cellRect i j)
        (hμs := G.measure_cellRect_ne_top i j) (c := (1 : ℝ))] with p hsmul hind
    rw [hsmul, Pi.smul_apply, RectGrid2D.cellBasisLp, hind, smul_eq_mul]
    by_cases hp : p ∈ G.cellRect i j <;> simp [hp]
  have h2 : ∀ i : Fin G.N_x,
      ∀ᵐ p ∂(volume.restrict G.domain),
        (∑ j : Fin G.N_y, u i j • G.cellBasisLp i j) p =
          ∑ j : Fin G.N_y, (G.cellRect i j).indicator (fun _ ↦ u i j) p := by
    intro i
    filter_upwards [lp_coeFn_finset_sum Finset.univ (fun j : Fin G.N_y ↦ u i j • G.cellBasisLp i j),
      eventually_all.mpr (h1 i)] with p hsum hpj
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ hpj j
  filter_upwards [lp_coeFn_finset_sum Finset.univ
      (fun i : Fin G.N_x ↦ ∑ j : Fin G.N_y, u i j • G.cellBasisLp i j),
    eventually_all.mpr h2] with p hsum hpi
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ hpi i

/-- Exact $L^2(D)$ inner-product identity for `cellReconstruction G`:
$\langle \mathcal{E}u, \mathcal{E}v \rangle_{L^2(D)} =
\Delta x \, \Delta y \sum_{i,j} u_{i,j} v_{i,j}$. -/
theorem inner_cellReconstruction (G : RectGrid2D) (u v : Fin G.N_x → Fin G.N_y → ℝ) :
    ⟪cellReconstruction G u, cellReconstruction G v⟫ =
      G.dx * G.dy * ∑ i : Fin G.N_x, ∑ j : Fin G.N_y, u i j * v i j := by
  rw [cellReconstruction_eq_sum, cellReconstruction_eq_sum]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, G.inner_cellBasisLp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp; ring
    · intro j' _ hjj'
      have hne : (i, j) ≠ (i, j') := fun h ↦ hjj' (Prod.ext_iff.mp h).2.symm
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  · intro i' _ hii'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : (i, j) ≠ (i', j') := fun h ↦ hii' (Prod.ext_iff.mp h).1.symm
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Exact $L^2(D)$ norm-squared scaling of `cellReconstruction G`:
$\|\mathcal{E}u\|_{L^2(D)}^2 = \Delta x \, \Delta y \sum_{i,j} u_{i,j}^2$. -/
theorem norm_sq_cellReconstruction (G : RectGrid2D) (u : Fin G.N_x → Fin G.N_y → ℝ) :
    ‖cellReconstruction G u‖ ^ 2 =
      G.dx * G.dy * ∑ i : Fin G.N_x, ∑ j : Fin G.N_y, u i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cellReconstruction]
  simp_rw [sq]

/-- Cell-averaging left inverse of `cellReconstruction G` (`NN_FPN.tex`, Eq. (49), line 1774):
$\frac{1}{\Delta x \, \Delta y} \int_{C_{i,j}} (\mathcal{E}u)(x, y) \, dx \, dy = u_{i,j}$. -/
theorem setIntegral_cellReconstruction_cellRect (G : RectGrid2D)
    (u : Fin G.N_x → Fin G.N_y → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) :
    (1 / (G.dx * G.dy)) *
        (∫ p in G.cellRect i j, cellReconstruction G u p ∂(volume.restrict G.domain)) =
      u i j := by
  have h1 : (∫ p in G.cellRect i j, cellReconstruction G u p ∂(volume.restrict G.domain)) =
      ⟪G.cellBasisLp i j, cellReconstruction G u⟫ :=
    (L2.inner_indicatorConstLp_one (G.measurableSet_cellRect i j)
      (G.measure_cellRect_ne_top i j) (cellReconstruction G u)).symm
  rw [h1, cellReconstruction_eq_sum]
  simp_rw [inner_sum, real_inner_smul_right, G.inner_cellBasisLp]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hpos : G.dx * G.dy ≠ 0 := (mul_pos G.dx_pos G.dy_pos).ne'
      calc 1 / (G.dx * G.dy) * (u i j * (G.dx * G.dy))
          = u i j * ((G.dx * G.dy) / (G.dx * G.dy)) := by ring
        _ = u i j := by rw [div_self hpos, mul_one]
    · intro j' _ hjj'
      have hne : (i, j) ≠ (i, j') := fun h ↦ hjj' (Prod.ext_iff.mp h).2.symm
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  · intro i' _ hii'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : (i, j) ≠ (i', j') := fun h ↦ hii' (Prod.ext_iff.mp h).1.symm
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Injectivity of the cell reconstruction operator $\mathcal{E}$ (`NN_FPN.tex`, line 404). -/
theorem cellReconstruction_injective (G : RectGrid2D) :
    Function.Injective (cellReconstruction G) := by
  intro u v huv
  ext i j
  rw [← setIntegral_cellReconstruction_cellRect G u i j, huv,
    setIntegral_cellReconstruction_cellRect G v i j]

/-- Linear equivalence induced by `cellReconstruction G` onto the subspace of cellwise-constant
functions in $L^2(D)$ (`NN_FPN.tex`, Section 3.1, line 404). -/
def cellReconstructionLinearEquiv (G : RectGrid2D) :
    (Fin G.N_x → Fin G.N_y → ℝ) ≃ₗ[ℝ] LinearMap.range (cellReconstruction G).toLinearMap :=
  LinearEquiv.ofInjective (cellReconstruction G).toLinearMap (cellReconstruction_injective G)

@[simp, grind =]
theorem coe_cellReconstructionLinearEquiv (G : RectGrid2D) (u : Fin G.N_x → Fin G.N_y → ℝ) :
    (cellReconstructionLinearEquiv G u : Lp ℝ 2 (volume.restrict G.domain)) =
      cellReconstruction G u := by rfl

end CellReconstruction

/-! ### Appendix B.3: 2D second-order MUSCL finite-volume spatial operator (`\label{eq:fv}`) -/

section FiniteVolumeMUSCL

/-- Periodic cyclic index shift $i \mapsto (i + 1) \bmod N$ on `Fin N` for $0 < N$, bundled as an
equivalence with inverse $i \mapsto (i + N - 1) \bmod N$. -/
def periodicShiftEquiv {N : ℕ} (hN : 0 < N) : Fin N ≃ Fin N where
  toFun i := ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩
  invFun i := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv i := by
    ext
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt i.2) with htop | hlt
    · have hi : i.1 + 1 = N := htop
      rw [hi, Nat.mod_self, zero_add]
      have hsub : N - 1 = i.1 := by omega
      rw [hsub, Nat.mod_eq_of_lt i.2]
    · rw [Nat.mod_eq_of_lt hlt]
      have hcalc : i.1 + 1 + N - 1 = i.1 + N := by omega
      rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext
    dsimp only
    rcases Nat.eq_zero_or_pos i.1 with hzero | hpos
    · rw [hzero, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hN zero_lt_one)]
      have h1 : N - 1 + 1 = N := by omega
      rw [h1, Nat.mod_self]
    · have hcalc : i.1 + N - 1 = i.1 - 1 + N := by omega
      have hlt : i.1 - 1 < N := by omega
      rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hpos,
        Nat.mod_eq_of_lt i.2]

/-- On interior indices $i + 1 < N$, `periodicShiftEquiv` agrees with the exact forward shift
$i + 1$, and for $1 \le i$ its inverse agrees with the exact backward shift $i - 1$. -/
theorem periodicShiftEquiv_interior {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (i.1 + 1 < N → (periodicShiftEquiv hN i).1 = i.1 + 1) ∧
      (1 ≤ i.1 → ((periodicShiftEquiv hN).symm i).1 = i.1 - 1) := by
  refine ⟨fun hlt ↦ Nat.mod_eq_of_lt hlt, fun hpos ↦ ?_⟩
  change (i.1 + N - 1) % N = i.1 - 1
  rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Component-wise horizontal `minmod` difference limiter
$(\mathbf{p}_{i,j}^x)_m = \mathrm{minmod}(v_{i+1,j,m} - v_{i,j,m},\; v_{i,j,m} - v_{i-1,j,m})$
(`NN_FPN.tex`, Appendix B.3, Eq. (52a), line 1807). -/
def fvSlopeX (G : RectGrid2D) (v : Fin G.N_x → Fin G.N_y → ι → ℝ)
    (i : Fin G.N_x) (j : Fin G.N_y) (m : ι) : ℝ :=
  minmod (v (periodicShiftEquiv G.hNx i) j m - v i j m)
    (v i j m - v ((periodicShiftEquiv G.hNx).symm i) j m)

/-- Component-wise vertical `minmod` difference limiter
$(\mathbf{p}_{i,j}^y)_m = \mathrm{minmod}(v_{i,j+1,m} - v_{i,j,m},\; v_{i,j,m} - v_{i,j-1,m})$
(`NN_FPN.tex`, Appendix B.3, Eq. (52b), line 1808). -/
def fvSlopeY (G : RectGrid2D) (v : Fin G.N_x → Fin G.N_y → ι → ℝ)
    (i : Fin G.N_x) (j : Fin G.N_y) (m : ι) : ℝ :=
  minmod (v i (periodicShiftEquiv G.hNy j) m - v i j m)
    (v i j m - v i ((periodicShiftEquiv G.hNy).symm j) m)

/-- Left reconstructed interface state $\mathbf{v}_{i+1/2,j}^- = \mathbf{v}_{i,j} +
\frac{\Delta x}{2} \mathbf{p}_{i,j}^x$ (`NN_FPN.tex`, Eq. (51a), line 1798). -/
def fvInterfaceXMinus (G : RectGrid2D) (v : Fin G.N_x → Fin G.N_y → ι → ℝ)
    (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  v i j + (G.dx / 2) • fvSlopeX G v i j

/-- Right reconstructed interface state $\mathbf{v}_{i+1/2,j}^+ = \mathbf{v}_{i+1,j} -
\frac{\Delta x}{2} \mathbf{p}_{i+1,j}^x$ (`NN_FPN.tex`, Eq. (51a), line 1799). -/
def fvInterfaceXPlus (G : RectGrid2D) (v : Fin G.N_x → Fin G.N_y → ι → ℝ)
    (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  let iNext := periodicShiftEquiv G.hNx i
  v iNext j - (G.dx / 2) • fvSlopeX G v iNext j

/-- Bottom reconstructed interface state $\mathbf{v}_{i,j+1/2}^- = \mathbf{v}_{i,j} +
\frac{\Delta y}{2} \mathbf{p}_{i,j}^y$ (`NN_FPN.tex`, Eq. (51b), line 1800). -/
def fvInterfaceYMinus (G : RectGrid2D) (v : Fin G.N_x → Fin G.N_y → ι → ℝ)
    (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  v i j + (G.dy / 2) • fvSlopeY G v i j

/-- Top reconstructed interface state $\mathbf{v}_{i,j+1/2}^+ = \mathbf{v}_{i,j+1} -
\frac{\Delta y}{2} \mathbf{p}_{i,j+1}^y$ (`NN_FPN.tex`, Eq. (51b), line 1801). -/
def fvInterfaceYPlus (G : RectGrid2D) (v : Fin G.N_x → Fin G.N_y → ι → ℝ)
    (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  let jNext := periodicShiftEquiv G.hNy j
  v i jNext - (G.dy / 2) • fvSlopeY G v i jNext

/-- Upwind Rusanov/Roe numerical flux across vertical face $(i + 1/2, j)$:
$\mathbf{F}_{i+1/2,j}^x = \frac{1}{2} \tilde{\mathbf{A}}^{(1)} (\mathbf{v}_{i+1/2,j}^- +
\mathbf{v}_{i+1/2,j}^+) - \frac{1}{2} |\tilde{\mathbf{A}}^{(1)}| (\mathbf{v}_{i+1/2,j}^+ -
\mathbf{v}_{i+1/2,j}^-)$. -/
def fvNumFluxX (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  (1 / 2 : ℝ) • (A₁ *ᵥ (fvInterfaceXMinus G v i j + fvInterfaceXPlus G v i j)) -
    (1 / 2 : ℝ) • (symmMatrixAbs A₁ hA₁ *ᵥ (fvInterfaceXPlus G v i j - fvInterfaceXMinus G v i j))

/-- Upwind Rusanov/Roe numerical flux across horizontal face $(i, j + 1/2)$:
$\mathbf{F}_{i,j+1/2}^y = \frac{1}{2} \tilde{\mathbf{A}}^{(2)} (\mathbf{v}_{i,j+1/2}^- +
\mathbf{v}_{i,j+1/2}^+) - \frac{1}{2} |\tilde{\mathbf{A}}^{(2)}| (\mathbf{v}_{i,j+1/2}^+ -
\mathbf{v}_{i,j+1/2}^-)$. -/
def fvNumFluxY (G : RectGrid2D) (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  (1 / 2 : ℝ) • (A₂ *ᵥ (fvInterfaceYMinus G v i j + fvInterfaceYPlus G v i j)) -
    (1 / 2 : ℝ) • (symmMatrixAbs A₂ hA₂ *ᵥ (fvInterfaceYPlus G v i j - fvInterfaceYMinus G v i j))

/-- Finite-volume advective flux divergence on cell $(i, j)$:
$\frac{1}{\Delta x}(\mathbf{F}_{i+1/2,j}^x - \mathbf{F}_{i-1/2,j}^x) +
\frac{1}{\Delta y}(\mathbf{F}_{i,j+1/2}^y - \mathbf{F}_{i,j-1/2}^y)$
(`\label{eq:fv}`, `NN_FPN.tex`, lines 1780–1789). -/
def fvFluxDiv (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  (1 / G.dx) • (fvNumFluxX G A₁ hA₁ v i j -
      fvNumFluxX G A₁ hA₁ v ((periodicShiftEquiv G.hNx).symm i) j) +
    (1 / G.dy) • (fvNumFluxY G A₂ hA₂ v i j -
      fvNumFluxY G A₂ hA₂ v i ((periodicShiftEquiv G.hNy).symm j))

/-- Exact term-by-term algebraic agreement of `fvFluxDiv` with the four-line stencil in
`\label{eq:fv}` (`NN_FPN.tex`, lines 1780–1789). -/
theorem fvFluxDiv_eq_stencil (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) :
    let iPrev := (periodicShiftEquiv G.hNx).symm i
    let jPrev := (periodicShiftEquiv G.hNy).symm j
    fvFluxDiv G A₁ hA₁ A₂ hA₂ v i j =
      (1 / (2 * G.dx)) • (A₁ *ᵥ ((fvInterfaceXMinus G v i j + fvInterfaceXPlus G v i j) -
          (fvInterfaceXMinus G v iPrev j + fvInterfaceXPlus G v iPrev j))) -
        (1 / (2 * G.dx)) • (symmMatrixAbs A₁ hA₁ *ᵥ
          (fvInterfaceXPlus G v i j - (fvInterfaceXMinus G v i j + fvInterfaceXPlus G v iPrev j) +
            fvInterfaceXMinus G v iPrev j)) +
        (1 / (2 * G.dy)) • (A₂ *ᵥ ((fvInterfaceYMinus G v i j + fvInterfaceYPlus G v i j) -
          (fvInterfaceYMinus G v i jPrev + fvInterfaceYPlus G v i jPrev))) -
        (1 / (2 * G.dy)) • (symmMatrixAbs A₂ hA₂ *ᵥ
          (fvInterfaceYPlus G v i j - (fvInterfaceYMinus G v i j + fvInterfaceYPlus G v i jPrev) +
            fvInterfaceYMinus G v i jPrev)) := by
  intro iPrev jPrev
  ext m
  simp only [fvFluxDiv, fvNumFluxX, fvNumFluxY, iPrev, jPrev, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, Matrix.mulVec_add]
  ring

/-- Spatially constant moment fields have identically zero finite-volume flux divergence. -/
theorem fvFluxDiv_const (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (v₀ : ι → ℝ)
    (i : Fin G.N_x) (j : Fin G.N_y) :
    fvFluxDiv G A₁ hA₁ A₂ hA₂ (fun _ _ ↦ v₀) i j = 0 := by
  have hsx : ∀ i', fvSlopeX G (fun _ _ ↦ v₀) i' j = 0 := by intro i'; ext m; simp [fvSlopeX]
  have hsy : ∀ j', fvSlopeY G (fun _ _ ↦ v₀) i j' = 0 := by intro j'; ext m; simp [fvSlopeY]
  ext m
  simp [fvFluxDiv, fvNumFluxX, fvNumFluxY, fvInterfaceXMinus, fvInterfaceXPlus,
    fvInterfaceYMinus, fvInterfaceYPlus, hsx, hsy]

/-- Discrete conservation of the MUSCL finite-volume numerical flux over the periodic mesh:
$\sum_{i=0}^{N_x - 1} \sum_{j=0}^{N_y - 1} (\text{fvFluxDiv}\;\vec{\mathbf{v}})_{i,j} = 0$. -/
theorem sum_fvFluxDiv_eq_zero (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (v : Fin G.N_x → Fin G.N_y → ι → ℝ) :
    (∑ i : Fin G.N_x, ∑ j : Fin G.N_y, fvFluxDiv G A₁ hA₁ A₂ hA₂ v i j) = 0 := by
  have hx : ∀ j : Fin G.N_y,
      (∑ i : Fin G.N_x, (fvNumFluxX G A₁ hA₁ v i j -
        fvNumFluxX G A₁ hA₁ v ((periodicShiftEquiv G.hNx).symm i) j)) = 0 := by
    intro j
    rw [Finset.sum_sub_distrib,
      Equiv.sum_comp (periodicShiftEquiv G.hNx).symm (fun i ↦ fvNumFluxX G A₁ hA₁ v i j), sub_self]
  have hy : ∀ i : Fin G.N_x,
      (∑ j : Fin G.N_y, (fvNumFluxY G A₂ hA₂ v i j -
        fvNumFluxY G A₂ hA₂ v i ((periodicShiftEquiv G.hNy).symm j))) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib,
      Equiv.sum_comp (periodicShiftEquiv G.hNy).symm (fun j ↦ fvNumFluxY G A₂ hA₂ v i j), sub_self]
  simp only [fvFluxDiv, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i j ↦ fvNumFluxX G A₁ hA₁ v i j -
    fvNumFluxX G A₁ hA₁ v ((periodicShiftEquiv G.hNx).symm i) j)]
  simp_rw [hx, hy, Finset.sum_const_zero, smul_zero, add_zero]

/-- Semi-discrete finite-volume spatial operator $\mathbf{L}(\sigma_f)\vec{\mathbf{v}}$ combining
MUSCL advective flux divergence, absorption, scattering, and spectral filtering on cell $(i, j)$
(`\label{eq:fv}` and `\label{eq:fv_vec}`, `NN_FPN.tex`, lines 1778–1793 and 1824). -/
def fvSpatialOp (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (G_mat F_mat : Matrix ι ι ℝ)
    (σ_a σ_s σ_f : Fin G.N_x → Fin G.N_y → ℝ)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) : ι → ℝ :=
  fvFluxDiv G A₁ hA₁ A₂ hA₂ v i j +
    σ_a i j • v i j +
    σ_s i j • (G_mat *ᵥ v i j) +
    σ_f i j • (F_mat *ᵥ v i j)

lemma fvSpatialOp_def (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (G_mat F_mat : Matrix ι ι ℝ)
    (σ_a σ_s σ_f : Fin G.N_x → Fin G.N_y → ℝ)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) :
    fvSpatialOp G A₁ hA₁ A₂ hA₂ G_mat F_mat σ_a σ_s σ_f v i j =
      fvFluxDiv G A₁ hA₁ A₂ hA₂ v i j +
        σ_a i j • v i j +
        σ_s i j • (G_mat *ᵥ v i j) +
        σ_f i j • (F_mat *ᵥ v i j) := by rfl

/-- Cell-wise three-column discrete operator feature matrix $\bm{\xi}_{i,j}(\vec{\mathbf{v}}) \in
\mathbb{R}^{\iota \times 3}$ (`NN_FPN.tex`, Eq. (15) and Appendix B.3 lines 1819, 1827). -/
def fvFeatureMatrix (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (G_mat : Matrix ι ι ℝ)
    (σ_a σ_s : Fin G.N_x → Fin G.N_y → ℝ)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) :
    Matrix ι (Fin 3) ℝ :=
  Matrix.of fun m col ↦
    match col with
    | 0 => fvFluxDiv G A₁ hA₁ A₂ hA₂ v i j m
    | 1 => (σ_a i j + σ_s i j) * v i j m
    | 2 => σ_s i j * (((G_mat - 1) *ᵥ v i j) m)

/-- Summing the three columns of `fvFeatureMatrix` at cell $(i, j)$ recovers the unfiltered
discrete transport operator (`fvSpatialOp` with $\sigma_f = 0$). -/
theorem sum_cols_fvFeatureMatrix_eq (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (G_mat F_mat : Matrix ι ι ℝ)
    (σ_a σ_s : Fin G.N_x → Fin G.N_y → ℝ)
    (v : Fin G.N_x → Fin G.N_y → ι → ℝ) (i : Fin G.N_x) (j : Fin G.N_y) (m : ι) :
    (∑ col : Fin 3, fvFeatureMatrix G A₁ hA₁ A₂ hA₂ G_mat σ_a σ_s v i j m col) =
      fvSpatialOp G A₁ hA₁ A₂ hA₂ G_mat F_mat σ_a σ_s (fun _ _ ↦ 0) v i j m := by
  rw [Fin.sum_univ_three]
  simp only [fvFeatureMatrix, Matrix.of_apply, fvSpatialOp_def, zero_smul, Pi.add_apply,
    Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply]
  ring

/-- Data-driven semi-discrete spatial operator
$\mathbf{L}(\Sigma_f(\bm{\xi}(\vec{\mathbf{v}}), \vec{\mathbf{s}}; \bm{w})) \vec{\mathbf{v}}$
(`\label{eq:fv_vec}`, `NN_FPN.tex`, line 1824). -/
def fvDataDrivenOp {W : Type*} (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (G_mat F_mat : Matrix ι ι ℝ)
    (σ_a σ_s : Fin G.N_x → Fin G.N_y → ℝ)
    (filterAnsatz : Matrix ι (Fin 3) ℝ → (ι → ℝ) → W → ℝ)
    (v s : Fin G.N_x → Fin G.N_y → ι → ℝ) (w : W) : Fin G.N_x → Fin G.N_y → ι → ℝ :=
  fvSpatialOp G A₁ hA₁ A₂ hA₂ G_mat F_mat σ_a σ_s
    (fun i j ↦ filterAnsatz (fvFeatureMatrix G A₁ hA₁ A₂ hA₂ G_mat σ_a σ_s v i j) (s i j) w) v

lemma fvDataDrivenOp_def {W : Type*} (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (h₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (h₂ : A₂.IsHermitian) (Gₘ Fₘ : Matrix ι ι ℝ)
    (σₐ σₛ : Fin G.N_x → Fin G.N_y → ℝ) (fA : Matrix ι (Fin 3) ℝ → (ι → ℝ) → W → ℝ)
    (v s : Fin G.N_x → Fin G.N_y → ι → ℝ) (w : W) :
    fvDataDrivenOp G A₁ h₁ A₂ h₂ Gₘ Fₘ σₐ σₛ fA v s w = fvSpatialOp G A₁ h₁ A₂ h₂ Gₘ Fₘ
      σₐ σₛ (fun i j ↦ fA (fvFeatureMatrix G A₁ h₁ A₂ h₂ Gₘ σₐ σₛ v i j) (s i j) w) v := by rfl

end FiniteVolumeMUSCL

/-! ### Appendix B.3 & Section 3.2: Heun RK2 time-stepper and recursive parameter sensitivity -/

section HeunAndSensitivity

/-- First stage $\vec{\mathbf{v}}^{(1)} = \vec{\mathbf{v}}^k -
\Delta t \, \mathbf{L}(\vec{\mathbf{v}}^k, \vec{\mathbf{s}}^k, \bm{w}) + \Delta t \,
\vec{\mathbf{s}}^k$ of Heun's method (`\label{eq:Heun}`, Eq. (55a) of `NN_FPN.tex`). -/
def heunFPNStage1 {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s_k : V) (w : W) (v_k : V) : V :=
  v_k - dt • L_op v_k s_k w + dt • s_k

lemma heunFPNStage1_def {V W : Type*} [AddCommGroup V] [Module ℝ V] (L_op : V → V → W → V)
    (dt : ℝ) (s_k : V) (w : W) (v_k : V) :
    heunFPNStage1 L_op dt s_k w v_k = v_k - dt • L_op v_k s_k w + dt • s_k := by rfl

/-- Second stage $\vec{\mathbf{v}}^{(2)} = \vec{\mathbf{v}}^{(1)} - \Delta t \,
\mathbf{L}(\vec{\mathbf{v}}^{(1)}, \vec{\mathbf{s}}^{k+1}, \bm{w}) + \Delta t \,
\vec{\mathbf{s}}^{k+1}$ of Heun's method (`\label{eq:Heun}`, Eq. (55b) of `NN_FPN.tex`). -/
def heunFPNStage2 {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s_k s_succ : V) (w : W) (v_k : V) : V :=
  let v₁ := heunFPNStage1 L_op dt s_k w v_k
  v₁ - dt • L_op v₁ s_succ w + dt • s_succ

lemma heunFPNStage2_def {V W : Type*} [AddCommGroup V] [Module ℝ V] (L_op : V → V → W → V)
    (dt : ℝ) (s_k s_succ : V) (w : W) (v_k : V) : heunFPNStage2 L_op dt s_k s_succ w v_k =
    heunFPNStage1 L_op dt s_k w v_k - dt • L_op (heunFPNStage1 L_op dt s_k w v_k) s_succ w +
      dt • s_succ := by rfl

/-- One-step Shu–Osher explicit Heun RK2 update operator
$\mathbf{H}^k(\vec{\mathbf{v}}^k; \bm{w}) = \frac{1}{2}(\vec{\mathbf{v}}^k +
\vec{\mathbf{v}}^{(2)})$ (`\label{eq:Heun}`, Eqs. (55)–(56) of `NN_FPN.tex`, with
$\vec{\mathbf{v}}^k$ in place of the printed $\vec{\mathbf{v}}^{(1)}$ in Eq. (55c)). -/
def heunFPNStep {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s_k s_succ : V) (v_k : V) (w : W) : V :=
  (1 / 2 : ℝ) • (v_k + heunFPNStage2 L_op dt s_k s_succ w v_k)

lemma heunFPNStep_def {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s_k s_succ : V) (v_k : V) (w : W) :
    heunFPNStep L_op dt s_k s_succ v_k w =
      (1 / 2 : ℝ) • (v_k + heunFPNStage2 L_op dt s_k s_succ w v_k) := by rfl

/-- Closed-form predictor-corrector expansion of `heunFPNStep`:
$\vec{\mathbf{v}}^k + \frac{\Delta t}{2}\big((\vec{\mathbf{s}}^k -
\mathbf{L}(\vec{\mathbf{v}}^k, \vec{\mathbf{s}}^k, \bm{w})) + (\vec{\mathbf{s}}^{k+1} -
\mathbf{L}(\vec{\mathbf{v}}^{(1)}, \vec{\mathbf{s}}^{k+1}, \bm{w}))\big)$. -/
theorem heunFPNStep_eq_predictor_corrector {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s_k s_succ : V) (v_k : V) (w : W) :
    heunFPNStep L_op dt s_k s_succ v_k w =
      v_k + (dt / 2) • ((s_k - L_op v_k s_k w) +
        (s_succ - L_op (heunFPNStage1 L_op dt s_k w v_k) s_succ w)) := by
  set v₁ := heunFPNStage1 L_op dt s_k w v_k
  set L₂ := L_op v₁ s_succ w
  have hv₁ : v₁ = v_k + dt • (s_k - L_op v_k s_k w) := by
    dsimp only [v₁, heunFPNStage1]; rw [smul_sub]; abel
  change (1 / 2 : ℝ) • (v_k + (v₁ - dt • L₂ + dt • s_succ)) =
    v_k + (dt / 2) • ((s_k - L_op v_k s_k w) + (s_succ - L₂))
  rw [hv₁]
  module

/-- When $\vec{\mathbf{s}}^k = \vec{\mathbf{s}}^{k+1} = \vec{\mathbf{s}}$, `heunFPNStep` coincides
identically with the canonical autonomous explicit Heun map `heunStep` for
$f(\vec{\mathbf{v}}) = \vec{\mathbf{s}} -
\mathbf{L}(\vec{\mathbf{v}}, \vec{\mathbf{s}}, \bm{w})$. -/
theorem heunFPNStep_eq_heunStep {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s : V) (v_k : V) (w : W) :
    heunFPNStep L_op dt s s v_k w = heunStep (fun v ↦ s - L_op v s w) dt v_k := by
  have h1 : heunFPNStage1 L_op dt s w v_k = v_k + dt • (s - L_op v_k s w) := by
    rw [heunFPNStage1, smul_sub]; abel
  rw [heunFPNStep_eq_predictor_corrector, h1, heunStep_apply]

/-- Equivalently, under stationary stage source $\vec{\mathbf{s}}$, `heunFPNStep` equals the
Butcher-tableau evaluation `heunTableau.explicitStep`. -/
theorem heunFPNStep_eq_heunTableau_explicitStep {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s : V) (v_k : V) (w : W) :
    heunFPNStep L_op dt s s v_k w =
      heunTableau.explicitStep (fun v ↦ s - L_op v s w) dt v_k := by
  rw [heunFPNStep_eq_heunStep, heunTableau_explicitStep_eq_heunStep]

/-- Concrete 2D finite-volume + Heun RK2 step operator $\mathbf{H}^k$ specializing `heunFPNStep`
to `fvDataDrivenOp` (`NN_FPN.tex`, Appendix B.3, `\label{eq:Heun}` and Eq. (56)). -/
def fvHeunStep {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (G : RectGrid2D) (A₁ : Matrix ι ι ℝ) (hA₁ : A₁.IsHermitian)
    (A₂ : Matrix ι ι ℝ) (hA₂ : A₂.IsHermitian) (G_mat F_mat : Matrix ι ι ℝ)
    (σ_a σ_s : Fin G.N_x → Fin G.N_y → ℝ)
    (filterAnsatz : Matrix ι (Fin 3) ℝ → (ι → ℝ) → W → ℝ)
    (dt : ℝ) (sSeq : ℕ → Fin G.N_x → Fin G.N_y → ι → ℝ)
    (k : ℕ) (v_k : Fin G.N_x → Fin G.N_y → ι → ℝ) (w : W) : Fin G.N_x → Fin G.N_y → ι → ℝ :=
  heunFPNStep (fvDataDrivenOp G A₁ hA₁ A₂ hA₂ G_mat F_mat σ_a σ_s filterAnsatz)
    dt (sSeq k) (sSeq (k + 1)) v_k w

/-- Multi-step discrete trajectory $\vec{\mathbf{v}}^{k+1}(\bm{w}) =
\mathbf{H}^k(\vec{\mathbf{v}}^k(\bm{w}); \bm{w})$ starting from $\vec{\mathbf{v}}^0(\bm{w}) =
\vec{\mathbf{v}}_0$ (`\label{eq:time_stepper}` and Eq. (56) of `NN_FPN.tex`). -/
def discreteTrajectory {V W : Type*} (H : ℕ → V → W → V) (v₀ : V) : ℕ → W → V
  | 0, _ => v₀
  | k + 1, w => H k (discreteTrajectory H v₀ k w) w

@[simp, grind =]
theorem discreteTrajectory_zero {V W : Type*} (H : ℕ → V → W → V) (v₀ : V) (w : W) :
    discreteTrajectory H v₀ 0 w = v₀ := by rfl

@[simp, grind =]
theorem discreteTrajectory_succ {V W : Type*} (H : ℕ → V → W → V) (v₀ : V) (k : ℕ) (w : W) :
    discreteTrajectory H v₀ (k + 1) w = H k (discreteTrajectory H v₀ k w) w := by rfl

/-- Recursive sensitivity operator sequence $D_{\bm{w}} \vec{\mathbf{v}}^0 = 0$ and
$D_{\bm{w}} \vec{\mathbf{v}}^{k+1} = D_{\bm{w}} \mathbf{H}^k + D_{\vec{\mathbf{v}}} \mathbf{H}^k
\circ D_{\bm{w}} \vec{\mathbf{v}}^k$ (`NN_FPN.tex`, Appendix B.3, Eq. (57), lines 1850–1854). -/
def discreteTrajectorySensitivity {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (DvH : ℕ → V →L[ℝ] V) (DwH : ℕ → W →L[ℝ] V) : ℕ → (W →L[ℝ] V)
  | 0 => 0
  | k + 1 => DwH k + (DvH k).comp (discreteTrajectorySensitivity DvH DwH k)

@[simp, grind =]
theorem discreteTrajectorySensitivity_zero {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (DvH : ℕ → V →L[ℝ] V) (DwH : ℕ → W →L[ℝ] V) :
    discreteTrajectorySensitivity DvH DwH 0 = 0 := by rfl

@[simp, grind =]
theorem discreteTrajectorySensitivity_succ {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (DvH : ℕ → V →L[ℝ] V) (DwH : ℕ → W →L[ℝ] V) (k : ℕ) :
    discreteTrajectorySensitivity DvH DwH (k + 1) =
      DwH k + (DvH k).comp (discreteTrajectorySensitivity DvH DwH k) := by rfl

/-- Base step $k = 0$: $\vec{\mathbf{v}}^0(\bm{w}) = \vec{\mathbf{v}}_0$ has zero parameter Fréchet
derivative. -/
theorem hasFDerivAt_discreteTrajectory_zero {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (H : ℕ → V → W → V) (v₀ : V) (w : W) :
    HasFDerivAt (discreteTrajectory H v₀ 0) (0 : W →L[ℝ] V) w :=
  hasFDerivAt_const v₀ w

/-- Single-step sensitivity recursion (Eq. (57) of `NN_FPN.tex`): if `H k` is jointly Fréchet
differentiable at $(\vec{\mathbf{v}}^k(\bm{w}), \bm{w})$ with partial Fréchet derivatives `DvH` and
`DwH`, then $\vec{\mathbf{v}}^{k+1}$ has Fréchet derivative `DwH + DvH.comp Dvk` at $\bm{w}$. -/
theorem hasFDerivAt_discreteTrajectory_succ {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : ℕ → V → W → V} {v₀ : V} {k : ℕ} {w : W}
    {Dvk : W →L[ℝ] V} {DvH : V →L[ℝ] V} {DwH : W →L[ℝ] V}
    (hvk : HasFDerivAt (discreteTrajectory H v₀ k) Dvk w)
    (hHk : HasFDerivAt (Function.uncurry (H k))
      (DvH.comp (ContinuousLinearMap.fst ℝ V W) + DwH.comp (ContinuousLinearMap.snd ℝ V W))
      (discreteTrajectory H v₀ k w, w)) :
    HasFDerivAt (discreteTrajectory H v₀ (k + 1)) (DwH + DvH.comp Dvk) w := by
  have hprod : HasFDerivAt (fun w' ↦ (discreteTrajectory H v₀ k w', w'))
      (Dvk.prod (ContinuousLinearMap.id ℝ W)) w :=
    hvk.prodMk (hasFDerivAt_id w)
  have hcomp := HasFDerivAt.comp (g := Function.uncurry (H k))
    (f := fun w' ↦ (discreteTrajectory H v₀ k w', w')) w hHk hprod
  have hlin : (DvH.comp (ContinuousLinearMap.fst ℝ V W) +
        DwH.comp (ContinuousLinearMap.snd ℝ V W)).comp (Dvk.prod (ContinuousLinearMap.id ℝ W)) =
      DwH + DvH.comp Dvk := by
    ext dw
    simp [add_comm]
  rwa [hlin] at hcomp

/-- Multi-step inductive parameter Fréchet differentiability of `discreteTrajectory` up to step
$K \in \mathbb{N}$ (`NN_FPN.tex`, Appendix B.3, Eq. (57), lines 1850–1854). -/
theorem hasFDerivAt_discreteTrajectory {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : ℕ → V → W → V} {v₀ : V} {w : W}
    {DvH : ℕ → V →L[ℝ] V} {DwH : ℕ → W →L[ℝ] V} (K : ℕ)
    (hH : ∀ k < K, HasFDerivAt (Function.uncurry (H k))
      ((DvH k).comp (ContinuousLinearMap.fst ℝ V W) +
        (DwH k).comp (ContinuousLinearMap.snd ℝ V W))
      (discreteTrajectory H v₀ k w, w)) :
    HasFDerivAt (discreteTrajectory H v₀ K) (discreteTrajectorySensitivity DvH DwH K) w := by
  induction K with
  | zero =>
      exact hasFDerivAt_discreteTrajectory_zero H v₀ w
  | succ k ih =>
      rw [discreteTrajectorySensitivity_succ]
      exact hasFDerivAt_discreteTrajectory_succ
        (ih fun j hj ↦ hH j (Nat.lt_succ_of_lt hj))
        (hH k (Nat.lt_succ_self k))

/-- Continuous linear map extracting the cellwise particle concentration
$(\vec{\phi})_{i,j} = \sqrt{4\pi} \, (v_{i,j})_0^0$ from a discrete moment array
$v : \mathrm{Fin}\,N_x \to \mathrm{Fin}\,N_y \to \mathrm{HarmonicIndex}\,N \to \mathbb{R}$. -/
def discreteConcentrationCLM (N_x N_y N : ℕ) :
    (Fin N_x → Fin N_y → HarmonicIndex N → ℝ) →L[ℝ] (Fin N_x → Fin N_y → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.pi fun j ↦
      Real.sqrt (4 * π) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HarmonicIndex N ↦ ℝ)
            (harmonicIndexZero N)).comp
          ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin N_y ↦ HarmonicIndex N → ℝ) j).comp
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin N_x ↦ Fin N_y → HarmonicIndex N → ℝ) i)))

@[simp, grind =]
theorem discreteConcentrationCLM_apply (N_x N_y N : ℕ)
    (v : Fin N_x → Fin N_y → HarmonicIndex N → ℝ) (i : Fin N_x) (j : Fin N_y) :
    discreteConcentrationCLM N_x N_y N v i j =
      Real.sqrt (4 * π) * v i j (harmonicIndexZero N) := by
  simp [discreteConcentrationCLM]

/-- Cell-wise agreement of `discreteConcentrationCLM` with `particleConcentration ∘ pnExpansion`
from `Defs.lean` (`NN_FPN.tex`, Section 3.0, line 366). -/
theorem discreteConcentrationCLM_eq_particleConcentration (N_x N_y N : ℕ)
    (v : Fin N_x → Fin N_y → HarmonicIndex N → ℝ) (i : Fin N_x) (j : Fin N_y) :
    discreteConcentrationCLM N_x N_y N v i j =
      particleConcentration (pnExpansion N (v i j)) := by
  rw [discreteConcentrationCLM_apply, particleConcentration_pnExpansion]

/-- Discrete concentration solution operator
$\vec{\Phi}(\bm{w})_{i,j} = \sqrt{4\pi} \, (\vec{\mathbf{v}}^K(\bm{w})_{i,j})_0^0$ at final step
$K$ (`\label{eq:disc_solution_operator}` and Eq. (22) of `NN_FPN.tex`). -/
def discConcentrationOp {W : Type*} (N_x N_y N : ℕ)
    (H : ℕ → (Fin N_x → Fin N_y → HarmonicIndex N → ℝ) → W →
      (Fin N_x → Fin N_y → HarmonicIndex N → ℝ))
    (v₀ : Fin N_x → Fin N_y → HarmonicIndex N → ℝ) (K : ℕ) (w : W) :
    Fin N_x → Fin N_y → ℝ :=
  discreteConcentrationCLM N_x N_y N (discreteTrajectory H v₀ K w)

lemma discConcentrationOp_def {W : Type*} (N_x N_y N : ℕ)
    (H : ℕ → (Fin N_x → Fin N_y → HarmonicIndex N → ℝ) → W →
      (Fin N_x → Fin N_y → HarmonicIndex N → ℝ))
    (v₀ : Fin N_x → Fin N_y → HarmonicIndex N → ℝ) (K : ℕ) (w : W) :
    discConcentrationOp N_x N_y N H v₀ K w =
      discreteConcentrationCLM N_x N_y N (discreteTrajectory H v₀ K w) := by rfl

@[simp, grind =]
theorem discConcentrationOp_apply {W : Type*} (N_x N_y N : ℕ)
    (H : ℕ → (Fin N_x → Fin N_y → HarmonicIndex N → ℝ) → W →
      (Fin N_x → Fin N_y → HarmonicIndex N → ℝ))
    (v₀ : Fin N_x → Fin N_y → HarmonicIndex N → ℝ) (K : ℕ) (w : W)
    (i : Fin N_x) (j : Fin N_y) :
    discConcentrationOp N_x N_y N H v₀ K w i j =
      Real.sqrt (4 * π) * discreteTrajectory H v₀ K w i j (harmonicIndexZero N) := by
  rw [discConcentrationOp_def, discreteConcentrationCLM_apply]

/-- Exact Fréchet derivative of the discrete concentration operator (Eq. (22) of `NN_FPN.tex`,
lines 463–465): $\frac{\partial \vec{\Phi}}{\partial \bm{w}}(\bm{w}) = \sqrt{4\pi} \left[
\frac{\partial \vec{\mathbf{v}}^K}{\partial \bm{w}}(\bm{w})\right]_0^0$, satisfying
$(D_{\bm{w}} \vec{\Phi}(\bm{w})\,\delta\bm{w})_{i,j} =
\sqrt{4\pi}\,((D_{\bm{w}}\vec{\mathbf{v}}^K(\bm{w})\,\delta\bm{w})_{i,j})_0^0$. -/
theorem hasFDerivAt_discConcentrationOp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N_x N_y N : ℕ}
    {H : ℕ → (Fin N_x → Fin N_y → HarmonicIndex N → ℝ) → W →
      (Fin N_x → Fin N_y → HarmonicIndex N → ℝ)}
    {v₀ : Fin N_x → Fin N_y → HarmonicIndex N → ℝ} {K : ℕ} {w : W}
    {DvK : W →L[ℝ] (Fin N_x → Fin N_y → HarmonicIndex N → ℝ)}
    (hvK : HasFDerivAt (discreteTrajectory H v₀ K) DvK w) :
    HasFDerivAt (discConcentrationOp N_x N_y N H v₀ K)
        ((discreteConcentrationCLM N_x N_y N).comp DvK) w ∧
      ∀ (dw : W) (i : Fin N_x) (j : Fin N_y),
        ((discreteConcentrationCLM N_x N_y N).comp DvK) dw i j =
          Real.sqrt (4 * π) * (DvK dw) i j (harmonicIndexZero N) :=
  ⟨(discreteConcentrationCLM N_x N_y N).hasFDerivAt.comp w hvK,
    fun dw i j ↦ discreteConcentrationCLM_apply N_x N_y N (DvK dw) i j⟩

/-- End-to-end discretize-then-optimize Fréchet derivative of the empirical mini-batch objective on
a 2D rectangular mesh `(G : RectGrid2D)` combining `cellReconstruction G` ($\mathcal{E}$),
`discreteTrajectory`, `discreteTrajectorySensitivity`, `discConcentrationOp` (Eq. (22)), and
`concentrationDiscrepancyDeriv` (`\label{dJbar-dw}`, Eqs. (20)–(22), and Eq. (57)). -/
theorem hasFDerivAt_batchDiscObjective_trajectory {Γ W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : RectGrid2D) (N K : ℕ) {B : Finset Γ} (hB : B.Nonempty)
    {H : Γ → ℕ → (Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ) → W →
      (Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ)}
    (v₀ : Γ → Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ)
    (φRef : Γ → Fin G.N_x → Fin G.N_y → ℝ) {w : W}
    {DvH : Γ → ℕ → (Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ) →L[ℝ]
      (Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ)}
    {DwH : Γ → ℕ → W →L[ℝ] (Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ)}
    (hH : ∀ b ∈ B, ∀ k < K, HasFDerivAt (Function.uncurry (H b k))
      ((DvH b k).comp (ContinuousLinearMap.fst ℝ _ W) +
        (DwH b k).comp (ContinuousLinearMap.snd ℝ _ W))
      (discreteTrajectory (H b) (v₀ b) k w, w)) :
    HasFDerivAt
      (batchDiscObjective B (cellReconstruction G)
        (fun b ↦ discConcentrationOp G.N_x G.N_y N (H b) (v₀ b) K) φRef)
      ((B.card : ℝ)⁻¹ • ∑ b ∈ B,
        (concentrationDiscrepancyDeriv
          (cellReconstruction G (discConcentrationOp G.N_x G.N_y N (H b) (v₀ b) K w))
          (cellReconstruction G (φRef b))).comp
          ((cellReconstruction G).comp
            ((discreteConcentrationCLM G.N_x G.N_y N).comp
              (discreteTrajectorySensitivity (DvH b) (DwH b) K)))) w :=
  hasFDerivAt_batchDiscObjective hB (cellReconstruction G) φRef fun b hb ↦
    (hasFDerivAt_discConcentrationOp (hasFDerivAt_discreteTrajectory K (hH b hb))).1

private lemma isHermitian_fluxMatrix_local (N : ℕ) (m : Fin 3) :
    (fluxMatrix N m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial, fluxMatrix_apply]
  congr 1; ext ω; ring

/-- Concrete instantiation of `fvHeunStep` on the spherical harmonic moment matrices
$\mathbf{A}^{(0)}, \mathbf{A}^{(1)}, \mathbf{G}, \mathbf{F}$ from `Defs.lean` over any 2D mesh
`G : RectGrid2D` and harmonic order $N$. -/
def fvHeunStepHarmonic {W : Type*} (G : RectGrid2D) (N : ℕ) (g f : ℝ → ℝ)
    (σ_a σ_s : Fin G.N_x → Fin G.N_y → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (dt : ℝ) (sSeq : ℕ → Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ)
    (k : ℕ) (v_k : Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ) (w : W) :
    Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ :=
  fvHeunStep G
    (fluxMatrix N 0) (isHermitian_fluxMatrix_local N 0)
    (fluxMatrix N 1) (isHermitian_fluxMatrix_local N 1)
    (scatteringMatrix N g) (filterMatrix N f)
    σ_a σ_s filterAnsatz dt sSeq k v_k w

/-- Unfolding `fvHeunStepHarmonic` directly to `heunFPNStep` over `fvDataDrivenOp`. -/
theorem fvHeunStepHarmonic_eq_heunFPNStep {W : Type*} (G : RectGrid2D) (N : ℕ) (g f : ℝ → ℝ)
    (σₐ σₛ : Fin G.N_x → Fin G.N_y → ℝ)
    (fA : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ) (dt : ℝ)
    (sSeq : ℕ → Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ) (k : ℕ)
    (v_k : Fin G.N_x → Fin G.N_y → HarmonicIndex N → ℝ) (w : W)
    (h0 : (fluxMatrix N 0).IsHermitian) (h1 : (fluxMatrix N 1).IsHermitian) :
    fvHeunStepHarmonic G N g f σₐ σₛ fA dt sSeq k v_k w = heunFPNStep (fvDataDrivenOp G
      (fluxMatrix N 0) h0 (fluxMatrix N 1) h1 (scatteringMatrix N g) (filterMatrix N f) σₐ σₛ fA)
      dt (sSeq k) (sSeq (k + 1)) v_k w := by rfl

/-- Non-degenerate $2 \times 2$ square domain $(0, 2)^2$ mesh witness (`NN_FPN.tex`, Section 4.2,
$[-1, 1]^2$ side lengths $L_x = L_y = 2$) with unit cell area $\Delta x \, \Delta y = 1$ and
nonzero $L^2(D)$ reconstruction norm on nontrivial cell states. -/
theorem exists_nondeg_rectGrid2D_witness :
    ∃ G : RectGrid2D, G.N_x = 2 ∧ G.N_y = 2 ∧ G.dx = 1 ∧ G.dy = 1 ∧
      ‖cellReconstruction G (fun i j ↦ ((i.1 + j.1 + 1 : ℕ) : ℝ))‖ ^ 2 = 18 := by
  let G0 : RectGrid2D := squareRectGrid2D 2 2 2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨G0, rfl, rfl, ?_, ?_, ?_⟩
  · simp [G0, RectGrid2D.dx, squareRectGrid2D]
  · simp [G0, RectGrid2D.dy, squareRectGrid2D]
  · rw [norm_sq_cellReconstruction]
    change (2 / (2 : ℝ)) * (2 / (2 : ℝ)) *
      ∑ i : Fin 2, ∑ j : Fin 2, ((i.1 + j.1 + 1 : ℕ) : ℝ) ^ 2 = 18
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    norm_num

end HeunAndSensitivity

end Papers.arxiv_2510_05452
