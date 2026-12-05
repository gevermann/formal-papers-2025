module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, Yue Yu, Joost
   Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J.
   R. Hughes, Mats G. Larson, "An optimal Petrov-Galerkin framework for operator networks",
   arXiv:2503.04024, https://arxiv.org/abs/2503.04024. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_04024.VariationalPG

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Benchmark PDEs, Network Architectures, and Petrov–Galerkin Bases

This module formalizes all mathematical network components, trial bases, exact optimal weighting
functions, boundary-layer basis functions, and 1D/2D advection–diffusion PDE setups from Section
4 of Charles et al., *An optimal Petrov-Galerkin framework for operator
networks* (`arXiv:2503.04024v1`) under standard Lean axioms:

1. **Random Fourier Forcing Families** (`\eqref{eqn:1D_forcing}`, `\eqref{eqn:2D_forcing}`):
   defines the 10-mode 1D and $10 \times 10$-mode 2D Fourier forcing families `forcingSample1D`
   and `forcingSample2D`, proving smoothness (`ContDiff ℝ ⊤`) and normalization bounds in
   $[-1, 1]$.
2. **Hat Activation, Exponential Dirichlet Cutoff, and MLP Realization** (`\eqref{eqn:hat}`,
   `\eqref{eqn:cutoff}`, Tables `\ref{tab:1D_D_network_summary}` and
   `\ref{tab:1D_AD_network_summary}`):
   defines the three-ReLU hat activation `hatAct` (piecewise formula, Lipschitz continuity, range
   $[0, 1]$), the exponential boundary cutoff `dirichletCutoff` (symmetry, upper/lower bounds,
   smoothness, and asymptotic convergence as $p \to \infty$ at $\{0, 1\}$ and on $(0, 1)$), the
   cutoff-multiplied network realization `pgVarmionMLP1D`, and concrete `NeuralNetwork.ANN`
   architectures `ann1DDiff` (`[1, 10, 20, 30, 10]`, `1180` parameters) and `ann1DAdvDiff`
   (`[1, 10, 20, 30, 40, 30, 15]`, `3805` parameters).
3. **1D Pure Diffusion Trial Basis and Exact Optimal Weighting Functions**:
   defines the open unit interval `unitIntervalOpen` in `EuclideanSpace ℝ (Fin 1)` (proving
   `MeasureTheory.IsBoundedLipschitzDomain`), the orthonormal sine basis `sineBasis1D`, the closed
   form `pureDiffusionWeight1D`, its second-order ODE identity, the $H^1_0(0, 1)$ lifting operator
   `liftSmoothZeroBC1D`, and proves that the lifted `pureDiffusionWeight1D` is the exact
   Lax–Milgram `adjointWeighting` of the lifted `sineBasis1D` with respect to `TauCeti.W1p0.valueL`.
4. **1D Advection–Diffusion Boundary-Layer Basis** (`\eqref{eqn:1D_boundarylayerbasis}`):
   defines `advDiffAux1D` and `advDiffBoundaryLayer1D`, proving homogeneous Dirichlet boundary
   values at $0$ and $1$, smoothness, and the exact second-order adjoint ODE
   $-\kappa \Phi_n'' - c \Phi_n' = \sqrt{2}\sin(n \pi x)$.
5. **2D Advection–Diffusion Rotating Vortex and Tensorized Sine Basis**
   (`\eqref{eqn:2D_puresinebasis}`):
   defines `sineBasis2D` (boundary vanishing and 2D $L^2$ orthonormality) and the rotating vortex
   velocity field `vortexVelocity2D`, proving smoothness, global boundedness, pointwise
   incompressibility ($\nabla \cdot c = 0$), coercivity of `advectionDiffusionFormDirichlet`, and
   unique weak solvability via `existsUnique_weakSolution`.

## Main declarations

* `Papers.arxiv_2503_04024.forcingSample1D`, `Papers.arxiv_2503_04024.forcingSample2D`.
* `Papers.arxiv_2503_04024.hatAct`, `Papers.arxiv_2503_04024.dirichletCutoff`,
  `Papers.arxiv_2503_04024.pgVarmionMLP1D`, `Papers.arxiv_2503_04024.ann1DDiff`,
  `Papers.arxiv_2503_04024.ann1DAdvDiff`.
* `Papers.arxiv_2503_04024.unitIntervalOpen`, `Papers.arxiv_2503_04024.sineBasis1D`,
  `Papers.arxiv_2503_04024.pureDiffusionWeight1D`,
  `Papers.arxiv_2503_04024.liftSmoothZeroBC1D`,
  `Papers.arxiv_2503_04024.pureDiffusionWeight1D_eq_adjointWeighting`.
* `Papers.arxiv_2503_04024.advDiffAux1D`, `Papers.arxiv_2503_04024.advDiffBoundaryLayer1D`,
  `Papers.arxiv_2503_04024.advDiffBoundaryLayer1D_solves_ode`.
* `Papers.arxiv_2503_04024.sineBasis2D`, `Papers.arxiv_2503_04024.vortexVelocity2D`,
  `Papers.arxiv_2503_04024.div_vortexVelocity2D_eq_zero`,
  `Papers.arxiv_2503_04024.isCoercive_vortexAdvDiff2D`,
  `Papers.arxiv_2503_04024.existsUnique_weakSolution_vortexAdvDiff2D`.

## Source correspondence

From `manuscript_arxiv_v1.tex` (`arXiv:2503.04024v1`):

* Section 4.1, `\eqref{eqn:1D_forcing}`, `\eqref{eqn:2D_forcing}`:
  `forcingSample1D`, `forcingSample2D`, `abs_forcingSample1D_le_one`,
  `abs_forcingSample2D_le_one`.
* Section 4.2, `\eqref{eqn:hat}`, `\eqref{eqn:cutoff}`,
  Tables `\ref{tab:1D_D_network_summary}` and `\ref{tab:1D_AD_network_summary}`:
  `hatAct`, `dirichletCutoff`, `pgVarmionMLP1D`, `ann1DDiff`, `ann1DAdvDiff`,
  `paramCount_ann1DDiff`, `paramCount_ann1DAdvDiff`.
* Section 4.3 (1D Diffusion problem): `unitIntervalOpen`, `sineBasis1D`, `integral_sineBasis1D_mul`,
  `pureDiffusionWeight1D`, `pureDiffusionWeight1D_solves_ode`, `liftSmoothZeroBC1D`,
  `pureDiffusionWeight1D_eq_adjointWeighting`.
* Section 4.4 (1D Advection–diffusion problem), `\eqref{eqn:1D_boundarylayerbasis}`:
  `advDiffAux1D`, `advDiffBoundaryLayer1D`, `advDiffBoundaryLayer1D_zero_one`,
  `advDiffBoundaryLayer1D_solves_ode`.
* Section 4.5 (2D Advection–diffusion problem), `\eqref{eqn:2D_puresinebasis}`:
  `sineBasis2D`, `integral_sineBasis2D_mul`, `vortexVelocity2D`, `div_vortexVelocity2D_eq_zero`,
  `isCoercive_vortexAdvDiff2D`, `existsUnique_weakSolution_vortexAdvDiff2D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04024

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### Section 4.1: Random Fourier Forcing Families -/

section ForcingFamilies

/-- Normalized 10-mode 1D Fourier sine forcing sample
`x ↦ D * ∑_{j=0}^9 a_j sin((j + 1) π x + b_j)`. -/
def forcingSample1D (D : ℝ) (a b : Fin 10 → ℝ) (x : ℝ) : ℝ :=
  D * ∑ j : Fin 10, a j * Real.sin ((((j : ℕ) : ℝ) + 1) * Real.pi * x + b j)

/-- Definitional unfolding of `forcingSample1D`. -/
theorem forcingSample1D_def (D : ℝ) (a b : Fin 10 → ℝ) :
    forcingSample1D D a b =
      fun x ↦ D * ∑ j : Fin 10, a j * Real.sin ((((j : ℕ) : ℝ) + 1) * Real.pi * x + b j) := by rfl

/-- Pointwise evaluation of `forcingSample1D`. -/
@[simp, grind =]
theorem forcingSample1D_apply (D : ℝ) (a b : Fin 10 → ℝ) (x : ℝ) :
    forcingSample1D D a b x =
      D * ∑ j : Fin 10, a j * Real.sin ((((j : ℕ) : ℝ) + 1) * Real.pi * x + b j) := by rfl

/-- Every 1D Fourier forcing sample `forcingSample1D D a b` is smooth (`C^∞`). -/
theorem contDiff_forcingSample1D (D : ℝ) (a b : Fin 10 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (forcingSample1D D a b) := by
  rw [forcingSample1D_def]
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul ?_)
  exact Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Normalization bound: when `0 ≤ D` and `D * ∑ j, |a j| ≤ 1`, `forcingSample1D D a b` takes
values in `[-1, 1]`. -/
theorem abs_forcingSample1D_le_one {D : ℝ} {a b : Fin 10 → ℝ}
    (hD : 0 ≤ D) (hnorm : D * ∑ j : Fin 10, |a j| ≤ 1) (x : ℝ) :
    |forcingSample1D D a b x| ≤ 1 := by
  rw [forcingSample1D_apply, abs_mul, abs_of_nonneg hD]
  refine (mul_le_mul_of_nonneg_left ?_ hD).trans hnorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Normalized `10 × 10`-mode 2D Fourier sine forcing sample on `EuclideanSpace ℝ (Fin 2)`. -/
def forcingSample2D (D : ℝ) (a b c : Fin 10 → Fin 10 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  D * ∑ j : Fin 10, ∑ k : Fin 10,
    a j k * Real.sin ((((j : ℕ) : ℝ) + 1) * Real.pi * x 0 + b j k) *
      Real.sin ((((k : ℕ) : ℝ) + 1) * Real.pi * x 1 + c j k)

/-- Definitional unfolding of `forcingSample2D`. -/
theorem forcingSample2D_def (D : ℝ) (a b c : Fin 10 → Fin 10 → ℝ) :
    forcingSample2D D a b c = fun x ↦
      D * ∑ j : Fin 10, ∑ k : Fin 10,
        a j k * Real.sin ((((j : ℕ) : ℝ) + 1) * Real.pi * x 0 + b j k) *
          Real.sin ((((k : ℕ) : ℝ) + 1) * Real.pi * x 1 + c j k) := by rfl

/-- Pointwise evaluation of `forcingSample2D`. -/
@[simp, grind =]
theorem forcingSample2D_apply (D : ℝ) (a b c : Fin 10 → Fin 10 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    forcingSample2D D a b c x =
      D * ∑ j : Fin 10, ∑ k : Fin 10,
        a j k * Real.sin ((((j : ℕ) : ℝ) + 1) * Real.pi * x 0 + b j k) *
          Real.sin ((((k : ℕ) : ℝ) + 1) * Real.pi * x 1 + c j k) := by rfl

/-- Every 2D Fourier forcing sample `forcingSample2D D a b c` is smooth (`C^∞`). -/
theorem contDiff_forcingSample2D (D : ℝ) (a b c : Fin 10 → Fin 10 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (forcingSample2D D a b c) := by
  rw [forcingSample2D_def]
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ?_)
  refine (contDiff_const.mul ?_).mul ?_
  · exact Real.contDiff_sin.comp ((contDiff_const.mul hx0).add contDiff_const)
  · exact Real.contDiff_sin.comp ((contDiff_const.mul hx1).add contDiff_const)

/-- Normalization bound: when `0 ≤ D` and `D * ∑ j, ∑ k, |a j k| ≤ 1`, `forcingSample2D D a b c`
takes values in `[-1, 1]`. -/
theorem abs_forcingSample2D_le_one {D : ℝ} {a b c : Fin 10 → Fin 10 → ℝ}
    (hD : 0 ≤ D) (hnorm : D * ∑ j : Fin 10, ∑ k : Fin 10, |a j k| ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |forcingSample2D D a b c x| ≤ 1 := by
  rw [forcingSample2D_apply, abs_mul, abs_of_nonneg hD]
  refine (mul_le_mul_of_nonneg_left ?_ hD).trans hnorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (Real.abs_sin_le_one _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

end ForcingFamilies

/-! ### Section 4.2: Hat Activation, Exponential Dirichlet Cutoff, and MLP Realization -/

section NetworkArchitectures

/-- The hat activation function `z ↦ ReLU(z) - ReLU(2z - 2) + ReLU(z - 2)` supported on `[0, 2]`. -/
def hatAct (z : ℝ) : ℝ :=
  NeuralNetwork.relu z - NeuralNetwork.relu (2 * z - 2) + NeuralNetwork.relu (z - 2)

/-- Definitional unfolding of `hatAct`. -/
theorem hatAct_def :
    hatAct = fun z ↦
      NeuralNetwork.relu z - NeuralNetwork.relu (2 * z - 2) + NeuralNetwork.relu (z - 2) := by rfl

/-- Pointwise evaluation of `hatAct`. -/
@[simp, grind =]
theorem hatAct_apply (z : ℝ) :
    hatAct z =
      NeuralNetwork.relu z - NeuralNetwork.relu (2 * z - 2) + NeuralNetwork.relu (z - 2) := by rfl

/-- Explicit piecewise linear representation of `hatAct` on `(-∞, 0]`, `[0, 1]`, `[1, 2]`, and
`[2, ∞)`. -/
theorem hatAct_eq_piecewise (z : ℝ) :
    hatAct z =
      if z ≤ 0 then 0 else if z ≤ 1 then z else if z ≤ 2 then 2 - z else 0 := by
  rw [hatAct_apply, NeuralNetwork.relu_def, NeuralNetwork.relu_def, NeuralNetwork.relu_def]
  split_ifs with h0 h1 h2
  · rw [max_eq_right h0, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- `hatAct` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_hatAct : LipschitzWith 1 hatAct := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, hatAct_eq_piecewise]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_le]
    split_ifs <;> constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_le]
    split_ifs <;> constructor <;> linarith

/-- `hatAct` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hatAct : LipschitzWith 2 hatAct :=
  lipschitzWith_one_hatAct.weaken (by norm_num)

/-- `hatAct` is globally continuous on `ℝ`. -/
theorem continuous_hatAct : Continuous hatAct :=
  lipschitzWith_one_hatAct.continuous

/-- `hatAct` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem hatAct_mem_Icc (z : ℝ) : hatAct z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hatAct_eq_piecewise]
  split_ifs <;> constructor <;> linarith

/-- Exponential Dirichlet cutoff function `g(x) = 1 + (e^{px} + e^{-p(x - 1)}) / (1 - e^p)`. -/
def dirichletCutoff (p x : ℝ) : ℝ :=
  1 + (Real.exp (p * x) + Real.exp (-p * (x - 1))) / (1 - Real.exp p)

/-- Definitional unfolding of `dirichletCutoff`. -/
theorem dirichletCutoff_def (p : ℝ) :
    dirichletCutoff p =
      fun x ↦ 1 + (Real.exp (p * x) + Real.exp (-p * (x - 1))) / (1 - Real.exp p) := by rfl

/-- Pointwise evaluation of `dirichletCutoff`. -/
@[simp, grind =]
theorem dirichletCutoff_apply (p x : ℝ) :
    dirichletCutoff p x =
      1 + (Real.exp (p * x) + Real.exp (-p * (x - 1))) / (1 - Real.exp p) := by rfl

/-- Reflection symmetry `dirichletCutoff p (1 - x) = dirichletCutoff p x` about `x = 1 / 2`. -/
theorem dirichletCutoff_one_sub (p x : ℝ) :
    dirichletCutoff p (1 - x) = dirichletCutoff p x := by
  rw [dirichletCutoff_apply, dirichletCutoff_apply]
  have h1 : p * (1 - x) = -p * (x - 1) := by ring
  have h2 : -p * (1 - x - 1) = p * x := by ring
  rw [h1, h2, add_comm (Real.exp (-p * (x - 1)))]

/-- Endpoint evaluation of `dirichletCutoff` at `x = 0` and `x = 1` when `p ≠ 0`. -/
theorem dirichletCutoff_zero_one {p : ℝ} (hp : p ≠ 0) :
    dirichletCutoff p 0 = 2 / (1 - Real.exp p) ∧
      dirichletCutoff p 1 = 2 / (1 - Real.exp p) := by
  have hexp : 1 - Real.exp p ≠ 0 := fun h ↦
    hp (Real.exp_injective ((sub_eq_zero.mp h).symm.trans Real.exp_zero.symm))
  have h0 : dirichletCutoff p 0 = 2 / (1 - Real.exp p) := by
    rw [dirichletCutoff_apply]
    have hmul : -p * (0 - 1) = p := by ring
    rw [mul_zero, Real.exp_zero, hmul, one_add_div hexp]
    ring
  exact ⟨h0, (by simpa using (dirichletCutoff_one_sub p 0).trans h0)⟩

/-- For `0 < p`, `dirichletCutoff p x ≤ 1` for all `x : ℝ`. -/
theorem dirichletCutoff_le_one {p : ℝ} (hp : 0 < p) (x : ℝ) :
    dirichletCutoff p x ≤ 1 := by
  rw [dirichletCutoff_apply]
  have hden : 1 - Real.exp p < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hp)
  have hnum : 0 < Real.exp (p * x) + Real.exp (-p * (x - 1)) := by positivity
  linarith [div_neg_of_pos_of_neg hnum hden]

/-- On `[0, 1]` for `0 < p`, `dirichletCutoff p x` is bounded below by its common endpoint value
`2 / (1 - Real.exp p)`. -/
theorem dirichletCutoff_ge_endpoints {p x : ℝ} (hp : 0 < p) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    2 / (1 - Real.exp p) ≤ dirichletCutoff p x := by
  have hden : 1 - Real.exp p < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hp)
  have h1 : 0 ≤ Real.exp (p * x) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hp.le hx.1))
  have h2 : 0 ≤ Real.exp (p * (1 - x)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hp.le (sub_nonneg.mpr hx.2)))
  have hprod : 0 ≤ (Real.exp (p * x) - 1) * (Real.exp (p * (1 - x)) - 1) := mul_nonneg h1 h2
  have hexp_sum : Real.exp (p * x) * Real.exp (p * (1 - x)) = Real.exp p := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiff : dirichletCutoff p x - 2 / (1 - Real.exp p) =
      -((Real.exp (p * x) - 1) * (Real.exp (p * (1 - x)) - 1)) / (1 - Real.exp p) := by
    rw [dirichletCutoff_apply, show -p * (x - 1) = p * (1 - x) by ring]
    field_simp [hden.ne]
    linear_combination hexp_sum
  have hnonneg : 0 ≤ dirichletCutoff p x - 2 / (1 - Real.exp p) := by
    rw [hdiff]
    exact div_nonneg_of_nonpos (neg_nonpos.mpr hprod) hden.le
  linarith

/-- `dirichletCutoff p` is smooth (`C^∞`) in `x` for every `p : ℝ`. -/
theorem contDiff_dirichletCutoff (p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dirichletCutoff p) := by
  rw [dirichletCutoff_def]
  refine contDiff_const.add (ContDiff.div_const ?_ _)
  refine (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add ?_
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- At `x = 0` (and hence `x = 1` by symmetry), `dirichletCutoff p 0 → 0` as `p → +∞`. -/
theorem tendsto_dirichletCutoff_zero_atTop :
    Filter.Tendsto (fun p : ℝ ↦ dirichletCutoff p 0) Filter.atTop (nhds 0) := by
  have hexp_neg : Filter.Tendsto (fun p : ℝ ↦ Real.exp (-p)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hquot : Filter.Tendsto
      (fun p : ℝ ↦ (2 * Real.exp (-p)) / (Real.exp (-p) - 1)) Filter.atTop (nhds 0) := by
    simpa only [Pi.div_def, mul_zero, zero_sub, zero_div] using
      (hexp_neg.const_mul 2).div (hexp_neg.sub_const 1) (by norm_num : (0 : ℝ) - 1 ≠ 0)
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
  rw [(dirichletCutoff_zero_one hp.ne').1]
  have hexp_mul : Real.exp p * Real.exp (-p) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden1 : 1 - Real.exp p ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hp).ne
  have hden2 : Real.exp (-p) - 1 ≠ 0 := fun h ↦ by
    linarith [Real.exp_injective ((sub_eq_zero.mp h).trans Real.exp_zero.symm)]
  rw [div_eq_div_iff hden2 hden1]
  calc
    2 * Real.exp (-p) * (1 - Real.exp p)
        = 2 * (Real.exp (-p) - Real.exp p * Real.exp (-p)) := by ring
    _ = 2 * (Real.exp (-p) - 1) := by rw [hexp_mul]

/-- At every interior point `x ∈ (0, 1)`, `dirichletCutoff p x → 1` as `p → +∞`. -/
theorem tendsto_dirichletCutoff_interior_atTop {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun p : ℝ ↦ dirichletCutoff p x) Filter.atTop (nhds 1) := by
  have hexp_neg : Filter.Tendsto (fun p : ℝ ↦ Real.exp (-p)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hexp1 : Filter.Tendsto (fun p : ℝ ↦ Real.exp (p * (x - 1))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.mpr hx.2) Filter.tendsto_id)
  have hexp2 : Filter.Tendsto (fun p : ℝ ↦ Real.exp (p * (-x))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.atTop_mul_const_of_neg (neg_neg_of_pos hx.1) Filter.tendsto_id)
  have hlim : Filter.Tendsto
      (fun p : ℝ ↦ 1 + (Real.exp (p * (x - 1)) + Real.exp (p * (-x))) / (Real.exp (-p) - 1))
      Filter.atTop (nhds 1) := by
    simpa only [Pi.div_def, add_zero, zero_sub, zero_div] using tendsto_const_nhds.add
      ((hexp1.add hexp2).div (hexp_neg.sub_const 1) (by norm_num : (0 : ℝ) - 1 ≠ 0))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
  rw [dirichletCutoff_apply]
  congr 1
  have hden1 : 1 - Real.exp p ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hp).ne
  have hden2 : Real.exp (-p) - 1 ≠ 0 := fun h ↦ by
    linarith [Real.exp_injective ((sub_eq_zero.mp h).trans Real.exp_zero.symm)]
  have hm1 : Real.exp (p * (x - 1)) = Real.exp (p * x) * Real.exp (-p) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm2 : Real.exp (p * (-x)) = Real.exp (-p * (x - 1)) * Real.exp (-p) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm3 : Real.exp p * Real.exp (-p) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_div_iff hden2 hden1, hm1, hm2]
  calc
    (Real.exp (p * x) * Real.exp (-p) + Real.exp (-p * (x - 1)) * Real.exp (-p)) *
        (1 - Real.exp p)
        = (Real.exp (p * x) + Real.exp (-p * (x - 1))) *
            (Real.exp (-p) - Real.exp p * Real.exp (-p)) := by ring
    _ = (Real.exp (p * x) + Real.exp (-p * (x - 1))) * (Real.exp (-p) - 1) := by rw [hm3]

/-- Output basis functions `(i, x) ↦ dirichletCutoff p x * (ann.realizeAt hatAct hin hout ![x] i)`
of the 1D PG-VarMiON multi-layer perceptron with hat activation and Dirichlet cutoff. -/
def pgVarmionMLP1D (ann : NeuralNetwork.ANN) (p : ℝ) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) : Fin N → ℝ → ℝ :=
  fun i x ↦ dirichletCutoff p x * ann.realizeAt hatAct hin hout ![x] i

/-- Definitional unfolding of `pgVarmionMLP1D`. -/
theorem pgVarmionMLP1D_def (ann : NeuralNetwork.ANN) (p : ℝ) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) :
    pgVarmionMLP1D ann p N hin hout =
      fun i x ↦ dirichletCutoff p x * ann.realizeAt hatAct hin hout ![x] i := by rfl

/-- Pointwise evaluation of `pgVarmionMLP1D`. -/
@[simp, grind =]
theorem pgVarmionMLP1D_apply (ann : NeuralNetwork.ANN) (p : ℝ) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) (i : Fin N) (x : ℝ) :
    pgVarmionMLP1D ann p N hin hout i x =
      dirichletCutoff p x * ann.realizeAt hatAct hin hout ![x] i := by rfl

/-- Every output channel of `pgVarmionMLP1D` is a continuous function on `ℝ`. -/
theorem continuous_pgVarmionMLP1D (ann : NeuralNetwork.ANN) (p : ℝ) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) (i : Fin N) :
    Continuous (pgVarmionMLP1D ann p N hin hout i) := by
  have hvec : Continuous (fun x : ℝ ↦ (![x] : Fin 1 → ℝ)) :=
    continuous_pi fun j ↦ by fin_cases j; exact continuous_id
  have hnn : Continuous (fun x : ℝ ↦ ann.realizeAt hatAct hin hout ![x] i) :=
    (continuous_apply i).comp ((ann.continuous_realizeAt continuous_hatAct hin hout).comp hvec)
  exact (contDiff_dirichletCutoff p).continuous.mul hnn

/-- Zero-initialized affine layer `ℝ^m → ℝ^n` used to instantiate concrete MLP architectures. -/
private def zeroAffineLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n := ⟨0, 0⟩

/-- Concrete 1D pure-diffusion PG-VarMiON MLP architecture with input dimension `1`, three hidden
layers of widths `[10, 20, 30]`, and output dimension `10`. -/
def ann1DDiff : NeuralNetwork.ANN :=
  ⟨1, 10, .cons (zeroAffineLayer 1 10) (.cons (zeroAffineLayer 10 20)
    (.cons (zeroAffineLayer 20 30) (.single (zeroAffineLayer 30 10))))⟩

/-- Hidden-layer widths `[10, 20, 30]` of `ann1DDiff`. -/
@[simp]
theorem hiddenDim_ann1DDiff : ann1DDiff.hiddenDim = [10, 20, 30] := by rfl

/-- Dimension tuple `[1, 10, 20, 30, 10]` of `ann1DDiff`. -/
@[simp]
theorem dims_ann1DDiff : ann1DDiff.dims = [1, 10, 20, 30, 10] := by rfl

/-- Total trainable scalar parameter count `1180` of `ann1DDiff`. -/
@[simp]
theorem paramCount_ann1DDiff : ann1DDiff.paramCount = 1180 := by decide

/-- Any `ANN` with dimension tuple `[1, 10, 20, 30, 10]` has exactly `1180` scalar parameters. -/
theorem paramCount_eq_1180_of_dims {Φ : NeuralNetwork.ANN}
    (h : Φ.dims = [1, 10, 20, 30, 10]) : Φ.paramCount = 1180 :=
  (NeuralNetwork.ANN.paramCount_eq_of_dims_eq (h.trans dims_ann1DDiff.symm)).trans
    paramCount_ann1DDiff

/-- Concrete 1D advection–diffusion PG-VarMiON MLP architecture with input dimension `1`, five
hidden layers of widths `[10, 20, 30, 40, 30]`, and output dimension `15`. -/
def ann1DAdvDiff : NeuralNetwork.ANN :=
  ⟨1, 15, .cons (zeroAffineLayer 1 10) (.cons (zeroAffineLayer 10 20)
    (.cons (zeroAffineLayer 20 30) (.cons (zeroAffineLayer 30 40)
      (.cons (zeroAffineLayer 40 30) (.single (zeroAffineLayer 30 15))))))⟩

/-- Hidden-layer widths `[10, 20, 30, 40, 30]` of `ann1DAdvDiff`. -/
@[simp]
theorem hiddenDim_ann1DAdvDiff : ann1DAdvDiff.hiddenDim = [10, 20, 30, 40, 30] := by rfl

/-- Dimension tuple `[1, 10, 20, 30, 40, 30, 15]` of `ann1DAdvDiff`. -/
@[simp]
theorem dims_ann1DAdvDiff : ann1DAdvDiff.dims = [1, 10, 20, 30, 40, 30, 15] := by rfl

/-- Total trainable scalar parameter count `3805` of `ann1DAdvDiff`. -/
@[simp]
theorem paramCount_ann1DAdvDiff : ann1DAdvDiff.paramCount = 3805 := by decide

/-- Any `ANN` with dimension tuple `[1, 10, 20, 30, 40, 30, 15]` has `3805` scalar parameters. -/
theorem paramCount_eq_3805_of_dims {Φ : NeuralNetwork.ANN}
    (h : Φ.dims = [1, 10, 20, 30, 40, 30, 15]) : Φ.paramCount = 3805 :=
  (NeuralNetwork.ANN.paramCount_eq_of_dims_eq (h.trans dims_ann1DAdvDiff.symm)).trans
    paramCount_ann1DAdvDiff

end NetworkArchitectures

/-! ### Section 4.3: 1D Pure Diffusion Trial Basis and Exact Optimal Weighting Functions -/

section PureDiffusion1D

/-- The canonical 1D open unit interval `(0, 1)` realized as the open Euclidean ball of radius
`1 / 2` centered at `1 / 2` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalOpen : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Metric.ball (WithLp.toLp 2 ![1 / 2]) (1 / 2), Metric.isOpen_ball⟩

/-- Definitional unfolding of `unitIntervalOpen`. -/
theorem unitIntervalOpen_def :
    unitIntervalOpen = ⟨Metric.ball (WithLp.toLp 2 ![1 / 2]) (1 / 2), Metric.isOpen_ball⟩ := by
  rfl

private lemma dist_center_unitInterval (x : EuclideanSpace ℝ (Fin 1)) :
    dist x (WithLp.toLp 2 ![1 / 2]) = |x 0 - 1 / 2| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Coordinate characterization of membership in `(unitIntervalOpen : Set _)`:
`x ∈ (unitIntervalOpen : Set _)` iff `x 0 ∈ (0, 1)`. -/
@[grind =]
theorem mem_unitIntervalOpen_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 := by
  change dist x (WithLp.toLp 2 ![1 / 2]) < 1 / 2 ↔ 0 < x 0 ∧ x 0 < 1
  rw [dist_center_unitInterval, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

/-- Simp-normal-form coordinate characterization of membership in `unitIntervalOpen`. -/
@[simp, grind =]
theorem mem_unitIntervalOpen (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitIntervalOpen ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 :=
  mem_unitIntervalOpen_iff x

private lemma mem_frontier_unitIntervalOpen_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) ↔
      x 0 = 0 ∨ x 0 = 1 := by
  change x ∈ frontier (Metric.ball (WithLp.toLp 2 ![1 / 2]) (1 / 2)) ↔ _
  rw [frontier_ball (WithLp.toLp 2 ![1 / 2]) (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Metric.mem_sphere, dist_center_unitInterval]
  constructor
  · intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h with h1 | h2
    · right; linarith
    · left; linarith
  · rintro (h0 | h1)
    · rw [h0]; norm_num
    · rw [h1]; norm_num

/-- `unitIntervalOpen` is a bounded Lipschitz domain in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isBoundedLipschitzDomain_unitIntervalOpen :
    MeasureTheory.IsBoundedLipschitzDomain
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) :=
  MeasureTheory.isBoundedLipschitzDomain_ball (by decide : 0 < 1)
    (WithLp.toLp 2 ![1 / 2]) (by norm_num : (0 : ℝ) < 1 / 2)

/-- Left boundary endpoint `0` of `unitIntervalOpen` in `EuclideanSpace ℝ (Fin 1)`. -/
def leftEndpoint1D : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![0]

/-- Definitional unfolding of `leftEndpoint1D`. -/
theorem leftEndpoint1D_def : leftEndpoint1D = WithLp.toLp 2 ![0] := by rfl

/-- Right boundary endpoint `1` of `unitIntervalOpen` in `EuclideanSpace ℝ (Fin 1)`. -/
def rightEndpoint1D : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional unfolding of `rightEndpoint1D`. -/
theorem rightEndpoint1D_def : rightEndpoint1D = WithLp.toLp 2 ![1] := by rfl

/-- Orthonormal 1D sine trial basis `x ↦ √2 sin((j + 1) π x)` on `[0, 1]`. -/
def sineBasis1D (j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * x)

/-- Definitional unfolding of `sineBasis1D`. -/
theorem sineBasis1D_def (j : ℕ) :
    sineBasis1D j = fun x ↦ Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * x) := by
  rfl

/-- Pointwise evaluation of `sineBasis1D`. -/
@[simp, grind =]
theorem sineBasis1D_apply (j : ℕ) (x : ℝ) :
    sineBasis1D j x = Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * x) := by
  rfl

/-- `sineBasis1D j` vanishes at both endpoints `x = 0` and `x = 1`. -/
theorem sineBasis1D_zero_one (j : ℕ) :
    sineBasis1D j 0 = 0 ∧ sineBasis1D j 1 = 0 := by
  refine ⟨by simp [sineBasis1D_apply], ?_⟩
  rw [sineBasis1D_apply, mul_one, show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

/-- `sineBasis1D j` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_sineBasis1D (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (sineBasis1D j) := by
  rw [sineBasis1D_def]
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma integral_cos_int_mul_pi {m : ℤ} (hm : m ≠ 0) :
    (∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x)) = 0 := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * t))
        (Real.cos ((m : ℝ) * Real.pi * x) * ((m : ℝ) * Real.pi)) x :=
      (Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x hlin
    convert hsin.div_const ((m : ℝ) * Real.pi) using 1
    field_simp [hmπ]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_one, mul_zero,
    Real.sin_zero, Real.sin_int_mul_pi, zero_div, sub_self]

/-- `L²(0, 1)` orthonormality of `sineBasis1D`. -/
theorem integral_sineBasis1D_mul (j k : ℕ) :
    (∫ x in (0 : ℝ)..1, sineBasis1D j x * sineBasis1D k x) = if j = k then 1 else 0 := by
  have hpoint : ∀ x : ℝ,
      sineBasis1D j x * sineBasis1D k x =
        Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x) -
          Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by
    rw [sineBasis1D_apply, sineBasis1D_apply]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have htrig : 2 * Real.sin (((j : ℝ) + 1) * Real.pi * x) *
          Real.sin (((k : ℝ) + 1) * Real.pi * x) =
        Real.cos ((((j : ℝ) + 1) * Real.pi * x) - (((k : ℝ) + 1) * Real.pi * x)) -
          Real.cos ((((j : ℝ) + 1) * Real.pi * x) + (((k : ℝ) + 1) * Real.pi * x)) := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    calc
      Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * x) *
          (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sin (((j : ℝ) + 1) * Real.pi * x) *
              Real.sin (((k : ℝ) + 1) * Real.pi * x) := by ring
      _ = _ := by
            rw [hsq, htrig]
            congr 1 <;> congr 1 <;> push_cast <;> ring
  simp_rw [hpoint]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hint1 hint2,
    integral_cos_int_mul_pi (m := ((j + k + 2 : ℕ) : ℤ)) (by omega), sub_zero]
  split_ifs with hjk
  · subst hjk
    simp
  · exact integral_cos_int_mul_pi (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hjk))

/-- Exact optimal weighting function `ψ_j(x) = √2 / ((j + 1)² π² κ) sin((j + 1) π x)` for the 1D
pure diffusion problem on `[0, 1]`. -/
def pureDiffusionWeight1D (κ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2 * κ) *
    Real.sin (((j : ℝ) + 1) * Real.pi * x)

/-- Definitional unfolding of `pureDiffusionWeight1D`. -/
theorem pureDiffusionWeight1D_def (κ : ℝ) (j : ℕ) :
    pureDiffusionWeight1D κ j = fun x ↦
      Real.sqrt 2 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2 * κ) *
        Real.sin (((j : ℝ) + 1) * Real.pi * x) := by
  rfl

/-- Pointwise evaluation of `pureDiffusionWeight1D`. -/
@[simp, grind =]
theorem pureDiffusionWeight1D_apply (κ : ℝ) (j : ℕ) (x : ℝ) :
    pureDiffusionWeight1D κ j x =
      Real.sqrt 2 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2 * κ) *
        Real.sin (((j : ℝ) + 1) * Real.pi * x) := by
  rfl

/-- `pureDiffusionWeight1D κ j` vanishes at both endpoints `x = 0` and `x = 1`. -/
theorem pureDiffusionWeight1D_zero_one (κ : ℝ) (j : ℕ) :
    pureDiffusionWeight1D κ j 0 = 0 ∧ pureDiffusionWeight1D κ j 1 = 0 := by
  refine ⟨by simp [pureDiffusionWeight1D_apply], ?_⟩
  rw [pureDiffusionWeight1D_apply, mul_one,
    show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

/-- `pureDiffusionWeight1D κ j` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_pureDiffusionWeight1D (κ : ℝ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (pureDiffusionWeight1D κ j) := by
  rw [pureDiffusionWeight1D_def]
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Classical ODE identity `-κ ψ_j''(x) = φ_j(x)` satisfied by `pureDiffusionWeight1D κ j` for
`κ ≠ 0`. -/
private lemma deriv_pureDiffusionWeight1D (κ : ℝ) (j : ℕ) :
    deriv (pureDiffusionWeight1D κ j) = fun t ↦
      Real.sqrt 2 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2 * κ) *
        (((j : ℝ) + 1) * Real.pi) * Real.cos ((((j : ℝ) + 1) * Real.pi) * t) := by
  let ω : ℝ := ((j : ℝ) + 1) * Real.pi
  let C : ℝ := Real.sqrt 2 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2 * κ)
  ext t
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h := ((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul C
  rw [pureDiffusionWeight1D_def]
  exact (h.congr_deriv (by ring)).deriv

/-- Classical ODE identity `-κ ψ_j''(x) = φ_j(x)` satisfied by `pureDiffusionWeight1D κ j` for
`κ ≠ 0`. -/
theorem pureDiffusionWeight1D_solves_ode {κ : ℝ} (hκ : κ ≠ 0) (j : ℕ) (x : ℝ) :
    -κ * deriv (deriv (pureDiffusionWeight1D κ j)) x = sineBasis1D j x := by
  let ω : ℝ := ((j : ℝ) + 1) * Real.pi
  let C : ℝ := Real.sqrt 2 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2 * κ)
  have hd2 : deriv (deriv (pureDiffusionWeight1D κ j)) x = -C * ω ^ 2 * Real.sin (ω * x) := by
    rw [deriv_pureDiffusionWeight1D]
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have h := ((Real.hasDerivAt_cos (ω * x)).comp x hlin).const_mul (C * ω)
    exact (h.congr_deriv (by ring)).deriv
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hd2, sineBasis1D_apply]
  dsimp only [C, ω]
  field_simp [hj_pos.ne', hπ, hκ]

private lemma gradient_comp_proj0 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x =
      deriv g (x 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
  have hgd : HasDerivAt g (deriv g (x 0)) (x 0) :=
    (hg.differentiable one_ne_zero (x 0)).hasDerivAt
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      ((deriv g (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x := by
    have hcomp := hgd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert hcomp using 1
    ext v
    simp
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  convert hf using 1
  ext v
  simp [EuclideanSpace.inner_single_left]

private lemma exists_w1p_comp_proj0 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ v : TauCeti.W1p volume unitIntervalOpen 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
        (fun x ↦ g (x 0)) ∧
      TauCeti.W1p.gradient v =ᵐ[
          volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
        (fun x ↦ deriv g (x 0) • EuclideanSpace.single (0 : Fin 1) 1) := by
  have hgE : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) :=
    hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  obtain ⟨v, hv, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitIntervalOpen) (p := 2)
      isOpen_univ hgE.contDiffOn
      (Metric.isBounded_ball.isCompact_closure) subset_closure (Set.subset_univ _)
  refine ⟨v, hv, hgrad.trans (Filter.Eventually.of_forall (gradient_comp_proj0 hg))⟩

/-- Canonical Sobolev lifting of any `C¹` function `g : ℝ → ℝ` satisfying `g 0 = 0` and `g 1 = 0`
into `W^{1,2}_0(unitIntervalOpen)`. -/
def liftSmoothZeroBC1D (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    TauCeti.W1p0 volume unitIntervalOpen 2 :=
  ⟨Classical.choose (exists_w1p_comp_proj0 hg), by
    have hv := (Classical.choose_spec (exists_w1p_comp_proj0 hg)).1
    have hgE_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))
        (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
      (hg.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).continuousOn
    change Classical.choose (exists_w1p_comp_proj0 hg) ∈
      TauCeti.w1p0Submodule volume unitIntervalOpen 2
    rw [TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (by decide : 0 < 1)
      isBoundedLipschitzDomain_unitIntervalOpen, Lp.eq_zero_iff_ae_eq_zero]
    refine (TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn
      (by decide : 0 < 1) isBoundedLipschitzDomain_unitIntervalOpen hgE_cont hv).trans ?_
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    rcases (mem_frontier_unitIntervalOpen_iff x).mp hx with hx0 | hx1
    · simp [hx0, hg0]
    · simp [hx1, hg1]⟩

/-- Almost-everywhere value identification for `liftSmoothZeroBC1D`. -/
theorem value_liftSmoothZeroBC1D_ae (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    TauCeti.W1p.value (liftSmoothZeroBC1D g hg hg0 hg1 : TauCeti.W1p volume unitIntervalOpen 2) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ g (x 0) :=
  (Classical.choose_spec (exists_w1p_comp_proj0 hg)).1

/-- Almost-everywhere weak-gradient identification for `liftSmoothZeroBC1D`. -/
theorem gradient_liftSmoothZeroBC1D_ae (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    TauCeti.W1p.gradient
        (liftSmoothZeroBC1D g hg hg0 hg1 : TauCeti.W1p volume unitIntervalOpen 2) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ deriv g (x 0) • EuclideanSpace.single (0 : Fin 1) 1 :=
  (Classical.choose_spec (exists_w1p_comp_proj0 hg)).2

/-- Essential boundedness of the constant-diffusion zero-drift energy integrand on
`unitIntervalOpen`. -/
theorem pureDiffusionMemLp1D (κ : ℝ) :
    MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        (advectionDiffusionMatrix (fun _ : EuclideanSpace ℝ (Fin 1) ↦ κ) x) 0 0) ⊤
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_advectionDiffusionIntegrand_of_bounds (κ_max := |κ|) (β := 0)
    (abs_nonneg κ) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)

/-- Coercivity of the 1D pure-diffusion bilinear form on `W^{1,2}_0(unitIntervalOpen)` for
constant `0 < κ`. -/
theorem isCoercive_pureDiffusion1D {κ : ℝ} (hκ : 0 < κ) :
    IsCoercive (advectionDiffusionFormDirichlet (pureDiffusionMemLp1D κ)) :=
  isCoercive_advectionDiffusionFormDirichlet_of_divFree (d := 0) (pureDiffusionMemLp1D κ) hκ
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) (i := 0) (a := 0) (b := 1)
    (fun x hx ↦ Set.Ioo_subset_Icc_self ((mem_unitIntervalOpen_iff x).mp hx))
    (fun _ ↦ by simp)

private lemma pureDiffusionForm_eq_inner_of_ode {Ω : Opens (EuclideanSpace ℝ (Fin 1))} {κ : ℝ}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        (advectionDiffusionMatrix (fun _ : EuclideanSpace ℝ (Fin 1) ↦ κ) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
    {ψj φj : TauCeti.W1p0 volume Ω 2} {G F : ℝ → ℝ}
    (hdG : ContDiff ℝ (⊤ : ℕ∞) (deriv G))
    (hode : ∀ t : ℝ, -κ * deriv (deriv G) t = F t)
    (hgrad_ψ : TauCeti.W1p.gradient (ψj : TauCeti.W1p volume Ω 2) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ deriv G (x 0) • EuclideanSpace.single (0 : Fin 1) 1)
    (hval_φj : TauCeti.W1p.value (φj : TauCeti.W1p volume Ω 2) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ F (x 0))
    (w : TauCeti.W1p0 volume Ω 2) :
    advectionDiffusionFormDirichlet hcoeff w ψj =
      ⟪TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) w,
        TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) φj⟫_ℝ := by
  let L₁ : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
    (advectionDiffusionForm hcoeff).flip (ψj : TauCeti.W1p volume Ω 2)
  let L₂ : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (TauCeti.W1p.value (φj : TauCeti.W1p volume Ω 2))).comp TauCeti.W1p.valueL
  have hclosed : IsClosed {v : TauCeti.W1p volume Ω 2 | L₁ v = L₂ v} :=
    isClosed_eq L₁.continuous L₂.continuous
  have hmem : L₁ (w : TauCeti.W1p volume Ω 2) = L₂ (w : TauCeti.W1p volume Ω 2) :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) w.2
  · calc
      advectionDiffusionFormDirichlet hcoeff w ψj
          = advectionDiffusionForm hcoeff (w : TauCeti.W1p volume Ω 2)
              (ψj : TauCeti.W1p volume Ω 2) :=
            advectionDiffusionFormDirichlet_apply hcoeff w ψj
      _ = L₁ (w : TauCeti.W1p volume Ω 2) := (ContinuousLinearMap.flip_apply _ _ _).symm
      _ = L₂ (w : TauCeti.W1p volume Ω 2) := hmem
      _ = ⟪TauCeti.W1p.value (φj : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.valueL (w : TauCeti.W1p volume Ω 2)⟫_ℝ :=
            (ContinuousLinearMap.comp_apply _ _ _).trans (innerSL_apply_apply ℝ _ _)
      _ = ⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.value (φj : TauCeti.W1p volume Ω 2)⟫_ℝ :=
            (congrArg (inner ℝ _) (TauCeti.W1p.valueL_apply _)).trans (real_inner_comm _ _)
      _ = ⟪TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) w,
            TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) φj⟫_ℝ :=
            congrArg₂ (inner ℝ) (TauCeti.W1p0.valueL_apply w).symm
              (TauCeti.W1p0.valueL_apply φj).symm
  · change L₁ (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
        L₂ (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)
    have hL₁ : L₁ (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          (κ * ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x,
              TauCeti.W1p.gradient (ψj : TauCeti.W1p volume Ω 2) x⟫_ℝ +
            ⟪(0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x,
              TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ *
                TauCeti.W1p.value (ψj : TauCeti.W1p volume Ω 2) x) :=
      (ContinuousLinearMap.flip_apply _ _ _).trans
        (advectionDiffusionForm_apply hcoeff
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) (ψj : TauCeti.W1p volume Ω 2))
    have hL₂ : L₂ (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪TauCeti.W1p.value (φj : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ :=
      (ContinuousLinearMap.comp_apply _ _ _).trans <|
        (innerSL_apply_apply ℝ _ _).trans <|
          (congrArg (inner ℝ _) (TauCeti.W1p.valueL_apply _)).trans
            (MeasureTheory.L2.inner_def _ _)
    refine hL₁.trans (Eq.trans ?_ hL₂.symm)
    have hval_φ := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
    have hgrad_φ : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let dψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ deriv G (x 0)
    have hdψ_cd : ContDiff ℝ (⊤ : ℕ∞) dψ :=
      hdG.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    have hlhs : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          (κ * ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x,
            TauCeti.W1p.gradient (ψj : TauCeti.W1p volume Ω 2) x⟫_ℝ +
          ⟪(0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ *
              TauCeti.W1p.value (ψj : TauCeti.W1p volume Ω 2) x)) =
        κ * ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e0 * dψ x := by
      have hae : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
            (κ * ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x,
              TauCeti.W1p.gradient (ψj : TauCeti.W1p volume Ω 2) x⟫_ℝ +
            ⟪(0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x,
              TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ *
                TauCeti.W1p.value (ψj : TauCeti.W1p volume Ω 2) x)) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
            κ * (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e0 * dψ x) := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad_φ, hgrad_ψ] with x hgx hψx
        rw [hgx, hψx, Pi.zero_apply, inner_zero_left, zero_mul, add_zero, real_inner_smul_right,
          inner_gradient_left, ← (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
        dsimp only [dψ]
        ring
      rw [hae, integral_const_mul]
      congr 1
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
        fun hmem' ↦ hx (φ.tsupport_subset hmem')
      have hzero : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) =ᶠ[nhds x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0 :=
        (hzero.fderiv_eq).trans (by simp)
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hfd]
      simp
    obtain ⟨L, hφ_lip⟩ :=
      (φ.contDiff.of_le (by simp)).lipschitzWith_of_hasCompactSupport φ.hasCompactSupport
        one_ne_zero
    have hibp : ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e0 * dψ x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * fderiv ℝ dψ x e0 :=
      TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn Ω.isOpen
        ((hdψ_cd.of_le (by simp)).contDiffOn) hφ_lip φ.hasCompactSupport φ.tsupport_subset e0
    have hfd_dψ : ∀ x : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ dψ x e0 = deriv (deriv G) (x 0) := fun x ↦ by
      have hd : HasDerivAt (deriv G) (deriv (deriv G) (x 0)) (x 0) :=
        (hdG.differentiable (by simp) (x 0)).hasDerivAt
      have hcomp := hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      simpa [dψ, e0, Function.comp_def] using DFunLike.congr_fun hcomp.fderiv e0
    have hode_int : (∫ x, κ * -((φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * fderiv ℝ dψ x e0)) =
        ∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * F (x 0) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hfd_dψ x, ← hode (x 0)]
      ring
    have hset : (∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * F (x 0)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * F (x 0) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
        fun hmem' ↦ hx (φ.tsupport_subset hmem')
      simp [image_eq_zero_of_notMem_tsupport hnot]
    calc
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          (κ * ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x,
              TauCeti.W1p.gradient (ψj : TauCeti.W1p volume Ω 2) x⟫_ℝ +
            ⟪(0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x,
              TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ *
                TauCeti.W1p.value (ψj : TauCeti.W1p volume Ω 2) x))
          = κ * ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e0 * dψ x := hlhs
      _ = κ * -∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * fderiv ℝ dψ x e0 :=
          congrArg (κ * ·) hibp
      _ = ∫ x, κ * -((φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * fderiv ℝ dψ x e0) :=
          (congrArg (κ * ·) (integral_neg _).symm).trans (integral_const_mul κ _).symm
      _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * F (x 0) := hode_int
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
            (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * F (x 0) := hset
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
            ⟪TauCeti.W1p.value (φj : TauCeti.W1p volume Ω 2) x,
              TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [hval_φ, hval_φj] with x hφx hφjx
          rw [hφx, hφjx]
          simp [mul_comm]

/-- On `W^{1,2}_0(unitIntervalOpen)` with constant diffusion `0 < κ` and zero drift, the lifted
`pureDiffusionWeight1D κ j` is the exact Lax–Milgram `adjointWeighting` of the lifted
`sineBasis1D j` with respect to `TauCeti.W1p0.valueL`. -/
theorem pureDiffusionWeight1D_eq_adjointWeighting {κ : ℝ} (hκ : 0 < κ)
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        (advectionDiffusionMatrix (fun _ : EuclideanSpace ℝ (Fin 1) ↦ κ) x) 0 0) ⊤
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))))
    (ha : IsCoercive (advectionDiffusionFormDirichlet hcoeff)) (j : ℕ) :
    liftSmoothZeroBC1D (pureDiffusionWeight1D κ j)
        ((contDiff_pureDiffusionWeight1D κ j).of_le (by simp))
        (pureDiffusionWeight1D_zero_one κ j).1 (pureDiffusionWeight1D_zero_one κ j).2 =
      adjointWeighting ha
        (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
        (liftSmoothZeroBC1D (sineBasis1D j)
          ((contDiff_sineBasis1D j).of_le (by simp))
          (sineBasis1D_zero_one j).1 (sineBasis1D_zero_one j).2) := by
  have hdG : ContDiff ℝ (⊤ : ℕ∞) (deriv (pureDiffusionWeight1D κ j)) := by
    rw [deriv_pureDiffusionWeight1D]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact eq_adjointWeighting ha
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
    (pureDiffusionForm_eq_inner_of_ode hcoeff hdG (pureDiffusionWeight1D_solves_ode hκ.ne' j)
      (gradient_liftSmoothZeroBC1D_ae _ _ _ _) (value_liftSmoothZeroBC1D_ae _ _ _ _))

end PureDiffusion1D

/-! ### Section 4.4: 1D Advection–Diffusion Boundary-Layer Basis -/

section AdvectionDiffusion1D

/-- Exponential boundary-layer correction term `h(x, n)` in the 1D advection–diffusion trial basis,
with both exponential exponents evaluated at `c / κ` so that `Φ_n(0) = Φ_n(1) = 0`. -/
def advDiffAux1D (c κ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n * (Real.exp (c / κ * (1 - x)) - Real.exp (c / κ)) * c +
      (1 - Real.exp (c / κ * (1 - x))) * c) /
    (Real.exp (c / κ) - 1)

/-- Definitional unfolding of `advDiffAux1D`. -/
theorem advDiffAux1D_def (c κ : ℝ) (n : ℕ) :
    advDiffAux1D c κ n = fun x ↦
      ((-1 : ℝ) ^ n * (Real.exp (c / κ * (1 - x)) - Real.exp (c / κ)) * c +
          (1 - Real.exp (c / κ * (1 - x))) * c) /
        (Real.exp (c / κ) - 1) := by rfl

/-- Pointwise evaluation of `advDiffAux1D`. -/
@[simp, grind =]
theorem advDiffAux1D_apply (c κ : ℝ) (n : ℕ) (x : ℝ) :
    advDiffAux1D c κ n x =
      ((-1 : ℝ) ^ n * (Real.exp (c / κ * (1 - x)) - Real.exp (c / κ)) * c +
          (1 - Real.exp (c / κ * (1 - x))) * c) /
        (Real.exp (c / κ) - 1) := by rfl

/-- `advDiffAux1D c κ n` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_advDiffAux1D (c κ : ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (advDiffAux1D c κ n) := by
  rw [advDiffAux1D_def]
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.exp (c / κ * (1 - x))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  refine ContDiff.div_const ?_ _
  exact (((contDiff_const.mul (hexp.sub contDiff_const)).mul contDiff_const).add
    ((contDiff_const.sub hexp).mul contDiff_const))

/-- Handcrafted 1D advection–diffusion boundary-layer basis function `Φ_{m+1}(x)` (`m : ℕ`). -/
def advDiffBoundaryLayer1D (c κ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 *
    (Real.pi * κ * ((m : ℝ) + 1) * Real.sin (Real.pi * ((m : ℝ) + 1) * x) +
      c * Real.cos (Real.pi * ((m : ℝ) + 1) * x) + advDiffAux1D c κ (m + 1) x) /
    (Real.pi * ((m : ℝ) + 1) * ((Real.pi * ((m : ℝ) + 1) * κ) ^ 2 + c ^ 2))

/-- Definitional unfolding of `advDiffBoundaryLayer1D`. -/
theorem advDiffBoundaryLayer1D_def (c κ : ℝ) (m : ℕ) :
    advDiffBoundaryLayer1D c κ m = fun x ↦
      Real.sqrt 2 *
        (Real.pi * κ * ((m : ℝ) + 1) * Real.sin (Real.pi * ((m : ℝ) + 1) * x) +
          c * Real.cos (Real.pi * ((m : ℝ) + 1) * x) + advDiffAux1D c κ (m + 1) x) /
        (Real.pi * ((m : ℝ) + 1) * ((Real.pi * ((m : ℝ) + 1) * κ) ^ 2 + c ^ 2)) := by rfl

/-- Pointwise evaluation of `advDiffBoundaryLayer1D`. -/
@[simp, grind =]
theorem advDiffBoundaryLayer1D_apply (c κ : ℝ) (m : ℕ) (x : ℝ) :
    advDiffBoundaryLayer1D c κ m x =
      Real.sqrt 2 *
        (Real.pi * κ * ((m : ℝ) + 1) * Real.sin (Real.pi * ((m : ℝ) + 1) * x) +
          c * Real.cos (Real.pi * ((m : ℝ) + 1) * x) + advDiffAux1D c κ (m + 1) x) /
        (Real.pi * ((m : ℝ) + 1) * ((Real.pi * ((m : ℝ) + 1) * κ) ^ 2 + c ^ 2)) := by rfl

/-- For `c ≠ 0` and `κ ≠ 0`, `advDiffBoundaryLayer1D c κ m` satisfies homogeneous Dirichlet
boundary conditions at `x = 0` and `x = 1`. -/
theorem advDiffBoundaryLayer1D_zero_one {c κ : ℝ} (hc : c ≠ 0) (hκ : κ ≠ 0) (m : ℕ) :
    advDiffBoundaryLayer1D c κ m 0 = 0 ∧ advDiffBoundaryLayer1D c κ m 1 = 0 := by
  have hratio : c / κ ≠ 0 := div_ne_zero hc hκ
  have hexp_ne : Real.exp (c / κ) - 1 ≠ 0 := fun h ↦
    hratio (Real.exp_injective ((sub_eq_zero.mp h).trans Real.exp_zero.symm))
  refine ⟨?_, ?_⟩
  · rw [advDiffBoundaryLayer1D_apply, advDiffAux1D_apply]
    simp only [mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_one, zero_add, sub_zero,
      sub_self]
    have h0 : c + (1 - Real.exp (c / κ)) * c / (Real.exp (c / κ) - 1) = 0 := by
      field_simp [hexp_ne]; ring
    rw [h0, mul_zero, zero_div]
  · rw [advDiffBoundaryLayer1D_apply, advDiffAux1D_apply]
    have harg : Real.pi * ((m : ℝ) + 1) * 1 = ((m + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    simp only [mul_zero, zero_mul, zero_add, add_zero, sub_self, Real.exp_zero]
    have h1 : c * (-1 : ℝ) ^ (m + 1) +
        (-1 : ℝ) ^ (m + 1) * (1 - Real.exp (c / κ)) * c / (Real.exp (c / κ) - 1) = 0 := by
      field_simp [hexp_ne]; ring
    rw [h1, mul_zero, zero_div]

/-- `advDiffBoundaryLayer1D c κ m` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_advDiffBoundaryLayer1D (c κ : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (advDiffBoundaryLayer1D c κ m) := by
  rw [advDiffBoundaryLayer1D_def]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      Real.pi * κ * ((m : ℝ) + 1) * Real.sin (Real.pi * ((m : ℝ) + 1) * x)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hc' : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ c * Real.cos (Real.pi * ((m : ℝ) + 1) * x)) :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact ContDiff.div_const (contDiff_const.mul ((hs.add hc').add
    (contDiff_advDiffAux1D c κ (m + 1)))) _

private lemma advDiffAux1D_eq_affine_exp (c κ : ℝ) (n : ℕ) :
    advDiffAux1D c κ n = fun x ↦
      ((-1 : ℝ) ^ n * (-Real.exp (c / κ)) * c + c) / (Real.exp (c / κ) - 1) +
        ((((-1 : ℝ) ^ n * c - c) * Real.exp (c / κ)) / (Real.exp (c / κ) - 1)) *
          Real.exp (-(c / κ) * x) := by
  ext x
  rw [advDiffAux1D_apply]
  have hexp : Real.exp (c / κ * (1 - x)) = Real.exp (c / κ) * Real.exp (-(c / κ) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma deriv_advDiffAux1D (c κ : ℝ) (n : ℕ) :
    deriv (advDiffAux1D c κ n) = fun t ↦
      (((((-1 : ℝ) ^ n * c - c) * Real.exp (c / κ)) / (Real.exp (c / κ) - 1)) * (-(c / κ))) *
        Real.exp (-(c / κ) * t) := by
  let A : ℝ := ((-1 : ℝ) ^ n * (-Real.exp (c / κ)) * c + c) / (Real.exp (c / κ) - 1)
  let B : ℝ := (((-1 : ℝ) ^ n * c - c) * Real.exp (c / κ)) / (Real.exp (c / κ) - 1)
  let α : ℝ := -(c / κ)
  ext t
  rw [advDiffAux1D_eq_affine_exp c κ n]
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have h := (hasDerivAt_const t A).add (((Real.hasDerivAt_exp (α * t)).comp t hlin).const_mul B)
  exact (h.congr_deriv (by ring)).deriv

private lemma advDiffAux1D_ode {c κ : ℝ} (hκ : κ ≠ 0) (n : ℕ) (x : ℝ) :
    -κ * deriv (deriv (advDiffAux1D c κ n)) x - c * deriv (advDiffAux1D c κ n) x = 0 := by
  let B : ℝ := (((-1 : ℝ) ^ n * c - c) * Real.exp (c / κ)) / (Real.exp (c / κ) - 1)
  let α : ℝ := -(c / κ)
  have hd1 : deriv (advDiffAux1D c κ n) = fun t ↦ (B * α) * Real.exp (α * t) :=
    deriv_advDiffAux1D c κ n
  have hd2 : deriv (deriv (advDiffAux1D c κ n)) x = (B * α ^ 2) * Real.exp (α * x) := by
    rw [hd1]
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α x := by simpa using (hasDerivAt_id x).const_mul α
    exact ((((Real.hasDerivAt_exp (α * x)).comp x hlin).const_mul (B * α)).congr_deriv
      (by ring)).deriv
  rw [hd2, congrFun hd1 x]
  dsimp only [α]
  field_simp [hκ]
  ring

/-- Exact second-order boundary-layer ODE identity: for `c ≠ 0` and `κ ≠ 0`,
`-κ Φ_{m+1}''(x) - c Φ_{m+1}'(x) = √2 sin((m + 1) π x) = sineBasis1D m x`. -/
theorem advDiffBoundaryLayer1D_solves_ode {c κ : ℝ} (hc : c ≠ 0) (hκ : κ ≠ 0)
    (m : ℕ) (x : ℝ) :
    -κ * deriv (deriv (advDiffBoundaryLayer1D c κ m)) x -
      c * deriv (advDiffBoundaryLayer1D c κ m) x = sineBasis1D m x := by
  let ω : ℝ := Real.pi * ((m : ℝ) + 1)
  let C : ℝ := Real.sqrt 2 / (ω * ((ω * κ) ^ 2 + c ^ 2))
  let T : ℝ → ℝ := fun t ↦ ω * κ * Real.sin (ω * t) + c * Real.cos (ω * t)
  let H : ℝ → ℝ := advDiffAux1D c κ (m + 1)
  have hdecomp : advDiffBoundaryLayer1D c κ m = fun t ↦ C * (T t + H t) := by
    ext t; rw [advDiffBoundaryLayer1D_apply]; dsimp only [C, T, H, ω]; ring
  have hdT1 : deriv T = fun t ↦ ω ^ 2 * κ * Real.cos (ω * t) - ω * c * Real.sin (ω * t) := by
    ext t
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hs := ((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul (ω * κ)
    have hcs := ((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul c
    exact ((hs.add hcs).congr_deriv (by ring)).deriv
  have hdT2 : deriv (deriv T) x =
      -ω ^ 3 * κ * Real.sin (ω * x) - ω ^ 2 * c * Real.cos (ω * x) := by
    rw [hdT1]
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    have hcs := ((Real.hasDerivAt_cos (ω * x)).comp x hlin).const_mul (ω ^ 2 * κ)
    have hs := ((Real.hasDerivAt_sin (ω * x)).comp x hlin).const_mul (ω * c)
    exact ((hcs.sub hs).congr_deriv (by ring)).deriv
  have hT_cd : ContDiff ℝ (⊤ : ℕ∞) T :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_advDiffAux1D c κ (m + 1)
  have hd1 : deriv (advDiffBoundaryLayer1D c κ m) = fun t ↦ C * (deriv T t + deriv H t) := by
    ext t
    rw [hdecomp]
    have hsum : HasDerivAt (fun s : ℝ ↦ T s + H s) (deriv T t + deriv H t) t :=
      (hT_cd.differentiable (by simp) t).hasDerivAt.add
        (hH_cd.differentiable (by simp) t).hasDerivAt
    exact (hsum.const_mul C).deriv
  have hdT1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv T) := by
    rw [hdT1]
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hdH1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv H) := by
    dsimp only [H]
    rw [deriv_advDiffAux1D]
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hd2 : deriv (deriv (advDiffBoundaryLayer1D c κ m)) x =
      C * (deriv (deriv T) x + deriv (deriv H) x) := by
    rw [hd1]
    have hsum : HasDerivAt (fun s : ℝ ↦ deriv T s + deriv H s)
        (deriv (deriv T) x + deriv (deriv H) x) x :=
      (hdT1_cd.differentiable (by simp) x).hasDerivAt.add
        (hdH1_cd.differentiable (by simp) x).hasDerivAt
    exact (hsum.const_mul C).deriv
  have hlin_comb : -κ * deriv (deriv (advDiffBoundaryLayer1D c κ m)) x -
      c * deriv (advDiffBoundaryLayer1D c κ m) x =
      C * ((-κ * deriv (deriv T) x - c * deriv T x) +
        (-κ * deriv (deriv H) x - c * deriv H x)) := by
    rw [hd2, congrFun hd1 x]; ring
  rw [hlin_comb, advDiffAux1D_ode hκ (m + 1) x, add_zero, hdT2, congrFun hdT1 x,
    sineBasis1D_apply]
  have hω_pos : 0 < ω := mul_pos Real.pi_pos (by positivity)
  have hdenom_pos : 0 < (ω * κ) ^ 2 + c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  rw [show ((m : ℝ) + 1) * Real.pi * x = ω * x by dsimp only [ω]; ring]
  dsimp only [C]
  field_simp [hω_pos.ne', hdenom_pos.ne']
  ring

end AdvectionDiffusion1D

/-! ### Section 4.5: 2D Advection–Diffusion Rotating Vortex and Tensorized Sine Basis -/

section AdvectionDiffusion2D

/-- Tensorized 2D orthonormal sine basis `x ↦ sineBasis1D j₁ (x 0) * sineBasis1D j₂ (x 1)` on
`[0, 1]²`. -/
def sineBasis2D (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sineBasis1D j₁ (x 0) * sineBasis1D j₂ (x 1)

/-- Definitional unfolding of `sineBasis2D`. -/
theorem sineBasis2D_def (j₁ j₂ : ℕ) :
    sineBasis2D j₁ j₂ = fun x ↦ sineBasis1D j₁ (x 0) * sineBasis1D j₂ (x 1) := by rfl

/-- Pointwise evaluation of `sineBasis2D`. -/
@[simp, grind =]
theorem sineBasis2D_apply (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sineBasis2D j₁ j₂ x = sineBasis1D j₁ (x 0) * sineBasis1D j₂ (x 1) := by rfl

/-- Explicit product-sine formula `sineBasis2D j₁ j₂ x = 2 sin((j₁+1)π x₀) sin((j₂+1)π x₁)`. -/
theorem sineBasis2D_eq_two_mul_sin_mul_sin (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sineBasis2D j₁ j₂ x =
      2 * Real.sin (((j₁ : ℝ) + 1) * Real.pi * x 0) *
        Real.sin (((j₂ : ℝ) + 1) * Real.pi * x 1) := by
  rw [sineBasis2D_apply, sineBasis1D_apply, sineBasis1D_apply]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination Real.sin (((j₁ : ℝ) + 1) * Real.pi * x 0) *
    Real.sin (((j₂ : ℝ) + 1) * Real.pi * x 1) * hsq

/-- `sineBasis2D j₁ j₂` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_sineBasis2D (j₁ j₂ : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (sineBasis2D j₁ j₂) := by
  rw [sineBasis2D_def]
  exact ((contDiff_sineBasis1D j₁).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    ((contDiff_sineBasis1D j₂).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- `sineBasis2D j₁ j₂` vanishes on all four edges of the unit square `[0, 1]²`. -/
theorem sineBasis2D_eq_zero_on_boundary (j₁ j₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) :
    sineBasis2D j₁ j₂ x = 0 := by
  rw [sineBasis2D_apply]
  rcases hx with h0 | h1 | h2 | h3
  · rw [h0, (sineBasis1D_zero_one j₁).1, zero_mul]
  · rw [h1, (sineBasis1D_zero_one j₁).2, zero_mul]
  · rw [h2, (sineBasis1D_zero_one j₂).1, mul_zero]
  · rw [h3, (sineBasis1D_zero_one j₂).2, mul_zero]

/-- Iterated-integral `L²([0, 1]²)` orthonormality of `sineBasis2D`. -/
theorem integral_sineBasis2D_mul (i₁ i₂ j₁ j₂ : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      sineBasis2D i₁ i₂ (WithLp.toLp 2 ![x, y]) *
        sineBasis2D j₁ j₂ (WithLp.toLp 2 ![x, y])) =
      if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 := by
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        sineBasis2D i₁ i₂ (WithLp.toLp 2 ![x, y]) *
          sineBasis2D j₁ j₂ (WithLp.toLp 2 ![x, y])) =
        (sineBasis1D i₁ x * sineBasis1D j₁ x) * (if i₂ = j₂ then 1 else 0) := fun x ↦ by
    have hrew : (fun y : ℝ ↦
          sineBasis2D i₁ i₂ (WithLp.toLp 2 ![x, y]) *
            sineBasis2D j₁ j₂ (WithLp.toLp 2 ![x, y])) =
        fun y : ℝ ↦ (sineBasis1D i₁ x * sineBasis1D j₁ x) *
          (sineBasis1D i₂ y * sineBasis1D j₂ y) := by
      ext y
      simp only [sineBasis2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_sineBasis1D_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const, integral_sineBasis1D_mul]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

/-- Gaussian radial envelope `exp((1 - (5(x₀ - 3/4))² - (5(x₁ - 3/4))²) / 2)` of the 2D rotating
vortex velocity field centered at `(3/4, 3/4)`. -/
def vortexSpeedFactor2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp ((1 - (5 * (x 0 - 3 / 4)) ^ 2 - (5 * (x 1 - 3 / 4)) ^ 2) / 2)

/-- Definitional unfolding of `vortexSpeedFactor2D`. -/
theorem vortexSpeedFactor2D_def :
    vortexSpeedFactor2D = fun x ↦
      Real.exp ((1 - (5 * (x 0 - 3 / 4)) ^ 2 - (5 * (x 1 - 3 / 4)) ^ 2) / 2) := by rfl

/-- Pointwise evaluation of `vortexSpeedFactor2D`. -/
@[simp, grind =]
theorem vortexSpeedFactor2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexSpeedFactor2D x =
      Real.exp ((1 - (5 * (x 0 - 3 / 4)) ^ 2 - (5 * (x 1 - 3 / 4)) ^ 2) / 2) := by rfl

/-- Rotating vortex advection velocity field centered at `(3/4, 3/4)` in `EuclideanSpace ℝ (Fin 2)`
for the 2D advection–diffusion benchmark. -/
def vortexVelocity2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-5 * (x 1 - 3 / 4) * vortexSpeedFactor2D x,
       5 * (x 0 - 3 / 4) * vortexSpeedFactor2D x]

/-- Definitional unfolding of `vortexVelocity2D`. -/
theorem vortexVelocity2D_def :
    vortexVelocity2D = fun x ↦ WithLp.toLp 2
      ![-5 * (x 1 - 3 / 4) * vortexSpeedFactor2D x,
         5 * (x 0 - 3 / 4) * vortexSpeedFactor2D x] := by rfl

/-- Pointwise evaluation of `vortexVelocity2D`. -/
@[simp, grind =]
theorem vortexVelocity2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexVelocity2D x = WithLp.toLp 2
      ![-5 * (x 1 - 3 / 4) * vortexSpeedFactor2D x,
         5 * (x 0 - 3 / 4) * vortexSpeedFactor2D x] := by rfl

/-- First coordinate `c₁(x)` of `vortexVelocity2D`. -/
theorem vortexVelocity2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    vortexVelocity2D x 0 = -5 * (x 1 - 3 / 4) * vortexSpeedFactor2D x := by rfl

/-- Second coordinate `c₂(x)` of `vortexVelocity2D`. -/
theorem vortexVelocity2D_one (x : EuclideanSpace ℝ (Fin 2)) :
    vortexVelocity2D x 1 = 5 * (x 0 - 3 / 4) * vortexSpeedFactor2D x := by rfl

/-- `vortexSpeedFactor2D` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_vortexSpeedFactor2D :
    ContDiff ℝ (⊤ : ℕ∞) vortexSpeedFactor2D := by
  rw [vortexSpeedFactor2D_def]
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine Real.contDiff_exp.comp (ContDiff.div_const ?_ 2)
  exact (contDiff_const.sub ((contDiff_const.mul (hx0.sub contDiff_const)).pow 2)).sub
    ((contDiff_const.mul (hx1.sub contDiff_const)).pow 2)

/-- `vortexVelocity2D` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_vortexVelocity2D :
    ContDiff ℝ (⊤ : ℕ∞) vortexVelocity2D := by
  have hraw : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![-5 * (x 1 - 3 / 4) * vortexSpeedFactor2D x,
         5 * (x 0 - 3 / 4) * vortexSpeedFactor2D x]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · dsimp only [Matrix.cons_val_zero]
      exact ((contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const)).mul
          contDiff_vortexSpeedFactor2D)
    · dsimp only [Matrix.cons_val_one, Matrix.head_cons]
      exact ((contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const)).mul
          contDiff_vortexSpeedFactor2D)
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hraw

/-- Pointwise divergence-free identity `∇ · vortexVelocity2D = 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem div_vortexVelocity2D_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 2, fderiv ℝ vortexVelocity2D x (EuclideanSpace.single j 1) j = 0 := by
  have hdiff : DifferentiableAt ℝ vortexVelocity2D x :=
    contDiff_vortexVelocity2D.differentiable (by simp) x
  rw [Fin.sum_univ_two]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hc0 : HasDerivAt (fun t : ℝ ↦ x + t • e0) e0 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x using 1 <;> simp
  have hc1 : HasDerivAt (fun t : ℝ ↦ x + t • e1) e1 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x using 1 <;> simp
  have hcomp0 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc0 (by simp)
  have hcomp1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc1 (by simp)
  have hdf0 : HasDerivAt (fun t : ℝ ↦ vortexVelocity2D (x + t • e0) 0)
      (fderiv ℝ vortexVelocity2D x e0 0) 0 := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hcomp0
  have hdf1 : HasDerivAt (fun t : ℝ ↦ vortexVelocity2D (x + t • e1) 1)
      (fderiv ℝ vortexVelocity2D x e1 1) 0 := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hcomp1
  let u : ℝ := x 0 - 3 / 4
  let v : ℝ := x 1 - 3 / 4
  have hfn0 : (fun t : ℝ ↦ vortexVelocity2D (x + t • e0) 0) =
      fun t : ℝ ↦ -5 * v * Real.exp ((1 - (5 * (u + t)) ^ 2 - (5 * v) ^ 2) / 2) := by
    ext t; simp [vortexSpeedFactor2D_apply, e0, u, v, add_sub_right_comm]
  have hfn1 : (fun t : ℝ ↦ vortexVelocity2D (x + t • e1) 1) =
      fun t : ℝ ↦ 5 * u * Real.exp ((1 - (5 * u) ^ 2 - (5 * (v + t)) ^ 2) / 2) := by
    ext t; simp [vortexSpeedFactor2D_apply, e1, u, v, add_sub_right_comm]
  have hcalc0 : HasDerivAt
      (fun t : ℝ ↦ -5 * v * Real.exp ((1 - (5 * (u + t)) ^ 2 - (5 * v) ^ 2) / 2))
      (125 * u * v * vortexSpeedFactor2D x) 0 := by
    have hq : HasDerivAt (fun t : ℝ ↦ (1 - (5 * (u + t)) ^ 2 - (5 * v) ^ 2) / 2) (-25 * u) 0 := by
      have hp := (((hasDerivAt_id (0 : ℝ)).const_add u).const_mul 5).pow 2
      have hs := (hp.const_sub 1).sub_const ((5 * v) ^ 2)
      exact (hs.div_const 2).congr_deriv (by simp; ring)
    refine (((Real.hasDerivAt_exp _).comp 0 hq).const_mul (-5 * v)).congr_deriv ?_
    simp only [vortexSpeedFactor2D_apply, u, v, add_zero]; ring
  have hcalc1 : HasDerivAt
      (fun t : ℝ ↦ 5 * u * Real.exp ((1 - (5 * u) ^ 2 - (5 * (v + t)) ^ 2) / 2))
      (-125 * u * v * vortexSpeedFactor2D x) 0 := by
    have hq : HasDerivAt (fun t : ℝ ↦ (1 - (5 * u) ^ 2 - (5 * (v + t)) ^ 2) / 2) (-25 * v) 0 := by
      have hp := (((hasDerivAt_id (0 : ℝ)).const_add v).const_mul 5).pow 2
      have hs := hp.const_sub (1 - (5 * u) ^ 2)
      exact (hs.div_const 2).congr_deriv (by simp; ring)
    refine (((Real.hasDerivAt_exp _).comp 0 hq).const_mul (5 * u)).congr_deriv ?_
    simp only [vortexSpeedFactor2D_apply, u, v, add_zero]; ring
  rw [hfn0] at hdf0
  rw [hfn1] at hdf1
  change fderiv ℝ vortexVelocity2D x e0 0 + fderiv ℝ vortexVelocity2D x e1 1 = 0
  rw [hdf0.unique hcalc0, hdf1.unique hcalc1]
  ring

private lemma abs_mul_vortexSpeedFactor2D_le (s t : ℝ) :
    |s| * Real.exp ((1 - s ^ 2 - t ^ 2) / 2) ≤ Real.exp (1 / 2) := by
  have hs1 : |s| ≤ s ^ 2 / 2 + 1 := by
    have hsq : 0 ≤ (|s| - 1) ^ 2 := sq_nonneg (|s| - 1)
    linarith [sq_abs s]
  have hs2 : s ^ 2 / 2 + 1 ≤ Real.exp (s ^ 2 / 2) := Real.add_one_le_exp (s ^ 2 / 2)
  calc
    |s| * Real.exp ((1 - s ^ 2 - t ^ 2) / 2)
        ≤ Real.exp (s ^ 2 / 2) * Real.exp ((1 - s ^ 2 - t ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (hs1.trans hs2) (Real.exp_nonneg _)
    _ = Real.exp ((1 - t ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [sq_nonneg t])

/-- Global uniform Euclidean norm bound `‖vortexVelocity2D x‖ ≤ √2 * exp(1 / 2)` on `ℝ²`. -/
theorem norm_vortexVelocity2D_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖vortexVelocity2D x‖ ≤ Real.sqrt 2 * Real.exp (1 / 2) := by
  have hc0 : |vortexVelocity2D x 0| ≤ Real.exp (1 / 2) := by
    rw [vortexVelocity2D_zero, vortexSpeedFactor2D_apply, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _), show |-5 * (x 1 - 3 / 4)| = |5 * (x 1 - 3 / 4)| by
        rw [← abs_neg]; ring_nf]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      abs_mul_vortexSpeedFactor2D_le (5 * (x 1 - 3 / 4)) (5 * (x 0 - 3 / 4))
  have hc1 : |vortexVelocity2D x 1| ≤ Real.exp (1 / 2) := by
    rw [vortexVelocity2D_one, vortexSpeedFactor2D_apply, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact abs_mul_vortexSpeedFactor2D_le (5 * (x 0 - 3 / 4)) (5 * (x 1 - 3 / 4))
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  have hsq0 : |vortexVelocity2D x 0| ^ 2 ≤ Real.exp (1 / 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hc0 2
  have hsq1 : |vortexVelocity2D x 1| ^ 2 ≤ Real.exp (1 / 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hc1 2
  have hsum : |vortexVelocity2D x 0| ^ 2 + |vortexVelocity2D x 1| ^ 2 ≤
      (Real.sqrt 2 * Real.exp (1 / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Essential boundedness of the 2D rotating-vortex advection–diffusion integrand for any constant
diffusion `κ : ℝ` on any open set `Ω ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem vortexAdvDiffMemLp2D (κ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        (advectionDiffusionMatrix (fun _ : EuclideanSpace ℝ (Fin 2) ↦ κ) x)
        (vortexVelocity2D x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_advectionDiffusionIntegrand_of_bounds
    (κ_max := |κ|) (β := Real.sqrt 2 * Real.exp (1 / 2))
    (abs_nonneg κ) aestronglyMeasurable_const
    contDiff_vortexVelocity2D.continuous.aestronglyMeasurable
    (fun _ _ ↦ le_rfl) (fun x _ ↦ norm_vortexVelocity2D_le x)

/-- End-to-end coercivity of the 2D rotating-vortex advection–diffusion Dirichlet bilinear form on
any slab-contained open domain `Ω ⊆ {x | x 0 ∈ [0, 1]}` for constant `0 < κ`. -/
theorem isCoercive_vortexAdvDiff2D {κ : ℝ} (hκ : 0 < κ)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), x 0 ∈ Set.Icc (0 : ℝ) 1) :
    IsCoercive (advectionDiffusionFormDirichlet (vortexAdvDiffMemLp2D κ Ω)) :=
  isCoercive_advectionDiffusionFormDirichlet_of_contDiff_divFree (d := 1)
    (vortexAdvDiffMemLp2D κ Ω) hκ (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    hslab ((contDiff_vortexVelocity2D.of_le (by simp)).contDiffOn)
    (fun x _ ↦ div_vortexVelocity2D_eq_zero x)

/-- End-to-end existence and uniqueness of the weak solution in `W^{1,2}_0(Ω)` for the 2D
rotating-vortex advection–diffusion PDE on any open domain `Ω ⊆ {x | x 0 ∈ [0, 1]}` with `0 < κ`. -/
theorem existsUnique_weakSolution_vortexAdvDiff2D {κ : ℝ} (hκ : 0 < κ)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), x 0 ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) :
    ∃! u : TauCeti.W1p0 volume Ω 2,
      IsWeakSolution (advectionDiffusionFormDirichlet (vortexAdvDiffMemLp2D κ Ω)) ℓ u :=
  existsUnique_weakSolution (isCoercive_vortexAdvDiff2D hκ hslab) ℓ

/-- Canonical open 2D unit square `(0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareOpen2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1},
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)⟩

/-- Membership characterization for `unitSquareOpen2D`. -/
@[simp, grind =]
theorem mem_unitSquareOpen2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareOpen2D ↔
      x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Concrete unique weak solvability of the 2D rotating-vortex advection–diffusion PDE on the open
unit square `unitSquareOpen2D` for any constant `0 < κ` and forcing `f ∈ L²(unitSquareOpen2D)`. -/
theorem existsUnique_weakSolution_vortexAdvDiff_unitSquare2D {κ : ℝ} (hκ : 0 < κ)
    (f : Lp ℝ 2 (volume.restrict (unitSquareOpen2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume unitSquareOpen2D 2,
      IsWeakSolution
        (advectionDiffusionFormDirichlet (vortexAdvDiffMemLp2D κ unitSquareOpen2D))
        ((innerSL ℝ f).comp TauCeti.W1p0.valueL) u :=
  existsUnique_weakSolution_vortexAdvDiff2D hκ
    (fun x hx ↦ Set.Ioo_subset_Icc_self ((mem_unitSquareOpen2D_iff x).mp hx).1)
    ((innerSL ℝ f).comp TauCeti.W1p0.valueL)

end AdvectionDiffusion2D

end Papers.arxiv_2503_04024
