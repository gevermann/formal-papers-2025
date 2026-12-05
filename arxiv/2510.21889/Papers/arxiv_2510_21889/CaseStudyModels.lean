module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2510_21889.CGNSOnlineSmoother

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Case Study Models for Tipping Points, Multiscale Variability, and Atmospheric Blocking

Formalization of Section 3: (1) climate tipping model (Section 3.1
`\label{sec:Climate_Tipping}`, Eqs. (24a)–(24c) `\label{eq:climate_model}`), (2) 4D multiscale
atmospheric model (Section 3.2 `\label{sec:Multiscale}`, Eqs. (25a)–(25d) `\label{eq:multiscale}`,
Figure `\label{fig:network}`), and (3) noisy Lorenz-84 model (Section 3.3 `\label{sec:Lorenz84}`,
Eqs. (26a)–(26c) `\label{eq:lorenz84model}`), with defaults, 3D/conditional 1D CGNS forms, energy
conservation, skew/dissipative splittings, and decay-rate scaling.

## Main declarations

* `Papers.arxiv_2510_21889.ClimateTippingCoeffs`,
  `Papers.arxiv_2510_21889.climateTippingDefaultCoeffs`,
  `Papers.arxiv_2510_21889.climateTippingDefaultCoeffs_pos`,
  `Papers.arxiv_2510_21889.climateTippingDefaultCoeffs_regimes`,
  `Papers.arxiv_2510_21889.climateTippingDrift`,
  `Papers.arxiv_2510_21889.climateTippingCGNS`,
  `Papers.arxiv_2510_21889.climateTippingCondYX`,
  `Papers.arxiv_2510_21889.climateTippingCondGammaY`,
  `Papers.arxiv_2510_21889.climateTipping_eqDecayRate`: Section 3.1 climate tipping model and
  `ε → 0⁺` decay-rate scaling.
* `Papers.arxiv_2510_21889.MultiscaleCoeffs`,
  `Papers.arxiv_2510_21889.multiscaleDefaultCoeffs`,
  `Papers.arxiv_2510_21889.multiscaleSkewMat`,
  `Papers.arxiv_2510_21889.multiscaleDiagMat`,
  `Papers.arxiv_2510_21889.multiscaleQuadNonlin`,
  `Papers.arxiv_2510_21889.multiscaleDrift`,
  `Papers.arxiv_2510_21889.multiscaleCGNS`,
  `Papers.arxiv_2510_21889.multiscaleCondY1X1`,
  `Papers.arxiv_2510_21889.multiscaleCondY2X2`,
  `Papers.arxiv_2510_21889.multiscaleNetwork`: Section 3.2 multiscale model, energy conservation,
  correlated noise (`cgnsGramXY ≠ 0`), and `fig:network` causal graph.
* `Papers.arxiv_2510_21889.Lorenz84Coeffs`,
  `Papers.arxiv_2510_21889.lorenz84DefaultCoeffs`,
  `Papers.arxiv_2510_21889.lorenz84Drift`,
  `Papers.arxiv_2510_21889.lorenz84QuadNonlin`,
  `Papers.arxiv_2510_21889.lorenz84_wave_energy_balance`,
  `Papers.arxiv_2510_21889.lorenz84CGNS`,
  `Papers.arxiv_2510_21889.lorenz84CondXY`,
  `Papers.arxiv_2510_21889.lorenz84CondXZ`: Section 3.3 noisy Lorenz-84 model, energy
  conservation, and antidamping threshold `x = 1`.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 3.1, Eqs. (24a)–(24c).
  - Section 3.2, Eqs. (25a)–(25d),
    Figure.
  - Section 3.3, Eqs. (26a)–(26c).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2510_21889

private lemma cgnsGramXX_eq {k l w₁ w₂ : Type*} [Fintype w₁] [Fintype w₂]
    (c : CGNSCoeffs k l w₁ w₂) :
    cgnsGramXX c = c.sigmaX1 * c.sigmaX1ᵀ + c.sigmaX2 * c.sigmaX2ᵀ := rfl

private lemma cgnsGramXY_eq {k l w₁ w₂ : Type*} [Fintype w₁] [Fintype w₂]
    (c : CGNSCoeffs k l w₁ w₂) :
    cgnsGramXY c = c.sigmaX1 * c.sigmaY1ᵀ + c.sigmaX2 * c.sigmaY2ᵀ := rfl

/-! ### 1. Climate Tipping Model (`sec:Climate_Tipping`, Eqs. (24a)–(24c) `eq:climate_model`) -/

section ClimateTipping

/-- Coefficient record for the three-dimensional climate tipping model in `(x, y, γ)`. -/
@[ext]
structure ClimateTippingCoeffs where
  /-- Timescale separation ratio $\varepsilon$ between fast mode $y$ and slow mode $x$. -/
  eps : ℝ
  /-- Cubic damping coefficient $d_x$ in the slow mode $x$. -/
  dx : ℝ
  /-- Linear coupling coefficient $\alpha$ of fast mode $y$ into the $x$-drift. -/
  alpha : ℝ
  /-- Additive noise amplitude $\sigma_x$ driving the slow mode $x$. -/
  sigmaX : ℝ
  /-- Linear damping coefficient $d_y$ of the fast weather mode $y$. -/
  dy : ℝ
  /-- Constant forcing offset $\beta$ in the fast weather mode $y$. -/
  beta : ℝ
  /-- Scaled noise amplitude $\sigma_y$ driving the fast weather mode $y$. -/
  sigmaY : ℝ
  /-- Ornstein--Uhlenbeck damping rate $d_\gamma$ of the stochastic parameter $\gamma$. -/
  dGamma : ℝ
  /-- Mean equilibrium value $\bar{\gamma}$ of the stochastic parameter $\gamma$. -/
  gammaBar : ℝ
  /-- Additive noise amplitude $\sigma_\gamma$ driving the parameter $\gamma$. -/
  sigmaGamma : ℝ

/-- Default coefficients for the climate tipping model indexed by timescale ratio `ε`. -/
noncomputable def climateTippingDefaultCoeffs (ε : ℝ) : ClimateTippingCoeffs :=
  { eps := ε, dx := 1 / 3, alpha := 4, sigmaX := 1 / 5, dy := 1 / 5, beta := -4 / 5,
    sigmaY := 3 / 10, dGamma := 1 / 2, gammaBar := 1, sigmaGamma := 2 }

/-- Strict positivity and sign bounds for `climateTippingDefaultCoeffs ε` when `0 < ε < 1`. -/
theorem climateTippingDefaultCoeffs_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let p := climateTippingDefaultCoeffs ε
    0 < p.eps ∧ p.eps < 1 ∧ 0 < p.dx ∧ 0 < p.alpha ∧ 0 < p.sigmaX ∧ 0 < p.dy ∧
      p.beta < 0 ∧ 0 < p.sigmaY ∧ 0 < p.dGamma ∧ 0 < p.gammaBar ∧ 0 < p.sigmaGamma := by
  dsimp [climateTippingDefaultCoeffs]; refine ⟨hε, hε1, ?_⟩; norm_num

/-- Verification of parameter regimes `ε ∈ {1/100, 1/10}` for `climateTippingDefaultCoeffs`. -/
theorem climateTippingDefaultCoeffs_regimes {ε : ℝ} (hε : ε ∈ ({1 / 100, 1 / 10} : Set ℝ)) :
    let p := climateTippingDefaultCoeffs ε
    0 < p.eps ∧ p.eps < 1 ∧ 0 < p.sigmaX ∧ 0 < p.dy ∧ 0 < p.alpha ∧ 0 < p.sigmaY := by
  rcases hε with rfl | rfl <;>
    exact let h := climateTippingDefaultCoeffs_pos (by norm_num) (by norm_num)
      ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Full 3D deterministic drift of the climate tipping model at state `u = ![x, y, γ]`. -/
noncomputable def climateTippingDrift (p : ClimateTippingCoeffs) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 - p.dx * u 0 ^ 3 - p.alpha * u 1, u 2 * u 0 + p.beta - (p.dy / p.eps) * u 1,
    -p.dGamma * (u 2 - p.gammaBar)]

/-- Full 3D diffusion matrix `diag(σ_x, σ_y / √ε, σ_γ)` of the climate tipping model. -/
noncomputable def climateTippingDiff (p : ClimateTippingCoeffs) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p.sigmaX, p.sigmaY / Real.sqrt p.eps, p.sigmaGamma]

/-- Definitional unfolding of `climateTippingDrift`. -/
theorem climateTippingDrift_def (p : ClimateTippingCoeffs) (u : Fin 3 → ℝ) :
    climateTippingDrift p u = ![u 0 - p.dx * u 0 ^ 3 - p.alpha * u 1,
      u 2 * u 0 + p.beta - (p.dy / p.eps) * u 1, -p.dGamma * (u 2 - p.gammaBar)] := rfl

/-- Zero-th component of `climateTippingDrift` (slow `x` mode). -/
@[simp] theorem climateTippingDrift_zero (p : ClimateTippingCoeffs) (u : Fin 3 → ℝ) :
    climateTippingDrift p u 0 = u 0 - p.dx * u 0 ^ 3 - p.alpha * u 1 := rfl

/-- First component of `climateTippingDrift` (fast `y` mode). -/
@[simp] theorem climateTippingDrift_one (p : ClimateTippingCoeffs) (u : Fin 3 → ℝ) :
    climateTippingDrift p u 1 = u 2 * u 0 + p.beta - (p.dy / p.eps) * u 1 := rfl

/-- Second component of `climateTippingDrift` (stochastic parameter `γ`). -/
@[simp] theorem climateTippingDrift_two (p : ClimateTippingCoeffs) (u : Fin 3 → ℝ) :
    climateTippingDrift p u 2 = -p.dGamma * (u 2 - p.gammaBar) := rfl

/-- Diagonal diffusion covariance `D Dᵀ = diag(σ_x², σ_y² / ε, σ_γ²)` when `0 ≤ ε`. -/
theorem climateTippingDiff_mul_transpose (p : ClimateTippingCoeffs) (hε : 0 ≤ p.eps) :
    climateTippingDiff p * (climateTippingDiff p)ᵀ =
      Matrix.diagonal ![p.sigmaX ^ 2, p.sigmaY ^ 2 / p.eps, p.sigmaGamma ^ 2] := by
  rw [climateTippingDiff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [← sq, div_pow, Real.sq_sqrt hε]

/-- 3D CGNS coefficients `(x; (y, γ))` with observed `x` and latent `(y, γ)`. -/
noncomputable def climateTippingCGNS (p : ClimateTippingCoeffs) (x : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 2) (Fin 1) (Fin 2) :=
  { lambdaX := !![-p.alpha, 0], fx := ![x - p.dx * x ^ 3],
    sigmaX1 := !![p.sigmaX], sigmaX2 := 0,
    lambdaY := !![-p.dy / p.eps, x; 0, -p.dGamma], fy := ![p.beta, p.dGamma * p.gammaBar],
    sigmaY1 := 0, sigmaY2 := Matrix.diagonal ![p.sigmaY / Real.sqrt p.eps, p.sigmaGamma] }

/-- Drift consistency between `climateTippingCGNS` and `climateTippingDrift`. -/
theorem climateTippingCGNS_drift_eq (p : ClimateTippingCoeffs) (x y γ : ℝ) :
    let c := climateTippingCGNS p x
    (c.lambdaX *ᵥ ![y, γ] + c.fx) 0 = climateTippingDrift p ![x, y, γ] 0 ∧
      c.lambdaY *ᵥ ![y, γ] + c.fy =
        ![climateTippingDrift p ![x, y, γ] 1, climateTippingDrift p ![x, y, γ] 2] := by
  dsimp [climateTippingCGNS]; refine ⟨by simp; ring, ?_⟩
  ext i; fin_cases i <;> simp <;> ring

/-- Observed noise Gramian of `climateTippingCGNS` equals `diag(σ_x²)`. -/
theorem climateTippingCGNS_gramXX (p : ClimateTippingCoeffs) (x : ℝ) :
    cgnsGramXX (climateTippingCGNS p x) = Matrix.diagonal ![p.sigmaX ^ 2] := by
  rw [cgnsGramXX_eq]; dsimp [climateTippingCGNS]
  ext i j; fin_cases i; fin_cases j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]; simp [sq]

/-- Cross-noise Gramian of `climateTippingCGNS` vanishes identically. -/
theorem climateTippingCGNS_gramXY (p : ClimateTippingCoeffs) (x : ℝ) :
    cgnsGramXY (climateTippingCGNS p x) = 0 := by
  rw [cgnsGramXY_eq]; ext i j; fin_cases i; fin_cases j <;> simp [climateTippingCGNS]

/-- Positive definiteness of the observed noise Gramian in `climateTippingCGNS` for `σ_x ≠ 0`. -/
theorem climateTippingCGNS_gramXX_posDef {p : ClimateTippingCoeffs} (hσ : p.sigmaX ≠ 0) (x : ℝ) :
    (cgnsGramXX (climateTippingCGNS p x)).PosDef := by
  rw [climateTippingCGNS_gramXX, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i; exact sq_pos_of_ne_zero hσ

/-- Conditional 1D CGNS for `y → x | γ`: target observed `x`, latent cause `y`, ancillary `γ`. -/
noncomputable def climateTippingCondYX (p : ClimateTippingCoeffs) (x γ : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  { lambdaX := !![-p.alpha], fx := ![x - p.dx * x ^ 3], sigmaX1 := !![p.sigmaX], sigmaX2 := 0,
    lambdaY := !![-p.dy / p.eps], fy := ![γ * x + p.beta], sigmaY1 := 0,
    sigmaY2 := !![p.sigmaY / Real.sqrt p.eps] }

/-- Drift consistency between `climateTippingCondYX` and `climateTippingDrift`. -/
theorem climateTippingCondYX_drift_eq (p : ClimateTippingCoeffs) (x y γ : ℝ) :
    let c := climateTippingCondYX p x γ
    (c.lambdaX *ᵥ ![y] + c.fx) 0 = climateTippingDrift p ![x, y, γ] 0 ∧
      (c.lambdaY *ᵥ ![y] + c.fy) 0 = climateTippingDrift p ![x, y, γ] 1 := by
  dsimp [climateTippingCondYX]; constructor <;> simp <;> ring

/-- Vanishing cross-noise Gramian of `climateTippingCondYX`. -/
theorem climateTippingCondYX_gramXY (p : ClimateTippingCoeffs) (x γ : ℝ) :
    cgnsGramXY (climateTippingCondYX p x γ) = 0 := by
  rw [cgnsGramXY_eq]; ext i j; fin_cases i; fin_cases j; simp [climateTippingCondYX]

/-- Positive definiteness of `cgnsGramXX` for `climateTippingCondYX` when `σ_x ≠ 0`. -/
theorem climateTippingCondYX_gramXX_posDef {p : ClimateTippingCoeffs} (hσ : p.sigmaX ≠ 0)
    (x γ : ℝ) : (cgnsGramXX (climateTippingCondYX p x γ)).PosDef := by
  have hxx : cgnsGramXX (climateTippingCondYX p x γ) = Matrix.diagonal ![p.sigmaX ^ 2] := by
    rw [cgnsGramXX_eq]; dsimp [climateTippingCondYX]
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]; simp [sq]
  rw [hxx, Matrix.posDef_diagonal_iff]; intro i; fin_cases i; exact sq_pos_of_ne_zero hσ

/-- Conditional 1D CGNS for `γ → y | x`: target observed `y`, latent cause `γ`, ancillary `x`. -/
noncomputable def climateTippingCondGammaY (p : ClimateTippingCoeffs) (x y : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  { lambdaX := !![x], fx := ![p.beta - (p.dy / p.eps) * y],
    sigmaX1 := !![p.sigmaY / Real.sqrt p.eps], sigmaX2 := 0,
    lambdaY := !![-p.dGamma], fy := ![p.dGamma * p.gammaBar],
    sigmaY1 := 0, sigmaY2 := !![p.sigmaGamma] }

/-- Drift consistency between `climateTippingCondGammaY` and `climateTippingDrift`. -/
theorem climateTippingCondGammaY_drift_eq (p : ClimateTippingCoeffs) (x y γ : ℝ) :
    let c := climateTippingCondGammaY p x y
    (c.lambdaX *ᵥ ![γ] + c.fx) 0 = climateTippingDrift p ![x, y, γ] 1 ∧
      (c.lambdaY *ᵥ ![γ] + c.fy) 0 = climateTippingDrift p ![x, y, γ] 2 := by
  dsimp [climateTippingCondGammaY]; constructor <;> simp <;> ring

/-- Vanishing cross-noise Gramian of `climateTippingCondGammaY`. -/
theorem climateTippingCondGammaY_gramXY (p : ClimateTippingCoeffs) (x y : ℝ) :
    cgnsGramXY (climateTippingCondGammaY p x y) = 0 := by
  rw [cgnsGramXY_eq]; ext i j; fin_cases i; fin_cases j; simp [climateTippingCondGammaY]

/-- Equilibrium smoother decay-rate `G^{y, ∞} = √((d_y / ε * σ_x)^2 + (α * σ_y / √ε)^2) / σ_x`
for the conditional 1D system `y → x | γ`. -/
noncomputable def climateTipping_eqDecayRate (p : ClimateTippingCoeffs) : ℝ :=
  Real.sqrt ((p.dy / p.eps * p.sigmaX) ^ 2 + (p.alpha * p.sigmaY / Real.sqrt p.eps) ^ 2) /
    p.sigmaX

/-- Identification of `climateTipping_eqDecayRate` with the 1D equilibrium decay formula on
`climateTippingCondYX`. -/
theorem climateTipping_eqDecayRate_eq_condLinear (p : ClimateTippingCoeffs) (x γ : ℝ) :
    let c := climateTippingCondYX p x γ
    climateTipping_eqDecayRate p =
      Real.sqrt ((c.lambdaY 0 0 * c.sigmaX1 0 0) ^ 2 +
        (c.lambdaX 0 0 * c.sigmaY2 0 0) ^ 2) / c.sigmaX1 0 0 := by
  simp [climateTipping_eqDecayRate, climateTippingCondYX, mul_div_assoc]; congr 2; ring

/-- Strict positivity of `climateTipping_eqDecayRate` when `0 < ε`, `0 < d_y`, and `0 < σ_x`. -/
theorem climateTipping_eqDecayRate_pos {p : ClimateTippingCoeffs} (hε : 0 < p.eps)
    (hdy : 0 < p.dy) (hσ : 0 < p.sigmaX) : 0 < climateTipping_eqDecayRate p := by
  rw [climateTipping_eqDecayRate]; refine div_pos (Real.sqrt_pos.mpr ?_) hσ
  have h1 : 0 < (p.dy / p.eps * p.sigmaX) ^ 2 := by positivity
  linarith [sq_nonneg (p.alpha * p.sigmaY / Real.sqrt p.eps)]

/-- Fast-damping lower bound `d_y / ε ≤ climateTipping_eqDecayRate p`. -/
theorem climateTipping_dy_div_eps_le_eqDecayRate {p : ClimateTippingCoeffs} (hε : 0 < p.eps)
    (hdy : 0 ≤ p.dy) (hσ : 0 < p.sigmaX) : p.dy / p.eps ≤ climateTipping_eqDecayRate p := by
  rw [climateTipping_eqDecayRate, le_div_iff₀ hσ]
  have hnn : 0 ≤ p.dy / p.eps * p.sigmaX := by positivity
  conv_lhs => rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Scaled decay rate identity `ε * G^{y, ∞} = √(d_y² + ε (α σ_y / σ_x)²)`. -/
theorem climateTipping_eps_mul_eqDecayRate {p : ClimateTippingCoeffs} (hε : 0 < p.eps)
    (hσ : 0 < p.sigmaX) :
    p.eps * climateTipping_eqDecayRate p =
      Real.sqrt (p.dy ^ 2 + p.eps * (p.alpha * p.sigmaY / p.sigmaX) ^ 2) := by
  rw [climateTipping_eqDecayRate]
  have hmul : p.eps * (Real.sqrt ((p.dy / p.eps * p.sigmaX) ^ 2 +
      (p.alpha * p.sigmaY / Real.sqrt p.eps) ^ 2) / p.sigmaX) = (p.eps / p.sigmaX) *
      Real.sqrt ((p.dy / p.eps * p.sigmaX) ^ 2 + (p.alpha * p.sigmaY / Real.sqrt p.eps) ^ 2) := by
    ring
  rw [hmul, ← Real.sqrt_sq (div_pos hε hσ).le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; have hsq : Real.sqrt p.eps ^ 2 = p.eps := Real.sq_sqrt hε.le
  field_simp [hε.ne', hσ.ne']; rw [hsq]; ring

/-- Strict antitonicity of `climateTipping_eqDecayRate` with respect to timescale ratio `ε > 0`.
-/
theorem climateTipping_eqDecayRate_strictAntiOn (p : ClimateTippingCoeffs) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hσ : 0 < p.sigmaX)
    (hpos : p.dy ≠ 0 ∨ p.alpha * p.sigmaY ≠ 0) :
    climateTipping_eqDecayRate { p with eps := ε₂ } <
      climateTipping_eqDecayRate { p with eps := ε₁ } := by
  have hε₂ : 0 < ε₂ := hε₁.trans hε₁₂
  rw [climateTipping_eqDecayRate, climateTipping_eqDecayRate]
  refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_) hσ
  have heq : ∀ ε, 0 ≤ ε → (p.dy / ε * p.sigmaX) ^ 2 + (p.alpha * p.sigmaY / Real.sqrt ε) ^ 2 =
      (p.dy * p.sigmaX) ^ 2 / ε ^ 2 + (p.alpha * p.sigmaY) ^ 2 / ε := fun ε hε ↦ by
    rw [div_pow, Real.sq_sqrt hε]; ring
  rw [heq ε₂ hε₂.le, heq ε₁ hε₁.le]
  rcases hpos with hdy | hα
  · have h1 := div_lt_div_of_pos_left (sq_pos_of_ne_zero (mul_ne_zero hdy hσ.ne'))
      (sq_pos_of_pos hε₁) (sq_lt_sq' (by linarith) hε₁₂)
    have h2 := div_le_div_of_nonneg_left (sq_nonneg (p.alpha * p.sigmaY)) hε₁ hε₁₂.le
    linarith
  · have h1 := div_le_div_of_nonneg_left (sq_nonneg (p.dy * p.sigmaX))
      (sq_pos_of_pos hε₁) (sq_lt_sq' (by linarith) hε₁₂).le
    have h2 := div_lt_div_of_pos_left (sq_pos_of_ne_zero hα) hε₁ hε₁₂
    linarith

/-- Fast-separation limit `ε * G^{y, ∞} → d_y` as `ε → 0⁺`. -/
theorem climateTipping_tendsto_eps_mul_eqDecayRate {p : ClimateTippingCoeffs} (hdy : 0 ≤ p.dy)
    (hσ : 0 < p.sigmaX) :
    Tendsto (fun ε ↦ ε * climateTipping_eqDecayRate { p with eps := ε }) (𝓝[>] 0) (𝓝 p.dy) := by
  have heq : (fun ε ↦ ε * climateTipping_eqDecayRate { p with eps := ε }) =ᶠ[𝓝[>] 0]
      (fun ε ↦ Real.sqrt (p.dy ^ 2 + ε * (p.alpha * p.sigmaY / p.sigmaX) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact climateTipping_eps_mul_eqDecayRate (p := { p with eps := ε }) hε hσ
  refine Tendsto.congr' heq.symm ?_
  have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt (p.dy ^ 2 + ε * (p.alpha * p.sigmaY / p.sigmaX) ^ 2))
      (𝓝 0) (𝓝 (Real.sqrt (p.dy ^ 2 + 0 * (p.alpha * p.sigmaY / p.sigmaX) ^ 2))) :=
    ((continuous_const.add (continuous_id.mul continuous_const)).sqrt).continuousAt.tendsto
  simpa [Real.sqrt_sq hdy] using hlim.mono_left nhdsWithin_le_nhds

/-- Divergence of `climateTipping_eqDecayRate` to `+∞` as `ε → 0⁺` when `0 < d_y` and
`0 < σ_x`. -/
theorem climateTipping_tendsto_eqDecayRate_atTop {p : ClimateTippingCoeffs} (hdy : 0 < p.dy)
    (hσ : 0 < p.sigmaX) :
    Tendsto (fun ε ↦ climateTipping_eqDecayRate { p with eps := ε }) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (Filter.Tendsto.const_mul_atTop hdy tendsto_inv_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact climateTipping_dy_div_eps_le_eqDecayRate (p := { p with eps := ε }) hε hdy.le hσ

/-- Exact squared equilibrium decay rates `4000` (`ε = 1/100`) and `364` (`ε = 1/10`) for default
climate tipping parameters. -/
theorem climateTippingDefault_eqDecayRate_sq :
    climateTipping_eqDecayRate (climateTippingDefaultCoeffs (1 / 100)) ^ 2 = 4000 ∧
      climateTipping_eqDecayRate (climateTippingDefaultCoeffs (1 / 10)) ^ 2 = 364 ∧
      climateTipping_eqDecayRate (climateTippingDefaultCoeffs (1 / 10)) <
        climateTipping_eqDecayRate (climateTippingDefaultCoeffs (1 / 100)) := by
  have h01 : climateTipping_eqDecayRate (climateTippingDefaultCoeffs (1 / 100)) ^ 2 = 4000 := by
    rw [climateTipping_eqDecayRate, div_pow, Real.sq_sqrt (by positivity)]
    simp only [climateTippingDefaultCoeffs]
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h1 : climateTipping_eqDecayRate (climateTippingDefaultCoeffs (1 / 10)) ^ 2 = 364 := by
    rw [climateTipping_eqDecayRate, div_pow, Real.sq_sqrt (by positivity)]
    simp only [climateTippingDefaultCoeffs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  exact ⟨h01, h1, climateTipping_eqDecayRate_strictAntiOn (climateTippingDefaultCoeffs (1 / 100))
    (ε₁ := 1 / 100) (ε₂ := 1 / 10) (by norm_num) (by norm_num)
    (by norm_num [climateTippingDefaultCoeffs])
    (Or.inl (by norm_num [climateTippingDefaultCoeffs]))⟩

end ClimateTipping

/-! ### 2. Multiscale Atmospheric Model
(`sec:Multiscale`, Eqs. (25a)–(25d) `eq:multiscale`, `fig:network`) -/

section Multiscale

/-- Coefficient record for the 4D multiscale atmospheric model in `(x₁, x₂, y₁, y₂)`. -/
@[ext]
structure MultiscaleCoeffs where
  /-- Linear growth or damping rate $a_1$ of slow variable $x_1$. -/
  a1 : ℝ
  /-- Cubic damping coefficient $c_1$ stabilizing slow variable $x_1$. -/
  c1 : ℝ
  /-- Linear damping coefficient $c_2$ of slow variable $x_2$. -/
  c2 : ℝ
  /-- Skew-symmetric linear coupling strength $M$ between slow modes $x_1$ and $x_2$. -/
  M : ℝ
  /-- Quadratic energy-conserving $x_1$-weighted cross-coupling coefficient $M_1$. -/
  M1 : ℝ
  /-- Quadratic energy-conserving $x_2$-weighted cross-coupling coefficient $M_2$. -/
  M2 : ℝ
  /-- Multiplicative coupling coefficient $I_{11}$ between $x_1$ and fast mode $y_1$. -/
  I11 : ℝ
  /-- Multiplicative coupling coefficient $I_{12}$ between $x_1$ and fast mode $y_2$. -/
  I12 : ℝ
  /-- Multiplicative coupling coefficient $I_{21}$ between $x_2$ and fast mode $y_1$. -/
  I21 : ℝ
  /-- Multiplicative coupling coefficient $I_{22}$ between $x_2$ and fast mode $y_2$. -/
  I22 : ℝ
  /-- Skew-symmetric linear coupling coefficient $L_{11}$ between $x_1$ and $y_1$. -/
  L11 : ℝ
  /-- Skew-symmetric linear coupling coefficient $L_{12}$ between $x_1$ and $y_2$. -/
  L12 : ℝ
  /-- Skew-symmetric linear coupling coefficient $L_{21}$ between $x_2$ and $y_1$. -/
  L21 : ℝ
  /-- Skew-symmetric linear coupling coefficient $L_{22}$ between $x_2$ and $y_2$. -/
  L22 : ℝ
  /-- Direct additive noise amplitude $\sigma_{x_1}$ driving slow variable $x_1$. -/
  sigmaX1 : ℝ
  /-- Direct additive noise amplitude $\sigma_{x_2}$ driving slow variable $x_2$. -/
  sigmaX2 : ℝ
  /-- Unscaled linear damping rate $\gamma_1$ of fast weather mode $y_1$. -/
  gamma1 : ℝ
  /-- Unscaled linear damping rate $\gamma_2$ of fast weather mode $y_2$. -/
  gamma2 : ℝ
  /-- Timescale separation ratio $\varepsilon$ between slow $(x_1, x_2)$ and fast $(y_1, y_2)$. -/
  eps : ℝ
  /-- Skew-symmetric linear coupling strength $N$ between fast modes $y_1$ and $y_2$. -/
  N : ℝ
  /-- Scaled noise amplitude $\sigma_{y_1}$ for fast mode $y_1$ and correlated noise. -/
  sigmaY1 : ℝ
  /-- Scaled noise amplitude $\sigma_{y_2}$ for fast mode $y_2$ and correlated noise. -/
  sigmaY2 : ℝ
  /-- Time-dependent external forcing $f_1^x(t)$ on slow variable $x_1$. -/
  fx1 : ℝ → ℝ
  /-- Time-dependent external forcing $f_2^x(t)$ on slow variable $x_2$. -/
  fx2 : ℝ → ℝ
  /-- Time-dependent external forcing $f_1^y(t)$ on fast variable $y_1$. -/
  fy1 : ℝ → ℝ
  /-- Time-dependent external forcing $f_2^y(t)$ on fast variable $y_2$. -/
  fy2 : ℝ → ℝ

/-- Default coefficient and periodic forcing configuration for the 4D multiscale model. -/
noncomputable def multiscaleDefaultCoeffs : MultiscaleCoeffs :=
  { a1 := 1, c1 := 1 / 3, c2 := 2 / 5, M := 1 / 2, M1 := 1 / 2, M2 := -3 / 2,
    I11 := 3 / 5, I12 := 0, I21 := 0, I22 := 2, L11 := 1, L12 := 0, L21 := 0, L22 := 3 / 2,
    sigmaX1 := 3 / 20, sigmaX2 := 3 / 10, gamma1 := 1 / 2, gamma2 := 6 / 5, eps := 1 / 10,
    N := 4, sigmaY1 := 1, sigmaY2 := 2,
    fx1 := fun _ ↦ 0, fx2 := fun t ↦ 4 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * t / 36),
    fy1 := fun _ ↦ 1, fy2 := fun _ ↦ -1 }

/-- Vanishing cross-coupling coefficients `I₁₂, L₁₂, I₂₁, L₂₁ = 0` in `multiscaleDefaultCoeffs`.
-/
theorem multiscaleDefaultCoeffs_zeroCross : multiscaleDefaultCoeffs.I12 = 0 ∧
    multiscaleDefaultCoeffs.L12 = 0 ∧ multiscaleDefaultCoeffs.I21 = 0 ∧
    multiscaleDefaultCoeffs.L21 = 0 := by simp [multiscaleDefaultCoeffs]

/-- Asymmetric coupling, damping, and noise ordering between `(x₁, y₁)` and `(x₂, y₂)` in
`multiscaleDefaultCoeffs`. -/
theorem multiscaleDefaultCoeffs_asymmetry :
    multiscaleDefaultCoeffs.I11 < multiscaleDefaultCoeffs.I22 ∧
      multiscaleDefaultCoeffs.L11 < multiscaleDefaultCoeffs.L22 ∧
      multiscaleDefaultCoeffs.gamma1 < multiscaleDefaultCoeffs.gamma2 ∧
      multiscaleDefaultCoeffs.sigmaX1 < multiscaleDefaultCoeffs.sigmaX2 ∧
      multiscaleDefaultCoeffs.sigmaY1 < multiscaleDefaultCoeffs.sigmaY2 := by
  dsimp [multiscaleDefaultCoeffs]; norm_num

/-- Strict positivity and timescale bounds `0 < ε < 1` for `multiscaleDefaultCoeffs`. -/
theorem multiscaleDefaultCoeffs_pos :
    let p := multiscaleDefaultCoeffs
    0 < p.c1 ∧ 0 < p.c2 ∧ 0 < p.eps ∧ p.eps < 1 ∧ 0 < p.gamma1 ∧ 0 < p.gamma2 ∧
      0 < p.sigmaX1 ∧ 0 < p.sigmaX2 ∧ 0 < p.sigmaY1 ∧ 0 < p.sigmaY2 := by
  dsimp [multiscaleDefaultCoeffs]; norm_num

/-- Envelope bounds `fx2 t ∈ [7/2, 9/2]` for the periodic forcing in `multiscaleDefaultCoeffs`.
-/
theorem multiscaleDefaultCoeffs_fx2_mem_Icc (t : ℝ) :
    multiscaleDefaultCoeffs.fx2 t ∈ Icc (7 / 2 : ℝ) (9 / 2) := by
  have hs := abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * t / 36))
  dsimp [multiscaleDefaultCoeffs]; constructor <;> linarith

/-- Periodicity `fx2 (t + 36) = fx2 t` for `multiscaleDefaultCoeffs`. -/
theorem multiscaleDefaultCoeffs_fx2_periodic (t : ℝ) :
    multiscaleDefaultCoeffs.fx2 (t + 36) = multiscaleDefaultCoeffs.fx2 t := by
  dsimp [multiscaleDefaultCoeffs]
  rw [show 2 * Real.pi * (t + 36) / 36 = 2 * Real.pi * t / 36 + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- Skew-symmetric linear operator `L_skew` on `(x₁, x₂, y₁, y₂)` in the multiscale model. -/
def multiscaleSkewMat (p : MultiscaleCoeffs) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -p.M, p.L11, p.L12; p.M, 0, p.L21, p.L22;
    -p.L11, -p.L21, 0, p.N; -p.L12, -p.L22, -p.N, 0]

/-- Diagonal linear part `L_diag = diag(a₁, -c₂, -γ₁/ε, -γ₂/ε)` of the multiscale model. -/
noncomputable def multiscaleDiagMat (p : MultiscaleCoeffs) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![p.a1, -p.c2, -p.gamma1 / p.eps, -p.gamma2 / p.eps]

/-- Energy-conserving quadratic nonlinearity `B_nl(u)` of the 4D multiscale model. -/
def multiscaleQuadNonlin (p : MultiscaleCoeffs) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-u 1 * (p.M1 * u 0 + p.M2 * u 1) + p.I11 * u 0 * u 2 + p.I12 * u 0 * u 3,
    u 0 * (p.M1 * u 0 + p.M2 * u 1) + p.I21 * u 1 * u 2 + p.I22 * u 1 * u 3,
    -p.I11 * u 0 ^ 2 - p.I21 * u 1 ^ 2, -p.I12 * u 0 ^ 2 - p.I22 * u 1 ^ 2]

/-- Cubic damping term `[-c₁ x₁³, 0, 0, 0]` of the 4D multiscale model. -/
def multiscaleCubic (p : MultiscaleCoeffs) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p.c1 * u 0 ^ 3, 0, 0, 0]

/-- Time-dependent external forcing vector `[f₁^x(t), f₂^x(t), f₁^y(t), f₂^y(t)]`. -/
def multiscaleForcing (p : MultiscaleCoeffs) (t : ℝ) : Fin 4 → ℝ :=
  ![p.fx1 t, p.fx2 t, p.fy1 t, p.fy2 t]

/-- Full 4D deterministic drift of the multiscale model at state `u = ![x₁, x₂, y₁, y₂]`. -/
noncomputable def multiscaleDrift (p : MultiscaleCoeffs) (t : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.a1 * u 0 - p.c1 * u 0 ^ 3 - u 1 * (p.M + p.M1 * u 0 + p.M2 * u 1) +
      p.I11 * u 0 * u 2 + p.I12 * u 0 * u 3 + p.L11 * u 2 + p.L12 * u 3 + p.fx1 t,
    -p.c2 * u 1 + u 0 * (p.M + p.M1 * u 0 + p.M2 * u 1) +
      p.I21 * u 1 * u 2 + p.I22 * u 1 * u 3 + p.L21 * u 2 + p.L22 * u 3 + p.fx2 t,
    -(p.gamma1 / p.eps) * u 2 - p.L11 * u 0 - p.L21 * u 1 + p.N * u 3 -
      p.I11 * u 0 ^ 2 - p.I21 * u 1 ^ 2 + p.fy1 t,
    -(p.gamma2 / p.eps) * u 3 - p.L12 * u 0 - p.L22 * u 1 - p.N * u 2 -
      p.I12 * u 0 ^ 2 - p.I22 * u 1 ^ 2 + p.fy2 t]

/-- Skew-symmetry `(multiscaleSkewMat p)ᵀ = -multiscaleSkewMat p`. -/
theorem multiscaleSkewMat_transpose (p : MultiscaleCoeffs) :
    (multiscaleSkewMat p)ᵀ = -multiscaleSkewMat p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [multiscaleSkewMat]

/-- Energy orthogonality `u ⬝ᵥ multiscaleSkewMat p *ᵥ u = 0`. -/
theorem multiscaleSkewMat_dotProduct_mulVec (p : MultiscaleCoeffs) (u : Fin 4 → ℝ) :
    u ⬝ᵥ multiscaleSkewMat p *ᵥ u = 0 := by
  dsimp [dotProduct, Matrix.mulVec, multiscaleSkewMat]; simp only [Fin.sum_univ_four, Fin.isValue]
  change u 0 * (0 * u 0 + -p.M * u 1 + p.L11 * u 2 + p.L12 * u 3) +
    u 1 * (p.M * u 0 + 0 * u 1 + p.L21 * u 2 + p.L22 * u 3) + u 2 * (-p.L11 * u 0 +
    -p.L21 * u 1 + 0 * u 2 + p.N * u 3) + u 3 * (-p.L12 * u 0 + -p.L22 * u 1 +
    -p.N * u 2 + 0 * u 3) = 0; ring

/-- Symmetry of the diagonal damping/growth operator `multiscaleDiagMat p`. -/
theorem multiscaleDiagMat_isSymm (p : MultiscaleCoeffs) : (multiscaleDiagMat p).IsSymm :=
  Matrix.diagonal_transpose _

/-- Positive definiteness of `-multiscaleDiagMat p` in the dissipative regime `a₁ < 0` and
`c₂, γ₁, γ₂, ε > 0`. -/
theorem neg_multiscaleDiagMat_posDef {p : MultiscaleCoeffs} (ha1 : p.a1 < 0) (hc2 : 0 < p.c2)
    (hg1 : 0 < p.gamma1) (hg2 : 0 < p.gamma2) (hε : 0 < p.eps) :
    (-multiscaleDiagMat p).PosDef := by
  have hneg : -multiscaleDiagMat p =
      Matrix.diagonal ![-p.a1, p.c2, p.gamma1 / p.eps, p.gamma2 / p.eps] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [multiscaleDiagMat, neg_div]
  rw [hneg, Matrix.posDef_diagonal_iff]; intro i; fin_cases i
  exacts [neg_pos.mpr ha1, hc2, div_pos hg1 hε, div_pos hg2 hε]

/-- Exact energy conservation `u ⬝ᵥ multiscaleQuadNonlin p u = 0` for the quadratic terms. -/
theorem multiscaleQuadNonlin_energy (p : MultiscaleCoeffs) (u : Fin 4 → ℝ) :
    u ⬝ᵥ multiscaleQuadNonlin p u = 0 := by
  dsimp [dotProduct, multiscaleQuadNonlin]; simp only [Fin.sum_univ_four, Fin.isValue]
  change u 0 * (-u 1 * (p.M1 * u 0 + p.M2 * u 1) + p.I11 * u 0 * u 2 + p.I12 * u 0 * u 3) +
    u 1 * (u 0 * (p.M1 * u 0 + p.M2 * u 1) + p.I21 * u 1 * u 2 + p.I22 * u 1 * u 3) +
    u 2 * (-p.I11 * u 0 ^ 2 - p.I21 * u 1 ^ 2) + u 3 * (-p.I12 * u 0 ^ 2 - p.I22 * u 1 ^ 2) = 0
  ring

/-- Skew–diagonal–quadratic–cubic–forcing structural decomposition of `multiscaleDrift`. -/
theorem multiscaleDrift_eq_decomp (p : MultiscaleCoeffs) (t : ℝ) (u : Fin 4 → ℝ) :
    multiscaleDrift p t u = multiscaleSkewMat p *ᵥ u + multiscaleDiagMat p *ᵥ u +
      multiscaleQuadNonlin p u + multiscaleCubic p u + multiscaleForcing p t := by
  ext i; dsimp [multiscaleDrift, multiscaleSkewMat, multiscaleDiagMat, multiscaleQuadNonlin,
    multiscaleCubic, multiscaleForcing]; rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- 4D CGNS representation of the multiscale model with observed slow state `x = (x₁, x₂)`
(`Fin 2`) and unobserved fast state `y = (y₁, y₂)` (`Fin 2`). -/
noncomputable def multiscaleCGNS (p : MultiscaleCoeffs) (t : ℝ) (x : Fin 2 → ℝ) :
    CGNSCoeffs (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  { lambdaX := !![p.I11 * x 0 + p.L11, p.I12 * x 0 + p.L12;
                  p.I21 * x 1 + p.L21, p.I22 * x 1 + p.L22],
    fx := ![p.a1 * x 0 - p.c1 * x 0 ^ 3 - x 1 * (p.M + p.M1 * x 0 + p.M2 * x 1) + p.fx1 t,
            -p.c2 * x 1 + x 0 * (p.M + p.M1 * x 0 + p.M2 * x 1) + p.fx2 t],
    sigmaX1 := Matrix.diagonal ![p.sigmaX1, p.sigmaX2],
    sigmaX2 := !![(p.sigmaY1 / p.gamma1) * (p.L11 - p.I11 * x 0),
                  (p.sigmaY2 / p.gamma2) * (p.L12 - p.I12 * x 0);
                  (p.sigmaY1 / p.gamma1) * (p.L21 - p.I21 * x 1),
                  (p.sigmaY2 / p.gamma2) * (p.L22 - p.I22 * x 1)],
    lambdaY := !![-p.gamma1 / p.eps, p.N; -p.N, -p.gamma2 / p.eps],
    fy := ![-p.L11 * x 0 - p.L21 * x 1 - p.I11 * x 0 ^ 2 - p.I21 * x 1 ^ 2 + p.fy1 t,
            -p.L12 * x 0 - p.L22 * x 1 - p.I12 * x 0 ^ 2 - p.I22 * x 1 ^ 2 + p.fy2 t],
    sigmaY1 := 0,
    sigmaY2 := Matrix.diagonal ![p.sigmaY1 / Real.sqrt p.eps, p.sigmaY2 / Real.sqrt p.eps] }

/-- Drift consistency between `multiscaleCGNS` and `multiscaleDrift`. -/
theorem multiscaleCGNS_drift_eq (p : MultiscaleCoeffs) (t : ℝ) (x y : Fin 2 → ℝ) :
    let c := multiscaleCGNS p t x
    c.lambdaX *ᵥ y + c.fx = ![multiscaleDrift p t ![x 0, x 1, y 0, y 1] 0,
        multiscaleDrift p t ![x 0, x 1, y 0, y 1] 1] ∧
      c.lambdaY *ᵥ y + c.fy = ![multiscaleDrift p t ![x 0, x 1, y 0, y 1] 2,
        multiscaleDrift p t ![x 0, x 1, y 0, y 1] 3] := by
  dsimp [multiscaleCGNS]; constructor <;>
    (ext i; fin_cases i <;> simp [multiscaleDrift, dotProduct, Fin.sum_univ_two] <;> ring)

/-- Explicit correlated cross-noise Gramian matrix of `multiscaleCGNS`. -/
theorem multiscaleCGNS_gramXY (p : MultiscaleCoeffs) (t : ℝ) (x : Fin 2 → ℝ) :
    cgnsGramXY (multiscaleCGNS p t x) =
      !![(p.sigmaY1 ^ 2 / (p.gamma1 * Real.sqrt p.eps)) * (p.L11 - p.I11 * x 0),
         (p.sigmaY2 ^ 2 / (p.gamma2 * Real.sqrt p.eps)) * (p.L12 - p.I12 * x 0);
         (p.sigmaY1 ^ 2 / (p.gamma1 * Real.sqrt p.eps)) * (p.L21 - p.I21 * x 1),
         (p.sigmaY2 ^ 2 / (p.gamma2 * Real.sqrt p.eps)) * (p.L22 - p.I22 * x 1)] := by
  rw [cgnsGramXY_eq]; dsimp [multiscaleCGNS]; ext i j; fin_cases i <;> fin_cases j <;>
    · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]; simp [Fin.sum_univ_two]; ring

/-- Nonvanishing cross-noise Gramian `cgnsGramXY ≠ 0` at `![0, 0]` for `multiscaleDefaultCoeffs`.
-/
theorem multiscaleDefault_gramXY_ne_zero (t : ℝ) :
    cgnsGramXY (multiscaleCGNS multiscaleDefaultCoeffs t ![0, 0]) ≠ 0 := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  rw [multiscaleCGNS_gramXY] at h00
  simp only [multiscaleDefaultCoeffs, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue,
    Matrix.zero_apply, mul_zero, sub_zero, one_pow, mul_one] at h00
  have hsqrt : Real.sqrt (1 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hsqrt) h00

/-- Positive definiteness of `cgnsGramXX` for `multiscaleCGNS` when `σ_{x₁} ≠ 0` and
`σ_{x₂} ≠ 0`. -/
theorem multiscaleCGNS_gramXX_posDef {p : MultiscaleCoeffs} (hσ1 : p.sigmaX1 ≠ 0)
    (hσ2 : p.sigmaX2 ≠ 0) (t : ℝ) (x : Fin 2 → ℝ) :
    (cgnsGramXX (multiscaleCGNS p t x)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact cgnsGramXX_isSymm _
  · set c := multiscaleCGNS p t x
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hv; ext i; fin_cases i <;> simp [h0.1, h0.2]
    have hsplit : v ⬝ᵥ cgnsGramXX c *ᵥ v = (p.sigmaX1 * v 0) ^ 2 + (p.sigmaX2 * v 1) ^ 2 +
        ((c.sigmaX2ᵀ *ᵥ v) 0) ^ 2 + ((c.sigmaX2ᵀ *ᵥ v) 1) ^ 2 := by
      rw [cgnsGramXX_eq]; dsimp [c, multiscaleCGNS, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.isValue]; norm_num; ring
    simp only [star_trivial]; rw [hsplit]
    have hfirst : 0 < (p.sigmaX1 * v 0) ^ 2 + (p.sigmaX2 * v 1) ^ 2 := by
      rcases hv_ne with h0 | h1
      · linarith [sq_pos_of_ne_zero (mul_ne_zero hσ1 h0), sq_nonneg (p.sigmaX2 * v 1)]
      · linarith [sq_nonneg (p.sigmaX1 * v 0), sq_pos_of_ne_zero (mul_ne_zero hσ2 h1)]
    linarith [sq_nonneg ((c.sigmaX2ᵀ *ᵥ v) 0), sq_nonneg ((c.sigmaX2ᵀ *ᵥ v) 1)]

/-- Conditional 1D CGNS for `y₁ → x₁ | (x₂, y₂)` with ancillary `(x₂, y₂)` fixed as inputs. -/
noncomputable def multiscaleCondY1X1 (p : MultiscaleCoeffs) (t x1 x2 y2 : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 2) :=
  { lambdaX := !![p.I11 * x1 + p.L11],
    fx := ![p.a1 * x1 - p.c1 * x1 ^ 3 - x2 * (p.M + p.M1 * x1 + p.M2 * x2) +
      p.I12 * x1 * y2 + p.L12 * y2 + p.fx1 t],
    sigmaX1 := !![p.sigmaX1], sigmaX2 := !![(p.sigmaY1 / p.gamma1) * (p.L11 - p.I11 * x1),
      (p.sigmaY2 / p.gamma2) * (p.L12 - p.I12 * x1)],
    lambdaY := !![-p.gamma1 / p.eps],
    fy := ![-p.L11 * x1 - p.L21 * x2 + p.N * y2 - p.I11 * x1 ^ 2 - p.I21 * x2 ^ 2 + p.fy1 t],
    sigmaY1 := 0, sigmaY2 := !![p.sigmaY1 / Real.sqrt p.eps, 0] }

/-- Conditional 1D CGNS for `y₂ → x₂ | (x₁, y₁)` with ancillary `(x₁, y₁)` fixed as inputs. -/
noncomputable def multiscaleCondY2X2 (p : MultiscaleCoeffs) (t x1 x2 y1 : ℝ) :
    CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 2) :=
  { lambdaX := !![p.I22 * x2 + p.L22],
    fx := ![-p.c2 * x2 + x1 * (p.M + p.M1 * x1 + p.M2 * x2) +
      p.I21 * x2 * y1 + p.L21 * y1 + p.fx2 t],
    sigmaX1 := !![p.sigmaX2], sigmaX2 := !![(p.sigmaY1 / p.gamma1) * (p.L21 - p.I21 * x2),
      (p.sigmaY2 / p.gamma2) * (p.L22 - p.I22 * x2)],
    lambdaY := !![-p.gamma2 / p.eps],
    fy := ![-p.L12 * x1 - p.L22 * x2 - p.N * y1 - p.I12 * x1 ^ 2 - p.I22 * x2 ^ 2 + p.fy2 t],
    sigmaY1 := 0, sigmaY2 := !![0, p.sigmaY2 / Real.sqrt p.eps] }

/-- Drift consistency between `multiscaleCondY1X1` and `multiscaleDrift`. -/
theorem multiscaleCondY1X1_drift_eq (p : MultiscaleCoeffs) (t x1 x2 y1 y2 : ℝ) :
    let c := multiscaleCondY1X1 p t x1 x2 y2
    (c.lambdaX *ᵥ ![y1] + c.fx) 0 = multiscaleDrift p t ![x1, x2, y1, y2] 0 ∧
      (c.lambdaY *ᵥ ![y1] + c.fy) 0 = multiscaleDrift p t ![x1, x2, y1, y2] 2 := by
  dsimp [multiscaleCondY1X1, multiscaleDrift]; constructor <;> simp <;> ring

/-- Drift consistency between `multiscaleCondY2X2` and `multiscaleDrift`. -/
theorem multiscaleCondY2X2_drift_eq (p : MultiscaleCoeffs) (t x1 x2 y1 y2 : ℝ) :
    let c := multiscaleCondY2X2 p t x1 x2 y1
    (c.lambdaX *ᵥ ![y2] + c.fx) 0 = multiscaleDrift p t ![x1, x2, y1, y2] 1 ∧
      (c.lambdaY *ᵥ ![y2] + c.fy) 0 = multiscaleDrift p t ![x1, x2, y1, y2] 3 := by
  dsimp [multiscaleCondY2X2, multiscaleDrift]; constructor <;> simp <;> ring

/-- Cross-noise Gramian formula for `multiscaleCondY1X1`. -/
theorem multiscaleCondY1X1_gramXY (p : MultiscaleCoeffs) (t x1 x2 y2 : ℝ) :
    cgnsGramXY (multiscaleCondY1X1 p t x1 x2 y2) =
      !![(p.sigmaY1 ^ 2 / (p.gamma1 * Real.sqrt p.eps)) * (p.L11 - p.I11 * x1)] := by
  rw [cgnsGramXY_eq]; dsimp [multiscaleCondY1X1]; ext i j; fin_cases i; fin_cases j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]; simp [Fin.sum_univ_two]; ring

/-- Cross-noise Gramian formula for `multiscaleCondY2X2`. -/
theorem multiscaleCondY2X2_gramXY (p : MultiscaleCoeffs) (t x1 x2 y1 : ℝ) :
    cgnsGramXY (multiscaleCondY2X2 p t x1 x2 y1) =
      !![(p.sigmaY2 ^ 2 / (p.gamma2 * Real.sqrt p.eps)) * (p.L22 - p.I22 * x2)] := by
  rw [cgnsGramXY_eq]; dsimp [multiscaleCondY2X2]; ext i j; fin_cases i; fin_cases j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]; simp [Fin.sum_univ_two]; ring

/-- Undirected causal coupling graph on vertices `0 = x₁`, `1 = x₂`, `2 = y₁`, `3 = y₂`
induced by the nonzero coupling coefficients of the multiscale model. -/
def multiscaleNetwork (p : MultiscaleCoeffs) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1 ∧ (p.M ≠ 0 ∨ p.M1 ≠ 0 ∨ p.M2 ≠ 0)) ∨ (i = 2 ∧ j = 3 ∧ p.N ≠ 0) ∨
    (i = 0 ∧ j = 2 ∧ (p.I11 ≠ 0 ∨ p.L11 ≠ 0)) ∨ (i = 0 ∧ j = 3 ∧ (p.I12 ≠ 0 ∨ p.L12 ≠ 0)) ∨
    (i = 1 ∧ j = 2 ∧ (p.I21 ≠ 0 ∨ p.L21 ≠ 0)) ∨ (i = 1 ∧ j = 3 ∧ (p.I22 ≠ 0 ∨ p.L22 ≠ 0))

/-- Exact adjacency structure of `multiscaleNetwork multiscaleDefaultCoeffs` (`(0, 1)`, `(2, 3)`,
`(0, 2)`, `(1, 3)` present; cross-mode `(0, 3)` and `(1, 2)` absent). -/
theorem multiscaleDefaultNetwork_adj :
    let G := multiscaleNetwork multiscaleDefaultCoeffs
    G.Adj 0 1 ∧ G.Adj 2 3 ∧ G.Adj 0 2 ∧ G.Adj 1 3 ∧ ¬ G.Adj 0 3 ∧ ¬ G.Adj 1 2 := by
  dsimp only [multiscaleNetwork]; simp only [SimpleGraph.fromRel_adj, multiscaleDefaultCoeffs]
  refine ⟨⟨by decide, Or.inl (Or.inl ⟨trivial, trivial, Or.inl (by norm_num)⟩)⟩,
    ⟨by decide, Or.inl (Or.inr (Or.inl ⟨trivial, trivial, by norm_num⟩))⟩,
    ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inl ⟨trivial, trivial, Or.inl (by norm_num)⟩)))⟩,
    ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨trivial, trivial, Or.inl (by norm_num)⟩)))))⟩,
    by rintro ⟨_, h⟩; rcases h with h | h <;> simp at h,
    by rintro ⟨_, h⟩; rcases h with h | h <;> simp at h⟩

end Multiscale

/-! ### 3. Noisy Lorenz-84 Model (`sec:Lorenz84`, Eqs. (26a)–(26c) `eq:lorenz84model`) -/

section Lorenz84

/-- Coefficient record for the three-dimensional noisy Lorenz-84 model in `(x, y, z)`. -/
@[ext]
structure Lorenz84Coeffs where
  /-- Zonal-flow damping rate (Prandtl number) $a$ of the westerly jet $x$. -/
  a : ℝ
  /-- Advection strength $b$ governing wave displacement between $y$ and $z$. -/
  b : ℝ
  /-- Constant asymmetric topographic forcing $g$ on the cosine wave phase $y$. -/
  g : ℝ
  /-- Additive noise amplitude $\sigma_x$ driving the zonal flow $x$. -/
  sigmaX : ℝ
  /-- Additive noise amplitude $\sigma_y$ driving the cosine wave component $y$. -/
  sigmaY : ℝ
  /-- Additive noise amplitude $\sigma_z$ driving the sine wave component $z$. -/
  sigmaZ : ℝ
  /-- Time-dependent seasonal thermal-contrast forcing $f(t)$ on the zonal flow $x$. -/
  f : ℝ → ℝ

/-- Default coefficients and seasonal forcing for the noisy Lorenz-84 model. -/
noncomputable def lorenz84DefaultCoeffs : Lorenz84Coeffs :=
  { a := 1 / 4, b := 4, g := 1, sigmaX := 1 / 5, sigmaY := 1 / 5, sigmaZ := 1 / 5,
    f := fun t ↦ 8 + 3 * Real.cos (2 * Real.pi * t / 73) }

/-- Positivity and regime check `0 < a < 1` for `lorenz84DefaultCoeffs`. -/
theorem lorenz84DefaultCoeffs_pos :
    let p := lorenz84DefaultCoeffs
    0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ 0 < p.g ∧ 0 < p.sigmaX ∧ 0 < p.sigmaY ∧ 0 < p.sigmaZ := by
  dsimp [lorenz84DefaultCoeffs]; norm_num

/-- Seasonal forcing range `lorenz84DefaultCoeffs.f t ∈ [5, 11]`. -/
theorem lorenz84DefaultCoeffs_f_mem_Icc (t : ℝ) : lorenz84DefaultCoeffs.f t ∈ Icc (5 : ℝ) 11 := by
  have hc := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * t / 73))
  dsimp [lorenz84DefaultCoeffs]; constructor <;> linarith

/-- Periodicity `f (t + 73) = f t` of the seasonal forcing in `lorenz84DefaultCoeffs`. -/
theorem lorenz84DefaultCoeffs_f_periodic (t : ℝ) :
    lorenz84DefaultCoeffs.f (t + 73) = lorenz84DefaultCoeffs.f t := by
  dsimp [lorenz84DefaultCoeffs]
  rw [show 2 * Real.pi * (t + 73) / 73 = 2 * Real.pi * t / 73 + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- Full 3D deterministic drift of the noisy Lorenz-84 model at state `u = ![x, y, z]`. -/
def lorenz84Drift (p : Lorenz84Coeffs) (t : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-u 1 ^ 2 - u 2 ^ 2 - p.a * (u 0 - p.f t), -p.b * u 0 * u 2 + u 0 * u 1 - u 1 + p.g,
    p.b * u 0 * u 1 + u 0 * u 2 - u 2]

/-- Energy-conserving quadratic flow-wave nonlinearity of the noisy Lorenz-84 model. -/
def lorenz84QuadNonlin (p : Lorenz84Coeffs) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-u 1 ^ 2 - u 2 ^ 2, -p.b * u 0 * u 2 + u 0 * u 1, p.b * u 0 * u 1 + u 0 * u 2]

/-- Definitional unfolding of `lorenz84Drift`. -/
theorem lorenz84Drift_def (p : Lorenz84Coeffs) (t : ℝ) (u : Fin 3 → ℝ) :
    lorenz84Drift p t u = ![-u 1 ^ 2 - u 2 ^ 2 - p.a * (u 0 - p.f t),
      -p.b * u 0 * u 2 + u 0 * u 1 - u 1 + p.g, p.b * u 0 * u 1 + u 0 * u 2 - u 2] := rfl

/-- Zero-th component of `lorenz84Drift` (zonal jet `x`). -/
@[simp] theorem lorenz84Drift_zero (p : Lorenz84Coeffs) (t : ℝ) (u : Fin 3 → ℝ) :
    lorenz84Drift p t u 0 = -u 1 ^ 2 - u 2 ^ 2 - p.a * (u 0 - p.f t) := rfl

/-- First component of `lorenz84Drift` (cosine wave `y`). -/
@[simp] theorem lorenz84Drift_one (p : Lorenz84Coeffs) (t : ℝ) (u : Fin 3 → ℝ) :
    lorenz84Drift p t u 1 = -p.b * u 0 * u 2 + u 0 * u 1 - u 1 + p.g := rfl

/-- Second component of `lorenz84Drift` (sine wave `z`). -/
@[simp] theorem lorenz84Drift_two (p : Lorenz84Coeffs) (t : ℝ) (u : Fin 3 → ℝ) :
    lorenz84Drift p t u 2 = p.b * u 0 * u 1 + u 0 * u 2 - u 2 := rfl

/-- Exact energy conservation `u ⬝ᵥ lorenz84QuadNonlin p u = 0`. -/
theorem lorenz84QuadNonlin_energy (p : Lorenz84Coeffs) (u : Fin 3 → ℝ) :
    u ⬝ᵥ lorenz84QuadNonlin p u = 0 := by
  dsimp [dotProduct, lorenz84QuadNonlin]; simp only [Fin.sum_univ_three, Fin.isValue]
  change u 0 * (-u 1 ^ 2 - u 2 ^ 2) + u 1 * (-p.b * u 0 * u 2 + u 0 * u 1) +
    u 2 * (p.b * u 0 * u 1 + u 0 * u 2) = 0; ring

/-- Scalar expanded form of energy conservation for the Lorenz-84 quadratic nonlinearity. -/
theorem lorenz84QuadNonlin_energy_scalar (p : Lorenz84Coeffs) (x y z : ℝ) :
    x * (-y ^ 2 - z ^ 2) + y * (-p.b * x * z + x * y) + z * (p.b * x * y + x * z) = 0 := by
  simpa [dotProduct, Fin.sum_univ_three, lorenz84QuadNonlin] using
    lorenz84QuadNonlin_energy p ![x, y, z]

/-- Wave-energy balance at antidamping threshold `x = 1` for the `(y, z)` drift components:
`y(lorenz84Drift₁ - g) + z(lorenz84Drift₂) = (x - 1)(y² + z²)`. -/
theorem lorenz84_wave_energy_balance (p : Lorenz84Coeffs) (t x y z : ℝ) :
    y * (lorenz84Drift p t ![x, y, z] 1 - p.g) + z * lorenz84Drift p t ![x, y, z] 2 =
      (x - 1) * (y ^ 2 + z ^ 2) := by simp [lorenz84Drift]; ring

/-- Damping of wave energy when `x < 1` and `(y, z) ≠ (0, 0)`. -/
theorem lorenz84_wave_damped_of_lt_one (p : Lorenz84Coeffs) (t : ℝ) {x y z : ℝ} (hx : x < 1)
    (hyz : 0 < y ^ 2 + z ^ 2) :
    y * (lorenz84Drift p t ![x, y, z] 1 - p.g) + z * lorenz84Drift p t ![x, y, z] 2 < 0 := by
  rw [lorenz84_wave_energy_balance]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) hyz

/-- Antidamping (instability) of wave energy when `1 < x` and `(y, z) ≠ (0, 0)`. -/
theorem lorenz84_wave_antidamped_of_one_lt (p : Lorenz84Coeffs) (t : ℝ) {x y z : ℝ} (hx : 1 < x)
    (hyz : 0 < y ^ 2 + z ^ 2) :
    0 < y * (lorenz84Drift p t ![x, y, z] 1 - p.g) + z * lorenz84Drift p t ![x, y, z] 2 := by
  rw [lorenz84_wave_energy_balance]; exact mul_pos (sub_pos.mpr hx) hyz

/-- 3D CGNS coefficients `((y, z); x)` for Lorenz-84 with observed `(y, z)` and latent `x`. -/
def lorenz84CGNS (p : Lorenz84Coeffs) (t : ℝ) (yz : Fin 2 → ℝ) :
    CGNSCoeffs (Fin 2) (Fin 1) (Fin 2) (Fin 1) :=
  { lambdaX := !![-p.b * yz 1 + yz 0; p.b * yz 0 + yz 1], fx := ![-yz 0 + p.g, -yz 1],
    sigmaX1 := Matrix.diagonal ![p.sigmaY, p.sigmaZ], sigmaX2 := 0, lambdaY := !![-p.a],
    fy := ![-yz 0 ^ 2 - yz 1 ^ 2 + p.a * p.f t], sigmaY1 := 0, sigmaY2 := !![p.sigmaX] }

/-- Drift consistency between `lorenz84CGNS` and `lorenz84Drift`. -/
theorem lorenz84CGNS_drift_eq (p : Lorenz84Coeffs) (t x y z : ℝ) :
    let c := lorenz84CGNS p t ![y, z]
    c.lambdaX *ᵥ ![x] + c.fx = ![lorenz84Drift p t ![x, y, z] 1, lorenz84Drift p t ![x, y, z] 2] ∧
      (c.lambdaY *ᵥ ![x] + c.fy) 0 = lorenz84Drift p t ![x, y, z] 0 := by
  dsimp [lorenz84CGNS]; refine ⟨by ext i; fin_cases i <;> simp <;> ring, by simp; ring⟩

/-- Observed noise Gramian of `lorenz84CGNS` equals `diag(σ_y², σ_z²)`. -/
theorem lorenz84CGNS_gramXX (p : Lorenz84Coeffs) (t : ℝ) (yz : Fin 2 → ℝ) :
    cgnsGramXX (lorenz84CGNS p t yz) = Matrix.diagonal ![p.sigmaY ^ 2, p.sigmaZ ^ 2] := by
  rw [cgnsGramXX_eq]; dsimp [lorenz84CGNS]; ext i j; fin_cases i <;> fin_cases j <;> simp [sq]

/-- Vanishing cross-noise Gramian of `lorenz84CGNS`. -/
theorem lorenz84CGNS_gramXY (p : Lorenz84Coeffs) (t : ℝ) (yz : Fin 2 → ℝ) :
    cgnsGramXY (lorenz84CGNS p t yz) = 0 := by
  rw [cgnsGramXY_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [lorenz84CGNS]

/-- Positive definiteness of `cgnsGramXX` for `lorenz84CGNS` when `σ_y ≠ 0` and `σ_z ≠ 0`. -/
theorem lorenz84CGNS_gramXX_posDef {p : Lorenz84Coeffs} (hσy : p.sigmaY ≠ 0) (hσz : p.sigmaZ ≠ 0)
    (t : ℝ) (yz : Fin 2 → ℝ) : (cgnsGramXX (lorenz84CGNS p t yz)).PosDef := by
  rw [lorenz84CGNS_gramXX, Matrix.posDef_diagonal_iff]; intro i; fin_cases i
  exacts [sq_pos_of_ne_zero hσy, sq_pos_of_ne_zero hσz]

/-- Conditional 1D CGNS for `x → y | z`: target observed `y`, latent cause `x`, ancillary `z`. -/
def lorenz84CondXY (p : Lorenz84Coeffs) (t y z : ℝ) : CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  { lambdaX := !![-p.b * z + y], fx := ![-y + p.g], sigmaX1 := !![p.sigmaY], sigmaX2 := 0,
    lambdaY := !![-p.a], fy := ![-y ^ 2 - z ^ 2 + p.a * p.f t],
    sigmaY1 := 0, sigmaY2 := !![p.sigmaX] }

/-- Conditional 1D CGNS for `x → z | y`: target observed `z`, latent cause `x`, ancillary `y`. -/
def lorenz84CondXZ (p : Lorenz84Coeffs) (t y z : ℝ) : CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  { lambdaX := !![p.b * y + z], fx := ![-z], sigmaX1 := !![p.sigmaZ], sigmaX2 := 0,
    lambdaY := !![-p.a], fy := ![-y ^ 2 - z ^ 2 + p.a * p.f t],
    sigmaY1 := 0, sigmaY2 := !![p.sigmaX] }

/-- Drift consistency between `lorenz84CondXY` and `lorenz84Drift`. -/
theorem lorenz84CondXY_drift_eq (p : Lorenz84Coeffs) (t x y z : ℝ) :
    let c := lorenz84CondXY p t y z
    (c.lambdaX *ᵥ ![x] + c.fx) 0 = lorenz84Drift p t ![x, y, z] 1 ∧
      (c.lambdaY *ᵥ ![x] + c.fy) 0 = lorenz84Drift p t ![x, y, z] 0 := by
  dsimp [lorenz84CondXY]; constructor <;> simp <;> ring

/-- Drift consistency between `lorenz84CondXZ` and `lorenz84Drift`. -/
theorem lorenz84CondXZ_drift_eq (p : Lorenz84Coeffs) (t x y z : ℝ) :
    let c := lorenz84CondXZ p t y z
    (c.lambdaX *ᵥ ![x] + c.fx) 0 = lorenz84Drift p t ![x, y, z] 2 ∧
      (c.lambdaY *ᵥ ![x] + c.fy) 0 = lorenz84Drift p t ![x, y, z] 0 := by
  dsimp [lorenz84CondXZ]; constructor <;> simp <;> ring

/-- Vanishing cross-noise Gramian of `lorenz84CondXY`. -/
theorem lorenz84CondXY_gramXY (p : Lorenz84Coeffs) (t y z : ℝ) :
    cgnsGramXY (lorenz84CondXY p t y z) = 0 := by
  rw [cgnsGramXY_eq]; ext i j; fin_cases i; fin_cases j; simp [lorenz84CondXY]

/-- Vanishing cross-noise Gramian of `lorenz84CondXZ`. -/
theorem lorenz84CondXZ_gramXY (p : Lorenz84Coeffs) (t y z : ℝ) :
    cgnsGramXY (lorenz84CondXZ p t y z) = 0 := by
  rw [cgnsGramXY_eq]; ext i j; fin_cases i; fin_cases j; simp [lorenz84CondXZ]

end Lorenz84

end Papers.arxiv_2510_21889
