module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_15602.ConsumptionInvestmentHjb
public import Papers.arxiv_2505_15602.CrraClosedForm
public import Papers.arxiv_2505_15602.CrraDemo
public import Papers.arxiv_2505_15602.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# `(2n + 2)`-Dimensional Heston–CIR–Jump CRRA Optimal Consumption-Investment

Formalization of the `(2n + 2)`-dimensional stochastic-variance, stochastic-jump-intensity, and
stochastic-interest-rate CRRA optimal consumption-investment model from Section 5.2
and Appendix D.2 of
Patrick Cheridito, Jean-Loup Dupret, and Donatien Hainaut, *"Deep Learning for Continuous-Time
Stochastic Control with Jumps"* (`arXiv:2505.15602v3`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Following `GPI2.tex` (`arXiv:2505.15602v3`, lines 1129–1201), the CRRA utility exponent is
`δ = 1 - γ < 1`, `δ ≠ 0`, and the state vector is `X_t^α = (v_t, λ_t, r_t, Y_{t-}^α)` where
`v_t` is the CIR variance state with stock volatilities `σ_t^i = √(v_t^i)`, `W` is a
`(3n + 1)`-dimensional Brownian motion with correlation matrix `Σ`, and the control action space is
`A = ℝ₊^{n+1}` guarded for post-jump solvency via `crraJumpSolventActionSet`.

## Main declarations

* State embeddings, variance/volatility slices, and admissibility domain: `crraStochState`,
  `crraStochVar`, `crraStochVolVec`, `crraStochLambda`, `crraStochRate`, `crraStochWealth`,
  `crraStochDomain`, `crraStochJumpShift`.
* Full `(2n + 2)`-dimensional coefficients, `CFC.sqrt` diffusion bridge, and HJB equation:
  `crraStochMuX`, `crraStochSigmaX`, `crraStochGammaX`, `crraStoch_add_smul_gammaX`,
  `crraStochLocalHam`, `crraStochDiffusionOp_eq_jumpCtrlDiffusionOp`, `crraStochHjbOp`,
  `IsCrraStochHjbSolution`, `isCrraStochHjbSolution_iff`.
* Stock correlation extraction, general wealth-only reduction, and non-vacuity:
  `crraStochStockCorr`, `crraStochStockCorr_posSemidef`, `crraStochHjbOp_wealthOnly_eq_constHjbOp`,
  `isCrraStochHjbSolution_wealthOnly_iff_constHjb`,
  `isCrraStochHjbSolution_nonvacuous_domain_nonempty`, `isCrraStochHjbSolution_nonvacuous`
  (unconditional `n = 2`, `Sigma = 1`, `λ = ![1, 1]`, `δ = -1` witness).
* Formalization notes counterexamples (`GPI2.tex:1169–1174, 1193`): `crraStochGammaXLiteral`,
  `crraStochGammaXLiteral_counterexample`, `crraStochRate_neg_counterexample`.

## Source correspondence

* `GPI2.tex` (`arXiv:2505.15602v3`):
  * Section 5.2 (`\label{exo2}`, lines 676–725) and Appendix D.2 (`\label{optc2}`, lines
    1129–1201): all `crraStoch*` and
    `IsCrraStochHjbSolution` declarations.

## Formalization notes

* Appendix D.2 (`\label{optc2}`, `GPI2.tex:1169–1174`, `arXiv:2505.15602v3`): writes a single
  vector `γ_X(t, X_t^α) = (0_n, 0_n, 0, Y_{t-}^α π_t^⊤ 1_n)^⊤` outside
  `d ∑_{i=1}^n ∑_j (e^{Z_j^i} - 1)`, applying the aggregate wealth share `∑_k π^k` to every
  asset jump and contradicting both `\eqref{dynconst2}` (line 1155) and `\eqref{HJBinv2}` (line
  1197, which uses `y + y π^i (e^{Z_1^i} - 1)`). Disproved in
  `crraStochGammaXLiteral_counterexample` for `π ∈ (0, ∞)^2`; repaired via the assetwise column
  family `crraStochGammaX x π i` inside `crraStochLocalHam`.
* Appendix D.2 (`\label{HJBinv2}`, `GPI2.tex:1193`, `arXiv:2505.15602v3`): writes the spatial
  domain of Eq. `\eqref{HJBinv2}` as `ℝ_+^n × ℝ_+^n × ℝ × ℝ_+`, allowing `r < 0` despite the CIR
  diffusion coefficient `ν_r √(r_t)` in lines 1134 and 1181. Disproved in
  `crraStochRate_neg_counterexample`; repaired via `0 ≤ crraStochRate x` in `crraStochDomain` and
  `IsCrraStochHjbSolution`.
* Appendix D.2 (`\label{optc2}`, `GPI2.tex:1158`, `arXiv:2505.15602v3`): states the control set
  as `A = ℝ₊^{n+1}`, which allows `π_i > 1` where negative log-normal jumps exit the
  positive-wealth domain `y > 0` (`crraJumpActionSet_exit_domain_counterexample` in
  `ConsumptionInvestmentHjb.lean`). `IsCrraStochHjbSolution` therefore quantifies over
  `crraJumpSolventActionSet (crraStochLambda x) ψ`, which coincides with the full
  `crraJumpActionSet n = ℝ₊^{n+1}` whenever `λ = 0` or `0 ≤ ψ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace

section CrraStochastic

variable {n : ℕ}

/-- Embeds the `(2n + 2)`-dimensional state `X = (v, λ, r, y)` into
`EuclideanSpace ℝ (Fin (2 * n + 2))` with variance `v` in indices `0 .. n - 1`, jump intensity
`λ` in `n .. 2n - 1`, short interest rate `r` at index `2n`, and wealth `y` at index `2n + 1`. -/
def crraStochState (vVec lamVec : EuclideanSpace ℝ (Fin n)) (r y : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  WithLp.toLp 2 fun k : Fin (2 * n + 2) ↦
    if h1 : k.1 < n then vVec ⟨k.1, h1⟩
    else if h2 : k.1 < 2 * n then lamVec ⟨k.1 - n, by omega⟩
    else if k.1 = 2 * n then r
    else y

theorem crraStochState_def (vVec lamVec : EuclideanSpace ℝ (Fin n)) (r y : ℝ) :
    crraStochState vVec lamVec r y =
      WithLp.toLp 2 fun k : Fin (2 * n + 2) ↦
        if h1 : k.1 < n then vVec ⟨k.1, h1⟩
        else if h2 : k.1 < 2 * n then lamVec ⟨k.1 - n, by omega⟩
        else if k.1 = 2 * n then r
        else y := by rfl

/-- Coordinate slice extracting the stochastic variance vector `v ∈ EuclideanSpace ℝ (Fin n)`
from `x : EuclideanSpace ℝ (Fin (2 * n + 2))`. -/
def crraStochVar (x : EuclideanSpace ℝ (Fin (2 * n + 2))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ x ⟨i.1, by omega⟩

theorem crraStochVar_def (x : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    crraStochVar x = WithLp.toLp 2 fun i : Fin n ↦ x ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem crraStochVar_apply (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (i : Fin n) :
    crraStochVar x i = x ⟨i.1, by omega⟩ := by rfl

/-- Stock volatility vector `σ_t^i = √(v_t^i)` extracted from the variance coordinates
`crraStochVar x` (`GPI2.tex:1141, 1155, 1188`). -/
def crraStochVolVec (x : EuclideanSpace ℝ (Fin (2 * n + 2))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt (crraStochVar x i)

theorem crraStochVolVec_def (x : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    crraStochVolVec x = WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt (crraStochVar x i) := by rfl

@[simp, grind =]
theorem crraStochVolVec_apply (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (i : Fin n) :
    crraStochVolVec x i = Real.sqrt (crraStochVar x i) := by rfl

/-- Coordinate slice extracting the stochastic jump-intensity vector `λ ∈ EuclideanSpace ℝ (Fin n)`
from `x : EuclideanSpace ℝ (Fin (2 * n + 2))`. -/
def crraStochLambda (x : EuclideanSpace ℝ (Fin (2 * n + 2))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ x ⟨n + i.1, by omega⟩

theorem crraStochLambda_def (x : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    crraStochLambda x = WithLp.toLp 2 fun i : Fin n ↦ x ⟨n + i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem crraStochLambda_apply (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (i : Fin n) :
    crraStochLambda x i = x ⟨n + i.1, by omega⟩ := by rfl

/-- Coordinate projection extracting the stochastic short interest rate `r` from
`x : EuclideanSpace ℝ (Fin (2 * n + 2))`. -/
def crraStochRate (x : EuclideanSpace ℝ (Fin (2 * n + 2))) : ℝ :=
  x ⟨2 * n, by omega⟩

/-- Coordinate projection extracting the investor's wealth `y` from
`x : EuclideanSpace ℝ (Fin (2 * n + 2))`. -/
def crraStochWealth (x : EuclideanSpace ℝ (Fin (2 * n + 2))) : ℝ :=
  x ⟨2 * n + 1, by omega⟩

theorem crraStochRate_def (x : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    crraStochRate x = x ⟨2 * n, by omega⟩ := by rfl

theorem crraStochWealth_def (x : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    crraStochWealth x = x ⟨2 * n + 1, by omega⟩ := by rfl

@[simp]
theorem crraStochVar_state (vVec lamVec : EuclideanSpace ℝ (Fin n)) (r y : ℝ) :
    crraStochVar (crraStochState vVec lamVec r y) = vVec := by
  ext i
  simp [crraStochVar, crraStochState]

@[simp]
theorem crraStochLambda_state (vVec lamVec : EuclideanSpace ℝ (Fin n)) (r y : ℝ) :
    crraStochLambda (crraStochState vVec lamVec r y) = lamVec := by
  ext i
  have hlt : n + i.1 < 2 * n := by omega
  simp [crraStochLambda, crraStochState, hlt]

@[simp]
theorem crraStochRate_state (vVec lamVec : EuclideanSpace ℝ (Fin n)) (r y : ℝ) :
    crraStochRate (crraStochState vVec lamVec r y) = r := by
  have h1 : ¬ (2 * n < n) := by omega
  simp [crraStochRate, crraStochState, h1]

@[simp]
theorem crraStochWealth_state (vVec lamVec : EuclideanSpace ℝ (Fin n)) (r y : ℝ) :
    crraStochWealth (crraStochState vVec lamVec r y) = y := by
  have h1 : ¬ (2 * n + 1 < n) := by omega
  have h2 : ¬ (2 * n + 1 < 2 * n) := by omega
  simp [crraStochWealth, crraStochState, h1, h2]

/-- Admissible state domain for the `(2n + 2)`-dimensional Heston–CIR–jump model: nonnegative
CIR variances `0 ≤ vᵢ`, nonnegative jump intensities `0 ≤ λᵢ`, nonnegative CIR short rate `0 ≤ r`
(guarding `Real.sqrt r`), and strictly positive wealth `0 < y`. -/
def crraStochDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * n + 2))) :=
  {x | (∀ i : Fin n, 0 ≤ crraStochVar x i) ∧ (∀ i : Fin n, 0 ≤ crraStochLambda x i) ∧
    0 ≤ crraStochRate x ∧ 0 < crraStochWealth x}

@[simp, grind =]
theorem mem_crraStochDomain_iff (x : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    x ∈ crraStochDomain n ↔
      (∀ i : Fin n, 0 ≤ crraStochVar x i) ∧ (∀ i : Fin n, 0 ≤ crraStochLambda x i) ∧
      0 ≤ crraStochRate x ∧ 0 < crraStochWealth x := by
  rfl

/-- Wealth-only jump update `(v, λ, r, y + Δy)` in `EuclideanSpace ℝ (Fin (2 * n + 2))` shifting
only the wealth coordinate `2n + 1` by `Δy`. -/
def crraStochJumpShift (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (Δy : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  x + Δy • EuclideanSpace.single ⟨2 * n + 1, by omega⟩ (1 : ℝ)

theorem crraStochJumpShift_def (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (Δy : ℝ) :
    crraStochJumpShift x Δy = x + Δy • EuclideanSpace.single ⟨2 * n + 1, by omega⟩ (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem crraStochJumpShift_apply (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (Δy : ℝ)
    (k : Fin (2 * n + 2)) :
    crraStochJumpShift x Δy k =
      if k = ⟨2 * n + 1, by omega⟩ then x k + Δy else x k := by
  rw [crraStochJumpShift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hk : k = ⟨2 * n + 1, by omega⟩
  · subst hk; simp
  · simp [hk]

@[simp]
theorem crraStochWealth_jumpShift (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (Δy : ℝ) :
    crraStochWealth (crraStochJumpShift x Δy) = crraStochWealth x + Δy := by
  simp [crraStochWealth]

/-- Full `(2n + 2)`-dimensional drift vector `μ_X(t, x, π, c) ∈ EuclideanSpace ℝ (Fin (2 * n + 2))`
(`GPI2.tex:1164–1169`) with CIR drifts `a_v (b_v - v)`, `a_lam (b_lam - λ)`, `a_r (b_r(t) - r)`,
and wealth drift `y (r + ⟪π, μ - r 1_n⟫ - c)`. -/
def crraStochMuX (a_v b_v a_lam b_lam : Fin n → ℝ) (a_r : ℝ) (b_r : ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  WithLp.toLp 2 fun k : Fin (2 * n + 2) ↦
    if h1 : k.1 < n then
      a_v ⟨k.1, h1⟩ * (b_v ⟨k.1, h1⟩ - crraStochVar x ⟨k.1, h1⟩)
    else if h2 : k.1 < 2 * n then
      a_lam ⟨k.1 - n, by omega⟩ *
        (b_lam ⟨k.1 - n, by omega⟩ - crraStochLambda x ⟨k.1 - n, by omega⟩)
    else if k.1 = 2 * n then
      a_r * (b_r t - crraStochRate x)
    else
      crraStochWealth x * (crraStochRate x + ⟪π, μ - crraStochRate x • crraJumpOnes n⟫_ℝ - c)

theorem crraStochMuX_def (a_v b_v a_lam b_lam : Fin n → ℝ) (a_r : ℝ) (b_r : ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) :
    crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π =
      WithLp.toLp 2 fun k : Fin (2 * n + 2) ↦
        if h1 : k.1 < n then
          a_v ⟨k.1, h1⟩ * (b_v ⟨k.1, h1⟩ - crraStochVar x ⟨k.1, h1⟩)
        else if h2 : k.1 < 2 * n then
          a_lam ⟨k.1 - n, by omega⟩ *
            (b_lam ⟨k.1 - n, by omega⟩ - crraStochLambda x ⟨k.1 - n, by omega⟩)
        else if k.1 = 2 * n then
          a_r * (b_r t - crraStochRate x)
        else
          crraStochWealth x *
            (crraStochRate x + ⟪π, μ - crraStochRate x • crraJumpOnes n⟫_ℝ - c) := by rfl

@[simp]
theorem crraStochMuX_wealth (a_v b_v a_lam b_lam : Fin n → ℝ) (a_r : ℝ) (b_r : ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) :
    crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π ⟨2 * n + 1, by omega⟩ =
      crraStochWealth x * (crraStochRate x + ⟪π, μ - crraStochRate x • crraJumpOnes n⟫_ℝ - c) := by
  have h1 : ¬ (2 * n + 1 < n) := by omega
  have h2 : ¬ (2 * n + 1 < 2 * n) := by omega
  simp [crraStochMuX, h1, h2]

/-- Full `(2n + 2) × (3n + 1)` diffusion block matrix `Σ_X(x, π)` (`GPI2.tex:1177–1188`):
* rows `0 .. n - 1`: `0_{n×n}`, `D_v = diag(ν_v^i √v_i)`, `0_{n×n}`, `0_{n×1}`;
* rows `n .. 2n - 1`: `0_{n×n}`, `0_{n×n}`, `D_λ = diag(ν_λ^i √λ_i)`, `0_{n×1}`;
* row `2n`: `(0_{1×n}, 0_{1×n}, 0_{1×n}, ν_r √r)`;
* row `2n + 1`: `(D_Y, 0_{1×n}, 0_{1×n}, 0)` with `D_Y = (y π^i √v_i)_{1×n}`. -/
def crraStochSigmaX (ν_v ν_lam : Fin n → ℝ) (ν_r : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (π : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (2 * n + 2)) (Fin (3 * n + 1)) ℝ :=
  Matrix.of fun k col ↦
    if h1 : k.1 < n then
      if col.1 = n + k.1 then ν_v ⟨k.1, h1⟩ * Real.sqrt (crraStochVar x ⟨k.1, h1⟩) else 0
    else if h2 : k.1 < 2 * n then
      if col.1 = 2 * n + (k.1 - n) then
        ν_lam ⟨k.1 - n, by omega⟩ * Real.sqrt (crraStochLambda x ⟨k.1 - n, by omega⟩)
      else 0
    else if k.1 = 2 * n then
      if col.1 = 3 * n then ν_r * Real.sqrt (crraStochRate x) else 0
    else
      if hc : col.1 < n then
        crraStochWealth x * π ⟨col.1, hc⟩ * Real.sqrt (crraStochVar x ⟨col.1, hc⟩)
      else 0

theorem crraStochSigmaX_def (ν_v ν_lam : Fin n → ℝ) (ν_r : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (π : EuclideanSpace ℝ (Fin n)) :
    crraStochSigmaX ν_v ν_lam ν_r x π = Matrix.of fun k col ↦
      if h1 : k.1 < n then
        if col.1 = n + k.1 then ν_v ⟨k.1, h1⟩ * Real.sqrt (crraStochVar x ⟨k.1, h1⟩) else 0
      else if h2 : k.1 < 2 * n then
        if col.1 = 2 * n + (k.1 - n) then
          ν_lam ⟨k.1 - n, by omega⟩ * Real.sqrt (crraStochLambda x ⟨k.1 - n, by omega⟩)
        else 0
      else if k.1 = 2 * n then
        if col.1 = 3 * n then ν_r * Real.sqrt (crraStochRate x) else 0
      else
        if hc : col.1 < n then
          crraStochWealth x * π ⟨col.1, hc⟩ * Real.sqrt (crraStochVar x ⟨col.1, hc⟩)
        else 0 := by rfl

@[simp]
theorem crraStochSigmaX_wealth (ν_v ν_lam : Fin n → ℝ) (ν_r : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (π : EuclideanSpace ℝ (Fin n))
    (col : Fin (3 * n + 1)) :
    crraStochSigmaX ν_v ν_lam ν_r x π ⟨2 * n + 1, by omega⟩ col =
      if hc : col.1 < n then
        crraStochWealth x * π ⟨col.1, hc⟩ * Real.sqrt (crraStochVar x ⟨col.1, hc⟩)
      else 0 := by
  have h1 : ¬ (2 * n + 1 < n) := by omega
  have h2 : ¬ (2 * n + 1 < 2 * n) := by omega
  simp [crraStochSigmaX, h1, h2]

/-- Assetwise `(2n + 2)`-dimensional jump-amplitude column family `γ_{X,i}(x, π)` (`0` on
coordinates `0 .. 2n`, and `y πᵢ` on wealth coordinate `2n + 1`), matching `\eqref{dynconst2}`
and `\eqref{HJBinv2}`. -/
def crraStochGammaX (x : EuclideanSpace ℝ (Fin (2 * n + 2))) (π : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  (crraStochWealth x * π i) • EuclideanSpace.single ⟨2 * n + 1, by omega⟩ (1 : ℝ)

@[simp, grind =]
theorem crraStochGammaX_apply (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (π : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : Fin (2 * n + 2)) :
    crraStochGammaX x π i k =
      if k = ⟨2 * n + 1, by omega⟩ then crraStochWealth x * π i else 0 := by
  rw [crraStochGammaX, PiLp.smul_apply, smul_eq_mul]
  by_cases hk : k = ⟨2 * n + 1, by omega⟩
  · subst hk; simp
  · simp [hk]

/-- Adding a jump increment `u • crraStochGammaX x π i` shifts only the wealth coordinate by
`y πᵢ u`, coinciding with `crraStochJumpShift x (crraStochWealth x * π i * u)`. -/
theorem crraStoch_add_smul_gammaX (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (π : EuclideanSpace ℝ (Fin n)) (i : Fin n) (u : ℝ) :
    x + u • crraStochGammaX x π i = crraStochJumpShift x (crraStochWealth x * π i * u) := by
  ext k
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crraStochGammaX_apply,
    crraStochJumpShift_apply]
  split_ifs <;> ring

/-- Local control-dependent `(2n + 2)`-dimensional HJB Hamiltonian inside the supremum of the
stochastic-factor CRRA HJB equation (`\label{HJBinv2}`, `GPI2.tex:1195–1197`): full
`(2n + 2)`-dimensional drift, correlated second-order diffusion trace
`(1 / 2) Tr[(Σ_X Σ Σ_Xᵀ) ∇²_x V(t, x)]`, jump expectations driven by the assetwise columns
`crraStochGammaX x π i`, and CRRA consumption utility `(c y) ^ δ / δ` (`δ = 1 - γ < 1`,
`δ ≠ 0`). -/
def crraStochLocalHam {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π, jumpCtrlSpaceGrad V t x⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace ((crraStochSigmaX ν_v ν_lam ν_r x π * Sigma *
      (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ) * jumpCtrlSpaceHessian V t x) +
    (∑ i : Fin n, crraStochLambda x i *
      ∫ z, (V (t, x + ψ i z • crraStochGammaX x π i) - V (t, x)) ∂μZ) +
    (c * crraStochWealth x) ^ δ / δ

theorem crraStochLocalHam_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ) :
    crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ V =
      fun t x c π ↦
        ⟪crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π, jumpCtrlSpaceGrad V t x⟫_ℝ +
          (1 / 2 : ℝ) * Matrix.trace ((crraStochSigmaX ν_v ν_lam ν_r x π * Sigma *
            (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ) * jumpCtrlSpaceHessian V t x) +
          (∑ i : Fin n, crraStochLambda x i *
            ∫ z, (V (t, x + ψ i z • crraStochGammaX x π i) - V (t, x)) ∂μZ) +
          (c * crraStochWealth x) ^ δ / δ := by rfl

@[simp, grind =]
theorem crraStochLocalHam_apply {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) :
    crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ V t x c π =
      ⟪crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π, jumpCtrlSpaceGrad V t x⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace ((crraStochSigmaX ν_v ν_lam ν_r x π * Sigma *
          (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ) * jumpCtrlSpaceHessian V t x) +
        (∑ i : Fin n, crraStochLambda x i *
          ∫ z, (V (t, x + ψ i z • crraStochGammaX x π i) - V (t, x)) ∂μZ) +
        (c * crraStochWealth x) ^ δ / δ := by
  rw [crraStochLocalHam]

/-- Bridge equating the correlated `(2n + 2)`-dimensional drift-diffusion operator
`⟪μ_X, ∇_x V⟫ + (1 / 2) Tr[(Σ_X Σ Σ_Xᵀ) ∇²_x V]` (`GPI2.tex:1195`) with
`jumpCtrlDiffusionOp` using the effective volatility matrix
`σ_eff(y', a) = Σ_X(y', a.2) * CFC.sqrt Sigma` whenever `Sigma.PosSemidef`, via
`Matrix.PosSemidef.sqrt_mul_transpose_sqrt`. -/
theorem crraStochDiffusionOp_eq_jumpCtrlDiffusionOp
    (a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ}
    (hSigma : Sigma.PosSemidef)
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) :
    ⟪crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π, jumpCtrlSpaceGrad V t x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((crraStochSigmaX ν_v ν_lam ν_r x π * Sigma *
        (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ) * jumpCtrlSpaceHessian V t x) =
      jumpCtrlDiffusionOp
        (fun (s : ℝ) (y' : EuclideanSpace ℝ (Fin (2 * n + 2)))
            (a : ℝ × EuclideanSpace ℝ (Fin n)) ↦
          crraStochMuX a_v b_v a_lam b_lam a_r b_r μ s y' a.1 a.2)
        (fun (_ : ℝ) (y' : EuclideanSpace ℝ (Fin (2 * n + 2)))
            (a : ℝ × EuclideanSpace ℝ (Fin n)) ↦
          crraStochSigmaX ν_v ν_lam ν_r y' a.2 * CFC.sqrt Sigma)
        V t x (c, π) := by
  have hmat : (crraStochSigmaX ν_v ν_lam ν_r x π * CFC.sqrt Sigma) *
      (crraStochSigmaX ν_v ν_lam ν_r x π * CFC.sqrt Sigma)ᵀ =
      crraStochSigmaX ν_v ν_lam ν_r x π * Sigma * (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt Sigma) (CFC.sqrt Sigma)ᵀ _,
      hSigma.sqrt_mul_transpose_sqrt, ← Matrix.mul_assoc]
  rw [jumpCtrlDiffusionOp_apply]
  dsimp only
  rw [hmat]

/-- Full `(2n + 2)`-dimensional Heston–CIR–jump CRRA HJB operator evaluated at `(c, π)`. -/
def crraStochHjbOp {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) : ℝ :=
  jumpCtrlTimeDeriv V t x - ρ * V (t, x) +
    crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ V t x c π

theorem crraStochHjbOp_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ) :
    crraStochHjbOp μZ ρ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ V =
      fun t x c π ↦
        jumpCtrlTimeDeriv V t x - ρ * V (t, x) +
          crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ
            V t x c π := by rfl

@[simp, grind =]
theorem crraStochHjbOp_apply {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ)
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) :
    crraStochHjbOp μZ ρ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ V t x c π =
      jumpCtrlTimeDeriv V t x - ρ * V (t, x) +
        crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam
          μ Sigma ψ V t x c π := by
  rw [crraStochHjbOp]

/-- Full `(2n + 2)`-dimensional Heston–CIR–jump CRRA HJB equation (`\label{HJBinv2}`,
`GPI2.tex:1193–1199`) with CRRA exponent `δ = 1 - γ < 1`, `δ ≠ 0`, over
`(c, π) ∈ crraJumpSolventActionSet (crraStochLambda x) ψ` (`A = ℝ₊^{n+1}` with post-jump
solvency guard, coinciding with `crraJumpActionSet n` when `λ = 0` or `0 ≤ ψ`) on `[0, T) × D`
(with `D ⊆ crraStochDomain n` enforcing `0 ≤ v`, `0 ≤ λ`, `0 ≤ r`, `0 < y`), `Nonempty`- and
`BddAbove`-guarded `sSup`, and terminal condition `V(T, x) = (crraStochWealth x) ^ δ / δ`. -/
def IsCrraStochHjbSolution {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (T ρ δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (D : Set (EuclideanSpace ℝ (Fin (2 * n + 2))))
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ) : Prop :=
  D ⊆ crraStochDomain n ∧
  (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D,
    let S := {H_val : ℝ | ∃ (c : ℝ) (π : EuclideanSpace ℝ (Fin n)),
      (c, π) ∈ crraJumpSolventActionSet (crraStochLambda x) ψ ∧
      H_val = crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ
        V t x c π}
    S.Nonempty ∧ BddAbove S ∧ jumpCtrlTimeDeriv V t x - ρ * V (t, x) + sSup S = 0) ∧
  (∀ x ∈ D, V (T, x) = crraJumpUtility δ (crraStochWealth x))

@[simp, grind =]
theorem isCrraStochHjbSolution_iff {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (T ρ δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ) (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (D : Set (EuclideanSpace ℝ (Fin (2 * n + 2))))
    (V : ℝ × EuclideanSpace ℝ (Fin (2 * n + 2)) → ℝ) :
    IsCrraStochHjbSolution μZ T ρ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ D V ↔
      D ⊆ crraStochDomain n ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D,
        let S := {H_val : ℝ | ∃ (c : ℝ) (π : EuclideanSpace ℝ (Fin n)),
          (c, π) ∈ crraJumpSolventActionSet (crraStochLambda x) ψ ∧
          H_val = crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ
            V t x c π}
        S.Nonempty ∧ BddAbove S ∧ jumpCtrlTimeDeriv V t x - ρ * V (t, x) + sSup S = 0) ∧
      (∀ x ∈ D, V (T, x) = crraJumpUtility δ (crraStochWealth x)) := by
  rw [IsCrraStochHjbSolution]

private lemma gradient_crraStoch_wealthOnly (W : ℝ → ℝ → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin (2 * n + 2))}
    (hW1 : DifferentiableAt ℝ (fun w ↦ W t w) (crraStochWealth x)) :
    gradient (fun y : EuclideanSpace ℝ (Fin (2 * n + 2)) ↦ W t (crraStochWealth y)) x =
      deriv (fun w ↦ W t w) (crraStochWealth x) •
        EuclideanSpace.single ⟨2 * n + 1, by omega⟩ (1 : ℝ) := by
  have hproj_fd : HasFDerivAt crraStochWealth
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2))) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2))).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ W t (crraStochWealth y))
      (deriv (fun w ↦ W t w) (crraStochWealth x) •
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)))) x :=
    hW1.hasDerivAt.comp_hasFDerivAt x hproj_fd
  rw [gradient, hcomp.fderiv]
  apply (toDual ℝ (EuclideanSpace ℝ (Fin (2 * n + 2)))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  simp [EuclideanSpace.inner_single_left, crraStochWealth_def]

private lemma hessianMatrix_crraStoch_wealthOnly (W : ℝ → ℝ → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin (2 * n + 2))}
    (hW2 : ContDiffAt ℝ 2 (fun w ↦ W t w) (crraStochWealth x))
    (i j : Fin (2 * n + 2)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin (2 * n + 2)) ↦ W t (crraStochWealth y)) x i j =
      if i = ⟨2 * n + 1, by omega⟩ ∧ j = ⟨2 * n + 1, by omega⟩ then
        deriv (deriv (fun w ↦ W t w)) (crraStochWealth x)
      else 0 := by
  rw [hessianMatrix_apply]
  have hcd_proj : ContDiffAt ℝ 2 crraStochWealth x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2))).contDiff.contDiffAt
  have h2 := TauCeti.fderiv_fderiv_comp_apply hW2 hcd_proj
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hproj_fd : ∀ z, fderiv ℝ crraStochWealth z =
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2))) := fun z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2))).hasFDerivAt.fderiv
  have hproj_fd2 : fderiv ℝ (fderiv ℝ crraStochWealth) x = 0 := by
    rw [show fderiv ℝ crraStochWealth =
        fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2))) from
      funext hproj_fd]
    exact fderiv_const_apply _
  change fderiv ℝ (fderiv ℝ ((fun w ↦ W t w) ∘ crraStochWealth)) x _ _ = _
  rw [h2, hproj_fd2, zero_apply, zero_apply, ContinuousLinearMap.map_zero, add_zero, hproj_fd x,
    TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv]
  have hiter2 : iteratedDeriv 2 (fun w ↦ W t w) (crraStochWealth x) =
      deriv (deriv (fun w ↦ W t w)) (crraStochWealth x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp only [EuclideanSpace.coe_proj, PiLp.single_apply, smul_eq_mul, hiter2]
  by_cases hi : i = ⟨2 * n + 1, by omega⟩ <;> by_cases hj : j = ⟨2 * n + 1, by omega⟩
  · subst hi; subst hj; simp
  · have hji : ¬ (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) = j := fun h ↦ hj h.symm
    simp [hi, hj, hji]
  · have hii : ¬ (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) = i := fun h ↦ hi h.symm
    simp [hi, hj, hii]
  · have hii : ¬ (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) = i := fun h ↦ hi h.symm
    have hji : ¬ (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) = j := fun h ↦ hj h.symm
    simp [hi, hj, hii, hji]

/-- Top-left `n × n` stock Brownian correlation block extracted from the `(3n + 1) × (3n + 1)`
Brownian correlation matrix `Sigma`. -/
def crraStochStockCorr (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Sigma ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

theorem crraStochStockCorr_def (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ) :
    crraStochStockCorr Sigma =
      Matrix.of fun i j ↦ Sigma ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl

@[simp, grind =]
theorem crraStochStockCorr_apply (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (i j : Fin n) :
    crraStochStockCorr Sigma i j = Sigma ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl

@[simp]
theorem crraStochStockCorr_zero :
    crraStochStockCorr (0 : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ) = 0 := by
  ext i j; simp

private lemma crraStochStockCorr_one :
    crraStochStockCorr (1 : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ) = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Principal submatrix preservation of positive semidefiniteness: if the full
`(3n + 1) × (3n + 1)` correlation matrix `Sigma` is positive semidefinite, then its top-left
`n × n` stock correlation block `crraStochStockCorr Sigma` is positive semidefinite. -/
theorem crraStochStockCorr_posSemidef {Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ}
    (hSigma : Sigma.PosSemidef) : (crraStochStockCorr Sigma).PosSemidef := by
  have heq : crraStochStockCorr Sigma =
      Sigma.submatrix (fun i : Fin n ↦ ⟨i.1, by omega⟩)
        (fun i : Fin n ↦ ⟨i.1, by omega⟩) := by
    ext i j; rfl
  rw [heq]
  exact hSigma.submatrix _

private lemma sum_fin3n1_eq_sum_fin_n (f : Fin (3 * n + 1) → ℝ)
    (hf : ∀ col : Fin (3 * n + 1), ¬ col.1 < n → f col = 0) :
    (∑ col : Fin (3 * n + 1), f col) = ∑ i : Fin n, f ⟨i.1, by omega⟩ := by
  have heq3 : 3 * n + 1 = n + (2 * n + 1) := by omega
  let e : Fin (3 * n + 1) ≃ Fin (n + (2 * n + 1)) := finCongr heq3
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
  have htail : (∑ k : Fin (2 * n + 1), f (e.symm (Fin.natAdd n k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ hf _ ?_
    simp [e, Fin.natAdd]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq_idx : e.symm (Fin.castAdd (2 * n + 1) i) = ⟨i.1, by omega⟩ := by
    ext; simp [e]
  rw [heq_idx]

private lemma crraStochLocalHam_wealthOnly_eq {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ)
    (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (W : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (hW2 : ContDiffAt ℝ 2 (fun w ↦ W t w) (crraStochWealth x))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) :
    crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ
        (fun p ↦ W p.1 (crraStochWealth p.2)) t x c π =
      crraJumpConstLocalHam μZ (crraStochRate x) δ μ (crraStochLambda x)
        (crraStochVolVec x) (crraStochStockCorr Sigma) ψ W t (crraStochWealth x) c π := by
  have hW1 : DifferentiableAt ℝ (fun w ↦ W t w) (crraStochWealth x) :=
    hW2.differentiableAt (by decide)
  rw [crraStochLocalHam_apply, crraJumpConstLocalHam_apply, jumpCtrlSpaceGrad_apply,
    jumpCtrlSpaceHessian_apply]
  change ⟪crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π,
      gradient (fun y ↦ W t (crraStochWealth y)) x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((crraStochSigmaX ν_v ν_lam ν_r x π * Sigma *
        (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ) *
        hessianMatrix (fun y ↦ W t (crraStochWealth y)) x) +
      (∑ i : Fin n, crraStochLambda x i *
        ∫ z, (W t (crraStochWealth (x + ψ i z • crraStochGammaX x π i)) -
          W t (crraStochWealth x)) ∂μZ) +
      (c * crraStochWealth x) ^ δ / δ = _
  rw [gradient_crraStoch_wealthOnly W t hW1]
  have hdrift :
      ⟪crraStochMuX a_v b_v a_lam b_lam a_r b_r μ t x c π,
        deriv (fun w ↦ W t w) (crraStochWealth x) •
          EuclideanSpace.single (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) (1 : ℝ)⟫_ℝ =
      (crraStochRate x + ⟪π, μ - crraStochRate x • crraJumpOnes n⟫_ℝ - c) *
        crraStochWealth x * deriv (fun w ↦ W t w) (crraStochWealth x) := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial,
      crraStochMuX_wealth]
    ring
  have htrace :
      Matrix.trace ((crraStochSigmaX ν_v ν_lam ν_r x π * Sigma *
          (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ) *
        hessianMatrix (fun y : EuclideanSpace ℝ (Fin (2 * n + 2)) ↦ W t (crraStochWealth y)) x) =
      ⟪π, crraJumpMatVec (crraJumpCovMatrix (crraStochVolVec x) (crraStochStockCorr Sigma)) π⟫_ℝ *
        (crraStochWealth x) ^ 2 * deriv (deriv (fun w ↦ W t w)) (crraStochWealth x) := by
    set M := crraStochSigmaX ν_v ν_lam ν_r x π * Sigma * (crraStochSigmaX ν_v ν_lam ν_r x π)ᵀ
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, hessianMatrix_crraStoch_wealthOnly W t hW2]
    have hsum :
        (∑ i : Fin (2 * n + 2), ∑ j : Fin (2 * n + 2), M i j *
          (if j = ⟨2 * n + 1, by omega⟩ ∧ i = ⟨2 * n + 1, by omega⟩ then
            deriv (deriv (fun w ↦ W t w)) (crraStochWealth x) else 0)) =
        M ⟨2 * n + 1, by omega⟩ ⟨2 * n + 1, by omega⟩ *
          deriv (deriv (fun w ↦ W t w)) (crraStochWealth x) := by
      have hinner : ∀ i : Fin (2 * n + 2),
          (∑ j : Fin (2 * n + 2), M i j *
            (if j = ⟨2 * n + 1, by omega⟩ ∧ i = ⟨2 * n + 1, by omega⟩ then
              deriv (deriv (fun w ↦ W t w)) (crraStochWealth x) else 0)) =
          if i = ⟨2 * n + 1, by omega⟩ then
            M ⟨2 * n + 1, by omega⟩ ⟨2 * n + 1, by omega⟩ *
              deriv (deriv (fun w ↦ W t w)) (crraStochWealth x)
          else 0 := fun i ↦ by
        by_cases hi : i = ⟨2 * n + 1, by omega⟩
        · subst hi; simp [mul_ite]
        · simp [hi]
      simp_rw [hinner]
      simp
    rw [hsum]
    have hM : M ⟨2 * n + 1, by omega⟩ ⟨2 * n + 1, by omega⟩ =
        ⟪π, crraJumpMatVec (crraJumpCovMatrix (crraStochVolVec x)
          (crraStochStockCorr Sigma)) π⟫_ℝ * (crraStochWealth x) ^ 2 := by
      dsimp only [M]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      rw [sum_fin3n1_eq_sum_fin_n _ (fun k hk ↦ by
        simp [crraStochSigmaX_wealth, hk])]
      have hcol : ∀ j : Fin n,
          (∑ col : Fin (3 * n + 1),
            crraStochSigmaX ν_v ν_lam ν_r x π ⟨2 * n + 1, by omega⟩ col *
              Sigma col ⟨j.1, by omega⟩) *
            crraStochSigmaX ν_v ν_lam ν_r x π ⟨2 * n + 1, by omega⟩ ⟨j.1, by omega⟩ =
          (∑ i : Fin n,
            (crraStochWealth x * π i * crraStochVolVec x i) *
              Sigma ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) *
            (crraStochWealth x * π j * crraStochVolVec x j) := fun j ↦ by
        rw [sum_fin3n1_eq_sum_fin_n _ (fun col hcol ↦ by
          simp [crraStochSigmaX_wealth, hcol])]
        simp [crraStochSigmaX_wealth, crraStochVolVec_apply]
      simp_rw [hcol, PiLp.inner_apply, crraJumpMatVec_apply, crraJumpCovMatrix_mulVec,
        crraStochStockCorr_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hM]
  have hjump :
      (∑ i : Fin n, crraStochLambda x i *
        ∫ z, (W t (crraStochWealth (x + ψ i z • crraStochGammaX x π i)) -
          W t (crraStochWealth x)) ∂μZ) =
      ∑ i : Fin n, crraStochLambda x i *
        ∫ z, (W t (crraStochWealth x * (1 + π i * ψ i z)) - W t (crraStochWealth x)) ∂μZ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine integral_congr_ae (ae_of_all μZ fun z ↦ ?_)
    dsimp only
    rw [crraStoch_add_smul_gammaX, crraStochWealth_jumpShift]
    ring_nf
  simp only [crraStochWealth_def, crraStochRate_def,
    crraStochLambda_apply] at hdrift htrace hjump ⊢
  rw [hdrift, htrace, hjump]
  ring

/-- Exact wealth-only reduction theorem: when the value function `V(t, x) = W(t, y)` depends only
on `(t, y = crraStochWealth x)`, all partial derivatives and Hessian entries in the stochastic
variance, intensity, and interest-rate directions `0 .. 2n` vanish automatically—even when
`a_v, ν_v, a_lam, ν_lam, a_r, ν_r` are arbitrary (possibly nonzero)—so for **any**
`(3n + 1) × (3n + 1)` correlation matrix `Sigma` and **any** state `x`, `crraStochHjbOp` reduces
identically to `crraJumpConstHjbOp` with `σVec = crraStochVolVec x` and
`SigmaStock = crraStochStockCorr Sigma`. -/
theorem crraStochHjbOp_wealthOnly_eq_constHjbOp {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (ρ δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ)
    (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (W : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (hW2 : ContDiffAt ℝ 2 (fun w ↦ W t w) (crraStochWealth x))
    (c : ℝ) (π : EuclideanSpace ℝ (Fin n)) :
    crraStochHjbOp μZ ρ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ
        (fun p ↦ W p.1 (crraStochWealth p.2)) t x c π =
      crraJumpConstHjbOp μZ ρ (crraStochRate x) δ μ (crraStochLambda x)
        (crraStochVolVec x) (crraStochStockCorr Sigma) ψ W t (crraStochWealth x) c π := by
  rw [crraStochHjbOp_apply, crraJumpConstHjbOp_apply, jumpCtrlTimeDeriv_apply,
    crraStochLocalHam_wealthOnly_eq μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam
      μ Sigma ψ W t x hW2 c π]

/-- Reduction of `IsCrraStochHjbSolution` for a wealth-only value function
`V(t, x) = W(t, crraStochWealth x)` on any `D ⊆ crraStochDomain n` and for any
`(3n + 1) × (3n + 1)` matrix `Sigma`, with `σVec = crraStochVolVec x` and
`SigmaStock = crraStochStockCorr Sigma`. -/
theorem isCrraStochHjbSolution_wealthOnly_iff_constHjb {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (T ρ δ a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ)
    (a_v b_v ν_v a_lam b_lam ν_lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin (3 * n + 1)) (Fin (3 * n + 1)) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (D : Set (EuclideanSpace ℝ (Fin (2 * n + 2)))) (W : ℝ → ℝ → ℝ)
    (hW2 : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D,
      ContDiffAt ℝ 2 (fun w ↦ W t w) (crraStochWealth x)) :
    IsCrraStochHjbSolution μZ T ρ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ D
        (fun p ↦ W p.1 (crraStochWealth p.2)) ↔
      D ⊆ crraStochDomain n ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D,
        let S := {H_val : ℝ | ∃ (c : ℝ) (π : EuclideanSpace ℝ (Fin n)),
          (c, π) ∈ crraJumpSolventActionSet (crraStochLambda x) ψ ∧
          H_val = crraJumpConstLocalHam μZ (crraStochRate x) δ μ (crraStochLambda x)
            (crraStochVolVec x) (crraStochStockCorr Sigma) ψ W t (crraStochWealth x) c π}
        S.Nonempty ∧ BddAbove S ∧
        deriv (fun s ↦ W s (crraStochWealth x)) t -
          ρ * W t (crraStochWealth x) + sSup S = 0) ∧
      (∀ x ∈ D, W T (crraStochWealth x) = crraJumpUtility δ (crraStochWealth x)) := by
  rw [isCrraStochHjbSolution_iff]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_)
    Iff.rfl)
  have hS :
      {H_val : ℝ | ∃ (c : ℝ) (π : EuclideanSpace ℝ (Fin n)),
        (c, π) ∈ crraJumpSolventActionSet (crraStochLambda x) ψ ∧
        H_val = crraStochLocalHam μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam μ Sigma ψ
          (fun p ↦ W p.1 (crraStochWealth p.2)) t x c π} =
      {H_val : ℝ | ∃ (c : ℝ) (π : EuclideanSpace ℝ (Fin n)),
        (c, π) ∈ crraJumpSolventActionSet (crraStochLambda x) ψ ∧
        H_val = crraJumpConstLocalHam μZ (crraStochRate x) δ μ (crraStochLambda x)
          (crraStochVolVec x) (crraStochStockCorr Sigma) ψ W t (crraStochWealth x) c π} := by
    ext H_val
    refine exists₂_congr fun c π ↦ and_congr_right fun _ ↦ ?_
    rw [crraStochLocalHam_wealthOnly_eq μZ δ a_r b_r ν_r a_v b_v ν_v a_lam b_lam ν_lam
      μ Sigma ψ W t x (hW2 t ht x hx) c π]
  rw [hS, jumpCtrlTimeDeriv_apply]

/-- Nonemptiness witness for the invariant `(2n + 2)`-dimensional state slice
`crraStochDomain 2 ∩ {x | crraStochVar x = crraJumpOnes 2 ∧ crraStochLambda x = crraJumpOnes 2 ∧
crraStochRate x = 0}` at `v = ![1, 1]`, `λ = ![1, 1]`, `r = 0`, `y = 1`. -/
theorem isCrraStochHjbSolution_nonvacuous_domain_nonempty :
    crraStochState (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) 0 1 ∈
      (crraStochDomain 2 ∩ {x | crraStochVar x = crraJumpOnes 2 ∧
        crraStochLambda x = crraJumpOnes 2 ∧ crraStochRate x = 0}) := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp, by simp, by simp⟩,
    ?_, ?_, by simp⟩ <;>
    · ext i; fin_cases i <;> simp

/-- Unconditional non-degenerate witness for `IsCrraStochHjbSolution` in `n = 2` with `T = 1`,
`ρ = 3`, `δ = -1` (RRA `γ = 2`), `Sigma = 1` (yielding `crraStochStockCorr Sigma = 1 ≠ 0`),
active jump intensities `λ = ![1, 1]` with Dirac log-jump measure `Measure.dirac (Real.log 2)`,
`μ = ![7 / 4, 7 / 4]`, `r = 0`, and arbitrary CIR parameters `(a_r, b_r, ν_r, a_v, b_v, ν_v, a_lam,
b_lam, ν_lam)`, using `crraJumpValueAnsatz (crraJumpClosedFormA (-1) (11 / 2) 1) (-1)` on the
nonempty domain from `isCrraStochHjbSolution_nonvacuous_domain_nonempty`. -/
theorem isCrraStochHjbSolution_nonvacuous (a_r : ℝ) (b_r : ℝ → ℝ) (ν_r : ℝ)
    (a_v b_v ν_v a_lam b_lam ν_lam : Fin 2 → ℝ) :
    IsCrraStochHjbSolution (Measure.dirac (Real.log 2)) 1 3 (-1) a_r b_r ν_r
      a_v b_v ν_v a_lam b_lam ν_lam (WithLp.toLp 2 ![7 / 4, 7 / 4])
      (1 : Matrix (Fin (3 * 2 + 1)) (Fin (3 * 2 + 1)) ℝ) (fun _ z ↦ Real.exp z - 1)
      (crraStochDomain 2 ∩ {x | crraStochVar x = crraJumpOnes 2 ∧
        crraStochLambda x = crraJumpOnes 2 ∧ crraStochRate x = 0})
      (fun p ↦ crraJumpValueAnsatz (crraJumpClosedFormA (-1) (11 / 2) 1) (-1)
        p.1 (crraStochWealth p.2)) := by
  let μZ : Measure ℝ := Measure.dirac (Real.log 2)
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 4, 7 / 4]
  let ψ : Fin 2 → ℝ → ℝ := fun _ z ↦ Real.exp z - 1
  let A : ℝ → ℝ := crraJumpClosedFormA (-1) (11 / 2) 1
  let D : Set (EuclideanSpace ℝ (Fin (2 * 2 + 2))) :=
    crraStochDomain 2 ∩ {x | crraStochVar x = crraJumpOnes 2 ∧
      crraStochLambda x = crraJumpOnes 2 ∧ crraStochRate x = 0}
  have hA_pos_all : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < A t :=
    fun _ ht ↦ crraJumpClosedFormA_pos ht.2.le
  refine (isCrraStochHjbSolution_wealthOnly_iff_constHjb μZ 1 3 (-1) a_r b_r ν_r
    a_v b_v ν_v a_lam b_lam ν_lam μ (1 : Matrix (Fin (3 * 2 + 1)) (Fin (3 * 2 + 1)) ℝ) ψ D
    (crraJumpValueAnsatz A (-1)) ?_).2 ⟨fun _ hx ↦ hx.1, ?_, ?_⟩
  · intro t _ x hx
    exact contDiffAt_crraJumpValueAnsatz_wealth A t hx.1.2.2.2
  · intro t ht x hx
    have hvol : crraStochVolVec x = crraJumpOnes 2 := by
      ext i; simp [crraStochVolVec_apply, hx.2.1]
    rw [hx.2.2.1, hx.2.2.2, hvol, crraStochStockCorr_one]
    set S := {H_val : ℝ | ∃ (c : ℝ) (π : EuclideanSpace ℝ (Fin 2)),
      (c, π) ∈ crraJumpSolventActionSet (crraJumpOnes 2) ψ ∧
      H_val = crraJumpConstLocalHam μZ 0 (-1) μ (crraJumpOnes 2) (crraJumpOnes 2) 1 ψ
        (crraJumpValueAnsatz A (-1)) t (crraStochWealth x) c π}
    let pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hpStar_pos : ∀ i : Fin 2, 0 < pStar i := fun i ↦ by
      fin_cases i <;> norm_num [pStar]
    have hpStar_solv :
        ∀ i : Fin 2, 0 < crraJumpOnes 2 i → ∀ z : ℝ, 0 < 1 + pStar i * ψ i z := by
      intro i _ z
      have hpi : pStar i = 1 := by fin_cases i <;> rfl
      have hexp : 1 + pStar i * ψ i z = Real.exp z := by simp [ψ, hpi]
      rw [hexp]
      exact Real.exp_pos z
    have hA_pos : 0 < A t := hA_pos_all t ht
    have hcStar : 0 < crraJumpOptimalConsumption A (-1) t :=
      crraJumpOptimalConsumption_pos hA_pos
    have hexp_log2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have hfoc : crraJumpPortfolioFocVec μZ 0 (-1) μ (crraJumpOnes 2)
        (crraJumpOnes 2) 1 ψ pStar = 0 := by
      ext i
      rw [crraJumpPortfolioFocVec_apply]
      have hmat :
          crraJumpMatVec (crraJumpCovMatrix (crraJumpOnes 2) 1) pStar i = 1 := by
        fin_cases i <;> simp [crraJumpMatVec_apply, crraJumpCovMatrix_mulVec, pStar]
      have hjmp : (∫ z, ψ i z * (1 + pStar i * ψ i z) ^ (-1 - 1 : ℝ) ∂μZ) = 1 / 4 := by
        rw [integral_dirac]
        have hpi : pStar i = 1 := by fin_cases i <;> rfl
        simp only [ψ, hpi, one_mul, hexp_log2, add_sub_cancel]
        norm_num
      rw [hmat, hjmp]
      fin_cases i <;> · simp [μ]; norm_num
    have hmax : IsGreatest S (crraJumpConstLocalHam μZ 0 (-1) μ (crraJumpOnes 2)
        (crraJumpOnes 2) 1 ψ (crraJumpValueAnsatz A (-1)) t (crraStochWealth x)
        (crraJumpOptimalConsumption A (-1) t) pStar) := by
      refine ⟨⟨crraJumpOptimalConsumption A (-1) t, pStar,
        mem_crraJumpSolventActionSet_iff.2 ⟨⟨hcStar, hpStar_pos⟩, hpStar_solv⟩, rfl⟩, ?_⟩
      rintro H ⟨c, p, hmem_cp, rfl⟩
      obtain ⟨⟨hc_pos, _⟩, hp_solv⟩ := mem_crraJumpSolventActionSet_iff.1 hmem_cp
      rw [crraJumpConstLocalHam_ansatz_eq μZ 0 (by norm_num) μ (crraJumpOnes 2)
          (crraJumpOnes 2) 1 ψ hx.1.2.2.2 hcStar.le pStar
          (fun i _ z ↦ (hpStar_solv i (by simp) z).le),
        crraJumpConstLocalHam_ansatz_eq μZ 0 (by norm_num) μ (crraJumpOnes 2)
          (crraJumpOnes 2) 1 ψ hx.1.2.2.2 hc_pos.le p
          (fun i _ z ↦ (hp_solv i (by simp) z).le)]
      have hcons := crraJumpConsumptionObj_le_at_opt (δ := -1) hA_pos (by norm_num)
        (by norm_num) hc_pos
      have hport := crraJumpPortfolioObj_le_of_foc_solvent μZ 0 (by norm_num)
        (by norm_num) μ (crraJumpOnes 2) (crraJumpOnes 2) Matrix.PosSemidef.one ψ pStar p
        (fun _ ↦ by simp) hfoc hpStar_solv hp_solv
        (fun _ _ ↦ integrable_dirac eNorm_lt_top)
        (fun _ _ ↦ integrable_dirac eNorm_lt_top)
        (fun _ _ ↦ integrable_dirac eNorm_lt_top)
      exact mul_le_mul_of_nonneg_left (add_le_add hcons (mul_le_mul_of_nonneg_left hport
        hA_pos.le)) (Real.rpow_pos_of_pos hx.1.2.2.2 _).le
    refine ⟨hmax.nonempty, hmax.bddAbove, ?_⟩
    rw [hmax.csSup_eq, ← crraJumpConstHjbOp_apply]
    rw [crraJump_hjb_iff_ode μZ 3 0 (by norm_num) (by norm_num) μ (crraJumpOnes 2)
      (crraJumpOnes 2) 1 ψ (hasDerivAt_crraJumpClosedFormA (by norm_num) ht.2.le).differentiableAt
      hA_pos hx.1.2.2.2 pStar (fun i _ z ↦ (hpStar_solv i (by simp) z).le)]
    have hinner1 : ⟪pStar, μ - (0 : ℝ) • crraJumpOnes 2⟫_ℝ = 7 / 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, pStar, μ]; norm_num
    have hinner2 :
        ⟪pStar, crraJumpMatVec (crraJumpCovMatrix (crraJumpOnes 2) 1) pStar⟫_ℝ = 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, crraJumpMatVec_apply,
        crraJumpCovMatrix_mulVec, pStar]; norm_num
    have hjmp_val : ∀ i : Fin 2,
        (∫ z, ((1 + pStar i * ψ i z) ^ (-1 : ℝ) - 1) ∂μZ) = -(1 / 2 : ℝ) := fun i ↦ by
      rw [integral_dirac]
      have hpi : pStar i = 1 := by fin_cases i <;> rfl
      simp only [ψ, hpi, one_mul, hexp_log2, add_sub_cancel]
      norm_num
    rw [deriv_crraJumpClosedFormA_div (by norm_num) ht.2.le, hinner1, hinner2,
      Fin.sum_univ_two, hjmp_val 0, hjmp_val 1]
    simp only [crraJumpOnes_apply, one_mul]
    ring
  · intro x _
    dsimp only [A]
    rw [crraJumpValueAnsatz_apply, crraJumpClosedFormA_terminal, one_mul, crraJumpUtility_apply]

/-! ### Formalization notes counterexamples (`GPI2.tex:1169–1174, 1193`) -/

/-- Literal Appendix D.2 (`\label{optc2}`, `GPI2.tex:1169–1174`) vector shorthand `γ_X(x, π)`
placing the aggregate wealth factor `y ∑ᵢ πᵢ` on coordinate `2n + 1` outside the asset-jump sum.
-/
def crraStochGammaXLiteral (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (π : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (2 * n + 2)) :=
  (crraStochWealth x * ∑ i : Fin n, π i) • EuclideanSpace.single ⟨2 * n + 1, by omega⟩ (1 : ℝ)

@[simp, grind =]
theorem crraStochGammaXLiteral_apply (x : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (π : EuclideanSpace ℝ (Fin n)) (k : Fin (2 * n + 2)) :
    crraStochGammaXLiteral x π k =
      if k = ⟨2 * n + 1, by omega⟩ then crraStochWealth x * ∑ i : Fin n, π i else 0 := by
  rw [crraStochGammaXLiteral, PiLp.smul_apply, smul_eq_mul]
  by_cases hk : k = ⟨2 * n + 1, by omega⟩
  · subst hk; simp
  · simp [hk]

/-- Counterexample in `n = 2` on `π = (1 / 4, 1 / 2) ∈ (0, ∞)^2` and `y = 1` proving that
`GPI2.tex:1169–1174`'s literal `γ_X` (`crraStochGammaXLiteral`, wealth entry `3 / 4`) disagrees with
the assetwise column `crraStochGammaX x π 0` (wealth entry `1 / 4`), causing the literal jump
generator on `V(t, x) = y` under unit intensity `λ = (1, 1)` and unit jump shocks `ψᵢ = 1` to
yield `3 / 2` instead of `\eqref{dynconst2}` / `\eqref{HJBinv2}`'s `3 / 4`. -/
theorem crraStochGammaXLiteral_counterexample :
    let x : EuclideanSpace ℝ (Fin (2 * 2 + 2)) :=
      crraStochState (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) (1 / 2) 1
    let π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 2]
    let V : EuclideanSpace ℝ (Fin (2 * 2 + 2)) → ℝ := fun z ↦ crraStochWealth z
    x ∈ crraStochDomain 2 ∧ (∀ i : Fin 2, 0 < π i) ∧
    crraStochGammaXLiteral x π ⟨5, by omega⟩ = 3 / 4 ∧
    crraStochGammaX x π 0 ⟨5, by omega⟩ = 1 / 4 ∧
    crraStochGammaXLiteral x π ≠ crraStochGammaX x π 0 ∧
    (∑ i : Fin 2, crraStochLambda x i *
      (V (x + (1 : ℝ) • crraStochGammaXLiteral x π) - V x)) ≠
    (∑ i : Fin 2, crraStochLambda x i *
      (V (x + (1 : ℝ) • crraStochGammaX x π i) - V x)) := by
  intro x π V
  have hx : x ∈ crraStochDomain 2 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [x], fun i ↦ by fin_cases i <;> simp [x],
      by simp [x], by simp [x]⟩
  have hπ : ∀ i : Fin 2, 0 < π i := fun i ↦ by
    fin_cases i <;> norm_num [π]
  have hlit : crraStochGammaXLiteral x π ⟨5, by omega⟩ = 3 / 4 := by
    simp [crraStochGammaXLiteral_apply, x, Fin.sum_univ_two, π]
    norm_num
  have hcol0 : crraStochGammaX x π 0 ⟨5, by omega⟩ = 1 / 4 := by
    simp [crraStochGammaX_apply, x, π]
  have hne_vec : crraStochGammaXLiteral x π ≠ crraStochGammaX x π 0 := by
    intro h
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * 2 + 2)) ↦ v ⟨5, by omega⟩) h
    linarith
  have hx_w : crraStochWealth x = 1 := crraStochWealth_state _ _ _ _
  have hx_5 : x (5 : Fin (2 * 2 + 2)) = 1 := by simpa [crraStochWealth_def] using hx_w
  have hsum_lit : (∑ i : Fin 2, crraStochLambda x i *
      (V (x + (1 : ℝ) • crraStochGammaXLiteral x π) - V x)) = 3 / 2 := by
    have hstep : V (x + (1 : ℝ) • crraStochGammaXLiteral x π) - V x = 3 / 4 := by
      dsimp only [V]
      rw [crraStochWealth_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
        crraStochGammaXLiteral_apply]
      simp [hx_5, hx_w, Fin.sum_univ_two, π]; norm_num
    rw [Fin.sum_univ_two, hstep]
    simp [x]
    norm_num
  have hsum_true : (∑ i : Fin 2, crraStochLambda x i *
      (V (x + (1 : ℝ) • crraStochGammaX x π i) - V x)) = 3 / 4 := by
    have hstep : ∀ i : Fin 2, V (x + (1 : ℝ) • crraStochGammaX x π i) - V x = π i := fun i ↦ by
      dsimp only [V]
      rw [crraStoch_add_smul_gammaX, crraStochWealth_jumpShift, hx_w, one_mul, mul_one]; ring
    rw [Fin.sum_univ_two, hstep 0, hstep 1]
    simp [x, π]
    norm_num
  refine ⟨hx, hπ, hlit, hcol0, hne_vec, ?_⟩
  linarith

/-- Counterexample in `n = 1` disproving `GPI2.tex:1193`'s explicit `r ∈ ℝ` spatial domain: the
state `x = (1, 1, -1, 1)` satisfies `v > 0`, `λ > 0`, `y > 0`, and `r = -1 < 0`, so
`x ∉ crraStochDomain 1`, no real square root `s` with `s² = r` exists for `ν_r √{r_t}` in
`Σ_X ∈ ℝ^{(2n+2)×(3n+1)}` (`GPI2.tex:1134, 1181`), and `(Σ_X)_{2,3}² = 0 ≠ -1`. -/
theorem crraStochRate_neg_counterexample :
    let x : EuclideanSpace ℝ (Fin (2 * 1 + 2)) :=
      crraStochState (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1]) (-1) 1
    let π : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    crraStochRate x = -1 ∧ x ∉ crraStochDomain 1 ∧
    (¬ ∃ s : ℝ, s ^ 2 = crraStochRate x) ∧
    (crraStochSigmaX (fun _ ↦ 1) (fun _ ↦ 1) 1 x π ⟨2, by omega⟩ ⟨3, by omega⟩) ^ 2 ≠
      crraStochRate x := by
  intro x π
  have hr : crraStochRate x = -1 := by simp [x]
  have hnot : x ∉ crraStochDomain 1 := fun h ↦ by linarith [h.2.2.1, hr]
  have hno_sqrt : ¬ ∃ s : ℝ, s ^ 2 = crraStochRate x := by
    rintro ⟨s, hs⟩; nlinarith [sq_nonneg s]
  have hsig : crraStochSigmaX (fun _ ↦ 1) (fun _ ↦ 1) 1 x π ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 := by
    simp [crraStochSigmaX, hr, Real.sqrt_eq_zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  refine ⟨hr, hnot, hno_sqrt, ?_⟩
  rw [hsig, hr]
  norm_num

end CrraStochastic

end Papers.arxiv_2505_15602

end
