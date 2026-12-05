module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15602.ConsumptionInvestment
public import Papers.arxiv_2505_15602.Verification
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Optimal Consumption-Investment with Jumps: HJB Equation, ODE Reduction, and Verification

Formalization of the constant-coefficient CRRA HJB equation, scalar ODE
reduction, discounted reward functional,
action-set solvency guard (`A = ℝ₊^{n+1}`), and martingale verification theorem from
Section 5.2 and Appendix D.1 (`\label{optcv}`, `GPI2.tex:1028-1074`) of
Patrick Cheridito, Jean-Loup Dupret, and Donatien Hainaut, *"Deep Learning for Continuous-Time
Stochastic Control with Jumps"* (`arXiv:2505.15602v3`), proved under standard Lean axioms.

The CRRA utility exponent is `δ = 1 - γ < 1`, `δ ≠ 0` (covering both `0 < δ < 1` and `δ < 0`),
with separate asset volatility vector `σVec` (`σ = diag(σ¹, ..., σⁿ)`) and positive semidefinite
Brownian correlation matrix `Σ`. The volatility matrix `crraJumpVol` uses the symmetric positive
semidefinite square root `CFC.sqrt Sigma`, whose square reproduces `σ Σ σᵀ` in the HJB
second-order diffusion trace via `Matrix.PosSemidef.sqrt_mul_transpose_sqrt`.

## Main declarations

* Action sets, wealth domain, and solvency counterexample: `crraJumpActionSet`,
  `crraJumpSolventActionSet`, `crraJumpSolventActionSet_subset_actionSet`,
  `crraJumpSolventActionSet_eq_actionSet_of_zero_lam`,
  `crraJumpSolventActionSet_eq_actionSet_of_nonneg_jump`, `crraJumpDomain`,
  `crraJumpActionSet_exit_domain_counterexample`.
* Constant-coefficient HJB operator and ODE equivalence: `crraJumpConstLocalHam`,
  `crraJumpConstHjbOp`, `crraJumpConstLocalHam_ansatz_eq`, `crraJumpConstHjbOp_ansatz_eq`,
  `crraJump_hjb_iff_ode`, `crraJump_sSup_hjb_iff_ode`,
  `crraJump_sSup_hjb_iff_ode_of_zero_lam`.
* Discounted CRRA reward functional and `Verification.lean` bridge: `crraJumpReward`,
  `crraJumpMeasure`, `crraJumpRunReward`, `crraJumpTermReward`, `crraJumpDrift`, `crraJumpVol`,
  `crraJumpAmp`, `crraJumpDiscAnsatz`, `jumpCtrlHamiltonian_crraJumpDiscAnsatz`,
  `isJumpCtrlHJBSolution_crraJumpDiscAnsatz`, `crraJumpReward_eq_exp_mul_jumpCtrlProcessReward`,
  `crraJump_verification_theorem`, `isJumpCtrlHJBSolution_crraJumpDiscAnsatz_of_zero_lam`,
  `crraJump_verification_theorem_of_zero_lam`.

## Source correspondence

* `GPI2.tex`:
  * Appendix D.1 (`\label{optcv}`, lines 1028–1074): `crraJumpActionSet`,
    `crraJumpSolventActionSet`,
    `crraJumpConstLocalHam`, `crraJumpConstHjbOp`, `crraJump_sSup_hjb_iff_ode`,
    `crraJumpReward`, `isJumpCtrlHJBSolution_crraJumpDiscAnsatz`, and
    `crraJump_verification_theorem`.

## Formalization notes

* Appendix D.1 (`\label{optcv}`, `GPI2.tex:1036`, `arXiv:2505.15602v3`): states the control set
  as `A = ℝ₊^{n+1}` with log-normal asset jumps `ψᵢ(z) = exp z - 1`. Because `πᵢ > 1` is allowed
  in `ℝ₊^{n+1}`, sufficiently negative shocks `z` yield `1 + πᵢ (exp z - 1) < 0`, so post-jump
  wealth exits the positive-wealth domain `D = ℝ₊` where `y ↦ y ^ δ / δ` is defined (witnessed
  for `n = 1`, `π₀ = 2`, `z = -log 3` in `crraJumpActionSet_exit_domain_counterexample`). The HJB
  supremum and verification theorems therefore restrict to `crraJumpSolventActionSet lam ψ`, which
  coincides with the full `crraJumpActionSet n = ℝ₊^{n+1}` whenever `lam = 0` (no jumps) or
  `0 ≤ ψ` (nonnegative jumps).
* See also `Papers.arxiv_2505_15602.ConsumptionInvestment` for the literal global-sum portfolio
  FOC discrepancy (`GPI2.tex:1062`, `crraJumpPortfolioFocLiteral_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace

/-! ### Action sets, positive wealth domain, and solvency guard (`GPI2.tex:1036`) -/

section CrraActionAndDomain

variable {n : ℕ}

/-- Literal CRRA consumption-investment action set `A = ℝ₊^{n+1}` (`GPI2.tex:1036`): strictly
positive consumption-to-wealth rate `c > 0` and strictly positive risky-asset weights `πᵢ > 0`. -/
def crraJumpActionSet (n : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {a | 0 < a.1 ∧ ∀ i : Fin n, 0 < a.2 i}

@[simp, grind =]
theorem mem_crraJumpActionSet_iff {a : ℝ × EuclideanSpace ℝ (Fin n)} :
    a ∈ crraJumpActionSet n ↔ 0 < a.1 ∧ ∀ i : Fin n, 0 < a.2 i := by rfl

/-- Solvent subset of `crraJumpActionSet n` enforcing strict post-jump wealth positivity
`0 < 1 + πᵢ ψᵢ(z)` on every active jump channel (`0 < λᵢ`), so jump transitions preserve the
positive-wealth domain `D = ℝ₊`. -/
def crraJumpSolventActionSet {n : ℕ} {ΩZ : Type*} (lam : EuclideanSpace ℝ (Fin n))
    (ψ : Fin n → ΩZ → ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {a ∈ crraJumpActionSet n | ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + a.2 i * ψ i z}

@[simp, grind =]
theorem mem_crraJumpSolventActionSet_iff {ΩZ : Type*} {lam : EuclideanSpace ℝ (Fin n)}
    {ψ : Fin n → ΩZ → ℝ} {a : ℝ × EuclideanSpace ℝ (Fin n)} :
    a ∈ crraJumpSolventActionSet lam ψ ↔
      (0 < a.1 ∧ ∀ i : Fin n, 0 < a.2 i) ∧
        ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + a.2 i * ψ i z := by rfl

/-- `crraJumpSolventActionSet lam ψ` is a subset of `crraJumpActionSet n`. -/
theorem crraJumpSolventActionSet_subset_actionSet {ΩZ : Type*} (lam : EuclideanSpace ℝ (Fin n))
    (ψ : Fin n → ΩZ → ℝ) : crraJumpSolventActionSet lam ψ ⊆ crraJumpActionSet n :=
  fun _ ha ↦ ha.1

/-- Without jumps (`lam = 0`), the solvent action set equals the full `A = ℝ₊^{n+1}`. -/
theorem crraJumpSolventActionSet_eq_actionSet_of_zero_lam {ΩZ : Type*}
    {lam : EuclideanSpace ℝ (Fin n)} (hlam : lam = 0) (ψ : Fin n → ΩZ → ℝ) :
    crraJumpSolventActionSet lam ψ = crraJumpActionSet n := by
  ext a
  simp [hlam]

/-- With nonnegative jump sizes (`0 ≤ ψ i z`), the solvent action set equals the full
`A = ℝ₊^{n+1}`. -/
theorem crraJumpSolventActionSet_eq_actionSet_of_nonneg_jump {ΩZ : Type*}
    (lam : EuclideanSpace ℝ (Fin n)) {ψ : Fin n → ΩZ → ℝ}
    (hψ : ∀ i : Fin n, ∀ z : ΩZ, 0 ≤ ψ i z) :
    crraJumpSolventActionSet lam ψ = crraJumpActionSet n := by
  ext a
  simp only [mem_crraJumpSolventActionSet_iff, mem_crraJumpActionSet_iff, and_iff_left_iff_imp]
  intro ha i _ z
  have hmul : 0 ≤ a.2 i * ψ i z := mul_nonneg (ha.2 i).le (hψ i z)
  linarith

/-- Positive wealth domain `{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}` for CRRA utility. -/
def crraJumpDomain : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}

@[simp, grind =]
theorem mem_crraJumpDomain_iff {x : EuclideanSpace ℝ (Fin 1)} : x ∈ crraJumpDomain ↔ 0 < x 0 := by
  rfl

/-- Assetwise CRRA wealth jump amplitude `(y πᵢ ψᵢ(z)) e₀` indexed by `(i, z) : Fin n × ΩZ`. -/
def crraJumpAmp {ΩZ : Type*} (ψ : Fin n → ΩZ → ℝ) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (iz : Fin n × ΩZ) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 1) :=
  (x 0 * a.2 iz.1 * ψ iz.1 iz.2) • EuclideanSpace.single (0 : Fin 1) 1

theorem crraJumpAmp_def {ΩZ : Type*} (ψ : Fin n → ΩZ → ℝ) :
    crraJumpAmp ψ = fun _t x iz a ↦
      (x 0 * a.2 iz.1 * ψ iz.1 iz.2) • EuclideanSpace.single (0 : Fin 1) 1 := by rfl

@[simp, grind =]
theorem crraJumpAmp_apply {ΩZ : Type*} (ψ : Fin n → ΩZ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (iz : Fin n × ΩZ) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    crraJumpAmp ψ t x iz a =
      (x 0 * a.2 iz.1 * ψ iz.1 iz.2) • EuclideanSpace.single (0 : Fin 1) 1 := by rfl

/-- Counterexample showing why the literal `A = ℝ₊^{n+1}` action set (`GPI2.tex:1036`,
`arXiv:2505.15602v3`) requires a post-jump solvency guard under log-normal jumps: for
`a = (1, ![2]) ∈ crraJumpActionSet 1` and `ψ _ z = exp z - 1`, at `z = -log 3` the post-jump
multiplier is `1 + 2 * (exp (-log 3) - 1) = -1 / 3 < 0`, so every wealth state `x ∈ crraJumpDomain`
jumps strictly outside `crraJumpDomain` and `a ∉ crraJumpSolventActionSet (WithLp.toLp 2 ![1]) ψ`.
-/
theorem crraJumpActionSet_exit_domain_counterexample :
    let a : ℝ × EuclideanSpace ℝ (Fin 1) := (1, WithLp.toLp 2 ![2])
    let ψ : Fin 1 → ℝ → ℝ := fun _ z ↦ Real.exp z - 1
    let z₀ : ℝ := -Real.log 3
    a ∈ crraJumpActionSet 1 ∧
    1 + a.2 0 * ψ 0 z₀ = -(1 / 3 : ℝ) ∧
    (∀ y : ℝ, 0 < y → y * (1 + a.2 0 * ψ 0 z₀) < 0) ∧
    (∀ x ∈ crraJumpDomain, x + crraJumpAmp ψ 0 x (0, z₀) a ∉ crraJumpDomain) ∧
    a ∉ crraJumpSolventActionSet (WithLp.toLp 2 ![1]) ψ := by
  intro a ψ z₀
  have hfac : 1 + a.2 0 * ψ 0 z₀ = -(1 / 3 : ℝ) := by
    have hexp : Real.exp z₀ = 1 / 3 := by
      dsimp only [z₀]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    simp [a, ψ, hexp]
    norm_num
  have ha_mem : a ∈ crraJumpActionSet 1 := by
    refine ⟨by norm_num, fun i ↦ ?_⟩
    fin_cases i
    norm_num [a]
  have hy_neg : ∀ y : ℝ, 0 < y → y * (1 + a.2 0 * ψ 0 z₀) < 0 := by
    intro y hy
    rw [hfac]
    linarith
  have hexit : ∀ x ∈ crraJumpDomain, x + crraJumpAmp ψ 0 x (0, z₀) a ∉ crraJumpDomain := by
    intro x hx hmem
    rw [mem_crraJumpDomain_iff] at hx hmem
    have hx0 : (x + crraJumpAmp ψ 0 x (0, z₀) a) 0 = x 0 * (1 + a.2 0 * ψ 0 z₀) := by
      simp [crraJumpAmp_apply]
      ring
    rw [hx0] at hmem
    linarith [hy_neg (x 0) hx]
  have hnot_solv : a ∉ crraJumpSolventActionSet (WithLp.toLp 2 ![1]) ψ := by
    intro hsolv
    have hpos := hsolv.2 0 (by norm_num) z₀
    linarith [hfac]
  exact ⟨ha_mem, hfac, hy_neg, hexit, hnot_solv⟩

end CrraActionAndDomain

/-! ### Constant-coefficient CRRA HJB operator and scalar ODE equivalence -/

section CrraHjbOde

variable {n : ℕ}

/-- Local control-dependent Hamiltonian term inside the supremum of the constant-coefficient
CRRA HJB equation (`\label{HJBinv}`, `GPI2.tex:1047-1049`):
`(r + ⟪p, μ - r 1_n⟫ - c) y ∂_y V(t, y) + (1 / 2) ⟪p, (σ Σ σᵀ) p⟫ y² ∂²_{yy} V(t, y) +
 ∑ᵢ λᵢ ∫ (V(t, y (1 + pᵢ ψᵢ(z))) - V(t, y)) dμZ + (c y) ^ δ / δ`. -/
def crraJumpConstLocalHam {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (V : ℝ → ℝ → ℝ) (t y c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ - c) * y * deriv (fun w ↦ V t w) y +
    (1 / 2 : ℝ) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ * y ^ 2 *
      deriv (deriv (fun w ↦ V t w)) y +
    (∑ i : Fin n, lam i * ∫ z, (V t (y * (1 + p i * ψ i z)) - V t y) ∂μZ) +
    (c * y) ^ δ / δ

theorem crraJumpConstLocalHam_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (V : ℝ → ℝ → ℝ) :
    crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ V = fun t y c p ↦
      (r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ - c) * y * deriv (fun w ↦ V t w) y +
        (1 / 2 : ℝ) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ * y ^ 2 *
          deriv (deriv (fun w ↦ V t w)) y +
        (∑ i : Fin n, lam i * ∫ z, (V t (y * (1 + p i * ψ i z)) - V t y) ∂μZ) +
        (c * y) ^ δ / δ := by rfl

@[simp, grind =]
theorem crraJumpConstLocalHam_apply {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (V : ℝ → ℝ → ℝ) (t y c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ V t y c p =
      (r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ - c) * y * deriv (fun w ↦ V t w) y +
        (1 / 2 : ℝ) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ * y ^ 2 *
          deriv (deriv (fun w ↦ V t w)) y +
        (∑ i : Fin n, lam i * ∫ z, (V t (y * (1 + p i * ψ i z)) - V t y) ∂μZ) +
        (c * y) ^ δ / δ := by rfl

/-- Constant-coefficient CRRA HJB operator evaluated at a candidate control pair `(c, p)` on a
wealth value function `V : ℝ → ℝ → ℝ`. -/
def crraJumpConstHjbOp {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (V : ℝ → ℝ → ℝ) (t y c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s ↦ V s y) t - ρ * V t y +
    crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ V t y c p

theorem crraJumpConstHjbOp_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (V : ℝ → ℝ → ℝ) :
    crraJumpConstHjbOp μZ ρ r δ μ lam σVec Sigma ψ V = fun t y c p ↦
      deriv (fun s ↦ V s y) t - ρ * V t y +
        crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ V t y c p := by rfl

@[simp, grind =]
theorem crraJumpConstHjbOp_apply {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (ρ r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ΩZ → ℝ) (V : ℝ → ℝ → ℝ)
    (t y c : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    crraJumpConstHjbOp μZ ρ r δ μ lam σVec Sigma ψ V t y c p =
      deriv (fun s ↦ V s y) t - ρ * V t y +
        crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ V t y c p := by rfl

/-- Factoring `y ^ δ` out of `crraJumpConstLocalHam` on the separable CRRA Ansatz
`crraJumpValueAnsatz A δ` for any `δ ≠ 0`. -/
theorem crraJumpConstLocalHam_ansatz_eq {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) {A : ℝ → ℝ} {t y : ℝ} (hy : 0 < y)
    {c : ℝ} (hc : 0 ≤ c) (p : EuclideanSpace ℝ (Fin n))
    (hjump : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + p i * ψ i z) :
    crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ (crraJumpValueAnsatz A δ) t y c p =
      y ^ δ * (crraJumpConsumptionObj A δ t c +
        A t * crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ p) := by
  rw [crraJumpConstLocalHam_apply, deriv_crraJumpValueAnsatz_wealth A hδ0 t hy,
    deriv_deriv_crraJumpValueAnsatz_wealth A hδ0 t hy]
  have hsum :
      (∑ i : Fin n, lam i * ∫ z, (crraJumpValueAnsatz A δ t (y * (1 + p i * ψ i z)) -
        crraJumpValueAnsatz A δ t y) ∂μZ) =
      y ^ δ *
        (A t * ((1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hli : lam i = 0
    · simp [hli]
    · have hint_i :
          (∫ z, (crraJumpValueAnsatz A δ t (y * (1 + p i * ψ i z)) -
            crraJumpValueAnsatz A δ t y) ∂μZ) =
          A t * (y ^ δ / δ) * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ := by
        simp_rw [crraJumpValueAnsatz_jumpDiff A δ t hy.le (hjump i hli _),
          crraJumpValueAnsatz_apply]
        exact integral_const_mul _ _
      rw [hint_i]
      ring
  have hcons := crraJump_consumption_term_eq A hδ0 t hy hc
  rw [deriv_crraJumpValueAnsatz_wealth A hδ0 t hy] at hcons
  have hy1 : y * y ^ (δ - 1) = y ^ δ := by
    rw [mul_comm, ← Real.rpow_add_one hy.ne', sub_add_cancel]
  have hy2 : y ^ 2 * y ^ (δ - 2) = y ^ δ := by
    have h2 : y ^ (2 : ℕ) = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm
    rw [h2, ← Real.rpow_add hy, add_sub_cancel]
  rw [crraJumpPortfolioObj_apply, crraJumpPortfolioDiffObj_apply, hsum]
  calc
    (r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ - c) * y * (A t * y ^ (δ - 1)) +
        (1 / 2 : ℝ) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ * y ^ 2 *
          ((δ - 1) * A t * y ^ (δ - 2)) +
        y ^ δ * (A t * ((1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ)) +
        (c * y) ^ δ / δ =
      ((c * y) ^ δ / δ - c * y * (A t * y ^ (δ - 1))) +
        A t * (r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ) * (y * y ^ (δ - 1)) +
        (1 / 2 : ℝ) * (δ - 1) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ * A t *
          (y ^ 2 * y ^ (δ - 2)) +
        y ^ δ * (A t * ((1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ)) :=
      by ring
    _ = y ^ δ * (crraJumpConsumptionObj A δ t c +
        A t * (r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ +
          (1 / 2 : ℝ) * (δ - 1) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ +
          (1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ)) := by
      rw [hcons, hy1, hy2]
      ring

/-- Exact evaluation of `crraJumpConstHjbOp` on the separable Ansatz
`V(t, y) = crraJumpValueAnsatz A δ t y` at the optimal consumption rate
`c*(t) = crraJumpOptimalConsumption A δ t` and portfolio `p`. -/
theorem crraJumpConstHjbOp_ansatz_eq {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) {A : ℝ → ℝ} {t y : ℝ}
    (hA_diff : DifferentiableAt ℝ A t) (hA_pos : 0 < A t) (hy : 0 < y)
    (p : EuclideanSpace ℝ (Fin n))
    (hjump : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + p i * ψ i z) :
    crraJumpConstHjbOp μZ ρ r δ μ lam σVec Sigma ψ (crraJumpValueAnsatz A δ) t y
      (crraJumpOptimalConsumption A δ t) p =
      crraJumpValueAnsatz A δ t y *
        (deriv A t / A t - ρ + (1 - δ) * (A t) ^ (1 / (δ - 1)) +
          δ * crraJumpPortfolioDiffObj r δ μ σVec Sigma p +
          ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ) := by
  rw [crraJumpConstHjbOp_apply,
    crraJumpConstLocalHam_ansatz_eq μZ r hδ0 μ lam σVec Sigma ψ hy
      (crraJumpOptimalConsumption_pos hA_pos).le p hjump,
    deriv_crraJumpValueAnsatz_time hA_diff y,
    crraJumpConsumptionObj_at_opt hA_pos hδ0 hδ1, crraJumpValueAnsatz_apply,
    crraJumpPortfolioObj_apply, ← crraJumpOptimalConsumption_apply]
  have hA_ne : A t ≠ 0 := hA_pos.ne'
  field_simp [hδ0, hA_ne]
  ring

/-- Reduction of the constant-coefficient CRRA HJB operator at `(c*(t), p)` to the
logarithmic-derivative scalar ODE `\label{Aeq}` (`GPI2.tex:1066-1071`) for `A(t)`, valid for
all `δ ≠ 0`, `δ ≠ 1` and `A(t) > 0`. -/
theorem crraJump_hjb_iff_ode {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) {A : ℝ → ℝ} {t y : ℝ}
    (hA_diff : DifferentiableAt ℝ A t) (hA_pos : 0 < A t) (hy : 0 < y)
    (p : EuclideanSpace ℝ (Fin n))
    (hjump : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + p i * ψ i z) :
    crraJumpConstHjbOp μZ ρ r δ μ lam σVec Sigma ψ (crraJumpValueAnsatz A δ) t y
      (crraJumpOptimalConsumption A δ t) p = 0 ↔
      deriv A t / A t =
        ρ - (1 - δ) * (A t) ^ (1 / (δ - 1)) -
          δ * (r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ +
            (1 / 2 : ℝ) * (δ - 1) *
              ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ) -
          ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ := by
  rw [crraJumpConstHjbOp_ansatz_eq μZ ρ r hδ0 hδ1 μ lam σVec Sigma ψ hA_diff hA_pos hy p hjump]
  have hV_ne : crraJumpValueAnsatz A δ t y ≠ 0 := by
    rw [crraJumpValueAnsatz_apply]
    exact mul_ne_zero hA_pos.ne' (div_ne_zero (Real.rpow_pos_of_pos hy δ).ne' hδ0)
  rw [mul_eq_zero, or_iff_right hV_ne, crraJumpPortfolioDiffObj_apply]
  constructor <;> intro h <;> linarith

/-- Equivalence between the supremum HJB equation over `(c, p) ∈ crraJumpSolventActionSet lam ψ`
and the logarithmic-derivative scalar ODE `\label{Aeq}` (`GPI2.tex:1066-1071`) for `A(t)`:
whenever `A(t) > 0` (ensuring `c*(t) > 0`), `δ < 1`, `δ ≠ 0`, `Σ` is positive semidefinite, and
`p* ∈ ℝ₊^n` satisfies solvency and the first-order portfolio optimality equation, the supremum over
`crraJumpSolventActionSet lam ψ` is attained at `(c*(t), p*)` and the supremum HJB PDE reduces
equivalently to the scalar ODE for `A(t)`. When `lam = 0` or `0 ≤ ψ`, the solvent action set
coincides with the full `crraJumpActionSet n = ℝ₊^{n+1}`. -/
theorem crraJump_sSup_hjb_iff_ode {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) {A : ℝ → ℝ} {t y : ℝ}
    (hA_diff : DifferentiableAt ℝ A t) (hA_pos : 0 < A t) (hy : 0 < y)
    (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hpStar_solv : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hintP : ∀ i : Fin n, 0 < lam i → ∀ q : ℝ, 0 < q → (∀ z : ΩZ, 0 < 1 + q * ψ i z) →
      Integrable (fun z ↦ (1 + q * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, 0 < lam i →
      Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ) :
    deriv (fun s ↦ crraJumpValueAnsatz A δ s y) t - ρ * crraJumpValueAnsatz A δ t y +
        sSup {H_val : ℝ | ∃ a ∈ crraJumpSolventActionSet lam ψ,
          H_val = crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ
            (crraJumpValueAnsatz A δ) t y a.1 a.2} = 0 ↔
      deriv A t / A t =
        ρ - (1 - δ) * (A t) ^ (1 / (δ - 1)) -
          δ * (r + ⟪pStar, μ - r • crraJumpOnes n⟫_ℝ +
            (1 / 2 : ℝ) * (δ - 1) *
              ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ) -
          ∑ i : Fin n, lam i * ∫ z, ((1 + pStar i * ψ i z) ^ δ - 1) ∂μZ := by
  have hcStar_pos : 0 < crraJumpOptimalConsumption A δ t := crraJumpOptimalConsumption_pos hA_pos
  have haStar_mem : (crraJumpOptimalConsumption A δ t, pStar) ∈ crraJumpSolventActionSet lam ψ :=
    ⟨⟨hcStar_pos, hpStar_pos⟩, hpStar_solv⟩
  set H_opt : ℝ :=
    crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ (crraJumpValueAnsatz A δ) t y
      (crraJumpOptimalConsumption A δ t) pStar
  have hpStar_nz : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + pStar i * ψ i z :=
    fun i hli z ↦ (hpStar_solv i (lt_of_le_of_ne (hlam i) (Ne.symm hli)) z).le
  have hmax : IsGreatest
      {H_val : ℝ | ∃ a ∈ crraJumpSolventActionSet lam ψ,
        H_val = crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ
          (crraJumpValueAnsatz A δ) t y a.1 a.2} H_opt := by
    refine ⟨⟨(crraJumpOptimalConsumption A δ t, pStar), haStar_mem, rfl⟩, ?_⟩
    rintro H_val ⟨⟨c, p⟩, ⟨⟨hc_pos, hp_pos⟩, hp_solv⟩, rfl⟩
    have hp_nz : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + p i * ψ i z :=
      fun i hli z ↦ (hp_solv i (lt_of_le_of_ne (hlam i) (Ne.symm hli)) z).le
    have h_opt_eq := crraJumpConstLocalHam_ansatz_eq μZ r hδ0 μ lam σVec Sigma ψ
      (A := A) (t := t) hy hcStar_pos.le pStar hpStar_nz
    have h_p_eq := crraJumpConstLocalHam_ansatz_eq μZ r hδ0 μ lam σVec Sigma ψ
      (A := A) (t := t) hy hc_pos.le p hp_nz
    change _ ≤ H_opt
    rw [h_p_eq, show H_opt = _ from h_opt_eq]
    have hcons_le := crraJumpConsumptionObj_le_at_opt hA_pos hδ0 hδ1 hc_pos
    have hport_le := crraJumpPortfolioObj_le_of_foc_solvent μZ r hδ0 hδ1 μ lam σVec hSigma ψ
      pStar p hlam hfoc hpStar_solv hp_solv
      (fun i hi ↦ hintP i hi (pStar i) (hpStar_pos i) (hpStar_solv i hi))
      (fun i hi ↦ hintP i hi (p i) (hp_pos i) (hp_solv i hi)) hintDeriv
    have hyδ : 0 ≤ y ^ δ := (Real.rpow_pos_of_pos hy δ).le
    exact mul_le_mul_of_nonneg_left
      (add_le_add hcons_le (mul_le_mul_of_nonneg_left hport_le hA_pos.le)) hyδ
  rw [hmax.csSup_eq]
  change crraJumpConstHjbOp μZ ρ r δ μ lam σVec Sigma ψ (crraJumpValueAnsatz A δ) t y
      (crraJumpOptimalConsumption A δ t) pStar = 0 ↔ _
  exact crraJump_hjb_iff_ode μZ ρ r hδ0 hδ1.ne μ lam σVec Sigma ψ hA_diff hA_pos hy pStar hpStar_nz

/-- Special case of `crraJump_sSup_hjb_iff_ode` with zero jump intensity (`lam = 0`), where the
supremum runs over the full `crraJumpActionSet n = ℝ₊^{n+1}`. -/
theorem crraJump_sSup_hjb_iff_ode_of_zero_lam {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) {A : ℝ → ℝ} {t y : ℝ}
    (hA_diff : DifferentiableAt ℝ A t) (hA_pos : 0 < A t) (hy : 0 < y)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ 0 σVec Sigma ψ pStar = 0) :
    deriv (fun s ↦ crraJumpValueAnsatz A δ s y) t - ρ * crraJumpValueAnsatz A δ t y +
        sSup {H_val : ℝ | ∃ a ∈ crraJumpActionSet n,
          H_val = crraJumpConstLocalHam μZ r δ μ 0 σVec Sigma ψ
            (crraJumpValueAnsatz A δ) t y a.1 a.2} = 0 ↔
      deriv A t / A t =
        ρ - (1 - δ) * (A t) ^ (1 / (δ - 1)) -
          δ * (r + ⟪pStar, μ - r • crraJumpOnes n⟫_ℝ +
            (1 / 2 : ℝ) * (δ - 1) *
              ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ) := by
  rw [← crraJumpSolventActionSet_eq_actionSet_of_zero_lam (lam := (0 : EuclideanSpace ℝ (Fin n)))
      rfl ψ]
  simpa using crraJump_sSup_hjb_iff_ode μZ ρ r hδ0 hδ1 μ 0 σVec hSigma ψ hA_diff hA_pos hy
    (fun _ ↦ le_rfl) pStar hpStar_pos (fun _ h ↦ (lt_irrefl 0 h).elim) hfoc
    (fun _ h ↦ (lt_irrefl 0 h).elim) (fun _ h ↦ (lt_irrefl 0 h).elim)

end CrraHjbOde

/-! ### Discounted CRRA reward functional (`\eqref{optinvesst}`) and verification bridge -/

section CrraRewardAndBridge

variable {n : ℕ}

/-- Discounted finite-horizon CRRA expected utility reward functional (`\label{optinvesst}`,
`GPI2.tex:1030, 1040`). -/
def crraJumpReward {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T ρ δ : ℝ)
    (Y c : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, ((∫ s in t..T, Real.exp (-ρ * (s - t)) * crraJumpUtility δ (c s ω * Y s ω)) +
    Real.exp (-ρ * (T - t)) * crraJumpUtility δ (Y T ω)) ∂P

theorem crraJumpReward_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T ρ δ : ℝ)
    (Y c : ℝ → Ω → ℝ) :
    crraJumpReward P T ρ δ Y c = fun t ↦
      ∫ ω, ((∫ s in t..T, Real.exp (-ρ * (s - t)) * crraJumpUtility δ (c s ω * Y s ω)) +
        Real.exp (-ρ * (T - t)) * crraJumpUtility δ (Y T ω)) ∂P := by rfl

@[simp, grind =]
theorem crraJumpReward_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T ρ δ : ℝ)
    (Y c : ℝ → Ω → ℝ) (t : ℝ) : crraJumpReward P T ρ δ Y c t = ∫ ω, ((∫ s in t..T,
      Real.exp (-ρ * (s - t)) * crraJumpUtility δ (c s ω * Y s ω)) +
        Real.exp (-ρ * (T - t)) * crraJumpUtility δ (Y T ω)) ∂P := by rfl

/-- Combined Poisson jump measure `∑ᵢ λᵢ · (i, ·)_# μZ` on `Fin n × ΩZ`. -/
def crraJumpMeasure {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (lam : EuclideanSpace ℝ (Fin n)) : Measure (Fin n × ΩZ) :=
  ∑ i : Fin n, ENNReal.ofReal (lam i) • Measure.map (fun z : ΩZ ↦ (i, z)) μZ

theorem crraJumpMeasure_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (lam : EuclideanSpace ℝ (Fin n)) :
    crraJumpMeasure μZ lam =
      ∑ i : Fin n, ENNReal.ofReal (lam i) • Measure.map (fun z : ΩZ ↦ (i, z)) μZ := by rfl

@[simp]
theorem crraJumpMeasure_zero {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ) :
    crraJumpMeasure μZ (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [crraJumpMeasure]

/-- Discounted CRRA running reward `e^{-ρ t} U(c y)` on `EuclideanSpace ℝ (Fin 1)`. -/
def crraJumpRunReward (ρ δ t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (a : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ := Real.exp (-ρ * t) * crraJumpUtility δ (a.1 * x 0)

theorem crraJumpRunReward_def (ρ δ : ℝ) :
    crraJumpRunReward (n := n) ρ δ = fun t x a ↦
      Real.exp (-ρ * t) * crraJumpUtility δ (a.1 * x 0) := by rfl

@[simp, grind =]
theorem crraJumpRunReward_apply (ρ δ t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    crraJumpRunReward ρ δ t x a = Real.exp (-ρ * t) * crraJumpUtility δ (a.1 * x 0) := by rfl

/-- Discounted CRRA terminal reward `e^{-ρ T} U(y)` on `EuclideanSpace ℝ (Fin 1)`. -/
def crraJumpTermReward (ρ δ T : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-ρ * T) * crraJumpUtility δ (x 0)

theorem crraJumpTermReward_def (ρ δ T : ℝ) :
    crraJumpTermReward ρ δ T = fun x ↦ Real.exp (-ρ * T) * crraJumpUtility δ (x 0) := by rfl

@[simp, grind =]
theorem crraJumpTermReward_apply (ρ δ T : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    crraJumpTermReward ρ δ T x = Real.exp (-ρ * T) * crraJumpUtility δ (x 0) := by rfl

/-- Controlled CRRA wealth drift `y (r + ⟪π, μ - r 1_n⟫ - c) e₀` on `EuclideanSpace ℝ (Fin 1)`. -/
def crraJumpDrift (r : ℝ) (μ : EuclideanSpace ℝ (Fin n)) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 1) :=
  ((r + ⟪a.2, μ - r • crraJumpOnes n⟫_ℝ - a.1) * x 0) • EuclideanSpace.single (0 : Fin 1) 1

theorem crraJumpDrift_def (r : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    crraJumpDrift r μ = fun _t x a ↦
      ((r + ⟪a.2, μ - r • crraJumpOnes n⟫_ℝ - a.1) * x 0) •
        EuclideanSpace.single (0 : Fin 1) 1 := by rfl

@[simp, grind =]
theorem crraJumpDrift_apply (r : ℝ) (μ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : ℝ × EuclideanSpace ℝ (Fin n)) : crraJumpDrift r μ t x a =
      ((r + ⟪a.2, μ - r • crraJumpOnes n⟫_ℝ - a.1) * x 0) • EuclideanSpace.single (0 : Fin 1) 1 :=
  by rfl

/-- Controlled CRRA wealth volatility `1 × n` matrix `y πᵀ σ Σ^{1/2}` on
`EuclideanSpace ℝ (Fin 1)`, where `σ = diag(σ¹, ..., σⁿ)` and `Σ^{1/2} = CFC.sqrt Sigma` is the
PSD matrix square root of the Brownian correlation matrix `Σ`. -/
def crraJumpVol (σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ x 0 * ∑ i : Fin n, a.2 i * (σVec i * CFC.sqrt Sigma i j)

theorem crraJumpVol_def (σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    crraJumpVol σVec Sigma = fun _t x a ↦
      Matrix.of fun _ j ↦ x 0 * ∑ i : Fin n, a.2 i * (σVec i * CFC.sqrt Sigma i j) := by rfl

@[simp, grind =]
theorem crraJumpVol_apply (σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : ℝ × EuclideanSpace ℝ (Fin n))
    (k : Fin 1) (j : Fin n) :
    crraJumpVol σVec Sigma t x a k j =
      x 0 * ∑ i : Fin n, a.2 i * (σVec i * CFC.sqrt Sigma i j) := by rfl

theorem crraJumpVol_zero_sigma (Sigma : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    crraJumpVol (0 : EuclideanSpace ℝ (Fin n)) Sigma t x a = 0 := by
  ext _ _
  simp [crraJumpVol_apply]

/-- Discounted separable CRRA value function Ansatz `e^{-ρ t} A(t) (y ^ δ / δ)`. -/
def crraJumpDiscAnsatz (ρ : ℝ) (A : ℝ → ℝ) (δ : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-ρ * p.1) * crraJumpValueAnsatz A δ p.1 (p.2 0)

theorem crraJumpDiscAnsatz_def (ρ : ℝ) (A : ℝ → ℝ) (δ : ℝ) :
    crraJumpDiscAnsatz ρ A δ = fun p ↦
      Real.exp (-ρ * p.1) * crraJumpValueAnsatz A δ p.1 (p.2 0) := by rfl

@[simp, grind =]
theorem crraJumpDiscAnsatz_apply (ρ : ℝ) (A : ℝ → ℝ) (δ : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    crraJumpDiscAnsatz ρ A δ p =
      Real.exp (-ρ * p.1) * crraJumpValueAnsatz A δ p.1 (p.2 0) := by rfl

private lemma measurable_uncurry_fin {ΩZ : Type*} [MeasurableSpace ΩZ]
    (ψ : Fin n → ΩZ → ℝ) (hψ : ∀ i : Fin n, Measurable (ψ i)) :
    Measurable (fun iz : Fin n × ΩZ ↦ ψ iz.1 iz.2) := by
  intro s hs
  have heq : (fun iz : Fin n × ΩZ ↦ ψ iz.1 iz.2) ⁻¹' s =
      ⋃ i : Fin n, ({i} : Set (Fin n)) ×ˢ (ψ i ⁻¹' s) := by
    ext ⟨i, z⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (MeasurableSet.singleton i).prod ((hψ i) hs)

private lemma jumpCtrlTimeDeriv_crraJumpDiscAnsatz (ρ : ℝ) {A : ℝ → ℝ} (δ : ℝ) {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (x : EuclideanSpace ℝ (Fin 1)) :
    jumpCtrlTimeDeriv (crraJumpDiscAnsatz ρ A δ) t x = Real.exp (-ρ * t) *
      (deriv (fun s ↦ crraJumpValueAnsatz A δ s (x 0)) t -
        ρ * crraJumpValueAnsatz A δ t (x 0)) := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (-ρ * Real.exp (-ρ * t)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ -ρ * s) (-ρ) t := by
      simpa using (hasDerivAt_id' t).const_mul (-ρ)
    convert hmul.exp using 1; ring
  have hval : HasDerivAt (fun s ↦ crraJumpValueAnsatz A δ s (x 0))
      (deriv (fun s ↦ crraJumpValueAnsatz A δ s (x 0)) t) t :=
    (hasDerivAt_crraJumpValueAnsatz_time hA.hasDerivAt (x 0)).differentiableAt.hasDerivAt
  rw [jumpCtrlTimeDeriv_apply]
  have hprod := hexp.mul hval
  have heq : (fun s ↦ crraJumpDiscAnsatz ρ A δ (s, x)) =
      (fun s ↦ Real.exp (-ρ * s)) * fun s ↦ crraJumpValueAnsatz A δ s (x 0) := by
    ext s; simp [crraJumpDiscAnsatz_apply]
  rw [heq, hprod.deriv]
  ring

private lemma jumpCtrlSpaceGrad_crraJumpDiscAnsatz (ρ : ℝ) {A : ℝ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    jumpCtrlSpaceGrad (crraJumpDiscAnsatz ρ A δ) t x =
      (Real.exp (-ρ * t) * deriv (fun w ↦ crraJumpValueAnsatz A δ t w) (x 0)) •
        EuclideanSpace.single (0 : Fin 1) 1 := by
  have hproj_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hval : HasDerivAt (fun w ↦ Real.exp (-ρ * t) * crraJumpValueAnsatz A δ t w)
      (Real.exp (-ρ * t) * deriv (fun w ↦ crraJumpValueAnsatz A δ t w) (x 0)) (x 0) :=
    (hasDerivAt_crraJumpValueAnsatz_wealth A hδ t hx).const_mul _ |>.congr_deriv (by
      rw [deriv_crraJumpValueAnsatz_wealth A hδ t hx])
  rw [jumpCtrlSpaceGrad_apply, gradient]
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ crraJumpDiscAnsatz ρ A δ (t, y)) =
      (fun w ↦ Real.exp (-ρ * t) * crraJumpValueAnsatz A δ t w) ∘ fun y ↦ y 0 := by
    ext y; simp [crraJumpDiscAnsatz_apply]
  rw [hcomp, (hval.comp_hasFDerivAt x hproj_fd).fderiv]
  apply (toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v; simp [EuclideanSpace.inner_single_left]

private lemma jumpCtrlSpaceHessian_crraJumpDiscAnsatz (ρ : ℝ) {A : ℝ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    jumpCtrlSpaceHessian (crraJumpDiscAnsatz ρ A δ) t x 0 0 =
      Real.exp (-ρ * t) * deriv (deriv (fun w ↦ crraJumpValueAnsatz A δ t w)) (x 0) := by
  let g : ℝ → ℝ := fun w ↦ Real.exp (-ρ * t) * crraJumpValueAnsatz A δ t w
  have hg2 : ContDiffAt ℝ 2 g (x 0) :=
    contDiffAt_const.mul (contDiffAt_crraJumpValueAnsatz_wealth A t hx)
  have hproj_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt
  have hproj_fd : ∀ z : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) z =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := fun z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fderiv
  have hproj_fd2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)) x = 0 := by
    rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
        fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) from funext hproj_fd]
    exact fderiv_const_apply _
  have h2 := TauCeti.fderiv_fderiv_comp_apply (f := g)
    (φ := fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hg2 hproj_cd
    (EuclideanSpace.single (0 : Fin 1) 1) (EuclideanSpace.single (0 : Fin 1) 1)
  rw [jumpCtrlSpaceHessian_apply, hessianMatrix_apply]
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ crraJumpDiscAnsatz ρ A δ (t, y)) =
      g ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 := by
    ext y; simp [g, crraJumpDiscAnsatz_apply]
  rw [hcomp, h2, hproj_fd2, zero_apply, zero_apply, ContinuousLinearMap.map_zero, add_zero,
    hproj_fd x, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv]
  have hiter2 : iteratedDeriv 2 g (x 0) =
      Real.exp (-ρ * t) * deriv (deriv (fun w ↦ crraJumpValueAnsatz A δ t w)) (x 0) := by
    have hev : deriv g =ᶠ[𝓝 (x 0)]
        fun w ↦ Real.exp (-ρ * t) * deriv (fun u ↦ crraJumpValueAnsatz A δ t u) w := by
      filter_upwards [Ioi_mem_nhds hx] with w hw
      dsimp only [g]
      rw [deriv_const_mul _ (hasDerivAt_crraJumpValueAnsatz_wealth A hδ t hw).differentiableAt]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_const_mul _
      (hasDerivAt_deriv_crraJumpValueAnsatz_wealth A hδ t hx).differentiableAt]
  simpa [EuclideanSpace.coe_proj, PiLp.single_apply] using hiter2

private lemma jumpCtrlJumpIntegral_crraJumpDiscAnsatz {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (ρ : ℝ) {A : ℝ → ℝ} {δ : ℝ}
    (lam : EuclideanSpace ℝ (Fin n)) (ψ : Fin n → ΩZ → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 ≤ x 0) (c : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (hlam : ∀ i : Fin n, 0 ≤ lam i) (hψ_meas : ∀ i : Fin n, 0 < lam i → Measurable (ψ i))
    (hjump : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 ≤ 1 + p i * ψ i z)
    (hint : ∀ i : Fin n, 0 < lam i → Integrable (fun z ↦ (1 + p i * ψ i z) ^ δ - 1) μZ) :
    jumpCtrlJumpIntegral (crraJumpMeasure μZ lam) (crraJumpAmp ψ)
        (crraJumpDiscAnsatz ρ A δ) t x (c, p) =
      Real.exp (-ρ * t) * ∑ i : Fin n, lam i * ∫ z,
        (crraJumpValueAnsatz A δ t (x 0 * (1 + p i * ψ i z)) -
          crraJumpValueAnsatz A δ t (x 0)) ∂μZ := by
  let ψ' : Fin n → ΩZ → ℝ := fun i z ↦ if 0 < lam i then ψ i z else 0
  have hψ'_meas : ∀ i : Fin n, Measurable (ψ' i) := fun i ↦ by
    dsimp only [ψ']
    split_ifs with hli
    · exact hψ_meas i hli
    · exact measurable_const
  let g : Fin n × ΩZ → ℝ := fun iz ↦
    jumpCtrlJumpDiff (crraJumpAmp ψ) (crraJumpDiscAnsatz ρ A δ) t x iz (c, p)
  let g' : Fin n × ΩZ → ℝ := fun iz ↦
    jumpCtrlJumpDiff (crraJumpAmp ψ') (crraJumpDiscAnsatz ρ A δ) t x iz (c, p)
  have hdiff_eq : ∀ (φ : Fin n → ΩZ → ℝ) (iz : Fin n × ΩZ),
      jumpCtrlJumpDiff (crraJumpAmp φ) (crraJumpDiscAnsatz ρ A δ) t x iz (c, p) =
        Real.exp (-ρ * t) * (A t * ((x 0 * (1 + p iz.1 * φ iz.1 iz.2)) ^ δ / δ) -
          crraJumpValueAnsatz A δ t (x 0)) := fun φ iz ↦ by
    have hx0 : (x + crraJumpAmp φ t x iz (c, p)) 0 = x 0 * (1 + p iz.1 * φ iz.1 iz.2) := by
      simp [crraJumpAmp_apply]; ring
    rw [jumpCtrlJumpDiff_apply, crraJumpDiscAnsatz_apply, crraJumpDiscAnsatz_apply, hx0,
      crraJumpValueAnsatz_apply, crraJumpValueAnsatz_apply]
    ring
  have hg'_meas : Measurable g' := by
    rw [show g' = fun iz : Fin n × ΩZ ↦ Real.exp (-ρ * t) *
        (A t * ((x 0 * (1 + p iz.1 * ψ' iz.1 iz.2)) ^ δ / δ) -
          crraJumpValueAnsatz A δ t (x 0)) from funext (hdiff_eq ψ')]
    have hp_m : Measurable (fun iz : Fin n × ΩZ ↦ p iz.1) :=
      measurable_from_top.comp measurable_fst
    exact measurable_const.mul ((measurable_const.mul (((measurable_const.mul
      (measurable_const.add (hp_m.mul (measurable_uncurry_fin ψ' hψ'_meas)))).pow_const
      δ).div_const δ)).sub measurable_const)
  have hg_eq : ∀ iz : Fin n × ΩZ, g iz = Real.exp (-ρ * t) *
      (A t * ((x 0 * (1 + p iz.1 * ψ iz.1 iz.2)) ^ δ / δ) -
        crraJumpValueAnsatz A δ t (x 0)) := hdiff_eq ψ
  have hg_ae : ∀ i : Fin n, 0 < lam i →
      g =ᵐ[Measure.map (fun z : ΩZ ↦ (i, z)) μZ] g' := by
    intro i hli_pos
    have hφ : Measurable (fun z : ΩZ ↦ (i, z)) := measurable_const.prodMk measurable_id
    have hfst : ∀ᵐ iz : Fin n × ΩZ ∂Measure.map (fun z : ΩZ ↦ (i, z)) μZ, iz.1 = i :=
      (ae_map_iff hφ.aemeasurable
        (show MeasurableSet {iz : Fin n × ΩZ | iz.1 = i} from
          measurable_fst (MeasurableSet.singleton i))).2 (.of_forall fun _ ↦ rfl)
    filter_upwards [hfst] with iz hiz
    have hψ_eq : ψ' iz.1 iz.2 = ψ iz.1 iz.2 := by
      rw [hiz]
      simp [ψ', hli_pos]
    dsimp only [g, g']
    rw [hdiff_eq ψ, hdiff_eq ψ', hψ_eq]
  have hgi_eq : ∀ i : Fin n, 0 < lam i → (fun z : ΩZ ↦ g' (i, z)) = fun z ↦ g (i, z) := by
    intro i hli_pos
    ext z
    have hψ_eq : ψ' i z = ψ i z := by simp [ψ', hli_pos]
    dsimp only [g, g']
    rw [hdiff_eq ψ, hdiff_eq ψ', hψ_eq]
  have hint_comp : ∀ i : Fin n, Integrable g
      (ENNReal.ofReal (lam i) • Measure.map (fun z : ΩZ ↦ (i, z)) μZ) := by
    intro i
    rcases eq_or_lt_of_le (hlam i) with hli0 | hli_pos
    · rw [← hli0, ENNReal.ofReal_zero, zero_smul]
      exact integrable_zero_measure
    · have hgi : Integrable (fun z ↦ g (i, z)) μZ := by
        have hpt : (fun z ↦ g (i, z)) = fun z ↦ Real.exp (-ρ * t) *
            (crraJumpValueAnsatz A δ t (x 0) * ((1 + p i * ψ i z) ^ δ - 1)) := by
          ext z; rw [hg_eq (i, z), ← crraJumpValueAnsatz_apply,
            crraJumpValueAnsatz_jumpDiff A δ t hx (hjump i hli_pos z)]
        rw [hpt]; exact ((hint i hli_pos).const_mul _).const_mul _
      have hgi' : Integrable (fun z ↦ g' (i, z)) μZ := by rwa [hgi_eq i hli_pos]
      have hg'map : Integrable g' (Measure.map (fun z : ΩZ ↦ (i, z)) μZ) :=
        (integrable_map_measure hg'_meas.aestronglyMeasurable
          (measurable_const.prodMk measurable_id).aemeasurable).2 hgi'
      exact ((integrable_congr (hg_ae i hli_pos)).2 hg'map).smul_measure ENNReal.ofReal_ne_top
  rw [jumpCtrlJumpIntegral_apply, crraJumpMeasure_def]
  change (∫ iz, g iz ∂∑ i : Fin n, ENNReal.ofReal (lam i) •
    Measure.map (fun z : ΩZ ↦ (i, z)) μZ) = _
  rw [integral_finsetSum_measure (fun i _ ↦ hint_comp i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hlam i) with hli0 | hli_pos
  · simp [← hli0]
  · have hφ : Measurable (fun z : ΩZ ↦ (i, z)) := measurable_const.prodMk measurable_id
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hlam i), smul_eq_mul,
      integral_congr_ae (hg_ae i hli_pos),
      integral_map hφ.aemeasurable hg'_meas.aestronglyMeasurable, hgi_eq i hli_pos]
    have heq : (fun z ↦ g (i, z)) = fun z ↦ Real.exp (-ρ * t) *
        (crraJumpValueAnsatz A δ t (x 0 * (1 + p i * ψ i z)) -
          crraJumpValueAnsatz A δ t (x 0)) := by
      ext z; rw [hg_eq (i, z), ← crraJumpValueAnsatz_apply]
    rw [heq, integral_const_mul]; ring

private lemma crraJumpVol_mul_transpose_entry (σVec : EuclideanSpace ℝ (Fin n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (c : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (crraJumpVol σVec Sigma t x (c, p) * (crraJumpVol σVec Sigma t x (c, p))ᵀ) 0 0 =
      ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ * (x 0) ^ 2 := by
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Sigma
  have hsqrt : S * Sᵀ = Sigma := hSigma.sqrt_mul_transpose_sqrt
  have hinner : ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ =
      ∑ i : Fin n, ∑ k : Fin n, p i * (σVec i * Sigma i k * σVec k) * p k := by
    simp only [PiLp.inner_apply, crraJumpMatVec_apply, Matrix.mulVec, dotProduct,
      crraJumpCovMatrix_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Matrix.mul_apply, hinner, Finset.sum_mul]
  simp only [crraJumpVol_apply, Matrix.transpose_apply]
  change (∑ j : Fin n, (x 0 * ∑ i : Fin n, p i * (σVec i * S i j)) *
      (x 0 * ∑ k : Fin n, p k * (σVec k * S k j))) = _
  have hstep1 :
      (∑ j : Fin n, (x 0 * ∑ i : Fin n, p i * (σVec i * S i j)) *
        (x 0 * ∑ k : Fin n, p k * (σVec k * S k j))) =
      ∑ i : Fin n, ∑ k : Fin n,
        (∑ j : Fin n, S i j * Sᵀ j k) * (p i * σVec i * σVec k * p k * (x 0) ^ 2) := by
    calc
      (∑ j : Fin n, (x 0 * ∑ i : Fin n, p i * (σVec i * S i j)) *
          (x 0 * ∑ k : Fin n, p k * (σVec k * S k j))) =
        ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
          (S i j * Sᵀ j k) * (p i * σVec i * σVec k * p k * (x 0) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.transpose_apply]
        ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (S i j * Sᵀ j k) * (p i * σVec i * σVec k * p k * (x 0) ^ 2) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (S i j * Sᵀ j k) * (p i * σVec i * σVec k * p k * (x 0) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin n,
          (∑ j : Fin n, S i j * Sᵀ j k) * (p i * σVec i * σVec k * p k * (x 0) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
  rw [hstep1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul_ik : (∑ j : Fin n, S i j * Sᵀ j k) = Sigma i k := by
    rw [← Matrix.mul_apply, hsqrt]
  rw [hmul_ik]
  ring

/-- Exact relation between `Verification.lean`'s Hamiltonian on `crraJumpDiscAnsatz` and
`crraJumpConstLocalHam` on `crraJumpValueAnsatz` for any `δ ≠ 0` and PSD `Σ`. -/
theorem jumpCtrlHamiltonian_crraJumpDiscAnsatz {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) {A : ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ crraJumpDomain) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (hψ_meas : ∀ i : Fin n, 0 < lam i → Measurable (ψ i))
    (hjump : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 ≤ 1 + p i * ψ i z)
    (hint : ∀ i : Fin n, 0 < lam i → Integrable (fun z ↦ (1 + p i * ψ i z) ^ δ - 1) μZ) :
    jumpCtrlHamiltonian (crraJumpMeasure μZ lam) (crraJumpRunReward ρ δ) (crraJumpDrift r μ)
        (crraJumpVol σVec Sigma) (fun _ _ _ ↦ (1 : ℝ)) (crraJumpAmp ψ)
        (crraJumpDiscAnsatz ρ A δ) t x (c, p) =
      Real.exp (-ρ * t) * crraJumpConstLocalHam μZ r δ μ lam σVec Sigma ψ
        (crraJumpValueAnsatz A δ) t (x 0) c p := by
  have hx0 : 0 < x 0 := hx
  have htr : Matrix.trace ((crraJumpVol σVec Sigma t x (c, p) *
      (crraJumpVol σVec Sigma t x (c, p))ᵀ) *
      jumpCtrlSpaceHessian (crraJumpDiscAnsatz ρ A δ) t x) =
      Real.exp (-ρ * t) * (⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ * (x 0) ^ 2 *
        deriv (deriv (fun w ↦ crraJumpValueAnsatz A δ t w)) (x 0)) := by
    rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one,
      crraJumpVol_mul_transpose_entry σVec hSigma t x c p,
      jumpCtrlSpaceHessian_crraJumpDiscAnsatz ρ hδ0 t hx0]
    ring
  rw [jumpCtrlHamiltonian_apply, jumpCtrlDiffusionOp_apply,
    jumpCtrlSpaceGrad_crraJumpDiscAnsatz ρ hδ0 t hx0, htr,
    jumpCtrlJumpIntegral_crraJumpDiscAnsatz μZ ρ lam ψ t hx0.le c p hlam hψ_meas hjump hint]
  simp only [crraJumpRunReward_apply, crraJumpUtility_apply, crraJumpDrift_apply,
    inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
    conj_trivial, one_mul, ite_true, crraJumpConstLocalHam_apply]
  ring

private lemma jumpCtrlHamiltonian_crraJumpDiscAnsatz_le_opt {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) {A : ℝ → ℝ} {t : ℝ} (hApos : 0 < A t)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ crraJumpDomain)
    (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hpStar_solv : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hψ_meas : ∀ i : Fin n, 0 < lam i → Measurable (ψ i))
    (hintP : ∀ i : Fin n, 0 < lam i → ∀ q : ℝ, 0 < q → (∀ z : ΩZ, 0 < 1 + q * ψ i z) →
      Integrable (fun z ↦ (1 + q * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, 0 < lam i →
      Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ)
    {a : ℝ × EuclideanSpace ℝ (Fin n)} (ha : a ∈ crraJumpSolventActionSet lam ψ) :
    jumpCtrlHamiltonian (crraJumpMeasure μZ lam) (crraJumpRunReward ρ δ) (crraJumpDrift r μ)
      (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) (crraJumpDiscAnsatz ρ A δ)
      t x a ≤
    jumpCtrlHamiltonian (crraJumpMeasure μZ lam) (crraJumpRunReward ρ δ) (crraJumpDrift r μ)
      (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) (crraJumpDiscAnsatz ρ A δ)
      t x (crraJumpOptimalConsumption A δ t, pStar) := by
  rcases a with ⟨c, p⟩
  rcases ha with ⟨⟨hc_pos, hp_pos⟩, hp_solv⟩
  have hcStar_pos : 0 < crraJumpOptimalConsumption A δ t := crraJumpOptimalConsumption_pos hApos
  have hpStar_nz : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + pStar i * ψ i z :=
    fun i hli z ↦ (hpStar_solv i (lt_of_le_of_ne (hlam i) (Ne.symm hli)) z).le
  have hp_nz : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + p i * ψ i z :=
    fun i hli z ↦ (hp_solv i (lt_of_le_of_ne (hlam i) (Ne.symm hli)) z).le
  rw [jumpCtrlHamiltonian_crraJumpDiscAnsatz μZ ρ r hδ0 μ lam σVec hSigma ψ hx c p hlam
      hψ_meas (fun i hi z ↦ (hp_solv i hi z).le)
      (fun i hi ↦ hintP i hi (p i) (hp_pos i) (hp_solv i hi)),
    jumpCtrlHamiltonian_crraJumpDiscAnsatz μZ ρ r hδ0 μ lam σVec hSigma ψ hx
      (crraJumpOptimalConsumption A δ t) pStar hlam hψ_meas
      (fun i hi z ↦ (hpStar_solv i hi z).le)
      (fun i hi ↦ hintP i hi (pStar i) (hpStar_pos i) (hpStar_solv i hi)),
    crraJumpConstLocalHam_ansatz_eq μZ r hδ0 μ lam σVec Sigma ψ hx hc_pos.le p hp_nz,
    crraJumpConstLocalHam_ansatz_eq μZ r hδ0 μ lam σVec Sigma ψ hx hcStar_pos.le pStar
      hpStar_nz]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (crraJumpConsumptionObj_le_at_opt hApos hδ0 hδ1 hc_pos)
    (mul_le_mul_of_nonneg_left (crraJumpPortfolioObj_le_of_foc_solvent μZ r hδ0 hδ1 μ lam σVec
      hSigma ψ pStar p hlam hfoc hpStar_solv hp_solv
      (fun i hi ↦ hintP i hi (pStar i) (hpStar_pos i) (hpStar_solv i hi))
      (fun i hi ↦ hintP i hi (p i) (hp_pos i) (hp_solv i hi)) hintDeriv) hApos.le))
    (Real.rpow_pos_of_pos hx δ).le) (Real.exp_pos _).le

/-- Classical HJB solution theorem embedding the constant-coefficient CRRA consumption-investment
problem into `IsJumpCtrlHJBSolution` on `[0, T) × crraJumpDomain` with solvent action set
`crraJumpSolventActionSet lam ψ`, valid for all `δ < 1`, `δ ≠ 0`, PSD `Σ`, and `0 < A t`.
When `lam = 0` or `0 ≤ ψ`, `crraJumpSolventActionSet lam ψ = crraJumpActionSet n`. -/
theorem isJumpCtrlHJBSolution_crraJumpDiscAnsatz {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) (A : ℝ → ℝ)
    (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (hA : ∀ t ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ A t ∧ 0 < A t) (hAT : A T = 1)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hpStar_solv : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hψ_meas : ∀ i : Fin n, 0 < lam i → Measurable (ψ i))
    (hintP : ∀ i : Fin n, 0 < lam i → ∀ q : ℝ, 0 < q → (∀ z : ΩZ, 0 < 1 + q * ψ i z) →
      Integrable (fun z ↦ (1 + q * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, 0 < lam i →
      Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ)
    (hode : ∀ t ∈ Set.Ico (0 : ℝ) T, deriv A t / A t = ρ - (1 - δ) * (A t) ^ (1 / (δ - 1)) -
      δ * (r + ⟪pStar, μ - r • crraJumpOnes n⟫_ℝ +
        (1 / 2 : ℝ) * (δ - 1) *
          ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ) -
      ∑ i : Fin n, lam i * ∫ z, ((1 + pStar i * ψ i z) ^ δ - 1) ∂μZ) :
    IsJumpCtrlHJBSolution (crraJumpMeasure μZ lam) T crraJumpDomain
      (crraJumpSolventActionSet lam ψ) (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
      (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ)
      (crraJumpDiscAnsatz ρ A δ) := by
  have hpStar_nz : ∀ i : Fin n, lam i ≠ 0 → ∀ z : ΩZ, 0 ≤ 1 + pStar i * ψ i z :=
    fun i hli z ↦ (hpStar_solv i (lt_of_le_of_ne (hlam i) (Ne.symm hli)) z).le
  refine (isJumpCtrlHJBSolution_iff ..).2 ⟨⟨((1 : ℝ), pStar), ⟨⟨zero_lt_one, hpStar_pos⟩,
      hpStar_solv⟩⟩, fun t ht x hx ↦ ?_, fun x _ ↦ by
      simp [crraJumpDiscAnsatz_apply, crraJumpValueAnsatz_apply, crraJumpTermReward_apply, hAT]⟩
  have ⟨hAd, hApos⟩ := hA t ht
  have haStar_mem : (crraJumpOptimalConsumption A δ t, pStar) ∈ crraJumpSolventActionSet lam ψ :=
    ⟨⟨crraJumpOptimalConsumption_pos hApos, hpStar_pos⟩, hpStar_solv⟩
  have hmax : ∀ a ∈ crraJumpSolventActionSet lam ψ,
      jumpCtrlHamiltonian (crraJumpMeasure μZ lam) (crraJumpRunReward ρ δ) (crraJumpDrift r μ)
        (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) (crraJumpDiscAnsatz ρ A δ)
        t x a ≤
      jumpCtrlHamiltonian (crraJumpMeasure μZ lam) (crraJumpRunReward ρ δ) (crraJumpDrift r μ)
        (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) (crraJumpDiscAnsatz ρ A δ)
        t x (crraJumpOptimalConsumption A δ t, pStar) := fun _ ha ↦
    jumpCtrlHamiltonian_crraJumpDiscAnsatz_le_opt μZ ρ r hδ0 hδ1 μ lam σVec hSigma ψ hApos hx
      hlam pStar hpStar_pos hpStar_solv hfoc hψ_meas hintP hintDeriv ha
  refine ⟨bddAbove_jumpCtrlHamiltonian_of_isMax _ _ _ _ _ _ _ t x hmax, ?_⟩
  rw [← jumpCtrlHamiltonian_eq_sSup_of_isMax _ _ _ _ _ _ _ t x haStar_mem hmax,
    jumpCtrlTimeDeriv_crraJumpDiscAnsatz ρ δ hAd x,
    jumpCtrlHamiltonian_crraJumpDiscAnsatz μZ ρ r hδ0 μ lam σVec hSigma ψ hx
      (crraJumpOptimalConsumption A δ t) pStar hlam hψ_meas
      (fun i hi z ↦ (hpStar_solv i hi z).le)
      (fun i hi ↦ hintP i hi (pStar i) (hpStar_pos i) (hpStar_solv i hi)),
    ← mul_add]
  have hconst0 : crraJumpConstHjbOp μZ ρ r δ μ lam σVec Sigma ψ (crraJumpValueAnsatz A δ) t (x 0)
      (crraJumpOptimalConsumption A δ t) pStar = 0 :=
    (crraJump_hjb_iff_ode μZ ρ r hδ0 hδ1.ne μ lam σVec Sigma ψ hAd hApos hx pStar
      hpStar_nz).2 (hode t ht)
  rw [crraJumpConstHjbOp_apply] at hconst0
  rw [hconst0, mul_zero]

/-- Exact scaling bridge between the discounted CRRA reward `crraJumpReward` and
`Defs.lean`'s `jumpCtrlProcessReward` with `crraJumpRunReward` / `crraJumpTermReward`. -/
theorem crraJumpReward_eq_exp_mul_jumpCtrlProcessReward {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T ρ δ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin 1)) (c : ℝ → Ω → ℝ)
    (π : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    crraJumpReward P T ρ δ (fun s ω ↦ X s ω 0) c t =
      Real.exp (ρ * t) * jumpCtrlProcessReward P T (crraJumpRunReward ρ δ)
        (crraJumpTermReward ρ δ T) X (fun s ω ↦ (c s ω, π s ω)) t := by
  rw [crraJumpReward_apply, jumpCtrlProcessReward_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [crraJumpRunReward_apply, crraJumpTermReward_apply]
  have h1 : (fun s ↦ Real.exp (-ρ * (s - t)) * crraJumpUtility δ (c s ω * X s ω 0)) =
      fun s ↦ Real.exp (ρ * t) * (Real.exp (-ρ * s) * crraJumpUtility δ (c s ω * X s ω 0)) := by
    ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : Real.exp (-ρ * (T - t)) = Real.exp (ρ * t) * Real.exp (-ρ * T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, intervalIntegral.integral_const_mul, mul_assoc, ← mul_add]

/-- Finite-horizon CRRA verification theorem proved via `jumpCtrl_verification_of_mem_domain`:
when `δ < 1`, `δ ≠ 0`, `Σ` is positive semidefinite, `A` solves the scalar ODE `\label{Aeq}` on
`[0, T)` with `0 < A t` and `A(T) = 1`, `p* ∈ ℝ₊^n` satisfies solvency and
`crraJumpPortfolioFocVec = 0`, and `XHat` is admissible on `𝒟` containing `crraJumpDiscAnsatz`
with action set `crraJumpSolventActionSet lam ψ`, the feedback policy `(c*(·), p*)` attains
`crraJumpValueAnsatz A δ t (x 0)` and dominates every admissible pair. When `lam = 0` or `0 ≤ ψ`,
the solvent action set equals the full `crraJumpActionSet n = ℝ₊^{n+1}`. -/
theorem crraJump_verification_theorem {ΩZ Ω : Type*} [MeasurableSpace ΩZ] [MeasurableSpace Ω]
    {P : Measure Ω} (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) (A : ℝ → ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)}
    (hvD : crraJumpDiscAnsatz ρ A δ ∈ 𝒟) (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (hA : ∀ t ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ A t ∧ 0 < A t) (hAT : A T = 1)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hpStar_solv : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hψ_meas : ∀ i : Fin n, 0 < lam i → Measurable (ψ i))
    (hintP : ∀ i : Fin n, 0 < lam i → ∀ q : ℝ, 0 < q → (∀ z : ΩZ, 0 < 1 + q * ψ i z) →
      Integrable (fun z ↦ (1 + q * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, 0 < lam i →
      Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ)
    (hode : ∀ t ∈ Set.Ico (0 : ℝ) T, deriv A t / A t = ρ - (1 - δ) * (A t) ^ (1 / (δ - 1)) -
      δ * (r + ⟪pStar, μ - r • crraJumpOnes n⟫_ℝ +
        (1 / 2 : ℝ) * (δ - 1) *
          ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ) -
      ∑ i : Fin n, lam i * ∫ z, ((1 + pStar i * ψ i z) ^ δ - 1) ∂μZ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin 1)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hAdmHat : IsAdmissibleJumpControl P (crraJumpMeasure μZ lam) T crraJumpDomain
      (crraJumpSolventActionSet lam ψ) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
      (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (crraJumpOptimalConsumption A δ s, pStar)) t x) :
    crraJumpReward P T ρ δ (fun s ω ↦ XHat s ω 0)
        (fun s _ ↦ crraJumpOptimalConsumption A δ s) t = crraJumpValueAnsatz A δ t (x 0) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin 1)) (c : ℝ → Ω → ℝ)
        (π : ℝ → Ω → EuclideanSpace ℝ (Fin n)),
      IsAdmissibleJumpControl P (crraJumpMeasure μZ lam) T crraJumpDomain
        (crraJumpSolventActionSet lam ψ) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) X
        (fun s ω ↦ (c s ω, π s ω)) t x →
      crraJumpReward P T ρ δ (fun s ω ↦ X s ω 0) c t ≤ crraJumpValueAnsatz A δ t (x 0)) ∧
    crraJumpValueAnsatz A δ t (x 0) = Real.exp (ρ * t) *
      jumpCtrlValueFunction P (crraJumpMeasure μZ lam) T crraJumpDomain
        (crraJumpSolventActionSet lam ψ) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) t x := by
  have hhjb := isJumpCtrlHJBSolution_crraJumpDiscAnsatz μZ T ρ r hδ0 hδ1 μ lam σVec hSigma ψ A
    hlam hA hAT pStar hpStar_pos hpStar_solv hfoc hψ_meas hintP hintDeriv hode
  obtain ⟨hAtt, hOpt, hVal⟩ := jumpCtrl_verification_of_mem_domain hvD hhjb
    (fun s hs _ _ ↦ ⟨⟨crraJumpOptimalConsumption_pos (hA s hs).2, hpStar_pos⟩, hpStar_solv⟩)
    (fun s hs _ hy _ ha ↦ jumpCtrlHamiltonian_crraJumpDiscAnsatz_le_opt μZ ρ r hδ0 hδ1 μ lam σVec
      hSigma ψ (hA s hs).2 hy hlam pStar hpStar_pos hpStar_solv hfoc hψ_meas hintP hintDeriv ha)
    ht hAdmHat
  have hcancel : ∀ z : ℝ, Real.exp (ρ * t) * (Real.exp (-ρ * t) * z) = z := fun z ↦ by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨?_, fun X c π hAdm ↦ ?_, by rw [← hVal, crraJumpDiscAnsatz_apply, hcancel]⟩
  · rw [jumpCtrlPolicyReward_apply] at hAtt
    rw [crraJumpReward_eq_exp_mul_jumpCtrlProcessReward _ _ _ _ _ _ (fun _ _ ↦ pStar),
      jumpCtrlProcessReward_apply, hAtt, crraJumpDiscAnsatz_apply, hcancel]
  · rw [crraJumpReward_eq_exp_mul_jumpCtrlProcessReward P T ρ δ X c π t]
    have hle := mul_le_mul_of_nonneg_left (hOpt X (fun s ω ↦ (c s ω, π s ω)) hAdm)
      (Real.exp_pos (ρ * t)).le
    rwa [crraJumpDiscAnsatz_apply, hcancel] at hle

/-- Corollary of `isJumpCtrlHJBSolution_crraJumpDiscAnsatz` for zero jump intensity (`lam = 0`),
where the HJB solution holds over the full `crraJumpActionSet n = ℝ₊^{n+1}`. -/
theorem isJumpCtrlHJBSolution_crraJumpDiscAnsatz_of_zero_lam {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ t ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ A t ∧ 0 < A t) (hAT : A T = 1)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ 0 σVec Sigma ψ pStar = 0)
    (hode : ∀ t ∈ Set.Ico (0 : ℝ) T, deriv A t / A t = ρ - (1 - δ) * (A t) ^ (1 / (δ - 1)) -
      δ * (r + ⟪pStar, μ - r • crraJumpOnes n⟫_ℝ +
        (1 / 2 : ℝ) * (δ - 1) *
          ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ)) :
    IsJumpCtrlHJBSolution (crraJumpMeasure μZ 0) T crraJumpDomain (crraJumpActionSet n)
      (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T) (crraJumpDrift r μ)
      (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) (crraJumpDiscAnsatz ρ A δ) := by
  rw [← crraJumpSolventActionSet_eq_actionSet_of_zero_lam (lam := (0 : EuclideanSpace ℝ (Fin n)))
      rfl ψ]
  exact isJumpCtrlHJBSolution_crraJumpDiscAnsatz μZ T ρ r hδ0 hδ1 μ 0 σVec hSigma ψ A
    (fun _ ↦ le_rfl) hA hAT pStar hpStar_pos (fun _ h ↦ (lt_irrefl 0 h).elim) hfoc
    (fun _ h ↦ (lt_irrefl 0 h).elim) (fun _ h ↦ (lt_irrefl 0 h).elim)
    (fun _ h ↦ (lt_irrefl 0 h).elim) (fun t ht ↦ by simpa using hode t ht)

/-- Corollary of `crraJump_verification_theorem` for zero jump intensity (`lam = 0`), where the
verification theorem holds over the full `crraJumpActionSet n = ℝ₊^{n+1}` without jump
measurability or integrability assumptions. -/
theorem crraJump_verification_theorem_of_zero_lam {ΩZ Ω : Type*} [MeasurableSpace ΩZ]
    [MeasurableSpace Ω] {P : Measure Ω} (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ1 : δ < 1) (μ σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) (A : ℝ → ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)} (hvD : crraJumpDiscAnsatz ρ A δ ∈ 𝒟)
    (hA : ∀ t ∈ Set.Ico (0 : ℝ) T, DifferentiableAt ℝ A t ∧ 0 < A t) (hAT : A T = 1)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ 0 σVec Sigma ψ pStar = 0)
    (hode : ∀ t ∈ Set.Ico (0 : ℝ) T, deriv A t / A t = ρ - (1 - δ) * (A t) ^ (1 / (δ - 1)) -
      δ * (r + ⟪pStar, μ - r • crraJumpOnes n⟫_ℝ +
        (1 / 2 : ℝ) * (δ - 1) *
          ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin 1)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hAdmHat : IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) T crraJumpDomain
      (crraJumpActionSet n) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
      (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (crraJumpOptimalConsumption A δ s, pStar)) t x) :
    crraJumpReward P T ρ δ (fun s ω ↦ XHat s ω 0)
        (fun s _ ↦ crraJumpOptimalConsumption A δ s) t = crraJumpValueAnsatz A δ t (x 0) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin 1)) (c : ℝ → Ω → ℝ)
        (π : ℝ → Ω → EuclideanSpace ℝ (Fin n)),
      IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) T crraJumpDomain
        (crraJumpActionSet n) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) X
        (fun s ω ↦ (c s ω, π s ω)) t x →
      crraJumpReward P T ρ δ (fun s ω ↦ X s ω 0) c t ≤ crraJumpValueAnsatz A δ t (x 0)) ∧
    crraJumpValueAnsatz A δ t (x 0) = Real.exp (ρ * t) *
      jumpCtrlValueFunction P (crraJumpMeasure μZ 0) T crraJumpDomain
        (crraJumpActionSet n) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) t x := by
  rw [← crraJumpSolventActionSet_eq_actionSet_of_zero_lam (lam := (0 : EuclideanSpace ℝ (Fin n)))
      rfl ψ] at hAdmHat ⊢
  exact crraJump_verification_theorem μZ T ρ r hδ0 hδ1 μ 0 σVec hSigma ψ A hvD
    (fun _ ↦ le_rfl) hA hAT pStar hpStar_pos (fun _ h ↦ (lt_irrefl 0 h).elim) hfoc
    (fun _ h ↦ (lt_irrefl 0 h).elim) (fun _ h ↦ (lt_irrefl 0 h).elim)
    (fun _ h ↦ (lt_irrefl 0 h).elim) (fun s hs ↦ by simpa using hode s hs) ht hAdmHat

end CrraRewardAndBridge

end Papers.arxiv_2505_15602

end
