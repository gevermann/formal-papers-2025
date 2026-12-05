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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Optimal Consumption-Investment with Jumps: Constant-Coefficient CRRA Formulation

Formalization of the constant-coefficient CRRA optimal consumption-investment utility, separable
value Ansatz, covariance structure `σ Σ σᵀ` (`σ = diag(σ¹, ..., σⁿ)` and PSD correlation matrix
`Σ`), and first-order concavity optimality theory from Section 5.2 and
Appendix D.1 of Patrick Cheridito, Jean-Loup Dupret, and
Donatien Hainaut, *"Deep Learning for Continuous-Time Stochastic Control with Jumps"*
(`arXiv:2505.15602v3`), proved under standard Lean axioms.

Following Appendix D.1 (`GPI2.tex:1037`), CRRA utility has relative risk aversion `γ > 0`, `γ ≠ 1`
and power exponent `δ = 1 - γ < 1`, `δ ≠ 0`, covering both `0 < δ < 1` and `δ < 0`. The HJB
operator, ODE equivalence, discounted reward functional, solvent action-set guard, and verification
bridge live in `Papers.arxiv_2505_15602.ConsumptionInvestmentHjb`. The closed-form `n = 1`
verification witness lives in `Papers.arxiv_2505_15602.CrraDemo`, the general closed-form ODE
solution and 1D portfolio FOC uniqueness live in `Papers.arxiv_2505_15602.CrraClosedForm`, and
the `(2n + 2)`-dimensional Heston–CIR–jump extension lives in
`Papers.arxiv_2505_15602.StochasticFactorCrra`.

## Main declarations

* Constant-coefficient CRRA utility and separable value Ansatz: `crraJumpUtility`,
  `crraJumpValueAnsatz`, `crraJumpValueAnsatz_terminal_iff`, `deriv_crraJumpValueAnsatz_time`,
  `deriv_crraJumpValueAnsatz_wealth`, `deriv_deriv_crraJumpValueAnsatz_wealth`,
  `contDiffAt_crraJumpValueAnsatz_wealth`, `crraJumpValueAnsatz_jumpDiff`,
  `one_add_mul_exp_sub_one_pos`.
* Consumption optimization on `c > 0` for `δ < 1`, `δ ≠ 0`: `crraJumpConsumptionObj`,
  `crraJumpOptimalConsumption`, `crraJumpOptimalConsumption_pos`,
  `crraJumpOptimalConsumption_mem_Ioo`, `crraJumpConsumptionObj_le_at_opt`,
  `crraJumpConsumptionObj_lt_at_opt`.
* Asset volatility / correlation covariance matrix `σ Σ σᵀ`: `crraJumpOnes`, `crraJumpMatVec`,
  `crraJumpCovMatrix`, `crraJumpCovMatrix_posSemidef`, `inner_crraJumpMatVec_cov_symm`,
  `inner_crraJumpMatVec_cov_nonneg`.
* Portfolio global concavity maximization for `δ < 1`, `δ ≠ 0` and PSD `Σ`:
  `crraJumpPortfolioDiffObj`, `crraJumpPortfolioObj`, `crraJumpPortfolioDiffObj_add_smul`,
  `hasDerivAt_crraJumpPortfolioDiffObj_dir`, `crraJumpPortfolioDiffObj_concave_step`,
  `crraJumpJumpIntegrand_le_tangent`, `crraJumpPortfolioFocVec`, `crraJump_portfolio_foc`,
  `crraJumpPortfolioObj_le_of_foc_solvent`, `crraJumpPortfolioObj_le_of_foc`.
* Literal Appendix D.1 (`\label{optcv}`, `GPI2.tex:1062`) global-sum FOC counterexample:
  `crraJumpPortfolioFocLiteral`, `crraJumpPortfolioFocLiteral_ne_zero_of_foc`,
  `crraJumpPortfolioFocLiteral_counterexample`.

## Source correspondence

* `GPI2.tex`:
  * Section 5.2 (`\label{exo2}`, lines 676–725) & Appendix D.1 (`\label{optcv}`, lines
    1004–1127): CRRA utility, separable Ansatz, covariance matrix `σ Σ σᵀ`,
    consumption optimality `\eqref{Ceq}`, and portfolio FOC optimality (with HJB/ODE/verification
    in `ConsumptionInvestmentHjb.lean`).

## Formalization notes

* Appendix D.1 (`\label{optcv}`, `GPI2.tex:1062`, `arXiv:2505.15602v3`): prints the jump
  first-order term as a scalar sum `∑_{i=1}^n λ^i 𝔼[...]` added to
  `(μ - r)^⊤ + σ Σ σ^⊤ π^* (δ - 1)`, which mixes vector orientation and applies the sum of all
  `n` assets to every coordinate. Disproved for `n = 2` in
  `crraJumpPortfolioFocLiteral_counterexample`; repaired coordinatewise in
  `crraJumpPortfolioFocVec`.
* Appendix D.1 (`\label{optcv}`, `GPI2.tex:1036`, `arXiv:2505.15602v3`): taking the literal action
  set `A = ℝ₊^{n+1}` with log-normal jumps `ψᵢ(z) = exp z - 1` allows `πᵢ > 1`, where negative
  jumps make `1 + πᵢ (exp z - 1) < 0` and exit the positive-wealth domain `D = ℝ₊`; see
  `crraJumpActionSet_exit_domain_counterexample` and the solvency guard
  `crraJumpSolventActionSet` in `Papers.arxiv_2505_15602.ConsumptionInvestmentHjb`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix RealInnerProductSpace

/-! ### Constant-coefficient CRRA consumption-investment with jumps -/

section CrraConstant

variable {n : ℕ}

/-- CRRA power utility function `U(c) = c ^ δ / δ` for relative risk aversion `γ > 0`, `γ ≠ 1`
and power exponent `δ = 1 - γ < 1`, `δ ≠ 0`. -/
def crraJumpUtility (δ c : ℝ) : ℝ := c ^ δ / δ

theorem crraJumpUtility_def (δ : ℝ) : crraJumpUtility δ = fun c ↦ c ^ δ / δ := by rfl

@[simp, grind =]
theorem crraJumpUtility_apply (δ c : ℝ) : crraJumpUtility δ c = c ^ δ / δ := by rfl

/-- Separable CRRA value function Ansatz `V(t, y) = A(t) (y ^ δ / δ)`. -/
def crraJumpValueAnsatz (A : ℝ → ℝ) (δ t y : ℝ) : ℝ := A t * (y ^ δ / δ)

theorem crraJumpValueAnsatz_def (A : ℝ → ℝ) (δ : ℝ) :
    crraJumpValueAnsatz A δ = fun t y ↦ A t * (y ^ δ / δ) := by rfl

@[simp, grind =]
theorem crraJumpValueAnsatz_apply (A : ℝ → ℝ) (δ t y : ℝ) :
    crraJumpValueAnsatz A δ t y = A t * (y ^ δ / δ) := by rfl

/-- Terminal boundary condition equivalence for `crraJumpValueAnsatz`: for `y > 0` and `δ ≠ 0`,
`V(T, y) = ε (y ^ δ / δ)` holds if and only if `A(T) = ε`. -/
theorem crraJumpValueAnsatz_terminal_iff {A : ℝ → ℝ} {δ T y ε : ℝ}
    (hy : 0 < y) (hδ : δ ≠ 0) :
    crraJumpValueAnsatz A δ T y = ε * (y ^ δ / δ) ↔ A T = ε := by
  rw [crraJumpValueAnsatz_apply]
  exact mul_left_inj' (div_ne_zero (Real.rpow_pos_of_pos hy δ).ne' hδ)

/-- Time derivative `HasDerivAt` of `crraJumpValueAnsatz`: `∂_t V(t, y) = A'(t) (y ^ δ / δ)`. -/
theorem hasDerivAt_crraJumpValueAnsatz_time {A : ℝ → ℝ} {δ t A' : ℝ}
    (hA : HasDerivAt A A' t) (y : ℝ) :
    HasDerivAt (fun s ↦ crraJumpValueAnsatz A δ s y) (A' * (y ^ δ / δ)) t := by
  rw [crraJumpValueAnsatz_def]; exact hA.mul_const (y ^ δ / δ)

/-- Time derivative `∂_t V(t, y) = A'(t) (y ^ δ / δ)` of `crraJumpValueAnsatz`. -/
theorem deriv_crraJumpValueAnsatz_time {A : ℝ → ℝ} {δ t : ℝ}
    (hA : DifferentiableAt ℝ A t) (y : ℝ) :
    deriv (fun s ↦ crraJumpValueAnsatz A δ s y) t = deriv A t * (y ^ δ / δ) :=
  (hasDerivAt_crraJumpValueAnsatz_time hA.hasDerivAt y).deriv

/-- First wealth derivative `HasDerivAt` of `crraJumpValueAnsatz`: for `y > 0` and `δ ≠ 0`,
`∂_y V(t, y) = A(t) y ^ (δ - 1)`. -/
theorem hasDerivAt_crraJumpValueAnsatz_wealth (A : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun w ↦ crraJumpValueAnsatz A δ t w) (A t * y ^ (δ - 1)) y := by
  simp_rw [crraJumpValueAnsatz_apply]
  convert ((Real.hasDerivAt_rpow_const (p := δ) (Or.inl hy.ne')).div_const δ).const_mul (A t)
    using 1
  field_simp [hδ]

/-- First wealth derivative `∂_y V(t, y) = A(t) y ^ (δ - 1)` of `crraJumpValueAnsatz`. -/
theorem deriv_crraJumpValueAnsatz_wealth (A : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun w ↦ crraJumpValueAnsatz A δ t w) y = A t * y ^ (δ - 1) :=
  (hasDerivAt_crraJumpValueAnsatz_wealth A hδ t hy).deriv

/-- Second wealth derivative `HasDerivAt` of `crraJumpValueAnsatz`: for `y > 0` and `δ ≠ 0`,
`∂²_{yy} V(t, y) = (δ - 1) A(t) y ^ (δ - 2)`. -/
theorem hasDerivAt_deriv_crraJumpValueAnsatz_wealth (A : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun w ↦ crraJumpValueAnsatz A δ t w))
      ((δ - 1) * A t * y ^ (δ - 2)) y := by
  have hev : deriv (fun w ↦ crraJumpValueAnsatz A δ t w) =ᶠ[𝓝 y]
      fun w ↦ A t * w ^ (δ - 1) := by
    filter_upwards [Ioi_mem_nhds hy] with w hw
    exact deriv_crraJumpValueAnsatz_wealth A hδ t hw
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert (Real.hasDerivAt_rpow_const (p := δ - 1) (Or.inl hy.ne')).const_mul (A t) using 1
  ring_nf

/-- Second wealth derivative `∂²_{yy} V(t, y) = (δ - 1) A(t) y ^ (δ - 2)` of
`crraJumpValueAnsatz`. -/
theorem deriv_deriv_crraJumpValueAnsatz_wealth (A : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ)
    {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun w ↦ crraJumpValueAnsatz A δ t w)) y =
      (δ - 1) * A t * y ^ (δ - 2) :=
  (hasDerivAt_deriv_crraJumpValueAnsatz_wealth A hδ t hy).deriv

/-- Second-order spatial smoothness `ContDiffAt ℝ 2` of `crraJumpValueAnsatz` at `0 < y`. -/
theorem contDiffAt_crraJumpValueAnsatz_wealth (A : ℝ → ℝ) {δ : ℝ} (t : ℝ)
    {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 2 (fun w ↦ crraJumpValueAnsatz A δ t w) y := by
  simp_rw [crraJumpValueAnsatz_apply]
  exact contDiffAt_const.mul ((contDiffAt_id.rpow_const_of_ne hy.ne').div_const δ)

/-- Multiplicative wealth-scaling jump identity for `crraJumpValueAnsatz`: for `y ≥ 0` and
`1 + u ≥ 0`, `V(t, y (1 + u)) - V(t, y) = V(t, y) ((1 + u) ^ δ - 1)`. -/
theorem crraJumpValueAnsatz_jumpDiff (A : ℝ → ℝ) (δ t : ℝ) {y u : ℝ}
    (hy : 0 ≤ y) (hu : 0 ≤ 1 + u) :
    crraJumpValueAnsatz A δ t (y * (1 + u)) - crraJumpValueAnsatz A δ t y =
      crraJumpValueAnsatz A δ t y * ((1 + u) ^ δ - 1) := by
  rw [crraJumpValueAnsatz_apply, crraJumpValueAnsatz_apply, Real.mul_rpow hy hu]
  ring

/-- Multiplicative wealth-scaling jump identity for `crraJumpValueAnsatz` with portfolio inner
product jump `u = ⟪p, ψ⟫_ℝ`. -/
theorem crraJumpValueAnsatz_jumpDiff_inner (A : ℝ → ℝ) (δ t : ℝ) {y : ℝ}
    {p ψ : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y) (hu : 0 ≤ 1 + ⟪p, ψ⟫_ℝ) :
    crraJumpValueAnsatz A δ t (y * (1 + ⟪p, ψ⟫_ℝ)) - crraJumpValueAnsatz A δ t y =
      crraJumpValueAnsatz A δ t y * ((1 + ⟪p, ψ⟫_ℝ) ^ δ - 1) :=
  crraJumpValueAnsatz_jumpDiff A δ t hy hu

/-- Positivity of post-jump multiplicative wealth factors on the open portfolio unit cube: for any
portfolio weight `π_i ∈ (0, 1)` and any real log-jump shock `z ∈ ℝ`, the factor
`1 + π_i (exp z - 1) = (1 - π_i) + π_i exp z` is strictly positive, guaranteeing positive post-jump
wealth without jump truncation. -/
theorem one_add_mul_exp_sub_one_pos {π_i z : ℝ} (hπ : π_i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 + π_i * (Real.exp z - 1) := by
  have hrew : 1 + π_i * (Real.exp z - 1) = (1 - π_i) + π_i * Real.exp z := by ring
  rw [hrew]
  have h1 : 0 < 1 - π_i := sub_pos.mpr hπ.2
  have h2 : 0 ≤ π_i * Real.exp z := mul_nonneg hπ.1.le (Real.exp_pos z).le
  linarith

private lemma crra_concave_rpow_tangent {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    v ^ δ / δ - u ^ δ / δ ≤ (v - u) * u ^ (δ - 1) ∧
      (v ≠ u → v ^ δ / δ - u ^ δ / δ < (v - u) * u ^ (δ - 1)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ δ / δ
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (x ^ (δ - 1)) x := fun x hx ↦ by
    convert (Real.hasDerivAt_rpow_const (p := δ) (Or.inl (Set.mem_Ioi.mp hx).ne')).div_const δ
      using 1
    field_simp [hδ0]
  have hcont : ∀ a b : ℝ, 0 < a → a < b → ContinuousOn f (Set.Icc a b) := fun a b ha _ ↦
    fun x hx ↦ (hderiv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hmvt : ∀ a b : ℝ, 0 < a → a < b →
      ∃ c ∈ Set.Ioo a b, c ^ (δ - 1) = (f b - f a) / (b - a) := fun a b ha hab ↦
    exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (δ - 1)) hab (hcont a b ha hab)
      fun x hx ↦ hderiv x (lt_trans ha hx.1)
  have hanti : ∀ x y : ℝ, 0 < x → x < y → y ^ (δ - 1) < x ^ (δ - 1) := fun x y hx hxy ↦
    Real.rpow_lt_rpow_of_neg hx hxy (sub_neg.mpr hδ1)
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨c, hc, hslope⟩ := hmvt u v hu huv
    have hlt : c ^ (δ - 1) < u ^ (δ - 1) := hanti u c hu hc.1
    have hdiff : 0 < v - u := sub_pos.mpr huv
    have hstrict : f v - f u < (v - u) * u ^ (δ - 1) := by
      have h1 : (f v - f u) / (v - u) < u ^ (δ - 1) := hslope ▸ hlt
      rw [mul_comm]
      exact (div_lt_iff₀ hdiff).mp h1
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  · simp
  · obtain ⟨c, hc, hslope⟩ := hmvt v u hv hvu
    have hlt : u ^ (δ - 1) < c ^ (δ - 1) := hanti c u (lt_trans hv hc.1) hc.2
    have hdiff : 0 < u - v := sub_pos.mpr hvu
    have hstrict : (u - v) * u ^ (δ - 1) < f u - f v := by
      have h1 : u ^ (δ - 1) < (f u - f v) / (u - v) := hslope ▸ hlt
      rw [mul_comm]
      exact (lt_div_iff₀ hdiff).mp h1
    have hstrict' : f v - f u < (v - u) * u ^ (δ - 1) := by linarith
    exact ⟨hstrict'.le, fun _ ↦ hstrict'⟩

/-- Reduced consumption objective `c ↦ c ^ δ / δ - c A(t)` obtained after factoring `y ^ δ`
out of `(c y) ^ δ / δ - c y ∂_y V(t, y)` in the CRRA HJB equation. -/
def crraJumpConsumptionObj (A : ℝ → ℝ) (δ t c : ℝ) : ℝ :=
  c ^ δ / δ - c * A t

theorem crraJumpConsumptionObj_def (A : ℝ → ℝ) (δ t : ℝ) :
    crraJumpConsumptionObj A δ t = fun c ↦ c ^ δ / δ - c * A t := by rfl

@[simp, grind =]
theorem crraJumpConsumptionObj_apply (A : ℝ → ℝ) (δ t c : ℝ) :
    crraJumpConsumptionObj A δ t c = c ^ δ / δ - c * A t := by rfl

/-- Factoring `y ^ δ` out of the consumption Hamiltonian terms `(c y) ^ δ / δ - c y ∂_y V(t, y)`
for `y > 0`, `c ≥ 0`, and `δ ≠ 0`. -/
theorem crraJump_consumption_term_eq (A : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ)
    {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    (c * y) ^ δ / δ - c * y * deriv (fun w ↦ crraJumpValueAnsatz A δ t w) y =
      y ^ δ * crraJumpConsumptionObj A δ t c := by
  rw [deriv_crraJumpValueAnsatz_wealth A hδ t hy, crraJumpConsumptionObj_apply,
    Real.mul_rpow hc hy.le]
  have hy_pow : y * y ^ (δ - 1) = y ^ δ := by
    rw [mul_comm, ← Real.rpow_add_one hy.ne', sub_add_cancel]
  calc
    c ^ δ * y ^ δ / δ - c * y * (A t * y ^ (δ - 1)) =
        c ^ δ * y ^ δ / δ - c * A t * (y * y ^ (δ - 1)) := by ring
    _ = y ^ δ * (c ^ δ / δ - c * A t) := by rw [hy_pow]; ring

/-- Analytical optimal consumption-to-wealth rate `c*(t) = A(t) ^ (1 / (δ - 1))`
(`\label{Ceq}`, `GPI2.tex:1057`). -/
def crraJumpOptimalConsumption (A : ℝ → ℝ) (δ t : ℝ) : ℝ :=
  (A t) ^ (1 / (δ - 1))

theorem crraJumpOptimalConsumption_def (A : ℝ → ℝ) (δ : ℝ) :
    crraJumpOptimalConsumption A δ = fun t ↦ (A t) ^ (1 / (δ - 1)) := by rfl

@[simp, grind =]
theorem crraJumpOptimalConsumption_apply (A : ℝ → ℝ) (δ t : ℝ) :
    crraJumpOptimalConsumption A δ t = (A t) ^ (1 / (δ - 1)) := by rfl

/-- Positivity of `crraJumpOptimalConsumption` when `A(t) > 0`, placing `c*(t) ∈ ℝ₊`. -/
theorem crraJumpOptimalConsumption_pos {A : ℝ → ℝ} {δ t : ℝ} (hA : 0 < A t) :
    0 < crraJumpOptimalConsumption A δ t :=
  Real.rpow_pos_of_pos hA _

/-- Auxiliary membership of the optimal consumption-to-wealth ratio `c*(t) = A(t) ^ (1 / (δ - 1))`
in the open unit interval `(0, 1)` whenever `A(t) > 1` and `δ < 1`. -/
theorem crraJumpOptimalConsumption_mem_Ioo {A : ℝ → ℝ} {δ t : ℝ} (hA : 1 < A t) (hδ1 : δ < 1) :
    crraJumpOptimalConsumption A δ t ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨crraJumpOptimalConsumption_pos (zero_lt_one.trans hA), ?_⟩
  rw [crraJumpOptimalConsumption_apply]
  exact Real.rpow_lt_one_of_one_lt_of_neg hA (div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hδ1))

/-- Key power identity `(c*(t)) ^ (δ - 1) = A(t)` when `A(t) > 0` and `δ ≠ 1`. -/
theorem crraJumpOptimalConsumption_rpow_sub_one {A : ℝ → ℝ} {δ t : ℝ}
    (hA : 0 < A t) (hδ1 : δ ≠ 1) :
    (crraJumpOptimalConsumption A δ t) ^ (δ - 1) = A t := by
  rw [crraJumpOptimalConsumption_apply, ← Real.rpow_mul hA.le,
    one_div_mul_cancel (sub_ne_zero.mpr hδ1), Real.rpow_one]

/-- Key power identity `(c*(t)) ^ δ = c*(t) * A(t)` when `A(t) > 0` and `δ ≠ 1`. -/
theorem crraJumpOptimalConsumption_rpow {A : ℝ → ℝ} {δ t : ℝ}
    (hA : 0 < A t) (hδ1 : δ ≠ 1) :
    (crraJumpOptimalConsumption A δ t) ^ δ = crraJumpOptimalConsumption A δ t * A t := by
  have hpos : 0 < crraJumpOptimalConsumption A δ t := crraJumpOptimalConsumption_pos hA
  calc
    (crraJumpOptimalConsumption A δ t) ^ δ =
        (crraJumpOptimalConsumption A δ t) ^ ((1 : ℝ) + (δ - 1)) := by ring_nf
    _ = (crraJumpOptimalConsumption A δ t) ^ (1 : ℝ) *
        (crraJumpOptimalConsumption A δ t) ^ (δ - 1) := Real.rpow_add hpos 1 (δ - 1)
    _ = crraJumpOptimalConsumption A δ t * A t := by
      rw [Real.rpow_one, crraJumpOptimalConsumption_rpow_sub_one hA hδ1]

/-- `HasDerivAt` of the reduced consumption objective `crraJumpConsumptionObj` for `c > 0` and
`δ ≠ 0`. -/
theorem hasDerivAt_crraJumpConsumptionObj (A : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ)
    {c : ℝ} (hc : 0 < c) :
    HasDerivAt (crraJumpConsumptionObj A δ t) (c ^ (δ - 1) - A t) c := by
  rw [crraJumpConsumptionObj_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ δ / δ) (c ^ (δ - 1)) c := by
    convert (Real.hasDerivAt_rpow_const (p := δ) (Or.inl hc.ne')).div_const δ using 1
    field_simp [hδ]
  have h2 : HasDerivAt (fun x : ℝ ↦ x * A t) (A t) c := by
    simpa using (hasDerivAt_id c).mul_const (A t)
  exact h1.sub h2

/-- Derivative of `crraJumpConsumptionObj` for `c > 0` and `δ ≠ 0`. -/
theorem deriv_crraJumpConsumptionObj (A : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ)
    {c : ℝ} (hc : 0 < c) :
    deriv (crraJumpConsumptionObj A δ t) c = c ^ (δ - 1) - A t :=
  (hasDerivAt_crraJumpConsumptionObj A hδ t hc).deriv

/-- First-order optimality condition for consumption: for `c > 0`, `A(t) > 0`, `δ ≠ 0`, and
`δ ≠ 1`, the derivative of `crraJumpConsumptionObj A δ t` vanishes at `c` if and only if
`c = crraJumpOptimalConsumption A δ t`. -/
theorem deriv_crraJumpConsumptionObj_eq_zero_iff {A : ℝ → ℝ} {δ t c : ℝ}
    (hA : 0 < A t) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (hc : 0 < c) :
    deriv (crraJumpConsumptionObj A δ t) c = 0 ↔ c = crraJumpOptimalConsumption A δ t := by
  rw [deriv_crraJumpConsumptionObj A hδ0 t hc, sub_eq_zero]
  have hsub : δ - 1 ≠ 0 := sub_ne_zero.mpr hδ1
  constructor
  · intro heq
    calc
      c = (c ^ (δ - 1)) ^ (1 / (δ - 1)) := by
        rw [← Real.rpow_mul hc.le, mul_one_div_cancel hsub, Real.rpow_one]
      _ = crraJumpOptimalConsumption A δ t := by
        rw [heq, crraJumpOptimalConsumption_apply]
  · rintro rfl
    exact crraJumpOptimalConsumption_rpow_sub_one hA hδ1

/-- Value of the reduced consumption objective `crraJumpConsumptionObj` at `c*(t)`:
equals `((1 - δ) / δ) c*(t) A(t)`. -/
theorem crraJumpConsumptionObj_at_opt {A : ℝ → ℝ} {δ t : ℝ}
    (hA : 0 < A t) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    crraJumpConsumptionObj A δ t (crraJumpOptimalConsumption A δ t) =
      ((1 - δ) / δ) * crraJumpOptimalConsumption A δ t * A t := by
  rw [crraJumpConsumptionObj_apply, crraJumpOptimalConsumption_rpow hA hδ1]
  field_simp [hδ0]

/-- Value of `crraJumpConsumptionObj` at `c*(t)` expressed as `((1 - δ) / δ) A(t) ^ (δ / (δ - 1))`.
-/
theorem crraJumpConsumptionObj_at_opt_rpow {A : ℝ → ℝ} {δ t : ℝ}
    (hA : 0 < A t) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    crraJumpConsumptionObj A δ t (crraJumpOptimalConsumption A δ t) =
      ((1 - δ) / δ) * (A t) ^ (δ / (δ - 1)) := by
  rw [crraJumpConsumptionObj_at_opt hA hδ0 hδ1, crraJumpOptimalConsumption_apply,
    mul_assoc, ← Real.rpow_add_one hA.ne']
  congr 2
  have hsub : δ - 1 ≠ 0 := sub_ne_zero.mpr hδ1
  field_simp [hsub]
  ring

/-- Global concavity maximization of the reduced consumption objective: for `δ < 1`, `δ ≠ 0`
(covering both `0 < δ < 1` and `δ < 0`), `A(t) > 0`, and every positive consumption rate `c > 0`,
`crraJumpConsumptionObj A δ t c` is bounded above by its value at
`c*(t) = crraJumpOptimalConsumption A δ t`. -/
theorem crraJumpConsumptionObj_le_at_opt {A : ℝ → ℝ} {δ t c : ℝ}
    (hA : 0 < A t) (hδ0 : δ ≠ 0) (hδ1 : δ < 1) (hc : 0 < c) :
    crraJumpConsumptionObj A δ t c ≤
      crraJumpConsumptionObj A δ t (crraJumpOptimalConsumption A δ t) := by
  set cStar := crraJumpOptimalConsumption A δ t
  have hcStar : 0 < cStar := crraJumpOptimalConsumption_pos hA
  have htan := (crra_concave_rpow_tangent hδ0 hδ1 hcStar hc).1
  rw [crraJumpOptimalConsumption_rpow_sub_one hA hδ1.ne] at htan
  rw [crraJumpConsumptionObj_apply, crraJumpConsumptionObj_apply]
  linarith

/-- Strict global concavity optimality of consumption: for `δ < 1`, `δ ≠ 0`, `A(t) > 0`, and any
`c > 0` distinct from `c*(t)`, `crraJumpConsumptionObj A δ t c` is strictly smaller than at
`c*(t)`. -/
theorem crraJumpConsumptionObj_lt_at_opt {A : ℝ → ℝ} {δ t c : ℝ}
    (hA : 0 < A t) (hδ0 : δ ≠ 0) (hδ1 : δ < 1) (hc : 0 < c)
    (hne : c ≠ crraJumpOptimalConsumption A δ t) :
    crraJumpConsumptionObj A δ t c <
      crraJumpConsumptionObj A δ t (crraJumpOptimalConsumption A δ t) := by
  set cStar := crraJumpOptimalConsumption A δ t
  have hcStar : 0 < cStar := crraJumpOptimalConsumption_pos hA
  have htan := (crra_concave_rpow_tangent hδ0 hδ1 hcStar hc).2 hne
  rw [crraJumpOptimalConsumption_rpow_sub_one hA hδ1.ne] at htan
  rw [crraJumpConsumptionObj_apply, crraJumpConsumptionObj_apply]
  linarith

/-- The all-ones vector `1_n ∈ EuclideanSpace ℝ (Fin n)` used in the excess-return vector
`μ - r 1_n` of the CRRA portfolio problem. -/
def crraJumpOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

theorem crraJumpOnes_def (n : ℕ) :
    crraJumpOnes n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem crraJumpOnes_apply (n : ℕ) (i : Fin n) : crraJumpOnes n i = 1 := by rfl

/-- Action of a matrix `M : Matrix (Fin n) (Fin n) ℝ` on `p : EuclideanSpace ℝ (Fin n)`. -/
def crraJumpMatVec (M : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M *ᵥ p.ofLp)

theorem crraJumpMatVec_def (M : Matrix (Fin n) (Fin n) ℝ) :
    crraJumpMatVec M = fun p ↦ WithLp.toLp 2 (M *ᵥ p.ofLp) := by rfl

@[simp, grind =]
theorem crraJumpMatVec_apply (M : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    crraJumpMatVec M p i = (M *ᵥ p.ofLp) i := by rfl

theorem crraJumpMatVec_add (M : Matrix (Fin n) (Fin n) ℝ)
    (p v : EuclideanSpace ℝ (Fin n)) :
    crraJumpMatVec M (p + v) = crraJumpMatVec M p + crraJumpMatVec M v := by
  ext i
  simp [crraJumpMatVec_apply, Matrix.mulVec_add]

theorem crraJumpMatVec_smul (M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    crraJumpMatVec M (s • v) = s • crraJumpMatVec M v := by
  ext i
  simp [crraJumpMatVec_apply, Matrix.mulVec_smul]

private lemma sum_mulVec_transpose_eq (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (p₀ v₀ : Fin n → ℝ) :
    (∑ k : Fin n, (∑ i : Fin n, Sigma i k * v₀ i) * (∑ j : Fin n, Sigma j k * p₀ j)) =
      ∑ i : Fin n, v₀ i * ∑ j : Fin n, (∑ k : Fin n, Sigma i k * Sigma j k) * p₀ j := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Adjoint identity `⟪Σᵀ p, Σᵀ v⟫ = ⟪(Σ Σᵀ) p, v⟫` on `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_crraJumpMatVec_transpose (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (p v : EuclideanSpace ℝ (Fin n)) :
    ⟪crraJumpMatVec Sigma.transpose p, crraJumpMatVec Sigma.transpose v⟫_ℝ =
      ⟪crraJumpMatVec (Sigma * Sigma.transpose) p, v⟫_ℝ := by
  simp only [PiLp.inner_apply, crraJumpMatVec_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_mulVec_transpose_eq Sigma p.ofLp v.ofLp

/-- Quadratic form identity `⟪p, (Σ Σᵀ) p⟫ = ‖Σᵀ p‖²` on `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_crraJumpMatVec_mul_transpose (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ⟪p, crraJumpMatVec (Sigma * Sigma.transpose) p⟫_ℝ =
      ‖crraJumpMatVec Sigma.transpose p‖ ^ 2 := by
  rw [real_inner_comm, ← inner_crraJumpMatVec_transpose, real_inner_self_eq_norm_sq]

/-- Asset return covariance matrix `σ Σ σᵀ` where `σ = diag(σ¹, ..., σⁿ)` and `Σ` is the
Brownian correlation matrix (`GPI2.tex:1017-1018, 1042, 1049, 1062, 1068`). -/
def crraJumpCovMatrix (σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal σVec * Sigma * (Matrix.diagonal σVec)ᵀ

theorem crraJumpCovMatrix_def (σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    crraJumpCovMatrix σVec Sigma =
      Matrix.diagonal σVec * Sigma * (Matrix.diagonal σVec)ᵀ := by rfl

@[simp, grind =]
theorem crraJumpCovMatrix_apply (σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    crraJumpCovMatrix σVec Sigma i j = σVec i * Sigma i j * σVec j := by
  rw [crraJumpCovMatrix_def, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

@[simp]
theorem crraJumpCovMatrix_mulVec (σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (crraJumpCovMatrix σVec Sigma *ᵥ v) i =
      σVec i * ∑ j : Fin n, Sigma i j * (σVec j * v j) := by
  simp only [Matrix.mulVec, dotProduct, crraJumpCovMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `σ Σ σᵀ` whenever the correlation matrix `Σ` is positive
semidefinite. -/
theorem crraJumpCovMatrix_posSemidef (σVec : EuclideanSpace ℝ (Fin n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef) :
    (crraJumpCovMatrix σVec Sigma).PosSemidef := by
  rw [crraJumpCovMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSigma.mul_mul_conjTranspose_same (Matrix.diagonal σVec)

/-- Symmetry of the covariance quadratic form `⟪u, (σ Σ σᵀ) v⟫ = ⟪(σ Σ σᵀ) u, v⟫` when `Σ` is
symmetric (`Sigma.IsHermitian`). -/
theorem inner_crraJumpMatVec_cov_symm (σVec : EuclideanSpace ℝ (Fin n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v⟫_ℝ =
      ⟪crraJumpMatVec (crraJumpCovMatrix σVec Sigma) u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, crraJumpMatVec_apply, Matrix.mulVec, dotProduct,
    crraJumpCovMatrix_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : Sigma i j = Sigma j i := by
    have h := congrFun (congrFun hSigma.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  rw [hsym]
  ring

/-- Nonnegativity of the covariance quadratic form `0 ≤ ⟪v, (σ Σ σᵀ) v⟫` for PSD `Σ`. -/
theorem inner_crraJumpMatVec_cov_nonneg (σVec : EuclideanSpace ℝ (Fin n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v⟫_ℝ := by
  have hpsd := (crraJumpCovMatrix_posSemidef σVec hSigma).dotProduct_mulVec_nonneg v.ofLp
  have heq : ⟪v, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v⟫_ℝ =
      star v.ofLp ⬝ᵥ (crraJumpCovMatrix σVec Sigma *ᵥ v.ofLp) := by
    simp only [PiLp.inner_apply, crraJumpMatVec_apply, dotProduct, RCLike.inner_apply,
      conj_trivial, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rwa [heq]

/-- Diffusion and drift part of the reduced CRRA portfolio objective on
`p ∈ EuclideanSpace ℝ (Fin n)`:
`r + ⟪p, μ - r 1_n⟫ + (1 / 2) (δ - 1) ⟪p, (σ Σ σᵀ) p⟫`. -/
def crraJumpPortfolioDiffObj (r δ : ℝ) (μ σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ +
    (1 / 2 : ℝ) * (δ - 1) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ

theorem crraJumpPortfolioDiffObj_def (r δ : ℝ) (μ σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    crraJumpPortfolioDiffObj r δ μ σVec Sigma = fun p ↦
      r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ +
        (1 / 2 : ℝ) * (δ - 1) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ := by rfl

@[simp, grind =]
theorem crraJumpPortfolioDiffObj_apply (r δ : ℝ) (μ σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    crraJumpPortfolioDiffObj r δ μ σVec Sigma p =
      r + ⟪p, μ - r • crraJumpOnes n⟫_ℝ +
        (1 / 2 : ℝ) * (δ - 1) * ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ := by rfl

/-- Full reduced CRRA portfolio objective `Φ_port(p)` obtained after factoring `A(t) y ^ δ` out of
the portfolio-dependent terms in the CRRA HJB equation:
`r + ⟪p, μ - r 1_n⟫ + (1 / 2) (δ - 1) ⟪p, (σ Σ σᵀ) p⟫ +
 (1 / δ) ∑ᵢ λᵢ ∫ ((1 + pᵢ ψᵢ(z)) ^ δ - 1) dμZ`. -/
def crraJumpPortfolioObj {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  crraJumpPortfolioDiffObj r δ μ σVec Sigma p +
    (1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ

theorem crraJumpPortfolioObj_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) :
    crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ = fun p ↦
      crraJumpPortfolioDiffObj r δ μ σVec Sigma p +
        (1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ := by rfl

@[simp, grind =]
theorem crraJumpPortfolioObj_apply {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ΩZ → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ p =
      crraJumpPortfolioDiffObj r δ μ σVec Sigma p +
        (1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ := by rfl

/-- Exact directional expansion of `crraJumpPortfolioDiffObj` along a perturbation `p + s • v`
for a symmetric correlation matrix `Σ`. -/
theorem crraJumpPortfolioDiffObj_add_smul (r δ : ℝ) (μ σVec : EuclideanSpace ℝ (Fin n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsHermitian)
    (p v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    crraJumpPortfolioDiffObj r δ μ σVec Sigma (p + s • v) =
      crraJumpPortfolioDiffObj r δ μ σVec Sigma p +
        s * ⟪(μ - r • crraJumpOnes n) +
          (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p, v⟫_ℝ +
        (1 / 2 : ℝ) * (δ - 1) * s ^ 2 *
          ⟪v, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v⟫_ℝ := by
  have hlin : crraJumpMatVec (crraJumpCovMatrix σVec Sigma) (p + s • v) =
      crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p +
        s • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v := by
    rw [crraJumpMatVec_add, crraJumpMatVec_smul]
  have hsym : ⟪p, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v⟫_ℝ =
      ⟪crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p, v⟫_ℝ :=
    inner_crraJumpMatVec_cov_symm σVec hSigma p v
  have hsym2 : ⟪v, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p⟫_ℝ =
      ⟪crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p, v⟫_ℝ :=
    real_inner_comm _ _
  rw [crraJumpPortfolioDiffObj_apply, crraJumpPortfolioDiffObj_apply, hlin]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hsym, hsym2, real_inner_comm v (μ - r • crraJumpOnes n)]
  ring

/-- Directional derivative of `crraJumpPortfolioDiffObj` along any direction `v`:
`d/ds|_{s=0} Φ_diff(p + s v) = ⟪(μ - r 1_n) + (δ - 1) (σ Σ σᵀ) p, v⟫`. -/
theorem hasDerivAt_crraJumpPortfolioDiffObj_dir (r δ : ℝ) (μ σVec : EuclideanSpace ℝ (Fin n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.IsHermitian)
    (p v : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ crraJumpPortfolioDiffObj r δ μ σVec Sigma (p + s • v))
      ⟪(μ - r • crraJumpOnes n) +
        (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p, v⟫_ℝ 0 := by
  simp_rw [crraJumpPortfolioDiffObj_add_smul r δ μ σVec hSigma]
  set c₀ : ℝ := crraJumpPortfolioDiffObj r δ μ σVec Sigma p
  set c₁ : ℝ :=
    ⟪(μ - r • crraJumpOnes n) +
      (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p, v⟫_ℝ
  set c₂ : ℝ := (1 / 2 : ℝ) * (δ - 1)
  set c₃ : ℝ := ⟪v, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v⟫_ℝ
  have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + s * c₁) c₁ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) c₀).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const c₁)
  have h2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2 * c₃) 0 0 := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using (hpow.const_mul c₂).mul_const c₃
  simpa using h1.fun_add h2

/-- Pointwise jump integrand derivative with respect to portfolio weight `pᵢ`: for `1 + pᵢ ψ > 0`
and `δ ≠ 0`, `d/dpᵢ (((1 + pᵢ ψ) ^ δ - 1) / δ) = ψ (1 + pᵢ ψ) ^ (δ - 1)`. -/
theorem hasDerivAt_crraJumpIntegrand {δ ψ w : ℝ} (hδ : δ ≠ 0) (hw : 0 < 1 + w * ψ) :
    HasDerivAt (fun x : ℝ ↦ ((1 + x * ψ) ^ δ - 1) / δ) (ψ * (1 + w * ψ) ^ (δ - 1)) w := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x * ψ) ψ w := by
    simpa using (hasDerivAt_const w (1 : ℝ)).fun_add ((hasDerivAt_id' w).mul_const ψ)
  have hrpow : HasDerivAt (fun x : ℝ ↦ (1 + x * ψ) ^ δ) (δ * (1 + w * ψ) ^ (δ - 1) * ψ) w := by
    convert hlin.rpow_const (Or.inl hw.ne') using 1
    ring
  convert (hrpow.sub_const 1).div_const δ using 1
  field_simp [hδ]

/-- Pointwise tangent inequality for the jump integrand under CRRA utility with `δ < 1`, `δ ≠ 0`:
whenever `1 + w * ψ > 0` and `1 + w' * ψ > 0`,
`((1 + w' * ψ) ^ δ - 1) / δ ≤ ((1 + w * ψ) ^ δ - 1) / δ + (w' - w) * ψ * (1 + w * ψ) ^ (δ - 1)`.
-/
theorem crraJumpJumpIntegrand_le_tangent {δ ψ w w' : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (hw : 0 < 1 + w * ψ) (hw' : 0 < 1 + w' * ψ) :
    ((1 + w' * ψ) ^ δ - 1) / δ ≤
      ((1 + w * ψ) ^ δ - 1) / δ + (w' - w) * (ψ * (1 + w * ψ) ^ (δ - 1)) := by
  have htan := (crra_concave_rpow_tangent hδ0 hδ1 hw hw').1
  have hdiff : ((1 + w' * ψ) ^ δ - 1) / δ - ((1 + w * ψ) ^ δ - 1) / δ =
      (1 + w' * ψ) ^ δ / δ - (1 + w * ψ) ^ δ / δ := by ring
  have hmul : (1 + w' * ψ - (1 + w * ψ)) * (1 + w * ψ) ^ (δ - 1) =
      (w' - w) * (ψ * (1 + w * ψ) ^ (δ - 1)) := by ring
  linarith

/-- Vector first-order portfolio optimality equation combining the diffusion-drift gradient
`(μ - r 1_n) + (δ - 1) (σ Σ σᵀ) p` with the jump expectation derivatives
`(λᵢ 𝔼[ψᵢ(Z₁) (1 + pᵢ ψᵢ(Z₁)) ^ (δ - 1)])_{i=1}^n`. -/
def crraJumpPortfolioFocVec {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (μ - r • crraJumpOnes n) + (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p +
    WithLp.toLp 2 (fun i : Fin n ↦
      lam i * ∫ z, ψ i z * (1 + p i * ψ i z) ^ (δ - 1) ∂μZ)

theorem crraJumpPortfolioFocVec_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) :
    crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ = fun p ↦
      (μ - r • crraJumpOnes n) + (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p +
        WithLp.toLp 2 (fun i : Fin n ↦
          lam i * ∫ z, ψ i z * (1 + p i * ψ i z) ^ (δ - 1) ∂μZ) := by rfl

@[simp, grind =]
theorem crraJumpPortfolioFocVec_apply {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ΩZ → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ p i =
      (μ i - r) + (δ - 1) * (crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p) i +
        lam i * (∫ z, ψ i z * (1 + p i * ψ i z) ^ (δ - 1) ∂μZ) := by
  simp [crraJumpPortfolioFocVec]

/-- Coordinate characterization of the portfolio first-order condition vector
`crraJumpPortfolioFocVec`: it vanishes in `EuclideanSpace ℝ (Fin n)` if and only if every asset `i`
satisfies the marginal equilibrium equation
`(μᵢ - r) + (δ - 1) ((σ Σ σᵀ) p)ᵢ + λᵢ 𝔼[ψᵢ(Z₁) (1 + pᵢ ψᵢ(Z₁)) ^ (δ - 1)] = 0`. -/
theorem crraJump_portfolio_foc {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ p = 0 ↔
      ∀ i : Fin n, (μ i - r) + (δ - 1) * (crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p) i +
        lam i * (∫ z, ψ i z * (1 + p i * ψ i z) ^ (δ - 1) ∂μZ) = 0 :=
  ⟨fun h i ↦ by rw [← crraJumpPortfolioFocVec_apply, h]; rfl,
    fun h ↦ by ext i; rw [crraJumpPortfolioFocVec_apply, h i]; rfl⟩

/-- Concavity of the diffusion-drift portfolio objective `crraJumpPortfolioDiffObj` for
`δ ≤ 1` and PSD correlation matrix `Σ`: along any perturbation `v`, the second-order variation is
nonpositive. -/
theorem crraJumpPortfolioDiffObj_concave_step {r δ : ℝ} (hδ1 : δ ≤ 1)
    (μ σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (p v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    crraJumpPortfolioDiffObj r δ μ σVec Sigma (p + s • v) ≤
      crraJumpPortfolioDiffObj r δ μ σVec Sigma p +
        s * ⟪(μ - r • crraJumpOnes n) +
          (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p, v⟫_ℝ := by
  rw [crraJumpPortfolioDiffObj_add_smul r δ μ σVec hSigma.isHermitian]
  have hneg : (1 / 2 : ℝ) * (δ - 1) * s ^ 2 *
      ⟪v, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) v⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg s))
      (inner_crraJumpMatVec_cov_nonneg σVec hSigma v)
  linarith

/-- Global concavity maximization for the reduced portfolio objective requiring post-jump solvency
and jump integrability only on active jump channels (`0 < lam i`): for `δ < 1`, `δ ≠ 0`, PSD `Σ`,
and nonnegative jump intensities `lam i ≥ 0`, any portfolio `p*` satisfying
`crraJumpPortfolioFocVec ... p* = 0` dominates every solvent portfolio `p`. -/
theorem crraJumpPortfolioObj_le_of_foc_solvent {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) (pStar p : EuclideanSpace ℝ (Fin n))
    (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hpStar : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hp : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + p i * ψ i z)
    (hintStar : ∀ i : Fin n, 0 < lam i → Integrable (fun z ↦ (1 + pStar i * ψ i z) ^ δ - 1) μZ)
    (hintP : ∀ i : Fin n, 0 < lam i → Integrable (fun z ↦ (1 + p i * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, 0 < lam i →
      Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ) :
    crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ p ≤
      crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ pStar := by
  have hdiff_step := crraJumpPortfolioDiffObj_concave_step (r := r) hδ1.le μ σVec hSigma pStar
    (p - pStar) 1
  rw [one_smul, add_sub_cancel, one_mul] at hdiff_step
  have hjump_sum :
      (1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ ≤
        (1 / δ) * ∑ i : Fin n, lam i * ∫ z, ((1 + pStar i * ψ i z) ^ δ - 1) ∂μZ +
          ∑ i : Fin n, (p i - pStar i) *
            (lam i * ∫ z, ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1) ∂μZ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hlam i) with hli0 | hli_pos
    · simp [← hli0]
    · have hpt : ∀ z : ΩZ,
          ((1 + p i * ψ i z) ^ δ - 1) / δ ≤
            ((1 + pStar i * ψ i z) ^ δ - 1) / δ +
              (p i - pStar i) * (ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) := fun z ↦
        crraJumpJumpIntegrand_le_tangent hδ0 hδ1 (hpStar i hli_pos z) (hp i hli_pos z)
      have hint_lhs : Integrable (fun z ↦ ((1 + p i * ψ i z) ^ δ - 1) / δ) μZ :=
        (hintP i hli_pos).div_const δ
      have hint_rhs : Integrable (fun z ↦ ((1 + pStar i * ψ i z) ^ δ - 1) / δ +
          (p i - pStar i) * (ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1))) μZ :=
        ((hintStar i hli_pos).div_const δ).add ((hintDeriv i hli_pos).const_mul (p i - pStar i))
      have hint_mono := integral_mono_ae hint_lhs hint_rhs (ae_of_all μZ hpt)
      simp_rw [div_eq_inv_mul] at hint_mono
      rw [integral_const_mul,
        integral_add ((hintStar i hli_pos).const_mul δ⁻¹) ((hintDeriv i hli_pos).const_mul _),
        integral_const_mul, integral_const_mul] at hint_mono
      have hjump_i :
          (1 / δ) * (∫ z, ((1 + p i * ψ i z) ^ δ - 1) ∂μZ) ≤
            (1 / δ) * (∫ z, ((1 + pStar i * ψ i z) ^ δ - 1) ∂μZ) +
              (p i - pStar i) * (∫ z, ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1) ∂μZ) := by
        simpa [one_div] using hint_mono
      have hmul := mul_le_mul_of_nonneg_left hjump_i hli_pos.le
      linarith
  have hgrad_inner :
      ⟪(μ - r • crraJumpOnes n) +
          (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar, p - pStar⟫_ℝ +
        ∑ i : Fin n, (p i - pStar i) *
          (lam i * ∫ z, ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1) ∂μZ) = 0 := by
    have hjump_inner :
        ∑ i : Fin n, (p i - pStar i) *
            (lam i * ∫ z, ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1) ∂μZ) =
          ⟪WithLp.toLp 2 (fun i : Fin n ↦
              lam i * ∫ z, ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1) ∂μZ),
            p - pStar⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [hjump_inner, ← inner_add_left]
    change ⟪crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar, p - pStar⟫_ℝ = 0
    rw [hfoc, inner_zero_left]
  rw [crraJumpPortfolioObj_apply, crraJumpPortfolioObj_apply]
  linarith

/-- Global concavity maximization for the reduced portfolio objective: for `δ < 1`, `δ ≠ 0`,
PSD correlation matrix `Σ`, nonnegative jump intensities `lam i ≥ 0`, and any portfolio `p*`
satisfying `crraJumpPortfolioFocVec ... p* = 0` with strictly positive post-jump factors
`0 < 1 + p*ᵢ ψᵢ(z)`, every portfolio `p` with strictly positive post-jump factors
`0 < 1 + pᵢ ψᵢ(z)` and integrable jump terms satisfies
`crraJumpPortfolioObj ... p ≤ crraJumpPortfolioObj ... p*`. -/
theorem crraJumpPortfolioObj_le_of_foc {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) (pStar p : EuclideanSpace ℝ (Fin n))
    (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hpStar : ∀ i : Fin n, ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hp : ∀ i : Fin n, ∀ z : ΩZ, 0 < 1 + p i * ψ i z)
    (hintStar : ∀ i : Fin n, Integrable (fun z ↦ (1 + pStar i * ψ i z) ^ δ - 1) μZ)
    (hintP : ∀ i : Fin n, Integrable (fun z ↦ (1 + p i * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ) :
    crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ p ≤
      crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ pStar :=
  crraJumpPortfolioObj_le_of_foc_solvent μZ r hδ0 hδ1 μ lam σVec hSigma ψ pStar p hlam hfoc
    (fun i _ ↦ hpStar i) (fun i _ ↦ hp i) (fun i _ ↦ hintStar i) (fun i _ ↦ hintP i)
    (fun i _ ↦ hintDeriv i)

end CrraConstant

/-! ### Literal Appendix D.1 (`\label{optcv}`, `GPI2.tex:1062`) FOC counterexample -/

section PortfolioFocLiteralNote

variable {n : ℕ}

/-- Literal Appendix D.1 (`\label{optcv}`, `GPI2.tex:1062`, `arXiv:2505.15602v3`) portfolio FOC
expression using the global scalar sum `∑ i, λᵢ 𝔼[...]` added uniformly to every coordinate via
`crraJumpOnes n`. -/
def crraJumpPortfolioFocLiteral {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (μ - r • crraJumpOnes n) + (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p +
    (∑ i : Fin n, lam i * ∫ z, ψ i z * (1 + p i * ψ i z) ^ (δ - 1) ∂μZ) • crraJumpOnes n

theorem crraJumpPortfolioFocLiteral_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) :
    crraJumpPortfolioFocLiteral μZ r δ μ lam σVec Sigma ψ = fun p ↦
      (μ - r • crraJumpOnes n) + (δ - 1) • crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p +
        (∑ i : Fin n, lam i * ∫ z, ψ i z * (1 + p i * ψ i z) ^ (δ - 1) ∂μZ) •
          crraJumpOnes n := by rfl

@[simp, grind =]
theorem crraJumpPortfolioFocLiteral_apply {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ΩZ → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    crraJumpPortfolioFocLiteral μZ r δ μ lam σVec Sigma ψ p i =
      (μ i - r) + (δ - 1) * (crraJumpMatVec (crraJumpCovMatrix σVec Sigma) p) i +
        ∑ j : Fin n, lam j * ∫ z, ψ j z * (1 + p j * ψ j z) ^ (δ - 1) ∂μZ := by
  simp [crraJumpPortfolioFocLiteral]

/-- Whenever `p` solves the coordinatewise FOC `crraJumpPortfolioFocVec = 0` and the global jump
sum differs from asset `i`'s jump marginal, `crraJumpPortfolioFocLiteral` fails to vanish. -/
theorem crraJumpPortfolioFocLiteral_ne_zero_of_foc {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ΩZ → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ p = 0)
    (hdiff : (∑ j : Fin n, lam j * ∫ z, ψ j z * (1 + p j * ψ j z) ^ (δ - 1) ∂μZ) ≠
      lam i * ∫ z, ψ i z * (1 + p i * ψ i z) ^ (δ - 1) ∂μZ) :
    crraJumpPortfolioFocLiteral μZ r δ μ lam σVec Sigma ψ p ≠ 0 := by
  intro hlit
  have h1 := congrArg (fun v ↦ v i) hlit; have h2 := congrArg (fun v ↦ v i) hfoc
  rw [crraJumpPortfolioFocLiteral_apply] at h1; rw [crraJumpPortfolioFocVec_apply] at h2
  exact hdiff (by linarith)

end PortfolioFocLiteralNote

/-- Concrete `n = 2` counterexample disproving the literal global-sum portfolio FOC in
Appendix D.1 (`\label{optcv}`, `GPI2.tex:1062`, `arXiv:2505.15602v3`): with `δ = 1 / 2`, `r = 0`,
`σVec = (1, 1)`, `Σ = I₂`, `λ = (1, 1)`, `μ = (29 / 12, 29 / 12)`, `μZ = δ_{-log 3}`, and
`ψᵢ(z) = exp z - 1`, `p* = (5 / 6, 5 / 6) ∈ (0, 1)²` solves `crraJumpPortfolioFocLiteral = 0`,
yet `crraJumpPortfolioFocVec ≠ 0` and `p = (24 / 25, 24 / 25) ∈ (0, 1)²` achieves strictly higher
objective value `1612 / 625 > 169 / 72`. -/
theorem crraJumpPortfolioFocLiteral_counterexample :
    let μZ : Measure ℝ := Measure.dirac (-Real.log 3)
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![29 / 12, 29 / 12]
    let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let σVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ψ : Fin 2 → ℝ → ℝ := fun _ z ↦ Real.exp z - 1
    let pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 6, 5 / 6]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 25, 24 / 25]
    (∀ i : Fin 2, pStar i ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ i : Fin 2, ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + q * ψ i (-Real.log 3)) ∧
    crraJumpPortfolioFocLiteral μZ 0 (1 / 2) μ lam σVec Sigma ψ pStar = 0 ∧
    crraJumpPortfolioFocVec μZ 0 (1 / 2) μ lam σVec Sigma ψ pStar ≠ 0 ∧
    crraJumpPortfolioObj μZ 0 (1 / 2) μ lam σVec Sigma ψ pStar <
      crraJumpPortfolioObj μZ 0 (1 / 2) μ lam σVec Sigma ψ p := by
  intro μZ μ lam σVec Sigma ψ pStar p
  have hexp : Real.exp (-Real.log 3) - 1 = -(2 / 3 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hpow49_half : (4 / 9 : ℝ) ^ (1 / 2 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow925_half : (9 / 25 : ℝ) ^ (1 / 2 : ℝ) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hcov : crraJumpCovMatrix σVec Sigma = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crraJumpCovMatrix_apply, σVec, Sigma]
  have hpStar_mem : ∀ i : Fin 2, pStar i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num [pStar]
  have hp_mem : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num [p]
  have hpos : ∀ i : Fin 2, ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + q * ψ i (-Real.log 3) :=
    fun _ q hq ↦ one_add_mul_exp_sub_one_pos hq
  have hlit : crraJumpPortfolioFocLiteral μZ 0 (1 / 2) μ lam σVec Sigma ψ pStar = 0 := by
    ext i
    have hsum : (∑ j : Fin 2, lam j * ∫ z, ψ j z * (1 + pStar j * ψ j z) ^ ((1 / 2 : ℝ) - 1)
        ∂μZ) = -2 := by
      rw [Fin.sum_univ_two]
      simp [μZ, ψ, hexp, lam, pStar]
      norm_num
    rw [crraJumpPortfolioFocLiteral_apply, hsum, hcov]
    fin_cases i <;> simp [μ, pStar, crraJumpMatVec_apply] <;> norm_num
  have hfoc_ne : crraJumpPortfolioFocVec μZ 0 (1 / 2) μ lam σVec Sigma ψ pStar ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [crraJumpPortfolioFocVec_apply, hcov] at hval
    simp [μ, pStar, crraJumpMatVec_apply, μZ, ψ, hexp, lam] at hval
    norm_num at hval
  have hobj_pStar : crraJumpPortfolioObj μZ 0 (1 / 2) μ lam σVec Sigma ψ pStar = 169 / 72 := by
    rw [crraJumpPortfolioObj_apply, crraJumpPortfolioDiffObj_apply, hcov, Fin.sum_univ_two]
    have hquad : ⟪pStar, crraJumpMatVec (1 : Matrix (Fin 2) (Fin 2) ℝ) pStar⟫_ℝ =
        2 * (5 / 6 : ℝ) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [pStar, crraJumpMatVec_apply]; norm_num
    have hlin : ⟪pStar, μ - (0 : ℝ) • crraJumpOnes 2⟫_ℝ = 2 * (5 / 6 : ℝ) * (29 / 12) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [pStar, μ]; norm_num
    simp only [hquad, hlin, μZ, integral_dirac, ψ, hexp, lam, pStar, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (1 : ℝ) + (5 / 6) * -(2 / 3) = 4 / 9 by norm_num, hpow49_half]
    norm_num
  have hobj_p : crraJumpPortfolioObj μZ 0 (1 / 2) μ lam σVec Sigma ψ p = 1612 / 625 := by
    rw [crraJumpPortfolioObj_apply, crraJumpPortfolioDiffObj_apply, hcov, Fin.sum_univ_two]
    have hquad : ⟪p, crraJumpMatVec (1 : Matrix (Fin 2) (Fin 2) ℝ) p⟫_ℝ =
        2 * (24 / 25 : ℝ) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [p, crraJumpMatVec_apply]; norm_num
    have hlin : ⟪p, μ - (0 : ℝ) • crraJumpOnes 2⟫_ℝ = 2 * (24 / 25 : ℝ) * (29 / 12) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p, μ]; norm_num
    simp only [hquad, hlin, μZ, integral_dirac, ψ, hexp, lam, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (1 : ℝ) + (24 / 25) * -(2 / 3) = 9 / 25 by norm_num, hpow925_half]
    norm_num
  refine ⟨hpStar_mem, hp_mem, hpos, hlit, hfoc_ne, ?_⟩
  rw [hobj_pStar, hobj_p]; norm_num

end Papers.arxiv_2505_15602

end
