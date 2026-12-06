module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Spohn, "The Popkov-Schütz two-lane
   lattice gas: Universality for general jump rates", arXiv:2510.12678 (v2),
   https://arxiv.org/abs/2510.12678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Popkov–Schütz Two-Lane Lattice Gas: Microscopic Rates, Rung Product Measure, and Currents

Formalizes Section 2 of Herbert Spohn, *The Popkov-Schütz two-lane lattice gas: Universality for
general jump rates* (`arXiv:2510.12678v2`): the eight nearest-neighbor exchange rates on a
two-lane ladder with spatial reflection symmetry, the rung-product stationary Gibbs distribution,
single-rung occupancy probabilities, and the exact steady-state current identity.

## Main declarations

- `Papers.arxiv_2510_12678.JumpRates`: Nonnegative exchange rate parameters
  `α, β, γ, δ, αTilde, βTilde, γTilde, δTilde ≥ 0` and stationarity predicate `IsStationary`.
- `Papers.arxiv_2510_12678.exchangeRateEta`, `exchangeRateZeta`, `bondCurrentEta`,
  `bondCurrentZeta`: Microscopic nearest-neighbor exchange rates and signed bond currents.
- `Papers.arxiv_2510_12678.omega`, `rungProb00`, `rungProb01`, `rungProb10`, `rungProb11`,
  `gibbsPMF`: Single-rung stationary probabilities and grand-canonical Gibbs mass function.
- `Papers.arxiv_2510_12678.currentEta`, `currentZeta`: Steady-state lane currents, their
  expectation identities, algebraic decomposition, and macroscopic reflection symmetry.

## Source correspondence

- Equations `(1)`–`(3)`: `exchangeRateEta`, `exchangeRateZeta`, `exchangeRateZeta_eq_reflect`,
  `currentEta_reflect_currentZeta`.
- Equations `(4)`–`(8)`: `gibbsPMF`, `IsStationary`, `rungProb00`–`rungProb11`, `omega`, `qParam`,
  `gibbsPMF_eq_rungProb`.
- Equations `(9)`–`(12)`: `aRate`–`dRate`, `expectedBondCurrentEta_eq_currentEta`, `currentEta`,
  `currentZeta`.

## Formalization Notes

In `PSgeneralLongRiv.tex` (`arXiv:2510.12678v2`), equation `(9)` omits a trailing factor `\Omega` in
its third term (`c(1 - u - v + \Omega)` instead of `c(1 - u - v + \Omega)\Omega`). The corrected
expression is used immediately by the author in equation `(12)` and is formalized in
`expectedBondCurrentEta_eq_currentEta` and `currentEta`.
-/

namespace Papers.arxiv_2510_12678

public section

/-! ### Jump rate parameters and stationarity -/

/-- Nonnegative nearest-neighbor exchange rate parameters for the two-lane Popkov–Schütz lattice
gas (`α, β, γ, δ, αTilde, βTilde, γTilde, δTilde ≥ 0`). -/
@[ext]
structure JumpRates where
  /-- Forward lane-1 jump rate when both opposite-lane sites are empty. -/
  α : ℝ
  /-- Forward lane-1 jump rate when both opposite-lane sites are occupied. -/
  β : ℝ
  /-- Forward lane-1 jump rate when `(ζ_j, ζ_{j+1}) = (1, 0)`. -/
  γ : ℝ
  /-- Forward lane-1 jump rate when `(ζ_j, ζ_{j+1}) = (0, 1)`. -/
  δ : ℝ
  /-- Backward lane-1 jump rate when both opposite-lane sites are empty. -/
  αTilde : ℝ
  /-- Backward lane-1 jump rate when both opposite-lane sites are occupied. -/
  βTilde : ℝ
  /-- Backward lane-1 jump rate when `(ζ_j, ζ_{j+1}) = (1, 0)`. -/
  γTilde : ℝ
  /-- Backward lane-1 jump rate when `(ζ_j, ζ_{j+1}) = (0, 1)`. -/
  δTilde : ℝ
  /-- Nonnegativity of `α`. -/
  α_nonneg : 0 ≤ α
  /-- Nonnegativity of `β`. -/
  β_nonneg : 0 ≤ β
  /-- Nonnegativity of `γ`. -/
  γ_nonneg : 0 ≤ γ
  /-- Nonnegativity of `δ`. -/
  δ_nonneg : 0 ≤ δ
  /-- Nonnegativity of `αTilde`. -/
  αTilde_nonneg : 0 ≤ αTilde
  /-- Nonnegativity of `βTilde`. -/
  βTilde_nonneg : 0 ≤ βTilde
  /-- Nonnegativity of `γTilde`. -/
  γTilde_nonneg : 0 ≤ γTilde
  /-- Nonnegativity of `δTilde`. -/
  δTilde_nonneg : 0 ≤ δTilde

attribute [nolint defsWithUnderscore] JumpRates.α JumpRates.β JumpRates.γ JumpRates.δ
attribute [nolint defsWithUnderscore] JumpRates.αTilde JumpRates.βTilde JumpRates.γTilde
attribute [nolint defsWithUnderscore] JumpRates.δTilde

/-- Effective bias `a = \alpha - \tilde{\alpha}` on empty opposite-lane rungs. -/
@[nolint defsWithUnderscore]
def aRate (r : JumpRates) : ℝ := r.α - r.αTilde

lemma aRate_def (r : JumpRates) : aRate r = r.α - r.αTilde := by unfold aRate; rfl

/-- Effective bias `b = \beta - \tilde{\beta}` on occupied opposite-lane rungs. -/
@[nolint defsWithUnderscore]
def bRate (r : JumpRates) : ℝ := r.β - r.βTilde

lemma bRate_def (r : JumpRates) : bRate r = r.β - r.βTilde := by unfold bRate; rfl

/-- Cross-coupling bias `c = \gamma - \tilde{\delta}` appearing in the steady-state current. -/
@[nolint defsWithUnderscore]
def cRate (r : JumpRates) : ℝ := r.γ - r.δTilde

lemma cRate_def (r : JumpRates) : cRate r = r.γ - r.δTilde := by unfold cRate; rfl

/-- Cross-coupling bias `d = \delta - \tilde{\gamma}` appearing in the steady-state current. -/
@[nolint defsWithUnderscore]
def dRate (r : JumpRates) : ℝ := r.δ - r.γTilde

lemma dRate_def (r : JumpRates) : dRate r = r.δ - r.γTilde := by unfold dRate; rfl

/-- Stationarity condition ensuring that the rung-product Gibbs measure with coupling parameter
`\nu` is invariant for the two-lane Popkov–Schütz dynamics:
`a = b = \gamma \mathrm{e}^{-\nu} - \tilde{\gamma} = \delta - \tilde{\delta} \mathrm{e}^{-\nu}`. -/
@[nolint defsWithUnderscore]
def IsStationary (r : JumpRates) (ν : ℝ) : Prop :=
  aRate r = bRate r ∧
    aRate r = r.γ * Real.exp (-ν) - r.γTilde ∧
    aRate r = r.δ - r.δTilde * Real.exp (-ν)

lemma isStationary_def (r : JumpRates) (ν : ℝ) :
    IsStationary r ν ↔
      aRate r = bRate r ∧
        aRate r = r.γ * Real.exp (-ν) - r.γTilde ∧
        aRate r = r.δ - r.δTilde * Real.exp (-ν) := Iff.rfl

/-- Cyclic TASEP specialization
(`\tilde{\alpha} = \tilde{\beta} = \tilde{\gamma} = \tilde{\delta} = 0`,
`\alpha = \beta = \delta = 1`, `\gamma = 1 + q`) for `q > -1`. -/
@[nolint defsWithUnderscore]
noncomputable def tasepCyclicRates (q : ℝ) (hq : -1 < q) : JumpRates where
  α := 1
  β := 1
  γ := 1 + q
  δ := 1
  αTilde := 0
  βTilde := 0
  γTilde := 0
  δTilde := 0
  α_nonneg := zero_le_one
  β_nonneg := zero_le_one
  γ_nonneg := by linarith
  δ_nonneg := zero_le_one
  αTilde_nonneg := le_rfl
  βTilde_nonneg := le_rfl
  γTilde_nonneg := le_rfl
  δTilde_nonneg := le_rfl

@[simp] lemma tasepCyclicRates_α (q : ℝ) (hq : -1 < q) : (tasepCyclicRates q hq).α = 1 := by
  unfold tasepCyclicRates; rfl
@[simp] lemma tasepCyclicRates_β (q : ℝ) (hq : -1 < q) : (tasepCyclicRates q hq).β = 1 := by
  unfold tasepCyclicRates; rfl
@[simp] lemma tasepCyclicRates_γ (q : ℝ) (hq : -1 < q) : (tasepCyclicRates q hq).γ = 1 + q := by
  unfold tasepCyclicRates; rfl
@[simp] lemma tasepCyclicRates_δ (q : ℝ) (hq : -1 < q) : (tasepCyclicRates q hq).δ = 1 := by
  unfold tasepCyclicRates; rfl
@[simp] lemma tasepCyclicRates_αTilde (q : ℝ) (hq : -1 < q) :
    (tasepCyclicRates q hq).αTilde = 0 := by unfold tasepCyclicRates; rfl
@[simp] lemma tasepCyclicRates_βTilde (q : ℝ) (hq : -1 < q) :
    (tasepCyclicRates q hq).βTilde = 0 := by unfold tasepCyclicRates; rfl
@[simp] lemma tasepCyclicRates_γTilde (q : ℝ) (hq : -1 < q) :
    (tasepCyclicRates q hq).γTilde = 0 := by unfold tasepCyclicRates; rfl
@[simp] lemma tasepCyclicRates_δTilde (q : ℝ) (hq : -1 < q) :
    (tasepCyclicRates q hq).δTilde = 0 := by unfold tasepCyclicRates; rfl

lemma tasepCyclicRates_aRate (q : ℝ) (hq : -1 < q) : aRate (tasepCyclicRates q hq) = 1 := by
  dsimp [aRate, tasepCyclicRates]; norm_num

lemma tasepCyclicRates_cRate (q : ℝ) (hq : -1 < q) : cRate (tasepCyclicRates q hq) = 1 + q := by
  dsimp [cRate, tasepCyclicRates]; ring

lemma tasepCyclicRates_dRate (q : ℝ) (hq : -1 < q) : dRate (tasepCyclicRates q hq) = 1 := by
  dsimp [dRate, tasepCyclicRates]; norm_num

/-- The cyclic TASEP rate family is stationary with coupling `\nu = \log(1 + q)`. -/
theorem tasepCyclicRates_isStationary (q : ℝ) (hq : -1 < q) :
    IsStationary (tasepCyclicRates q hq) (Real.log (1 + q)) := by
  have h1q : 0 < 1 + q := by linarith
  refine ⟨by dsimp [aRate, bRate, tasepCyclicRates], ?_, ?_⟩
  · dsimp [aRate, tasepCyclicRates]
    rw [Real.exp_neg, Real.exp_log h1q]
    field_simp [h1q.ne']
  · dsimp [aRate, tasepCyclicRates]
    ring

/-- Four-parameter family of stationary jump rates normalized to time scale `a = 1` for
`q > -1` and arbitrary nonnegative backward rates
`(\tilde{\alpha}, \tilde{\beta}, \tilde{\gamma}, \tilde{\delta}) \in [0, \infty)^4`. -/
@[nolint defsWithUnderscore]
noncomputable def generalStationaryRates (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    JumpRates where
  α := 1 + αT
  β := 1 + βT
  γ := (1 + q) * (1 + γT)
  δ := 1 + δT / (1 + q)
  αTilde := αT
  βTilde := βT
  γTilde := γT
  δTilde := δT
  α_nonneg := by linarith
  β_nonneg := by linarith
  γ_nonneg := mul_nonneg (by linarith) (by linarith)
  δ_nonneg := add_nonneg zero_le_one (div_nonneg hδT (by linarith))
  αTilde_nonneg := hαT
  βTilde_nonneg := hβT
  γTilde_nonneg := hγT
  δTilde_nonneg := hδT

@[simp] lemma generalStationaryRates_α (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).α = 1 + αT := by
  unfold generalStationaryRates; rfl

@[simp] lemma generalStationaryRates_β (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).β = 1 + βT := by
  unfold generalStationaryRates; rfl

@[simp] lemma generalStationaryRates_γ (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).γ = (1 + q) * (1 + γT) := by
  unfold generalStationaryRates; rfl

@[simp] lemma generalStationaryRates_δ (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).δ = 1 + δT / (1 + q) := by
  unfold generalStationaryRates; rfl

@[simp] lemma generalStationaryRates_αTilde (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).αTilde = αT := by
  unfold generalStationaryRates; rfl

@[simp] lemma generalStationaryRates_βTilde (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).βTilde = βT := by
  unfold generalStationaryRates; rfl

@[simp] lemma generalStationaryRates_γTilde (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).γTilde = γT := by
  unfold generalStationaryRates; rfl

@[simp] lemma generalStationaryRates_δTilde (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT).δTilde = δT := by
  unfold generalStationaryRates; rfl

lemma generalStationaryRates_aRate (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    aRate (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT) = 1 := by
  dsimp [aRate, generalStationaryRates]
  ring

/-- Every member of `generalStationaryRates` satisfies `IsStationary` at `\nu = \log(1 + q)`. -/
theorem generalStationaryRates_isStationary (q : ℝ) (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    IsStationary (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT)
      (Real.log (1 + q)) := by
  have h1q : 0 < 1 + q := by linarith
  refine ⟨by dsimp [aRate, bRate, generalStationaryRates]; ring, ?_, ?_⟩
  · dsimp [aRate, generalStationaryRates]
    rw [Real.exp_neg, Real.exp_log h1q]
    field_simp [h1q.ne']
    ring
  · dsimp [aRate, generalStationaryRates]
    rw [Real.exp_neg, Real.exp_log h1q]
    field_simp [h1q.ne']
    ring

/-! ### Microscopic nearest-neighbor exchange rates and bond currents -/

/-- Real-valued occupation indicator (`1` if occupied, `0` if empty). -/
@[nolint defsWithUnderscore]
def occ (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma occ_false : occ false = 0 := by unfold occ; rfl
@[simp] lemma occ_true : occ true = 1 := by unfold occ; rfl

lemma one_sub_occ (b : Bool) : 1 - occ b = occ (!b) := by
  cases b <;> simp

/-- Total nearest-neighbor exchange rate `c_{j,j+1}^\eta` on lane 1 given local occupations
`(\eta_j, \eta_{j+1}, \zeta_j, \zeta_{j+1})`. -/
@[nolint defsWithUnderscore]
def exchangeRateEta (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) : ℝ :=
  occ η₀ * (1 - occ η₁) *
    (r.α * (1 - occ ζ₀) * (1 - occ ζ₁) + r.β * occ ζ₀ * occ ζ₁ +
      r.γ * occ ζ₀ * (1 - occ ζ₁) + r.δ * (1 - occ ζ₀) * occ ζ₁) +
  (1 - occ η₀) * occ η₁ *
    (r.αTilde * (1 - occ ζ₀) * (1 - occ ζ₁) + r.βTilde * occ ζ₀ * occ ζ₁ +
      r.γTilde * occ ζ₀ * (1 - occ ζ₁) + r.δTilde * (1 - occ ζ₀) * occ ζ₁)

lemma exchangeRateEta_def (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    exchangeRateEta r η₀ η₁ ζ₀ ζ₁ =
      occ η₀ * (1 - occ η₁) *
        (r.α * (1 - occ ζ₀) * (1 - occ ζ₁) + r.β * occ ζ₀ * occ ζ₁ +
          r.γ * occ ζ₀ * (1 - occ ζ₁) + r.δ * (1 - occ ζ₀) * occ ζ₁) +
      (1 - occ η₀) * occ η₁ *
        (r.αTilde * (1 - occ ζ₀) * (1 - occ ζ₁) + r.βTilde * occ ζ₀ * occ ζ₁ +
          r.γTilde * occ ζ₀ * (1 - occ ζ₁) + r.δTilde * (1 - occ ζ₀) * occ ζ₁) := by
  unfold exchangeRateEta; rfl

/-- Total nearest-neighbor exchange rate `c_{j,j+1}^\zeta` on lane 2 given local occupations
`(\eta_j, \eta_{j+1}, \zeta_j, \zeta_{j+1})`. -/
@[nolint defsWithUnderscore]
def exchangeRateZeta (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) : ℝ :=
  occ ζ₀ * (1 - occ ζ₁) *
    (r.αTilde * (1 - occ η₀) * (1 - occ η₁) + r.βTilde * occ η₀ * occ η₁ +
      r.δTilde * occ η₀ * (1 - occ η₁) + r.γTilde * (1 - occ η₀) * occ η₁) +
  (1 - occ ζ₀) * occ ζ₁ *
    (r.α * (1 - occ η₀) * (1 - occ η₁) + r.β * occ η₀ * occ η₁ +
      r.δ * occ η₀ * (1 - occ η₁) + r.γ * (1 - occ η₀) * occ η₁)

lemma exchangeRateZeta_def (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    exchangeRateZeta r η₀ η₁ ζ₀ ζ₁ =
      occ ζ₀ * (1 - occ ζ₁) *
        (r.αTilde * (1 - occ η₀) * (1 - occ η₁) + r.βTilde * occ η₀ * occ η₁ +
          r.δTilde * occ η₀ * (1 - occ η₁) + r.γTilde * (1 - occ η₀) * occ η₁) +
      (1 - occ ζ₀) * occ ζ₁ *
        (r.α * (1 - occ η₀) * (1 - occ η₁) + r.β * occ η₀ * occ η₁ +
          r.δ * occ η₀ * (1 - occ η₁) + r.γ * (1 - occ η₀) * occ η₁) := by
  unfold exchangeRateZeta; rfl

/-- Spatial reflection `(j, j+1) \leftrightarrow (j+1, j)` combined with lane exchange
`\eta \leftrightarrow \zeta` transforms `c^\eta` into `c^\zeta`. -/
theorem exchangeRateZeta_eq_reflect (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    exchangeRateZeta r η₀ η₁ ζ₀ ζ₁ = exchangeRateEta r ζ₁ ζ₀ η₁ η₀ := by
  simp only [exchangeRateZeta_def, exchangeRateEta_def]
  ring

/-- Nonnegativity of lane-1 exchange rates. -/
theorem exchangeRateEta_nonneg (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    0 ≤ exchangeRateEta r η₀ η₁ ζ₀ ζ₁ := by
  cases η₀ <;> cases η₁ <;> cases ζ₀ <;> cases ζ₁ <;>
    simp [exchangeRateEta_def, r.α_nonneg, r.β_nonneg, r.γ_nonneg, r.δ_nonneg,
      r.αTilde_nonneg, r.βTilde_nonneg, r.γTilde_nonneg, r.δTilde_nonneg]

/-- Nonnegativity of lane-2 exchange rates. -/
theorem exchangeRateZeta_nonneg (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    0 ≤ exchangeRateZeta r η₀ η₁ ζ₀ ζ₁ := by
  rw [exchangeRateZeta_eq_reflect]
  exact exchangeRateEta_nonneg r ζ₁ ζ₀ η₁ η₀

/-- Signed instantaneous particle current across bond `(j, j+1)` on lane 1 (rightward jump rate
minus leftward jump rate). -/
@[nolint defsWithUnderscore]
def bondCurrentEta (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) : ℝ :=
  occ η₀ * (1 - occ η₁) *
    (r.α * (1 - occ ζ₀) * (1 - occ ζ₁) + r.β * occ ζ₀ * occ ζ₁ +
      r.γ * occ ζ₀ * (1 - occ ζ₁) + r.δ * (1 - occ ζ₀) * occ ζ₁) -
  (1 - occ η₀) * occ η₁ *
    (r.αTilde * (1 - occ ζ₀) * (1 - occ ζ₁) + r.βTilde * occ ζ₀ * occ ζ₁ +
      r.γTilde * occ ζ₀ * (1 - occ ζ₁) + r.δTilde * (1 - occ ζ₀) * occ ζ₁)

lemma bondCurrentEta_def (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    bondCurrentEta r η₀ η₁ ζ₀ ζ₁ =
      occ η₀ * (1 - occ η₁) *
        (r.α * (1 - occ ζ₀) * (1 - occ ζ₁) + r.β * occ ζ₀ * occ ζ₁ +
          r.γ * occ ζ₀ * (1 - occ ζ₁) + r.δ * (1 - occ ζ₀) * occ ζ₁) -
      (1 - occ η₀) * occ η₁ *
        (r.αTilde * (1 - occ ζ₀) * (1 - occ ζ₁) + r.βTilde * occ ζ₀ * occ ζ₁ +
          r.γTilde * occ ζ₀ * (1 - occ ζ₁) + r.δTilde * (1 - occ ζ₀) * occ ζ₁) := by
  unfold bondCurrentEta; rfl

/-- Signed instantaneous particle current across bond `(j, j+1)` on lane 2. -/
@[nolint defsWithUnderscore]
def bondCurrentZeta (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) : ℝ :=
  occ ζ₀ * (1 - occ ζ₁) *
    (r.αTilde * (1 - occ η₀) * (1 - occ η₁) + r.βTilde * occ η₀ * occ η₁ +
      r.δTilde * occ η₀ * (1 - occ η₁) + r.γTilde * (1 - occ η₀) * occ η₁) -
  (1 - occ ζ₀) * occ ζ₁ *
    (r.α * (1 - occ η₀) * (1 - occ η₁) + r.β * occ η₀ * occ η₁ +
      r.δ * occ η₀ * (1 - occ η₁) + r.γ * (1 - occ η₀) * occ η₁)

lemma bondCurrentZeta_def (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    bondCurrentZeta r η₀ η₁ ζ₀ ζ₁ =
      occ ζ₀ * (1 - occ ζ₁) *
        (r.αTilde * (1 - occ η₀) * (1 - occ η₁) + r.βTilde * occ η₀ * occ η₁ +
          r.δTilde * occ η₀ * (1 - occ η₁) + r.γTilde * (1 - occ η₀) * occ η₁) -
      (1 - occ ζ₀) * occ ζ₁ *
        (r.α * (1 - occ η₀) * (1 - occ η₁) + r.β * occ η₀ * occ η₁ +
          r.δ * occ η₀ * (1 - occ η₁) + r.γ * (1 - occ η₀) * occ η₁) := by
  unfold bondCurrentZeta; rfl

/-- Spatial reflection and lane swap reverses the sign of the instantaneous bond current. -/
theorem bondCurrentZeta_eq_neg_reflect (r : JumpRates) (η₀ η₁ ζ₀ ζ₁ : Bool) :
    bondCurrentZeta r η₀ η₁ ζ₀ ζ₁ = - bondCurrentEta r ζ₁ ζ₀ η₁ η₀ := by
  simp only [bondCurrentZeta_def, bondCurrentEta_def]
  ring

/-! ### Rung-product Gibbs distribution and single-rung probabilities -/

/-- Correlation parameter `q = \mathrm{e}^{\nu} - 1 > -1`. -/
@[nolint defsWithUnderscore]
noncomputable def qParam (ν : ℝ) : ℝ := Real.exp ν - 1

lemma qParam_def (ν : ℝ) : qParam ν = Real.exp ν - 1 := by unfold qParam; rfl

lemma one_add_qParam (ν : ℝ) : 1 + qParam ν = Real.exp ν := by
  rw [qParam_def]; ring

lemma neg_one_lt_qParam (ν : ℝ) : -1 < qParam ν := by
  have h := Real.exp_pos ν
  rw [qParam_def]
  linarith

/-- Quadratic discriminant `(1 + q(1 - u - v))^2 + 4 q u v` determining the rung pair occupancy
`\Omega`. -/
@[nolint defsWithUnderscore]
def omegaDiscriminant (q u v : ℝ) : ℝ :=
  (1 + q * (1 - u - v)) ^ 2 + 4 * q * u * v

lemma omegaDiscriminant_def (q u v : ℝ) :
    omegaDiscriminant q u v = (1 + q * (1 - u - v)) ^ 2 + 4 * q * u * v := by
  unfold omegaDiscriminant; rfl

/-- Expansion of `omegaDiscriminant` around `q = -1` showing nonnegativity on `[0, 1]^2`. -/
private lemma omegaDiscriminant_expand (q u v : ℝ) :
    omegaDiscriminant q u v =
      (u - v) ^ 2 + 2 * (u * (1 - u) + v * (1 - v)) * (q + 1) +
        (1 - u - v) ^ 2 * (q + 1) ^ 2 := by
  rw [omegaDiscriminant_def]
  ring

private lemma omegaDiscriminant_nonneg {q u v : ℝ} (hq : -1 < q)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ omegaDiscriminant q u v := by
  rw [omegaDiscriminant_expand]
  have hq1 : 0 ≤ q + 1 := by linarith
  have hu : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have hv : 0 ≤ v * (1 - v) := mul_nonneg hv0 (by linarith)
  positivity

/-- Positivity of the discriminant for all `q > -1` and interior densities `u, v \in (0, 1)`. -/
theorem omegaDiscriminant_pos {q u v : ℝ} (hq : -1 < q)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < omegaDiscriminant q u v := by
  rw [omegaDiscriminant_expand]
  have hq1 : 0 < q + 1 := by linarith
  have hu : 0 < u * (1 - u) := mul_pos hu0 (by linarith)
  have hv : 0 < v * (1 - v) := mul_pos hv0 (by linarith)
  have ht1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
  have ht2 : 0 < 2 * (u * (1 - u) + v * (1 - v)) * (q + 1) := by positivity
  have ht3 : 0 ≤ (1 - u - v) ^ 2 * (q + 1) ^ 2 := by positivity
  linarith

/-- Joint rung occupancy `\Omega = p_{11}` as a function of `q > -1` and densities `u, v`,
defined by `\frac{1}{2q}(-1 - q(1 - u - v) + \sqrt{(1 + q(1 - u - v))^2 + 4 q u v})` for
`q \ne 0` and continuously extended by `u v` at `q = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def omega (q u v : ℝ) : ℝ :=
  if q = 0 then u * v
  else (-1 - q * (1 - u - v) + Real.sqrt (omegaDiscriminant q u v)) / (2 * q)

lemma omega_eq_of_ne_zero {q : ℝ} (hq : q ≠ 0) (u v : ℝ) :
    omega q u v = (-1 - q * (1 - u - v) + Real.sqrt (omegaDiscriminant q u v)) / (2 * q) := by
  unfold omega; simp [hq]

@[simp]
lemma omega_zero (u v : ℝ) : omega 0 u v = u * v := by unfold omega; simp

lemma omega_symm (q u v : ℝ) : omega q u v = omega q v u := by
  by_cases hq : q = 0
  · simp [hq, mul_comm]
  · simp only [omega_eq_of_ne_zero hq]
    congr 2
    · ring
    · congr 1; rw [omegaDiscriminant_def, omegaDiscriminant_def]; ring

private lemma omega_denom_pos {q u v : ℝ} (hq : -1 < q)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < 1 + q * (1 - u - v) + Real.sqrt (omegaDiscriminant q u v) := by
  have hdisc_pos : 0 < omegaDiscriminant q u v := omegaDiscriminant_pos hq hu0 hu1 hv0 hv1
  by_cases hq_pos : 0 < q
  · have hgt : (1 + q * (1 - u - v)) ^ 2 < omegaDiscriminant q u v := by
      rw [omegaDiscriminant_def]
      have : 0 < 4 * q * u * v := by positivity
      linarith
    have habs : |1 + q * (1 - u - v)| < Real.sqrt (omegaDiscriminant q u v) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    linarith [neg_abs_le (1 + q * (1 - u - v))]
  · have h1uv : 1 - u - v ≤ 1 := by linarith
    have hbase : 0 < 1 + q * (1 - u - v) := by nlinarith
    linarith [Real.sqrt_pos.mpr hdisc_pos]

/-- Rationalized form of `\Omega` valid for all `q > -1` and interior `u, v \in (0, 1)`. -/
theorem omega_rationalized {q u v : ℝ} (hq : -1 < q)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    omega q u v =
      (2 * u * v) / (1 + q * (1 - u - v) + Real.sqrt (omegaDiscriminant q u v)) := by
  have hdisc_pos : 0 < omegaDiscriminant q u v := omegaDiscriminant_pos hq hu0 hu1 hv0 hv1
  have hsqrt_sq : Real.sqrt (omegaDiscriminant q u v) ^ 2 = omegaDiscriminant q u v :=
    Real.sq_sqrt hdisc_pos.le
  by_cases hq0 : q = 0
  · subst hq0
    have hdisc0 : omegaDiscriminant 0 u v = 1 := by rw [omegaDiscriminant_def]; ring
    rw [omega_zero, hdisc0, Real.sqrt_one]
    ring
  · rw [omega_eq_of_ne_zero hq0]
    have hden_pos := omega_denom_pos hq hu0 hu1 hv0 hv1
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hq0) hden_pos.ne']
    have hdiff :
        (-1 - q * (1 - u - v) + Real.sqrt (omegaDiscriminant q u v)) *
            (1 + q * (1 - u - v) + Real.sqrt (omegaDiscriminant q u v)) =
          Real.sqrt (omegaDiscriminant q u v) ^ 2 - (1 + q * (1 - u - v)) ^ 2 := by ring
    rw [hdiff, hsqrt_sq, omegaDiscriminant_def]
    ring

/-- Value of `\Omega` at half-filling `u = v = 1/2` for `q > -1`. -/
theorem omega_half_half {q : ℝ} (hq : -1 < q) :
    omega q (1 / 2) (1 / 2) = 1 / (2 * (Real.sqrt (1 + q) + 1)) := by
  rw [omega_rationalized hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hdisc : omegaDiscriminant q (1 / 2) (1 / 2) = 1 + q := by
    rw [omegaDiscriminant_def]; ring
  rw [hdisc]
  have h1 : 1 + q * (1 - (1 / 2 : ℝ) - 1 / 2) = 1 := by ring
  rw [h1]
  have hden : 1 + Real.sqrt (1 + q) ≠ 0 := by linarith [Real.sqrt_nonneg (1 + q)]
  field_simp [hden]
  ring

/-- Single-rung empty-empty probability `p_{00} = 1 - u - v + \Omega`. -/
@[nolint defsWithUnderscore]
noncomputable def rungProb00 (q u v : ℝ) : ℝ := 1 - u - v + omega q u v

lemma rungProb00_def (q u v : ℝ) : rungProb00 q u v = 1 - u - v + omega q u v := by
  unfold rungProb00; rfl

/-- Single-rung empty-occupied probability `p_{01} = v - \Omega`. -/
@[nolint defsWithUnderscore]
noncomputable def rungProb01 (q u v : ℝ) : ℝ := v - omega q u v

lemma rungProb01_def (q u v : ℝ) : rungProb01 q u v = v - omega q u v := by
  unfold rungProb01; rfl

/-- Single-rung occupied-empty probability `p_{10} = u - \Omega`. -/
@[nolint defsWithUnderscore]
noncomputable def rungProb10 (q u v : ℝ) : ℝ := u - omega q u v

lemma rungProb10_def (q u v : ℝ) : rungProb10 q u v = u - omega q u v := by
  unfold rungProb10; rfl

/-- Single-rung occupied-occupied probability `p_{11} = \Omega`. -/
@[nolint defsWithUnderscore]
noncomputable def rungProb11 (q u v : ℝ) : ℝ := omega q u v

lemma rungProb11_def (q u v : ℝ) : rungProb11 q u v = omega q u v := by
  unfold rungProb11; rfl

/-- Single-rung probability mass `p_{\eta,\zeta}` indexed by `Bool × Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def rungProb (q u v : ℝ) : Bool × Bool → ℝ
  | (false, false) => rungProb00 q u v
  | (false, true) => rungProb01 q u v
  | (true, false) => rungProb10 q u v
  | (true, true) => rungProb11 q u v

@[simp] lemma rungProb_false_false (q u v : ℝ) :
    rungProb q u v (false, false) = rungProb00 q u v := by unfold rungProb; rfl
@[simp] lemma rungProb_false_true (q u v : ℝ) :
    rungProb q u v (false, true) = rungProb01 q u v := by unfold rungProb; rfl
@[simp] lemma rungProb_true_false (q u v : ℝ) :
    rungProb q u v (true, false) = rungProb10 q u v := by unfold rungProb; rfl
@[simp] lemma rungProb_true_true (q u v : ℝ) :
    rungProb q u v (true, true) = rungProb11 q u v := by unfold rungProb; rfl

/-- Normalization of the four single-rung probabilities: `p_{00} + p_{01} + p_{10} + p_{11} = 1`. -/
theorem rungProb_sum_one (q u v : ℝ) :
    rungProb00 q u v + rungProb01 q u v + rungProb10 q u v + rungProb11 q u v = 1 := by
  simp only [rungProb00_def, rungProb01_def, rungProb10_def, rungProb11_def]
  ring

/-- Top-lane marginal density `p_{10} + p_{11} = u`. -/
theorem rungProb_marginal_eta (q u v : ℝ) :
    rungProb10 q u v + rungProb11 q u v = u := by
  simp only [rungProb10_def, rungProb11_def]
  ring

/-- Bottom-lane marginal density `p_{01} + p_{11} = v`. -/
theorem rungProb_marginal_zeta (q u v : ℝ) :
    rungProb01 q u v + rungProb11 q u v = v := by
  simp only [rungProb01_def, rungProb11_def]
  ring

/-- Quadratic Gibbs relation `(1 + q) p_{00} p_{11} = p_{01} p_{10}` satisfied by `\Omega`. -/
theorem rungProb_gibbs_relation {q u v : ℝ} (hq : -1 < q)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 + q) * rungProb00 q u v * rungProb11 q u v = rungProb01 q u v * rungProb10 q u v := by
  simp only [rungProb00_def, rungProb01_def, rungProb10_def, rungProb11_def]
  by_cases hq0 : q = 0
  · subst hq0; simp; ring
  · rw [omega_eq_of_ne_zero hq0]
    have hdisc_nonneg : 0 ≤ omegaDiscriminant q u v :=
      omegaDiscriminant_nonneg hq hu0 hu1 hv0 hv1
    have hsqrt_sq : Real.sqrt (omegaDiscriminant q u v) ^ 2 = omegaDiscriminant q u v :=
      Real.sq_sqrt hdisc_nonneg
    set S := Real.sqrt (omegaDiscriminant q u v)
    set B := 1 + q * (1 - u - v)
    have h2q : (2 * q) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hq0)
    apply mul_left_cancel₀ h2q
    have hlhs :
        (2 * q) ^ 2 * ((1 + q) * (1 - u - v + (-1 - q * (1 - u - v) + S) / (2 * q)) *
          ((-1 - q * (1 - u - v) + S) / (2 * q))) =
        (1 + q) * (2 * q * (1 - u - v) + (-B + S)) * (-B + S) := by
      dsimp [B]; field_simp [hq0]; ring
    have hrhs :
        (2 * q) ^ 2 * ((v - (-1 - q * (1 - u - v) + S) / (2 * q)) *
          (u - (-1 - q * (1 - u - v) + S) / (2 * q))) =
        (2 * q * v - (-B + S)) * (2 * q * u - (-B + S)) := by
      dsimp [B]; field_simp [hq0]; ring
    rw [hlhs, hrhs]
    have hS2 : S ^ 2 = B ^ 2 + 4 * q * u * v := by
      dsimp [S, B]; rw [hsqrt_sq, omegaDiscriminant_def]
    linear_combination q * hS2

private lemma omega_lt_left {q u v : ℝ} (hq : -1 < q)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    omega q u v < u := by
  have hdisc_pos : 0 < omegaDiscriminant q u v := omegaDiscriminant_pos hq hu0 hu1 hv0 hv1
  have hid :
      omegaDiscriminant q u v - (1 + q * (1 + u - v)) ^ 2 =
        -4 * q * u * (1 + q) * (1 - v) := by
    rw [omegaDiscriminant_def]; ring
  have h1q : 0 < 1 + q := by linarith
  have h1v : 0 < 1 - v := by linarith
  by_cases hq0 : q = 0
  · subst hq0; rw [omega_zero]; nlinarith
  · rw [omega_eq_of_ne_zero hq0]
    by_cases hq_pos : 0 < q
    · have hneg : -4 * q * u * (1 + q) * (1 - v) < 0 := by
        have : 0 < 4 * q * u * (1 + q) * (1 - v) := by positivity
        linarith
      have hlt : omegaDiscriminant q u v < (1 + q * (1 + u - v)) ^ 2 := by linarith
      have hpos : 0 < 1 + q * (1 + u - v) := by nlinarith
      have hsqrt : Real.sqrt (omegaDiscriminant q u v) < 1 + q * (1 + u - v) := by
        rw [← Real.sqrt_sq hpos.le]
        exact Real.sqrt_lt_sqrt hdisc_pos.le hlt
      rw [div_lt_iff₀ (by positivity)]
      linarith
    · have hq_neg : q < 0 := lt_of_le_of_ne (not_lt.mp hq_pos) hq0
      have hpos4 : 0 < -4 * q * u * (1 + q) * (1 - v) := by
        have hnq : 0 < -q := by linarith
        have : 0 < 4 * (-q) * u * (1 + q) * (1 - v) := by positivity
        linarith
      have hgt : (1 + q * (1 + u - v)) ^ 2 < omegaDiscriminant q u v := by linarith
      have hsqrt : 1 + q * (1 + u - v) < Real.sqrt (omegaDiscriminant q u v) := by
        have habs : |1 + q * (1 + u - v)| < Real.sqrt (omegaDiscriminant q u v) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
        exact lt_of_le_of_lt (le_abs_self _) habs
      rw [div_lt_iff_of_neg (by linarith)]
      linarith

/-- Strict positivity of all four single-rung probabilities for `q > -1` and `u, v \in (0, 1)`. -/
theorem rungProb_pos {q u v : ℝ} (hq : -1 < q)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) (ez : Bool × Bool) :
    0 < rungProb q u v ez := by
  have hOm_pos : 0 < omega q u v := by
    rw [omega_rationalized hq hu0 hu1 hv0 hv1]
    exact div_pos (by positivity) (omega_denom_pos hq hu0 hu1 hv0 hv1)
  have hOm_u : omega q u v < u := omega_lt_left hq hu0 hu1 hv0 hv1
  have hOm_v : omega q u v < v := by
    rw [omega_symm]; exact omega_lt_left hq hv0 hv1 hu0 hu1
  have hrel := rungProb_gibbs_relation hq hu0.le hu1.le hv0.le hv1.le
  have h1q : 0 < 1 + q := by linarith
  have hp11_pos : 0 < rungProb11 q u v := by rw [rungProb11_def]; exact hOm_pos
  have hp01_pos : 0 < rungProb01 q u v := by rw [rungProb01_def]; linarith
  have hp10_pos : 0 < rungProb10 q u v := by rw [rungProb10_def]; linarith
  have hp00_pos : 0 < rungProb00 q u v := by
    have hrhs : 0 < rungProb01 q u v * rungProb10 q u v := mul_pos hp01_pos hp10_pos
    rw [← hrel] at hrhs
    have hfac : 0 < (1 + q) * rungProb11 q u v := by positivity
    nlinarith
  rcases ez with ⟨_ | _, _ | _⟩
  · exact hp00_pos
  · exact hp01_pos
  · exact hp10_pos
  · exact hp11_pos

/-- Unnormalized single-rung Gibbs weight `\exp(-\nu \eta \zeta + \mu_1 \eta + \mu_2 \zeta)`. -/
@[nolint defsWithUnderscore]
noncomputable def gibbsWeight (ν μ₁ μ₂ : ℝ) (ez : Bool × Bool) : ℝ :=
  Real.exp (-ν * occ ez.1 * occ ez.2 + μ₁ * occ ez.1 + μ₂ * occ ez.2)

lemma gibbsWeight_def (ν μ₁ μ₂ : ℝ) (ez : Bool × Bool) :
    gibbsWeight ν μ₁ μ₂ ez =
      Real.exp (-ν * occ ez.1 * occ ez.2 + μ₁ * occ ez.1 + μ₂ * occ ez.2) := by
  unfold gibbsWeight; rfl

lemma gibbsWeight_pos (ν μ₁ μ₂ : ℝ) (ez : Bool × Bool) : 0 < gibbsWeight ν μ₁ μ₂ ez := by
  rw [gibbsWeight_def]; exact Real.exp_pos _

/-- Single-rung partition function
`Z = \sum_{\eta,\zeta \in \{0,1\}} \exp(-\nu \eta \zeta + \mu_1 \eta + \mu_2 \zeta)`. -/
@[nolint defsWithUnderscore]
noncomputable def gibbsPartition (ν μ₁ μ₂ : ℝ) : ℝ :=
  ∑ ez : Bool × Bool, gibbsWeight ν μ₁ μ₂ ez

lemma gibbsPartition_def (ν μ₁ μ₂ : ℝ) :
    gibbsPartition ν μ₁ μ₂ = ∑ ez : Bool × Bool, gibbsWeight ν μ₁ μ₂ ez := by
  unfold gibbsPartition; rfl

lemma gibbsPartition_pos (ν μ₁ μ₂ : ℝ) : 0 < gibbsPartition ν μ₁ μ₂ := by
  rw [gibbsPartition_def]
  exact Finset.sum_pos (fun ez _ => gibbsWeight_pos ν μ₁ μ₂ ez) Finset.univ_nonempty

/-- Single-rung grand-canonical Gibbs mass function `P(\eta, \zeta)` on `Bool × Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def gibbsPMF (ν μ₁ μ₂ : ℝ) : PMF (Bool × Bool) :=
  ⟨fun ez => ENNReal.ofReal (gibbsWeight ν μ₁ μ₂ ez / gibbsPartition ν μ₁ μ₂), by
    have hsum :
        (∑ ez : Bool × Bool,
          ENNReal.ofReal (gibbsWeight ν μ₁ μ₂ ez / gibbsPartition ν μ₁ μ₂)) =
        ENNReal.ofReal
          (∑ ez : Bool × Bool, gibbsWeight ν μ₁ μ₂ ez / gibbsPartition ν μ₁ μ₂) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      intro ez _
      exact div_nonneg (gibbsWeight_pos ν μ₁ μ₂ ez).le (gibbsPartition_pos ν μ₁ μ₂).le
    have hsum1 :
        (∑ ez : Bool × Bool, gibbsWeight ν μ₁ μ₂ ez / gibbsPartition ν μ₁ μ₂) = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← gibbsPartition_def]
      exact mul_inv_cancel₀ (gibbsPartition_pos ν μ₁ μ₂).ne'
    rw [hsum1, ENNReal.ofReal_one] at hsum
    simpa only [← hsum] using hasSum_fintype
      (fun ez : Bool × Bool => ENNReal.ofReal (gibbsWeight ν μ₁ μ₂ ez / gibbsPartition ν μ₁ μ₂))⟩

lemma gibbsPMF_toReal (ν μ₁ μ₂ : ℝ) (ez : Bool × Bool) :
    (gibbsPMF ν μ₁ μ₂ ez).toReal = gibbsWeight ν μ₁ μ₂ ez / gibbsPartition ν μ₁ μ₂ := by
  change (ENNReal.ofReal (gibbsWeight ν μ₁ μ₂ ez / gibbsPartition ν μ₁ μ₂)).toReal = _
  exact ENNReal.toReal_ofReal
    (div_nonneg (gibbsWeight_pos ν μ₁ μ₂ ez).le (gibbsPartition_pos ν μ₁ μ₂).le)

/-- Exact identification of the grand-canonical Gibbs distribution `(4)` with the
density-parametrized single-rung probabilities `(6)`–`(8)` (`q = \mathrm{e}^{\nu} - 1`). -/
theorem gibbsPMF_eq_rungProb (ν μ₁ μ₂ : ℝ) (ez : Bool × Bool) :
    let u := (gibbsPMF ν μ₁ μ₂ (true, false)).toReal + (gibbsPMF ν μ₁ μ₂ (true, true)).toReal
    let v := (gibbsPMF ν μ₁ μ₂ (false, true)).toReal + (gibbsPMF ν μ₁ μ₂ (true, true)).toReal
    (gibbsPMF ν μ₁ μ₂ ez).toReal = rungProb (qParam ν) u v ez := by
  intro u v
  set p00 := (gibbsPMF ν μ₁ μ₂ (false, false)).toReal
  set p01 := (gibbsPMF ν μ₁ μ₂ (false, true)).toReal
  set p10 := (gibbsPMF ν μ₁ μ₂ (true, false)).toReal
  set p11 := (gibbsPMF ν μ₁ μ₂ (true, true)).toReal
  have hp00 : 0 < p00 := by
    dsimp [p00]; rw [gibbsPMF_toReal]
    exact div_pos (gibbsWeight_pos _ _ _ _) (gibbsPartition_pos _ _ _)
  have hp01 : 0 < p01 := by
    dsimp [p01]; rw [gibbsPMF_toReal]
    exact div_pos (gibbsWeight_pos _ _ _ _) (gibbsPartition_pos _ _ _)
  have hp10 : 0 < p10 := by
    dsimp [p10]; rw [gibbsPMF_toReal]
    exact div_pos (gibbsWeight_pos _ _ _ _) (gibbsPartition_pos _ _ _)
  have hp11 : 0 < p11 := by
    dsimp [p11]; rw [gibbsPMF_toReal]
    exact div_pos (gibbsWeight_pos _ _ _ _) (gibbsPartition_pos _ _ _)
  have hsum1 : p00 + p01 + p10 + p11 = 1 := by
    simp only [p00, p01, p10, p11, gibbsPMF_toReal]
    rw [← add_div, ← add_div, ← add_div]
    have hZ : gibbsPartition ν μ₁ μ₂ =
        gibbsWeight ν μ₁ μ₂ (false, false) + gibbsWeight ν μ₁ μ₂ (false, true) +
        gibbsWeight ν μ₁ μ₂ (true, false) + gibbsWeight ν μ₁ μ₂ (true, true) := by
      simp [gibbsPartition_def, Fintype.sum_prod_type]
      ring
    rw [← hZ, div_self (gibbsPartition_pos _ _ _).ne']
  have hratio : (1 + qParam ν) * p00 * p11 = p01 * p10 := by
    simp only [p00, p01, p10, p11, gibbsPMF_toReal, one_add_qParam, gibbsWeight_def,
      occ_false, occ_true]
    have hZ := (gibbsPartition_pos ν μ₁ μ₂).ne'
    field_simp [hZ]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hp00_eq : p00 = 1 - u - v + p11 := by dsimp [u, v, p00, p01, p10, p11] at *; linarith
  have hp01_eq : p01 = v - p11 := by dsimp [v, p01, p11]; ring
  have hp10_eq : p10 = u - p11 := by dsimp [u, p10, p11]; ring
  have hOm : omega (qParam ν) u v = p11 := by
    by_cases hq0 : qParam ν = 0
    · rw [hq0, omega_zero]
      rw [hq0, hp00_eq, hp01_eq, hp10_eq] at hratio
      linarith [show (1 + 0) * (1 - u - v + p11) * p11 = (1 - u - v + p11) * p11 by ring,
        show (v - p11) * (u - p11) = u * v - (u + v) * p11 + p11 ^ 2 by ring]
    · rw [omega_eq_of_ne_zero hq0]
      have hquad : qParam ν * p11 ^ 2 + (1 + qParam ν * (1 - u - v)) * p11 - u * v = 0 := by
        rw [hp00_eq, hp01_eq, hp10_eq] at hratio
        linarith
      have hsq : (2 * qParam ν * p11 + 1 + qParam ν * (1 - u - v)) ^ 2 =
          omegaDiscriminant (qParam ν) u v := by
        rw [omegaDiscriminant_def]
        linear_combination 4 * qParam ν * hquad
      have hpos_root : 0 ≤ 2 * qParam ν * p11 + 1 + qParam ν * (1 - u - v) := by
        by_cases hq_pos : 0 < qParam ν
        · have h1 : 2 * qParam ν * p11 + 1 + qParam ν * (1 - u - v) =
              (1 + qParam ν) * p00 + p01 + p10 + (1 + qParam ν) * p11 := by
            dsimp [u, v, p00, p01, p10, p11] at hsum1 ⊢
            linear_combination -(1 + qParam ν) * hsum1
          rw [h1]
          positivity
        · push Not at hq_pos
          have h1q : 0 < 1 + qParam ν := by linarith [neg_one_lt_qParam ν]
          have hlin : 2 * qParam ν * p11 + 1 + qParam ν * (1 - u - v) =
              1 + qParam ν * (1 - u - v + 2 * p11) := by ring
          have hbd : 1 - u - v + 2 * p11 ≤ 1 := by
            have hid : 1 - u - v + 2 * p11 = p00 + p11 := by rw [hp00_eq]; ring
            linarith
          rw [hlin]
          nlinarith
      have hsqrt_eq : Real.sqrt (omegaDiscriminant (qParam ν) u v) =
          2 * qParam ν * p11 + 1 + qParam ν * (1 - u - v) := by
        rw [← hsq, Real.sqrt_sq hpos_root]
      rw [hsqrt_eq]
      field_simp [hq0]
      ring
  rcases ez with ⟨_ | _, _ | _⟩
  · simp only [rungProb_false_false, rungProb00_def, hOm]; exact hp00_eq
  · simp only [rungProb_false_true, rungProb01_def, hOm]; exact hp01_eq
  · simp only [rungProb_true_false, rungProb10_def, hOm]; exact hp10_eq
  · simp only [rungProb_true_true, rungProb11_def, hOm]; rfl

/-! ### Steady-state currents and algebraic decomposition -/

/-- Two-rung product expectation `\langle J_{j,j+1}^\eta \rangle` of the lane-1 signed current. -/
@[nolint defsWithUnderscore]
noncomputable def expectedBondCurrentEta (r : JumpRates) (q u v : ℝ) : ℝ :=
  ∑ e₀ : Bool, ∑ e₁ : Bool, ∑ z₀ : Bool, ∑ z₁ : Bool,
    rungProb q u v (e₀, z₀) * rungProb q u v (e₁, z₁) * bondCurrentEta r e₀ e₁ z₀ z₁

lemma expectedBondCurrentEta_def (r : JumpRates) (q u v : ℝ) :
    expectedBondCurrentEta r q u v =
      ∑ e₀ : Bool, ∑ e₁ : Bool, ∑ z₀ : Bool, ∑ z₁ : Bool,
        rungProb q u v (e₀, z₀) * rungProb q u v (e₁, z₁) * bondCurrentEta r e₀ e₁ z₀ z₁ := by
  unfold expectedBondCurrentEta; rfl

/-- Two-rung product expectation `\langle J_{j,j+1}^\zeta \rangle` of the lane-2 signed current. -/
@[nolint defsWithUnderscore]
noncomputable def expectedBondCurrentZeta (r : JumpRates) (q u v : ℝ) : ℝ :=
  ∑ e₀ : Bool, ∑ e₁ : Bool, ∑ z₀ : Bool, ∑ z₁ : Bool,
    rungProb q u v (e₀, z₀) * rungProb q u v (e₁, z₁) * bondCurrentZeta r e₀ e₁ z₀ z₁

lemma expectedBondCurrentZeta_def (r : JumpRates) (q u v : ℝ) :
    expectedBondCurrentZeta r q u v =
      ∑ e₀ : Bool, ∑ e₁ : Bool, ∑ z₀ : Bool, ∑ z₁ : Bool,
        rungProb q u v (e₀, z₀) * rungProb q u v (e₁, z₁) * bondCurrentZeta r e₀ e₁ z₀ z₁ := by
  unfold expectedBondCurrentZeta; rfl

/-- Steady-state current `j_\eta(u, v)` of lane 1 in its simplified algebraic form:
`j_\eta(u, v) = a u (1 - u) + (d - a)(u - \Omega)(v - \Omega) + (c - a)(1 - u - v + \Omega)\Omega`.
-/
@[nolint defsWithUnderscore]
noncomputable def currentEta (r : JumpRates) (q u v : ℝ) : ℝ :=
  aRate r * u * (1 - u) +
    (dRate r - aRate r) * (u - omega q u v) * (v - omega q u v) +
    (cRate r - aRate r) * (1 - u - v + omega q u v) * omega q u v

lemma currentEta_def (r : JumpRates) (q u v : ℝ) :
    currentEta r q u v =
      aRate r * u * (1 - u) +
        (dRate r - aRate r) * (u - omega q u v) * (v - omega q u v) +
        (cRate r - aRate r) * (1 - u - v + omega q u v) * omega q u v := by
  unfold currentEta; rfl

/-- Steady-state current `j_\zeta(u, v)` of lane 2. -/
@[nolint defsWithUnderscore]
noncomputable def currentZeta (r : JumpRates) (q u v : ℝ) : ℝ :=
  - currentEta r q v u

lemma currentZeta_def (r : JumpRates) (q u v : ℝ) :
    currentZeta r q u v = - currentEta r q v u := by
  unfold currentZeta; rfl

/-- Exact evaluation of the rung-product expectation `\langle J^\eta \rangle` when `a = b`,
establishing both the four-term single-rung probability formula and equation `(12)`. -/
theorem expectedBondCurrentEta_eq_currentEta (r : JumpRates) (hab : aRate r = bRate r)
    (q u v : ℝ) :
    expectedBondCurrentEta r q u v = currentEta r q u v := by
  have hb : r.β = r.α - r.αTilde + r.βTilde := by
    have := hab
    simp only [aRate_def, bRate_def] at this
    linarith
  simp only [expectedBondCurrentEta_def, currentEta_def, aRate_def, cRate_def, dRate_def,
    Fintype.sum_bool, rungProb_false_false, rungProb_false_true, rungProb_true_false,
    rungProb_true_true, rungProb00_def, rungProb01_def, rungProb10_def, rungProb11_def,
    bondCurrentEta_def, occ_false, occ_true]
  rw [hb]
  ring

/-- Exact evaluation of the rung-product expectation `\langle J^\zeta \rangle` when `a = b`. -/
theorem expectedBondCurrentZeta_eq_currentZeta (r : JumpRates) (hab : aRate r = bRate r)
    (q u v : ℝ) :
    expectedBondCurrentZeta r q u v = currentZeta r q u v := by
  have hb : r.β = r.α - r.αTilde + r.βTilde := by
    have := hab
    simp only [aRate_def, bRate_def] at this
    linarith
  simp only [expectedBondCurrentZeta_def, currentZeta_def, currentEta_def, aRate_def,
    cRate_def, dRate_def, Fintype.sum_bool, rungProb_false_false, rungProb_false_true,
    rungProb_true_false, rungProb_true_true, rungProb00_def, rungProb01_def, rungProb10_def,
    rungProb11_def, bondCurrentZeta_def, occ_false, occ_true, omega_symm q v u]
  rw [hb]
  ring

/-- Macroscopic reflection symmetry `j_\eta(u, v) = -j_\zeta(v, u)`. -/
theorem currentEta_reflect_currentZeta (r : JumpRates) (q u v : ℝ) :
    currentEta r q u v = - currentZeta r q v u := by
  simp [currentZeta_def]

end

end Papers.arxiv_2510_12678
