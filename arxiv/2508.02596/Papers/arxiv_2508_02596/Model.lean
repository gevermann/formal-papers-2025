module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.ItoCalculus
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import TauCeti.Probability.Process.TimeMeasure

/-!
# Infinite-Horizon Merton Portfolio Choice Model Formulation (`arXiv:2508.02596`, Section 2)

Formalizes the Black–Scholes continuous-time market, local $L^1$/$L^2$ consumption–investment
control spaces, self-financing wealth stochastic differential equation (`\eqref{eqCSE}`),
pathwise uniqueness and scaling of wealth trajectories, admissible strategies $\mathcal{A}(x)$,
CRRA utility objective $J(x; c, \pi)$ for high risk aversion $\gamma > 1$ under the standing
finiteness condition `\eqref{eq:standing}`, value function $V(x)$ (`\eqref{eqValueFunc}`), and
optimality predicate.

## Main declarations

* `Papers.«arxiv-2508.02596».MertonParams`
* `Papers.«arxiv-2508.02596».marketRiskPremium`, `Papers.«arxiv-2508.02596».moneyMarketAccount`,
  `Papers.«arxiv-2508.02596».riskyAsset`
* `Papers.«arxiv-2508.02596».IsLocL1Control`, `Papers.«arxiv-2508.02596».IsLocL2Control`,
  `Papers.«arxiv-2508.02596».IsWealthProcess`, `Papers.«arxiv-2508.02596».IsAdmissible`
* `Papers.«arxiv-2508.02596».isWealthProcess_discounted_eq_indist`,
  `Papers.«arxiv-2508.02596».isWealthProcess_indist`,
  `Papers.«arxiv-2508.02596».isWealthProcess_smul`,
  `Papers.«arxiv-2508.02596».isAdmissible_smul_iff`
* `Papers.«arxiv-2508.02596».crraNegDisutility`, `Papers.«arxiv-2508.02596».crraUtility`,
  `Papers.«arxiv-2508.02596».objectiveDisutility`, `Papers.«arxiv-2508.02596».objectiveFunctional`,
  `Papers.«arxiv-2508.02596».valueDisutility`, `Papers.«arxiv-2508.02596».valueFunction`,
  `Papers.«arxiv-2508.02596».IsOptimalStrategy`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Section 2):
  * Market dynamics & risk premium $\lambda = (\mu - r)/\sigma$: `marketRiskPremium`,
    `moneyMarketAccount`, `riskyAsset`.
  * Control spaces $L^{1,\mathbb{F}}_{\mathbf{loc}}(\Omega \times [0,\infty); \mathbb{R}^+)$ and
    $L^{2,\mathbb{F}}_{\mathbf{loc}}(\Omega \times [0,\infty); \mathbb{R})$: `IsLocL1Control`,
    `IsLocL2Control`.
  * State equation `\eqref{eqCSE}` and uniqueness: `IsWealthProcess`, `isWealthProcess_indist`.
  * Admissible strategies $\mathcal{A}(x)$: `IsAdmissible`.
  * Standing condition `\eqref{eq:standing}`, objective $J(x; c, \pi)$, value function $V(x)$
    (`\eqref{eqValueFunc}`), and optimality: `MertonParams`, `objectiveFunctional`,
    `valueFunction`, `IsOptimalStrategy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

/-! ### Market parameters and Black–Scholes assets -/

/-- Market and preference parameters `(r, μ, σ, ρ, γ)` for the high-risk-aversion Merton problem
(`γ > 1`, `σ > 0`, and the standing finiteness condition `\eqref{eq:standing}`). -/
@[ext]
structure MertonParams where
  /-- Risk-free money market interest rate `r ∈ ℝ`. -/
  r : ℝ
  /-- Risky asset drift `μ ∈ ℝ`. -/
  μ : ℝ
  /-- Risky asset volatility `σ > 0`. -/
  σ : ℝ
  /-- Subjective discount rate `ρ ∈ ℝ`. -/
  ρ : ℝ
  /-- Coefficient of relative risk aversion `γ > 1`. -/
  γ : ℝ
  /-- Strict positivity of volatility. -/
  hσ : 0 < σ
  /-- High risk aversion regime `γ > 1`. -/
  hγ : 1 < γ
  /-- Standing finiteness inequality `ρ > (1 - γ) (r + λ^2 / (2 γ))` (`\eqref{eq:standing}`). -/
  hstanding : (1 - γ) * (r + ((μ - r) / σ) ^ 2 / (2 * γ)) < ρ

/-- Market price of risk `λ := (μ - r) / σ` (Section 2). -/
def marketRiskPremium (μ r σ : ℝ) : ℝ := (μ - r) / σ

/-- Definitional unfolding of `marketRiskPremium`. -/
theorem marketRiskPremium_def (μ r σ : ℝ) : marketRiskPremium μ r σ = (μ - r) / σ := rfl

/-- The market risk premium associated with a `MertonParams` bundle. -/
def MertonParams.lam (p : MertonParams) : ℝ := marketRiskPremium p.μ p.r p.σ

/-- Definitional unfolding of `MertonParams.lam`. -/
theorem MertonParams.lam_def (p : MertonParams) :
    p.lam = marketRiskPremium p.μ p.r p.σ := rfl

/-- Money market account `S^0_t = exp (r t)` solving `dS^0_t = r S^0_t dt, S^0_0 = 1`. -/
def moneyMarketAccount (r : ℝ) (t : ℝ≥0) : ℝ := Real.exp (r * (t : ℝ))

/-- Pointwise evaluation of `moneyMarketAccount`. -/
@[simp, grind =]
theorem moneyMarketAccount_apply (r : ℝ) (t : ℝ≥0) :
    moneyMarketAccount r t = Real.exp (r * (t : ℝ)) := rfl

/-- Risky asset `S_t = s₀ exp ((r + σ λ - σ^2 / 2) t + σ W_t)` as a canonical
`TauCeti.Probability.geometricBrownianMotion`. -/
def riskyAsset {Ω : Type*} (s₀ r σ lam : ℝ) (W : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  TauCeti.Probability.geometricBrownianMotion s₀ (r + σ * lam) σ W

/-- Unfolding lemma for `riskyAsset`. -/
theorem riskyAsset_def {Ω : Type*} (s₀ r σ lam : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    riskyAsset s₀ r σ lam W =
      TauCeti.Probability.geometricBrownianMotion s₀ (r + σ * lam) σ W := rfl

/-! ### Control spaces, controlled wealth SDE, and admissibility -/

section ControlsAndWealth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Space `L^{1, 𝔽}_{loc}(Ω × [0, ∞); ℝ⁺)` of nonnegative strongly predictable consumption rates
satisfying `𝔼[∫_0^R |c_t| dt] < ∞` for every finite horizon `R : ℝ≥0` (Section 2). -/
def IsLocL1Control (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (c : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable ℱ c ∧ (∀ t ω, 0 ≤ c t ω) ∧
    ∀ R : ℝ≥0, Integrable (fun p : ℝ≥0 × Ω ↦ c p.1 p.2) ((timeMeasure R).prod P)

/-- Space `L^{2, 𝔽}_{loc}(Ω × [0, ∞); ℝ)` of strongly predictable risky-asset dollar allocations
satisfying `𝔼[∫_0^R |π_t|^2 dt] < ∞` for every finite horizon `R : ℝ≥0` (Section 2). -/
def IsLocL2Control (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (π : ℝ≥0 → Ω → ℝ) : Prop :=
  BrownianIntegrable ℱ P π

/-- Controlled wealth dynamics (`\eqref{eqCSE}`): `X` is a continuous Brownian Itô process
starting at `X_0 = x` `P`-a.s. and solving
`dX_t = (r X_t + σ λ π_t - c_t) dt + σ π_t dW_t`. -/
def IsWealthProcess (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam x : ℝ) (c π X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, X 0 ω = x) ∧
    IsItoProcess ℱ W P X (fun t ω ↦ r * X t ω + σ * lam * π t ω - c t ω)
      (fun t ω ↦ σ * π t ω)

/-- Explicit discounted wealth identity: if `X` solves `\eqref{eqCSE}` from `X_0 = x`, then
`e^{-r t} X_t = x + ∫_0^t e^{-r s} (σ λ π_s - c_s) ds + ∫_0^t e^{-r s} σ π_s dW_s`
up to `P`-indistinguishability. -/
theorem isWealthProcess_discounted_eq_indist {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam x : ℝ} {c π X : ℝ≥0 → Ω → ℝ}
    (hX : IsWealthProcess ℱ W P r σ lam x c π X) :
    (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) * X t ω) ≡ᵐ[P] fun (t : ℝ≥0) ω ↦
      x + (∫ s in Ioc 0 t, Real.exp (-r * (s : ℝ)) * (σ * lam * π s ω - c s ω) ∂nnvolume) +
        hX.2.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ Real.exp (-r * (s : ℝ)) * (σ * π s ω')) t ω := by
  have hexp := itoProcess_exp_mul hX.2 (-r)
  filter_upwards [hexp.eq_indist, hX.1] with ω hω h0 t
  have heq := hω t
  have hInt : (∫ s in Ioc 0 t,
        Real.exp (-r * (s : ℝ)) * (-r * X s ω + (r * X s ω + σ * lam * π s ω - c s ω)) ∂nnvolume) =
      ∫ s in Ioc 0 t, Real.exp (-r * (s : ℝ)) * (σ * lam * π s ω - c s ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  rw [heq, hInt, h0]; simp

/-- **Pathwise uniqueness of strong solutions to `\eqref{eqCSE}`**: any two wealth processes
`X₁, X₂` for the same initial wealth `x` and controls `(c, π)` are `P`-indistinguishable. -/
theorem isWealthProcess_indist {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam x : ℝ} {c π X₁ X₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsWealthProcess ℱ W P r σ lam x c π X₁)
    (h₂ : IsWealthProcess ℱ W P r σ lam x c π X₂) :
    X₁ ≡ᵐ[P] X₂ := by
  have hW := h₁.2.isFilteredPreBrownian
  have hdiff_loc := (itoProcess_exp_mul h₁.2 (-r)).locallyBrownianIntegrable_diff
  have hzero := hW.localItoIntegral_eq_zero_on_event_ae h₁.2.ae_continuous_W
    (hdiff_loc.sub hdiff_loc)
  have hsub := hW.localItoIntegral_sub_indist h₁.2.ae_continuous_W hdiff_loc hdiff_loc
  filter_upwards [isWealthProcess_discounted_eq_indist h₁,
    isWealthProcess_discounted_eq_indist h₂, hzero 0, hsub] with ω hd₁ hd₂ _ hsubω
  intro t
  have heq1 := hd₁ t; have heq2 := hd₂ t
  have hlin : Real.exp (-r * (t : ℝ)) * X₁ t ω = Real.exp (-r * (t : ℝ)) * X₂ t ω := by
    linarith
  exact mul_left_cancel₀ (Real.exp_ne_zero _) hlin

/-- Linearity of `\eqref{eqCSE}` under constant scaling `α : ℝ`. -/
theorem isWealthProcess_smul {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam x : ℝ} {c π X : ℝ≥0 → Ω → ℝ}
    (hX : IsWealthProcess ℱ W P r σ lam x c π X) (α : ℝ) :
    IsWealthProcess ℱ W P r σ lam (α * x) (fun t ω ↦ α * c t ω) (fun t ω ↦ α * π t ω)
      (fun t ω ↦ α * X t ω) := by
  refine ⟨hX.1.mono fun _ h0 ↦ by simp [h0], ?_⟩
  have hsm := itoProcess_smul hX.2 α
  have hdrift_eq : (fun (t : ℝ≥0) ω ↦ α * (r * X t ω + σ * lam * π t ω - c t ω)) =
      fun (t : ℝ≥0) ω ↦ r * (α * X t ω) + σ * lam * (α * π t ω) - α * c t ω := by
    ext t ω; ring
  have hdiff_eq : (fun (t : ℝ≥0) ω ↦ α * (σ * π t ω)) = fun (t : ℝ≥0) ω ↦ σ * (α * π t ω) := by
    ext t ω; ring
  exact itoProcess_congr_ae hsm hsm.isStronglyPredictable_X hsm.ae_continuous_X
    (hdrift_eq ▸ hsm.stronglyPredictable_drift)
    (by
      filter_upwards [hsm.ae_integrableOn_drift] with _ hi T
      exact (hi T).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioc)
    (hdiff_eq ▸ hsm.locallyBrownianIntegrable_diff)
    (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ _ ↦ by dsimp; ring)
    (.of_forall fun _ _ ↦ by dsimp; ring)

/-- Set `𝒜(x)` of admissible consumption–investment strategies `(c, π)` starting at wealth `x`,
requiring `c ∈ L^{1, 𝔽}_{loc}(ℝ⁺)`, `π ∈ L^{2, 𝔽}_{loc}(ℝ)`, and nonnegative wealth `X ≥ 0`
almost surely for all `t ≥ 0` (Section 2). -/
def IsAdmissible (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam x : ℝ) (c π : ℝ≥0 → Ω → ℝ) : Prop :=
  IsLocL1Control ℱ P c ∧ IsLocL2Control ℱ P π ∧
    ∃ X : ℝ≥0 → Ω → ℝ, IsWealthProcess ℱ W P r σ lam x c π X ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω

/-- Positive scaling invariance `α 𝒜(x) = 𝒜(α x)` for `α > 0` (Proposition 3.2, item 2). -/
theorem isAdmissible_smul_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam x α : ℝ} (hα : 0 < α) {c π : ℝ≥0 → Ω → ℝ} :
    IsAdmissible ℱ W P r σ lam (α * x) (fun t ω ↦ α * c t ω) (fun t ω ↦ α * π t ω) ↔
      IsAdmissible ℱ W P r σ lam x c π := by
  constructor
  · rintro ⟨⟨hc_pred, hc_nn, hc_int⟩, hπ, X', hX', hX'_nn⟩
    have hc1 : IsLocL1Control ℱ P c := by
      refine ⟨?_, fun t ω ↦ nonneg_of_mul_nonneg_right (hc_nn t ω) hα, fun R ↦ ?_⟩
      · have heq : c = fun t ω ↦ α⁻¹ * (α * c t ω) := by
          ext t ω; rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
        rw [heq]; exact hc_pred.const_mul α⁻¹
      · have heq : (fun p : ℝ≥0 × Ω ↦ c p.1 p.2) = fun p ↦ α⁻¹ * (α * c p.1 p.2) := by
          ext p; rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
        rw [heq]; exact (hc_int R).const_mul α⁻¹
    have hπ1 : IsLocL2Control ℱ P π := by
      have heq : π = fun t ω ↦ α⁻¹ * (α * π t ω) := by
        ext t ω; rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      rw [heq]; exact hπ.const_mul α⁻¹
    refine ⟨hc1, hπ1, fun t ω ↦ α⁻¹ * X' t ω, ?_,
      hX'_nn.mono fun ω hω t ↦ mul_nonneg (inv_nonneg.mpr hα.le) (hω t)⟩
    have hsm := isWealthProcess_smul hX' α⁻¹
    have hxa : α⁻¹ * (α * x) = x := by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    have hca : (fun t ω ↦ α⁻¹ * (α * c t ω)) = c := by
      ext t ω; rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    have hπa : (fun t ω ↦ α⁻¹ * (α * π t ω)) = π := by
      ext t ω; rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    rwa [hxa, hca, hπa] at hsm
  · rintro ⟨⟨hc_pred, hc_nn, hc_int⟩, hπ, X, hX, hX_nn⟩
    exact ⟨⟨hc_pred.const_mul α, fun t ω ↦ mul_nonneg hα.le (hc_nn t ω),
      fun R ↦ (hc_int R).const_mul α⟩, hπ.const_mul α,
      fun t ω ↦ α * X t ω, isWealthProcess_smul hX α,
      hX_nn.mono fun ω hω t ↦ mul_nonneg hα.le (hω t)⟩

/-! ### CRRA utility, objective functional, value function, and optimality -/

/-- Nonnegative extended-real disutility `-u(c) = c^{1 - γ} / (γ - 1) ∈ [0, ∞]` for `γ > 1`
and `c ≥ 0` (with `+∞` at `c ≤ 0`). -/
def crraNegDisutility (γ c : ℝ) : ℝ≥0∞ :=
  if c ≤ 0 then ⊤ else ENNReal.ofReal (c ^ (1 - γ) / (γ - 1))

/-- Definitional unfolding of `crraNegDisutility`. -/
theorem crraNegDisutility_def (γ c : ℝ) :
    crraNegDisutility γ c = if c ≤ 0 then ⊤ else ENNReal.ofReal (c ^ (1 - γ) / (γ - 1)) :=
  rfl

/-- CRRA instantaneous utility `u(c) = c^{1 - γ} / (1 - γ) ∈ [-∞, 0]` for `γ > 1` and `c ≥ 0`
(extended by `-∞` at `c ≤ 0`). -/
def crraUtility (γ c : ℝ) : EReal :=
  -(crraNegDisutility γ c : EReal)

/-- Pointwise evaluation of `crraNegDisutility` at positive consumption `0 < c`. -/
theorem crraNegDisutility_of_pos {γ c : ℝ} (hc : 0 < c) :
    crraNegDisutility γ c = ENNReal.ofReal (c ^ (1 - γ) / (γ - 1)) :=
  ite_eq_right (not_le.mpr hc)

/-- Pointwise evaluation of `crraUtility` at positive consumption `0 < c` and `1 < γ`. -/
theorem crraUtility_of_pos {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c) :
    crraUtility γ c = ((c ^ (1 - γ) / (1 - γ) : ℝ) : EReal) := by
  have hγ1 : 0 < γ - 1 := by linarith
  have h1γ : 1 - γ ≠ 0 := by linarith
  rw [crraUtility, crraNegDisutility_of_pos hc, EReal.coe_ennreal_ofReal,
    ← EReal.coe_neg, max_eq_left (by positivity)]
  congr 1
  have hγ1' : γ - 1 ≠ 0 := hγ1.ne'
  field_simp
  ring

/-- Extended-real disutility functional `-J(c) = 𝔼[∫_0^∞ e^{-ρ s} c_s^{1 - γ} / (γ - 1) ds]`
valued in `ℝ≥0∞`. -/
def objectiveDisutility (P : Measure Ω) (ρ γ : ℝ) (c : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ≥0 × Ω,
    ENNReal.ofReal (Real.exp (-ρ * (p.1 : ℝ))) * crraNegDisutility γ (c p.1 p.2)
    ∂(nnvolume.prod P)

/-- Definitional unfolding of `objectiveDisutility`. -/
theorem objectiveDisutility_def (P : Measure Ω) (ρ γ : ℝ) (c : ℝ≥0 → Ω → ℝ) :
    objectiveDisutility P ρ γ c =
      ∫⁻ p : ℝ≥0 × Ω,
        ENNReal.ofReal (Real.exp (-ρ * (p.1 : ℝ))) * crraNegDisutility γ (c p.1 p.2)
        ∂(nnvolume.prod P) :=
  rfl

/-- Objective functional `J(x; c, π) = J(c) = 𝔼[∫_0^∞ e^{-ρ s} c_s^{1 - γ} / (1 - γ) ds]`
valued in `[-∞, 0] ⊂ EReal` (Section 2). -/
def objectiveFunctional (P : Measure Ω) (ρ γ : ℝ) (c : ℝ≥0 → Ω → ℝ) : EReal :=
  -(objectiveDisutility P ρ γ c : EReal)

/-- Definitional unfolding of `objectiveFunctional`. -/
theorem objectiveFunctional_def (P : Measure Ω) (ρ γ : ℝ) (c : ℝ≥0 → Ω → ℝ) :
    objectiveFunctional P ρ γ c = -(objectiveDisutility P ρ γ c : EReal) :=
  rfl

/-- Every strategy has nonpositive objective `J(c) ≤ 0`. -/
theorem objectiveFunctional_nonpos (P : Measure Ω) (ρ γ : ℝ) (c : ℝ≥0 → Ω → ℝ) :
    objectiveFunctional P ρ γ c ≤ 0 := by
  simpa [objectiveFunctional] using EReal.coe_ennreal_nonneg (objectiveDisutility P ρ γ c)

/-- Scaling property `objectiveDisutility P ρ γ (α • c) = ENNReal.ofReal (α ^ (1 - γ)) *
objectiveDisutility P ρ γ c` for `α > 0` and `γ > 1`. -/
theorem objectiveDisutility_smul (P : Measure Ω) (ρ : ℝ) {γ α : ℝ} (hγ : 1 < γ) (hα : 0 < α)
    (c : ℝ≥0 → Ω → ℝ) :
    objectiveDisutility P ρ γ (fun t ω ↦ α * c t ω) =
      ENNReal.ofReal (α ^ (1 - γ)) * objectiveDisutility P ρ γ c := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hαr : 0 < α ^ (1 - γ) := Real.rpow_pos_of_pos hα _
  simp only [objectiveDisutility]
  rw [← lintegral_const_mul']
  · refine lintegral_congr fun p ↦ ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (α ^ (1 - γ))), mul_assoc]
    congr 1
    by_cases hc : c p.1 p.2 ≤ 0
    · have hac : α * c p.1 p.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le hc
      simp [crraNegDisutility, hc, hac, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hαr).ne']
    · push Not at hc
      have hac : 0 < α * c p.1 p.2 := mul_pos hα hc
      rw [crraNegDisutility_of_pos hc, crraNegDisutility_of_pos hac,
        ← ENNReal.ofReal_mul hαr.le]
      congr 1
      rw [Real.mul_rpow hα.le hc.le]
      ring
  · exact ENNReal.ofReal_ne_top

/-- Infimal disutility `-V(x) = inf_{(c, π) ∈ 𝒜(x)} (-J(c))` valued in `ℝ≥0∞`. -/
def valueDisutility (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam ρ γ x : ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0 → Ω → ℝ) (π : ℝ≥0 → Ω → ℝ) (_ : IsAdmissible ℱ W P r σ lam x c π),
    objectiveDisutility P ρ γ c

/-- Definitional unfolding of `valueDisutility`. -/
theorem valueDisutility_def (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam ρ γ x : ℝ) :
    valueDisutility ℱ W P r σ lam ρ γ x =
      ⨅ (c : ℝ≥0 → Ω → ℝ) (π : ℝ≥0 → Ω → ℝ) (_ : IsAdmissible ℱ W P r σ lam x c π),
        objectiveDisutility P ρ γ c :=
  rfl

/-- Value function `V(x) := sup_{(c, π) ∈ 𝒜(x)} J(x; c, π)` valued in `[-∞, 0] ⊂ EReal`
(`\eqref{eqValueFunc}`). -/
def valueFunction (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam ρ γ x : ℝ) : EReal :=
  -(valueDisutility ℱ W P r σ lam ρ γ x : EReal)

/-- Definitional unfolding of `valueFunction`. -/
theorem valueFunction_def (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam ρ γ x : ℝ) :
    valueFunction ℱ W P r σ lam ρ γ x = -(valueDisutility ℱ W P r σ lam ρ γ x : EReal) :=
  rfl

/-- The value function is always nonpositive (`V(x) ≤ 0`). -/
theorem valueFunction_nonpos (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam ρ γ x : ℝ) :
    valueFunction ℱ W P r σ lam ρ γ x ≤ 0 := by
  simpa [valueFunction] using
    EReal.coe_ennreal_nonneg (valueDisutility ℱ W P r σ lam ρ γ x)

/-- Any admissible strategy satisfies `J(c) ≤ V(x)`. -/
theorem objectiveFunctional_le_valueFunction {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam ρ γ x : ℝ} {c π : ℝ≥0 → Ω → ℝ}
    (hadm : IsAdmissible ℱ W P r σ lam x c π) :
    objectiveFunctional P ρ γ c ≤ valueFunction ℱ W P r σ lam ρ γ x := by
  rw [objectiveFunctional, valueFunction, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact iInf₂_le_of_le c π (iInf_le _ hadm)

/-- A consumption–investment strategy `(c*, π*) ∈ 𝒜(x)` is **optimal** starting at `x` if
it achieves `V(x) = J(c*)` (Section 2). -/
def IsOptimalStrategy (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ lam ρ γ x : ℝ) (c π : ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissible ℱ W P r σ lam x c π ∧
    objectiveFunctional P ρ γ c = valueFunction ℱ W P r σ lam ρ γ x

end ControlsAndWealth

end Papers.arxiv_2508_02596
