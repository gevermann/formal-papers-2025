module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2503_16039.MeanFieldDynamics

import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2503_16039.MeyerMarket
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.StrongLaw

/-!
# Infinite-Population Limit of Geometric Mean Wealth

Section 2.5 (`\label{sec:limit}`, `main.tex` L555–639) of arXiv:2503.16039v4 (Bank & Sedrakjan):
the infinite-product idiosyncratic mark space `Ec × (ℕ → Ei)`, lifted type-induced jump and
signal maps (`limitLiftEta`, `limitLiftZeta`, `limitInvestorType`), the infinite-population
driver predicate `HasLimitDrivers`, the random-type peer geometric mean wealth
`limitPeerGeomMeanWealth`, the strong-law convergence theorem
`tendsto_peerGeometricMeanWealth_infinite` (`Lemma 2.11`, `main.tex`
L579–639; `\eqref{eq:mean_components}` at L598–604, `\eqref{eq:mean_jumps}` at L606–608), and
concrete driver inhabitation `exists_limit_drivers`. Note that
`tendsto_peerGeometricMeanWealth_infinite` formalizes `Lemma 2.11` (`\label{lemma:limit}`,
`main.tex` L579–639) with the explicit `L¹(𝕋)` idiosyncratic volatility integrability hypothesis
`Integrable (fun t₀ ↦ (τ t₀).σ * π t₀ 0) 𝕋` (`main.tex` L611–639) and Bochner jump
log-integrability hypotheses (`main.tex` L589–592).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Infinite Product Mark Space and Type-Induced Strategies (`main.tex` L561–576) -/

/-- Infinite product idiosyncratic mark space `E^{\otimes \mathtt{i}} = \prod_{j \in \mathbb{N}}
E^{\mathtt{i},j}` (`main.tex` L571). -/
abbrev InfiniteIdioSpace (Ei : Type*) : Type _ := ℕ → Ei

/-- Infinite product idiosyncratic probability measure `\nu^{\otimes \mathtt{i}} =
\bigotimes_{j \in \mathbb{N}} \nu^{\mathtt{i}}` (`main.tex` L575). -/
def limitIdioMeasure {Ei : Type*} [MeasurableSpace Ei] (νi : Measure Ei) :
    Measure (InfiniteIdioSpace Ei) :=
  Measure.infinitePi fun _ : ℕ ↦ νi

theorem limitIdioMeasure_def {Ei : Type*} [MeasurableSpace Ei] (νi : Measure Ei) :
    limitIdioMeasure νi = Measure.infinitePi fun _ : ℕ ↦ νi := by rfl

scoped instance isProbabilityMeasure_limitIdioMeasure {Ei : Type*} [MeasurableSpace Ei]
    (νi : Measure Ei) [IsProbabilityMeasure νi] :
    IsProbabilityMeasure (limitIdioMeasure νi) := by
  rw [limitIdioMeasure_def]; infer_instance

/-- Intensity measure `\nu = \lambda (\nu^{\mathtt{c}} \otimes \nu^{\otimes \mathtt{i}})` on
the infinite-product mark space `Ec × (ℕ → Ei)` (`main.tex` L570–573). -/
def limitMarkMeasure {Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei] (lam : ℝ≥0)
    (νc : Measure Ec) (νi : Measure Ei) : Measure (Ec × InfiniteIdioSpace Ei) :=
  (lam : ℝ≥0∞) • νc.prod (limitIdioMeasure νi)

theorem limitMarkMeasure_def {Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (lam : ℝ≥0) (νc : Measure Ec) (νi : Measure Ei) :
    limitMarkMeasure lam νc νi = (lam : ℝ≥0∞) • νc.prod (limitIdioMeasure νi) := by rfl

scoped instance isFiniteMeasure_limitMarkMeasure {Ec Ei : Type*} [MeasurableSpace Ec]
    [MeasurableSpace Ei] (lam : ℝ≥0) (νc : Measure Ec) (νi : Measure Ei)
    [IsFiniteMeasure νc] [IsProbabilityMeasure νi] :
    IsFiniteMeasure (limitMarkMeasure lam νc νi) := ⟨by
  rw [limitMarkMeasure_def, smul_apply, smul_eq_mul, ← Set.univ_prod_univ, Measure.prod_prod,
    show (limitIdioMeasure νi) Set.univ = 1 from measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top νc Set.univ)⟩

/-- Lifted jump-size map `\eta^j(e^{\mathtt{c}}, e^{\mathtt{i}}) = \eta^{\mathtt{t}^j}
(e^{\mathtt{c}}, e^{\mathtt{i}, j})` on `Ec × (ℕ → Ei)` (`main.tex` L576). -/
def limitLiftEta {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ)
    (e : Ec × InfiniteIdioSpace Ei) : ℝ :=
  (τ (type_seq j)).η (e.1, e.2 j)

theorem limitLiftEta_def {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ) :
    limitLiftEta τ type_seq j = fun e ↦ (τ (type_seq j)).η (e.1, e.2 j) := by rfl

@[simp]
theorem limitLiftEta_apply {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ)
    (e : Ec × InfiniteIdioSpace Ei) :
    limitLiftEta τ type_seq j e = (τ (type_seq j)).η (e.1, e.2 j) := by rfl

/-- Lifted signal map `\zeta^j(e^{\mathtt{c}}, e^{\mathtt{i}}) = \zeta^{\mathtt{t}^j}
(e^{\mathtt{c}}, e^{\mathtt{i}, j})` on `Ec × (ℕ → Ei)` (`main.tex` L576). -/
def limitLiftZeta {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ)
    (e : Ec × InfiniteIdioSpace Ei) : ℝ :=
  (τ (type_seq j)).ζ (e.1, e.2 j)

theorem limitLiftZeta_def {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ) :
    limitLiftZeta τ type_seq j = fun e ↦ (τ (type_seq j)).ζ (e.1, e.2 j) := by rfl

@[simp]
theorem limitLiftZeta_apply {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ)
    (e : Ec × InfiniteIdioSpace Ei) :
    limitLiftZeta τ type_seq j e = (τ (type_seq j)).ζ (e.1, e.2 j) := by rfl

theorem measurable_limitLiftEta {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ) :
    Measurable (limitLiftEta τ type_seq j) := (τ (type_seq j)).η_meas.comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_limitLiftZeta {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ) :
    Measurable (limitLiftZeta τ type_seq j) := (τ (type_seq j)).ζ_meas.comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_limitLiftEta_param {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (j : ℕ) :
    Measurable (fun q : T × (Ec × InfiniteIdioSpace Ei) ↦ (τ q.1).η (q.2.1, q.2.2 j)) :=
  hτ.measurable_η.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

theorem measurable_limitLiftZeta_param {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (j : ℕ) :
    Measurable (fun q : T × (Ec × InfiniteIdioSpace Ei) ↦ (τ q.1).ζ (q.2.1, q.2.2 j)) :=
  hτ.measurable_ζ.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

/-- Lift investor `j`'s type `τ (type_seq j)` from `InvestorType (Ec × Ei)` to the
infinite-product mark space `InvestorType (Ec × (ℕ → Ei))` (`main.tex` L564, L576). -/
def limitInvestorType {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ) :
    InvestorType (Ec × InfiniteIdioSpace Ei) where
  x₀ := (τ (type_seq j)).x₀
  r := (τ (type_seq j)).r
  κ := (τ (type_seq j)).κ
  σ := (τ (type_seq j)).σ
  σ₀ := (τ (type_seq j)).σ₀
  η := limitLiftEta τ type_seq j
  ζ := limitLiftZeta τ type_seq j
  α := (τ (type_seq j)).α
  θ := (τ (type_seq j)).θ
  η_meas := measurable_limitLiftEta τ type_seq j
  ζ_meas := measurable_limitLiftZeta τ type_seq j
  x₀_pos := (τ (type_seq j)).x₀_pos
  σ_nonneg := (τ (type_seq j)).σ_nonneg
  σ₀_nonneg := (τ (type_seq j)).σ₀_nonneg
  α_pos := (τ (type_seq j)).α_pos
  α_ne_one := (τ (type_seq j)).α_ne_one
  θ_nonneg := (τ (type_seq j)).θ_nonneg
  θ_le_one := (τ (type_seq j)).θ_le_one

section LimitTypeProj

variable {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
  (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → T) (j : ℕ)

@[simp] theorem limitInvestorType_x₀ :
    (limitInvestorType τ type_seq j).x₀ = (τ (type_seq j)).x₀ := by rfl
@[simp] theorem limitInvestorType_r :
    (limitInvestorType τ type_seq j).r = (τ (type_seq j)).r := by rfl
@[simp] theorem limitInvestorType_κ :
    (limitInvestorType τ type_seq j).κ = (τ (type_seq j)).κ := by rfl
@[simp] theorem limitInvestorType_σ :
    (limitInvestorType τ type_seq j).σ = (τ (type_seq j)).σ := by rfl
@[simp] theorem limitInvestorType_σ₀ :
    (limitInvestorType τ type_seq j).σ₀ = (τ (type_seq j)).σ₀ := by rfl
@[simp] theorem limitInvestorType_η :
    (limitInvestorType τ type_seq j).η = limitLiftEta τ type_seq j := by rfl
@[simp] theorem limitInvestorType_ζ :
    (limitInvestorType τ type_seq j).ζ = limitLiftZeta τ type_seq j := by rfl
@[simp] theorem limitInvestorType_α :
    (limitInvestorType τ type_seq j).α = (τ (type_seq j)).α := by rfl
@[simp] theorem limitInvestorType_θ :
    (limitInvestorType τ type_seq j).θ = (τ (type_seq j)).θ := by rfl

end LimitTypeProj

/-! ### 2. Infinite-Population Drivers and Random-Type Wealth Processes -/

/-- Probabilistic driver assumptions for the `n → ∞` limit (`main.tex` L561–576):
i.i.d. `ℱ₀`-measurable investor types `type_seq` with law `𝕋`, an independent filtered Brownian
family `B` (`B none = W⁰`, `B (some j) = W^j`), and an independent Poisson random measure `N` on
`ℝ≥0 × (Ec × (ℕ → Ei))` with intensity `nnvolume ⊗ λ(νc ⊗ νi^{⊗ℕ})`. -/
def HasLimitDrivers {T Ω Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (𝕋 : Measure T) (type_seq : ℕ → Ω → T) (B : Option ℕ → ℝ≥0 → Ω → ℝ)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (lam : ℝ≥0) (νc : Measure Ec) (νi : Measure Ei) : Prop :=
  IsProbabilityMeasure P ∧ ℱ.SatisfiesStandardHypotheses P ∧
  (∀ j, Measurable[ℱ 0] (type_seq j)) ∧ iIndepFun type_seq P ∧
  (∀ j, HasLaw (type_seq j) 𝕋 P) ∧ IsFilteredIndepPreBrownian ℱ B P ∧
  (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
  IsPoissonRandomMeasure P N (nnvolume.prod (limitMarkMeasure lam νc νi)) ∧
  (∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)),
    MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A)) ∧
  (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
      inferInstance) (ℱ s) P) ∧
  IndepFun (fun ω k t ↦ B k t ω) N P ∧
  IndepFun (fun ω j ↦ type_seq j ω) (fun ω ↦ (fun k t ↦ B k t ω, N ω)) P ∧
  (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
      (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance)) (ℱ s) P)

theorem hasLimitDrivers_iff {T Ω Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (𝕋 : Measure T) (type_seq : ℕ → Ω → T) (B : Option ℕ → ℝ≥0 → Ω → ℝ)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (lam : ℝ≥0) (νc : Measure Ec) (νi : Measure Ei) :
    HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi ↔
      IsProbabilityMeasure P ∧ ℱ.SatisfiesStandardHypotheses P ∧
      (∀ j, Measurable[ℱ 0] (type_seq j)) ∧ iIndepFun type_seq P ∧
      (∀ j, HasLaw (type_seq j) 𝕋 P) ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      IsPoissonRandomMeasure P N (nnvolume.prod (limitMarkMeasure lam νc νi)) ∧
      (∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)),
        MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A)) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance) (ℱ s) P) ∧
      IndepFun (fun ω k t ↦ B k t ω) N P ∧
      IndepFun (fun ω j ↦ type_seq j ω) (fun ω ↦ (fun k t ↦ B k t ω, N ω)) P ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
          (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
            inferInstance)) (ℱ s) P) := by rfl

section LimitDriverAccessors

variable {T Ω Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
  [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {𝕋 : Measure T} {type_seq : ℕ → Ω → T}
  {B : Option ℕ → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei))}
  {lam : ℝ≥0} {νc : Measure Ec} {νi : Measure Ei}

theorem HasLimitDrivers.isProbabilityMeasure
    (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) : IsProbabilityMeasure P := h.1
theorem HasLimitDrivers.satisfiesStandardHypotheses (h : HasLimitDrivers P ℱ 𝕋 type_seq B N
    lam νc νi) : ℱ.SatisfiesStandardHypotheses P := h.2.1
theorem HasLimitDrivers.measurable_type_seq (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    ∀ j, Measurable[ℱ 0] (type_seq j) := h.2.2.1
theorem HasLimitDrivers.iIndepFun_type_seq
    (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) : iIndepFun type_seq P := h.2.2.2.1
theorem HasLimitDrivers.hasLaw_type_seq (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    ∀ j, HasLaw (type_seq j) 𝕋 P := h.2.2.2.2.1
theorem HasLimitDrivers.isFilteredIndepPreBrownian (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam
    νc νi) : IsFilteredIndepPreBrownian ℱ B P := h.2.2.2.2.2.1
theorem HasLimitDrivers.ae_continuous (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) := h.2.2.2.2.2.2.1
theorem HasLimitDrivers.isPoissonRandomMeasure
    (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    IsPoissonRandomMeasure P N (nnvolume.prod (limitMarkMeasure lam νc νi)) := h.2.2.2.2.2.2.2.1
theorem HasLimitDrivers.measurable_N_Ioc (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)),
      MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A) :=
  h.2.2.2.2.2.2.2.2.1
theorem HasLimitDrivers.indep_N_restrict (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P := h.2.2.2.2.2.2.2.2.2.1
theorem HasLimitDrivers.indepFun_BN (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    IndepFun (fun ω k t ↦ B k t ω) N P := h.2.2.2.2.2.2.2.2.2.2.1
theorem HasLimitDrivers.indepFun_type_BN
    (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) :
    IndepFun (fun ω j ↦ type_seq j ω) (fun ω ↦ (fun k t ↦ B k t ω, N ω)) P :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem HasLimitDrivers.indep_sup_BN_restrict (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc
    νi) : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P := h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Restricting the infinite-population driver family `B` to the first `n + 1` investors yields
a `HasMultiAgentDrivers` tuple on `Ec × (ℕ → Ei)`. -/
theorem HasLimitDrivers.hasMultiAgentDrivers_restrict
    (h : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi) (n : ℕ) :
    @HasMultiAgentDrivers n Ω (Ec × InfiniteIdioSpace Ei) ‹MeasurableSpace Ω› inferInstance P ℱ
      (fun k ↦ B (Option.map Fin.val k)) N (limitMarkMeasure lam νc νi) := by
  rw [hasMultiAgentDrivers_iff]; have hB := h.isFilteredIndepPreBrownian
  have hle_inc (s t : ℝ≥0) :
      MeasurableSpace.comap (fun ω (k : Option (Fin (n + 1))) ↦
        B (Option.map Fin.val k) t ω - B (Option.map Fin.val k) s ω) inferInstance ≤
      MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance :=
    MeasurableSpace.comap_le_comap_of_eq_comp
      (fun f : Option ℕ → ℝ ↦ fun k ↦ f (Option.map Fin.val k))
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Option.map Fin.val k)) rfl
  refine ⟨h.isProbabilityMeasure, h.satisfiesStandardHypotheses,
    ⟨h.isProbabilityMeasure, fun k ↦ hB.2.1 _, fun k ↦ hB.2.2.1 _, fun s t hst ↦
      ⟨(hB.2.2.2 hst).1.precomp (Option.map_injective Fin.val_injective),
        indep_of_indep_of_le_left (hB.2.2.2 hst).2 (hle_inc s t)⟩⟩,
    fun k ↦ h.ae_continuous _, h.isPoissonRandomMeasure, h.measurable_N_Ioc, h.indep_N_restrict,
    h.indepFun_BN.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _) measurable_id,
    fun s t hst ↦ indep_of_indep_of_le_left (h.indep_sup_BN_restrict hst)
      (sup_le_sup (hle_inc s t) le_rfl)⟩

end LimitDriverAccessors

/-- Investor `j`'s wealth process `X^j_t(\omega)` with random type `type_seq j \omega` and
signal-driven rule `\pi`, driven by `B (some j) = W^j`, `B none = W^0`, and `N` on
`Ec × (ℕ → Ei)` (`main.tex` L564–576, L612–616). -/
def limitInvestorWealth {T Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → Ω → T) (π : T → ℝ → ℝ)
    (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let ty := limitInvestorType τ (fun k ↦ type_seq k ω) j
  ty.x₀ *
    Real.exp (∫ _ in Set.Ioc 0 t, (ty.r + π (type_seq j ω) 0 * (ty.κ - ty.r)) ∂nnvolume) *
    (hB.coord_isFilteredPreBrownianReal (some j)).stochasticExp
      (fun _ ω' ↦ (τ (type_seq j ω')).σ * π (type_seq j ω') 0) t ω *
    (hB.coord_isFilteredPreBrownianReal none).stochasticExp
      (fun _ ω' ↦ (τ (type_seq j ω')).σ₀ * π (type_seq j ω') 0) t ω *
    Real.exp (∫ p in Set.Ioc 0 t ×ˢ Set.univ,
      Real.log (1 + π (type_seq j ω) (ty.ζ p.2) * ty.η p.2) ∂(N ω))

theorem limitInvestorWealth_def {T Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → Ω → T) (π : T → ℝ → ℝ)
    (j : ℕ) (t : ℝ≥0) (ω : Ω) :
    limitInvestorWealth hB N τ type_seq π j t ω =
      (τ (type_seq j ω)).x₀ *
        Real.exp (∫ _ in Set.Ioc 0 t,
          ((τ (type_seq j ω)).r + π (type_seq j ω) 0 *
            ((τ (type_seq j ω)).κ - (τ (type_seq j ω)).r)) ∂nnvolume) *
        (hB.coord_isFilteredPreBrownianReal (some j)).stochasticExp
          (fun _ ω' ↦ (τ (type_seq j ω')).σ * π (type_seq j ω') 0) t ω *
        (hB.coord_isFilteredPreBrownianReal none).stochasticExp
          (fun _ ω' ↦ (τ (type_seq j ω')).σ₀ * π (type_seq j ω') 0) t ω *
        Real.exp (∫ p in Set.Ioc 0 t ×ˢ Set.univ,
          Real.log (1 + π (type_seq j ω) ((τ (type_seq j ω)).ζ (p.2.1, p.2.2 j)) *
            (τ (type_seq j ω)).η (p.2.1, p.2.2 j)) ∂(N ω)) := by rfl

theorem limitInvestorWealth_pos {T Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → Ω → T) (π : T → ℝ → ℝ)
    (j : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 < limitInvestorWealth hB N τ type_seq π j t ω := by
  rw [limitInvestorWealth_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos (τ (type_seq j ω)).x₀_pos (Real.exp_pos _))
    ((hB.coord_isFilteredPreBrownianReal (some j)).stochasticExp_pos _ t ω))
    ((hB.coord_isFilteredPreBrownianReal none).stochasticExp_pos _ t ω)) (Real.exp_pos _)

/-- When `type_seq` is deterministic (`fun k _ ↦ tseq k`), `limitInvestorWealth` reduces
to `multiAgentWealth` for `limitInvestorType τ tseq j` and `signalDrivenLift Ω (π (tseq j))`. -/
theorem limitInvestorWealth_eq_multiAgentWealth_of_const {T Ω Ec Ei : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Option ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (tseq : ℕ → T) (π : T → ℝ → ℝ)
    (j : ℕ) (t : ℝ≥0) (ω : Ω) :
    limitInvestorWealth hB N τ (fun k _ ↦ tseq k) π j t ω =
      multiAgentWealth (hB.coord_isFilteredPreBrownianReal (some j))
        (hB.coord_isFilteredPreBrownianReal none) N (limitInvestorType τ tseq j)
        (signalDrivenLift Ω (π (tseq j))) t ω := by
  rw [limitInvestorWealth_def, multiAgentWealth_def]; simp only [limitInvestorType_x₀,
    limitInvestorType_r, limitInvestorType_κ, limitInvestorType_σ, limitInvestorType_σ₀,
    limitInvestorType_η, limitInvestorType_ζ, limitLiftEta_apply, limitLiftZeta_apply,
    signalDrivenLift_apply]

/-- Peer geometric mean wealth `\bar{X}^{-i, n}_t = (\prod_{j \in \{0,\dots,n\} \setminus \{i\}}
X^j_t)^{1/n}` in the `n`-peer limit sequence (`main.tex` L593, L613–615). -/
def limitPeerGeomMeanWealth {T Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → Ω → T) (π : T → ℝ → ℝ)
    (i n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∏ j ∈ (Finset.range (n + 1)).erase i,
    limitInvestorWealth hB N τ type_seq π j t ω) ^ ((n : ℝ)⁻¹)

theorem limitPeerGeomMeanWealth_def {T Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → Ω → T) (π : T → ℝ → ℝ)
    (i n : ℕ) (t : ℝ≥0) (ω : Ω) :
    limitPeerGeomMeanWealth hB N τ type_seq π i n t ω =
      (∏ j ∈ (Finset.range (n + 1)).erase i,
        limitInvestorWealth hB N τ type_seq π j t ω) ^ ((n : ℝ)⁻¹) := by rfl

theorem limitPeerGeomMeanWealth_pos {T Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → Ω → T) (π : T → ℝ → ℝ)
    (i n : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 < limitPeerGeomMeanWealth hB N τ type_seq π i n t ω := by
  rw [limitPeerGeomMeanWealth_def]
  exact Real.rpow_pos_of_pos
    (Finset.prod_pos fun j _ ↦ limitInvestorWealth_pos hB N τ type_seq π j t ω) _

/-- For all `n ≥ i`, `limitPeerGeomMeanWealth` agrees identically with `peerGeometricMeanWealth`
on the `(n + 1)`-investor vector. -/
theorem limitPeerGeomMeanWealth_eq_peerGeometricMeanWealth {T Ω Ec Ei : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Option ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (type_seq : ℕ → Ω → T) (π : T → ℝ → ℝ)
    {i n : ℕ} (hi : i ≤ n) (t : ℝ≥0) (ω : Ω) :
    limitPeerGeomMeanWealth hB N τ type_seq π i n t ω =
      peerGeometricMeanWealth ⟨i, Nat.lt_succ_of_le hi⟩
        (fun j : Fin (n + 1) ↦ limitInvestorWealth hB N τ type_seq π j.1) t ω := by
  rw [limitPeerGeomMeanWealth_def, peerGeometricMeanWealth_def]; congr 1
  refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.erase_subset _ _ hj)⟩)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase hj (congrArg Fin.val h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun j hj ↦ ⟨j.1, Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h), Finset.mem_range.mpr j.2⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Closed-form exponential Lévy representation for `limitInvestorWealth`
(`\eqref{eq:averageLevyStructure}` at individual coordinate level, `main.tex` L342–347,
L612–616). -/
theorem limitInvestorWealth_eq_exp_ae {T Ω Ec Ei : Type*} [MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Option ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (hτ : IsMeasurableTypeParam τ)
    {type_seq : ℕ → Ω → T} (htype : ∀ j, Measurable[ℱ 0] (type_seq j))
    {π : T → ℝ → ℝ} (hπ : Measurable (Function.uncurry π)) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      limitInvestorWealth hB N τ type_seq π j t ω =
        (τ (type_seq j ω)).x₀ * Real.exp (
          ((τ (type_seq j ω)).r + π (type_seq j ω) 0 *
            ((τ (type_seq j ω)).κ - (τ (type_seq j ω)).r) -
            (1 / 2 : ℝ) * ((τ (type_seq j ω)).σ ^ 2 + (τ (type_seq j ω)).σ₀ ^ 2) *
              (π (type_seq j ω) 0) ^ 2) * (t : ℝ) +
          ((τ (type_seq j ω)).σ * π (type_seq j ω) 0) * B (some j) t ω +
          ((τ (type_seq j ω)).σ₀ * π (type_seq j ω) 0) * B none t ω +
          ∫ p in Set.Ioc 0 t ×ˢ Set.univ,
            Real.log (1 + π (type_seq j ω) ((τ (type_seq j ω)).ζ (p.2.1, p.2.2 j)) *
              (τ (type_seq j ω)).η (p.2.1, p.2.2 j)) ∂(N ω)) := by
  let hW := hB.coord_isFilteredPreBrownianReal (some j)
  let hW0 := hB.coord_isFilteredPreBrownianReal none
  have hπ0 : Measurable (fun t₀ : T ↦ π t₀ 0) := hπ.comp (measurable_id.prodMk measurable_const)
  have hqv_eq (f : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
      itoQuadVar (fun _ ω' ↦ f ω') t ω = (f ω) ^ 2 * (t : ℝ) := by
    simp [itoQuadVar_apply, Measure.real_def, nnvolume_Ioc, mul_comm]
  have hsm {f : T → ℝ} (hf : Measurable f) :
      @StronglyMeasurable Ω ℝ _ (ℱ 0) (fun ω ↦ f (type_seq j ω) * π (type_seq j ω) 0) :=
    (measurable_mul.comp ((hf.comp (htype j)).prodMk (hπ0.comp (htype j)))).stronglyMeasurable
  filter_upwards [hW.localItoIntegral_const_indist (hcont (some j)) (hsm hτ.measurable_σ),
    hW0.localItoIntegral_const_indist (hcont none) (hsm hτ.measurable_σ₀),
    hW.eval_zero_ae_eq_zero, hW0.eval_zero_ae_eq_zero] with ω hω hω0 hz hz0 t
  rw [limitInvestorWealth_def, hW.stochasticExp_apply, hW0.stochasticExp_apply, hω t, hω0 t,
    hqv_eq, hqv_eq, hz, hz0, show (∫ _ in Set.Ioc 0 t, ((τ (type_seq j ω)).r +
      π (type_seq j ω) 0 * ((τ (type_seq j ω)).κ - (τ (type_seq j ω)).r)) ∂nnvolume) =
      ((τ (type_seq j ω)).r + π (type_seq j ω) 0 *
        ((τ (type_seq j ω)).κ - (τ (type_seq j ω)).r)) * (t : ℝ) by
      simp [Measure.real_def, nnvolume_Ioc, mul_comm]]
  simp only [sub_zero, mul_assoc]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; congr 1; ring

/-- Closed-form exponential Lévy representation for `limitPeerGeomMeanWealth`
(`\eqref{eq:averageLevyStructure}`, `main.tex` L342–347, L612–616). -/
theorem limitPeerGeomMeanWealth_eq_exp_ae {T Ω Ec Ei : Type*} [MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Option ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)))
    (τ : T → InvestorType (Ec × Ei)) (hτ : IsMeasurableTypeParam τ)
    {type_seq : ℕ → Ω → T} (htype : ∀ j, Measurable[ℱ 0] (type_seq j))
    {π : T → ℝ → ℝ} (hπ : Measurable (Function.uncurry π)) (i : ℕ) :
    ∀ᵐ ω ∂P, ∀ n ≥ 1, ∀ t : ℝ≥0,
      limitPeerGeomMeanWealth hB N τ type_seq π i n t ω =
        Real.exp (
          (n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i, Real.log (τ (type_seq j ω)).x₀ +
          (t : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i,
            ((τ (type_seq j ω)).r + π (type_seq j ω) 0 *
              ((τ (type_seq j ω)).κ - (τ (type_seq j ω)).r) -
              (1 / 2 : ℝ) * ((τ (type_seq j ω)).σ ^ 2 + (τ (type_seq j ω)).σ₀ ^ 2) *
                (π (type_seq j ω) 0) ^ 2)) +
          ((n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i,
            ((τ (type_seq j ω)).σ * π (type_seq j ω) 0) * B (some j) t ω) +
          B none t ω * ((n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i,
            (τ (type_seq j ω)).σ₀ * π (type_seq j ω) 0) +
          (n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i,
            ∫ p in Set.Ioc 0 t ×ˢ Set.univ,
              Real.log (1 + π (type_seq j ω) ((τ (type_seq j ω)).ζ (p.2.1, p.2.2 j)) *
                (τ (type_seq j ω)).η (p.2.1, p.2.2 j)) ∂(N ω)) := by
  filter_upwards [ae_all_iff.mpr fun k ↦
    limitInvestorWealth_eq_exp_ae hB hcont N τ hτ htype hπ k] with ω hω n _ t
  rw [limitPeerGeomMeanWealth_def, Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦
      limitInvestorWealth_pos hB N τ type_seq π j t ω),
    Real.log_prod fun j _ ↦ (limitInvestorWealth_pos hB N τ type_seq π j t ω).ne', mul_comm]
  congr 1
  have hlog_j (j : ℕ) : Real.log (limitInvestorWealth hB N τ type_seq π j t ω) =
      Real.log (τ (type_seq j ω)).x₀ + ((τ (type_seq j ω)).r + π (type_seq j ω) 0 *
        ((τ (type_seq j ω)).κ - (τ (type_seq j ω)).r) - (1 / 2 : ℝ) *
        ((τ (type_seq j ω)).σ ^ 2 + (τ (type_seq j ω)).σ₀ ^ 2) * (π (type_seq j ω) 0) ^ 2) *
        (t : ℝ) + ((τ (type_seq j ω)).σ * π (type_seq j ω) 0) * B (some j) t ω +
      ((τ (type_seq j ω)).σ₀ * π (type_seq j ω) 0) * B none t ω +
      ∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (1 + π (type_seq j ω)
        ((τ (type_seq j ω)).ζ (p.2.1, p.2.2 j)) *
        (τ (type_seq j ω)).η (p.2.1, p.2.2 j)) ∂(N ω) := by
    rw [hω j t, Real.log_mul (τ (type_seq j ω)).x₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [hlog_j, Finset.sum_add_distrib, mul_add, ← Finset.sum_mul]; ring

/-! ### 3. Product Strong Law and Poisson Jump-Mark Convergence Helpers -/

section LimitHelpers

private lemma measurable_restrict_set_lim {α : Type*} [MeasurableSpace α] {W : Set α}
    (hW : MeasurableSet W) : Measurable (fun ξ : Measure α ↦ ξ.restrict W) :=
  Measure.measurable_measure.mpr fun B hB ↦ by
    simp_rw [Measure.restrict_apply hB]; exact Measure.measurable_coe (hB.inter hW)

private lemma map_prod_infinitePi_eq_infinitePi_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
      (fun p : (ℕ → α) × (ℕ → β) ↦ fun j ↦ (p.1 j, p.2 j)) =
      Measure.infinitePi fun _ : ℕ ↦ μ.prod ν := by
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ μ; let ν_inf := Measure.infinitePi fun _ : ℕ ↦ ν
  have hΦ : Measurable (fun p : (ℕ → α) × (ℕ → β) ↦ fun j ↦ (p.1 j, p.2 j)) :=
    Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ.prod ν) fun s t ht ↦ ?_
  rw [Measure.map_apply hΦ (MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i)]
  change (μ_inf.prod ν_inf) {p : (ℕ → α) × (ℕ → β) | ∀ i ∈ s, (p.1 i, p.2 i) ∈ t i} =
    ∏ i ∈ s, (μ.prod ν) (t i)
  have hm_fin (u : Finset ℕ) :
      MeasurableSet {p : (ℕ → α) × (ℕ → β) | ∀ i ∈ u, (p.1 i, p.2 i) ∈ t i} := by
    rw [show {p : (ℕ → α) × (ℕ → β) | ∀ i ∈ u, (p.1 i, p.2 i) ∈ t i} =
        ⋂ i ∈ u, (fun p : (ℕ → α) × (ℕ → β) ↦ (p.1 i, p.2 i)) ⁻¹' t i by ext; simp]
    exact Finset.measurableSet_biInter u fun i _ ↦ (ht i).preimage
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ_inf, ν_inf]
  | @insert a s ha ih =>
    have hset_eq : {p : (ℕ → α) × (ℕ → β) | ∀ i ∈ insert a s, (p.1 i, p.2 i) ∈ t i} =
        {p | (p.1 a, p.2 a) ∈ t a ∧ ∀ i ∈ s, (p.1 i, p.2 i) ∈ t i} := by
      ext; simp [Finset.mem_insert]
    rw [hset_eq, Finset.prod_insert ha, ← ih, Measure.prod_apply (hset_eq ▸ hm_fin (insert a s))]
    have hdisj : Disjoint ({a} : Set ℕ) (s : Set ℕ) := Set.disjoint_singleton_left.mpr ha
    have hind_u : IndepFun (fun u : ℕ → α ↦ u a)
        (fun u : ℕ → α ↦ (s : Set ℕ).domRestrict u) μ_inf :=
      (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ) hdisj).comp
        (measurable_pi_apply (⟨a, Set.mem_singleton a⟩ : ({a} : Set ℕ))) measurable_id
    have hind_v : IndepFun (fun v : ℕ → β ↦ v a)
        (fun v : ℕ → β ↦ (s : Set ℕ).domRestrict v) ν_inf :=
      (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν) hdisj).comp
        (measurable_pi_apply (⟨a, Set.mem_singleton a⟩ : ({a} : Set ℕ))) measurable_id
    let S : Type := (s : Set ℕ)
    have hinner (u : ℕ → α) : ν_inf (Prod.mk u ⁻¹' {p : (ℕ → α) × (ℕ → β) |
          (p.1 a, p.2 a) ∈ t a ∧ ∀ i ∈ s, (p.1 i, p.2 i) ∈ t i}) =
        ν (Prod.mk (u a) ⁻¹' t a) * ν_inf {v : ℕ → β | ∀ i ∈ s, (u i, v i) ∈ t i} := by
      let A₁ := Prod.mk (u a) ⁻¹' t a
      let A₂ : Set (S → β) := ⋂ i : S, (fun w : S → β ↦ (u i.1, w i)) ⁻¹' t i.1
      rw [show Prod.mk u ⁻¹' {p : (ℕ → α) × (ℕ → β) | (p.1 a, p.2 a) ∈ t a ∧
            ∀ i ∈ s, (p.1 i, p.2 i) ∈ t i} = ((fun v : ℕ → β ↦ v a) ⁻¹' A₁) ∩
            ((fun v : ℕ → β ↦ (s : Set ℕ).domRestrict v) ⁻¹' A₂) by ext; simp [A₁, A₂, S],
        indepFun_iff_measure_inter_preimage_eq_mul.mp hind_v A₁ A₂
          ((ht a).preimage (measurable_const.prodMk measurable_id)) (.iInter fun i : S ↦
            (ht i.1).preimage (measurable_const.prodMk (measurable_pi_apply i))),
        ← Measure.map_apply (measurable_pi_apply a)
          ((ht a).preimage (measurable_const.prodMk measurable_id)),
        Measure.infinitePi_map_eval]; congr 2; ext; simp [A₂, S]
    simp_rw [hinner]
    let f₁ : α → ℝ≥0∞ := fun x ↦ ν (Prod.mk x ⁻¹' t a)
    let S_aux : Set ((S → α) × (ℕ → β)) :=
      ⋂ i : S, (fun q : (S → α) × (ℕ → β) ↦ (q.1 i, q.2 i.1)) ⁻¹' t i.1
    let f₂ : (S → α) → ℝ≥0∞ := fun x ↦ ν_inf (Prod.mk x ⁻¹' S_aux)
    have hf₁ : Measurable f₁ := measurable_measure_prodMk_left (ht a)
    have hf₂ : Measurable f₂ := measurable_measure_prodMk_left <| .iInter fun i : S ↦
      (ht i.1).preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i.1).comp measurable_snd))
    have heq_s (u : ℕ → α) : f₂ ((s : Set ℕ).domRestrict u) =
        ν_inf {v : ℕ → β | ∀ i ∈ s, (u i, v i) ∈ t i} := by
      dsimp [f₂]; congr 1; ext; simp [S_aux, S]
    change ∫⁻ u : ℕ → α, f₁ (u a) * ν_inf {v : ℕ → β | ∀ i ∈ s, (u i, v i) ∈ t i} ∂μ_inf = _
    simp_rw [← heq_s]
    rw [show (fun u : ℕ → α ↦ f₁ (u a) * f₂ ((s : Set ℕ).domRestrict u)) =
        (f₁ ∘ fun u ↦ u a) * (f₂ ∘ fun u ↦ (s : Set ℕ).domRestrict u) from rfl,
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf₁.comp (measurable_pi_apply a))
        (hf₂.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
        (hind_u.comp hf₁ hf₂)]
    congr 1
    · dsimp; rw [← lintegral_map hf₁ (measurable_pi_apply a), Measure.infinitePi_map_eval,
        ← Measure.prod_apply (ht a)]
    · rw [Measure.prod_apply (hm_fin s)]; exact lintegral_congr fun u ↦ (heq_s u).symm ▸ rfl

private lemma tendsto_erase_div_of_tendsto_range_div {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a j) atTop (𝓝 L)) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i, a j) atTop (𝓝 L) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine Tendsto.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn0]
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ)) *
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), a j) - (n : ℝ)⁻¹ * a i)
      atTop (𝓝 L) := by
    simpa using (h1.mul (h.comp (tendsto_add_atTop_nat 1))).sub
      (tendsto_inv_atTop_nhds_zero_nat.mul_const (a i))
  refine hlim.congr' (eventually_ge_atTop (max i 1) |>.mono fun n hn ↦ ?_)
  have hni := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_max_le_left hn))
  rw [← Finset.sum_erase_add _ _ hni]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  ring

private lemma measurable_eval_prodMk_of_lt_top {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable (fun p : α × Measure β ↦
      if p.2 Set.univ < ∞ then p.2 (Prod.mk p.1 ⁻¹' S) else 0) := by classical
  let f (T : Set (α × β)) (p : α × Measure β) : ℝ≥0∞ :=
    if p.2 Set.univ < ∞ then p.2 (Prod.mk p.1 ⁻¹' T) else 0
  change Measurable (f S)
  have hm_lt : MeasurableSet {p : α × Measure β | p.2 Set.univ < ∞} :=
    measurableSet_lt ((Measure.measurable_coe .univ).comp measurable_snd) measurable_const
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm
    (by rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
        exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, Set.prod_inter_prod.symm⟩)
    (by rw [show f ∅ = 0 from by ext; simp [f]]; exact measurable_const) ?_ ?_ ?_ S hS
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [show f (A ×ˢ B) = fun p : α × Measure β ↦
        if p.2 Set.univ < ∞ then (if p.1 ∈ A then p.2 B else 0) else 0 by
      ext ⟨a, μ⟩; dsimp [f]
      by_cases hfin : μ Set.univ < ∞ <;> by_cases ha : a ∈ A <;> simp [hfin, ha]]
    exact .ite hm_lt (.ite (hA.preimage measurable_fst)
      ((Measure.measurable_coe hB).comp measurable_snd) measurable_const) measurable_const
  · intro T hT ih
    rw [show f Tᶜ = fun p ↦ (if p.2 Set.univ < ∞ then p.2 Set.univ else 0) - f T p by
      ext ⟨a, μ⟩; dsimp [f]; split_ifs with hfin
      · exact measure_compl (hT.preimage measurable_prodMk_left)
          ((measure_mono (Set.subset_univ _)).trans_lt hfin).ne
      · simp]
    exact (Measurable.ite hm_lt ((Measure.measurable_coe .univ).comp measurable_snd)
      measurable_const).sub ih
  · intro T hTd hTm ih
    rw [show f (⋃ n, T n) = fun p ↦ ∑' n, f (T n) p by
      ext ⟨a, μ⟩; dsimp [f]; split_ifs with hfin
      · rw [Set.preimage_iUnion, measure_iUnion (fun _ _ hmn ↦ Disjoint.preimage _ (hTd hmn))
          fun n ↦ (hTm n).preimage measurable_prodMk_left]
      · simp]
    simp_rw [tsum_eq_iSup_sum]; exact .iSup fun s ↦ s.measurable_fun_sum fun n _ ↦ ih n

private lemma finite_positiveSingletons_of_isIntegerValued {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ] (hInt : μ.IsIntegerValued) :
    μ.positiveSingletons.Finite := by
  by_contra hinf
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (⌊(μ Set.univ).toNNReal⌋₊ + 1)
  have h1 : ((S.card : ℕ) : ℝ≥0∞) ≤ μ (S : Set X) := by
    rw [show (S : Set X) = ⋃ x ∈ S, ({x} : Set X) by ext y; simp,
      measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _)]
    simpa using Finset.sum_le_sum fun x hx ↦
      hInt.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp (hS_sub hx))
  have hle : ((⌊(μ Set.univ).toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ μ Set.univ :=
    hS_card ▸ h1.trans (measure_mono (Set.subset_univ _))
  have hlt : μ Set.univ < ((⌊(μ Set.univ).toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top _ _)]
    exact_mod_cast (by exact_mod_cast Nat.lt_floor_add_one ((μ Set.univ).toNNReal : ℝ) :
      (μ Set.univ).toNNReal < (⌊(μ Set.univ).toNNReal⌋₊ + 1 : ℕ))
  exact absurd (hle.trans_lt hlt) (lt_irrefl _)

private lemma ae_good_poisson_product {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋]
    (lam : ℝ≥0) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (g : T → Ec → Ei → ℝ) (hg_m : Measurable (fun p : T × (Ec × Ei) ↦ g p.1 p.2.1 p.2.2))
    (gbar : Ec → ℝ) (hgbar_m : Measurable gbar)
    (hgbar_eq : ∀ ec : Ec, gbar ec = ∫ q : T × Ei, g q.1 ec q.2 ∂(𝕋.prod νi))
    (hjump_int : ∀ᵐ ec ∂νc, Integrable (fun q : T × Ei ↦ g q.1 ec q.2) (𝕋.prod νi))
    (t : ℝ≥0) :
    MeasurableSet {p : (ℕ → T) × (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)) |
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        g (p.1 j) p.2.2.1 (p.2.2.2 j)) atTop (𝓝 (gbar p.2.2.1))} ∧
    ∀ᵐ tseq ∂(Measure.infinitePi fun _ : ℕ ↦ 𝕋),
      ((nnvolume.prod (limitMarkMeasure lam νc νi)).restrict (Set.Ioc 0 t ×ˢ Set.univ))
        (Prod.mk tseq ⁻¹' {p : (ℕ → T) × (ℝ≥0 × (Ec × InfiniteIdioSpace Ei)) |
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
            g (p.1 j) p.2.2.1 (p.2.2.2 j)) atTop (𝓝 (gbar p.2.2.1))}ᶜ) = 0 := by
  let X_mark := ℝ≥0 × (Ec × InfiniteIdioSpace Ei); let μ_T := Measure.infinitePi fun _ : ℕ ↦ 𝕋
  let μ_ei := limitIdioMeasure νi
  let Λ_t := (nnvolume.prod (limitMarkMeasure lam νc νi)).restrict (Set.Ioc 0 t ×ˢ Set.univ)
  have hΛt_fin : IsFiniteMeasure Λ_t := ⟨by
    rw [Measure.restrict_apply .univ, Set.univ_inter, Measure.prod_prod, nnvolume_Ioc, tsub_zero]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  let Good : Set ((ℕ → T) × X_mark) := {p | Tendsto (fun n : ℕ ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (p.1 j) p.2.2.1 (p.2.2.2 j)) atTop (𝓝 (gbar p.2.2.1))}
  let Good0 : Set (Ec × ((ℕ → T) × InfiniteIdioSpace Ei)) := {p | Tendsto (fun n : ℕ ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (p.2.1 j) p.1 (p.2.2 j)) atTop (𝓝 (gbar p.1))}
  have hGood0_j (j : ℕ) :
      Measurable (fun p : Ec × ((ℕ → T) × InfiniteIdioSpace Ei) ↦ g (p.2.1 j) p.1 (p.2.2 j)) := by
    change Measurable ((fun q : T × (Ec × Ei) ↦ g q.1 q.2.1 q.2.2) ∘
      fun p : Ec × ((ℕ → T) × InfiniteIdioSpace Ei) ↦ (p.2.1 j, (p.1, p.2.2 j)))
    exact hg_m.comp (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.prodMk ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))
  have hGood0_m : MeasurableSet Good0 := measurableSet_tendsto_fun
    (fun n ↦ measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ hGood0_j j))
    (hgbar_m.comp measurable_fst)
  let π₀ : (ℕ → T) × X_mark → Ec × ((ℕ → T) × InfiniteIdioSpace Ei) :=
    fun p ↦ (p.2.2.1, (p.1, p.2.2.2))
  have hπ₀ : Measurable π₀ := (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hGood_pre : Good = π₀ ⁻¹' Good0 := by ext ⟨_, _, _, _⟩; rfl
  have hGood_m : MeasurableSet Good := hGood_pre ▸ hGood0_m.preimage hπ₀
  have hmap_π₀ : (μ_T.prod Λ_t).map π₀ =
      (((lam : ℝ≥0∞) * (t : ℝ≥0∞)) • νc).prod (μ_T.prod μ_ei) := by
    have : IsFiniteMeasure (((lam : ℝ≥0∞) * (t : ℝ≥0∞)) • νc) := ⟨by
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top⟩
    refine (Measure.prod_eq fun A D hA hD ↦ ?_).symm
    rw [Measure.map_apply hπ₀ (hA.prod hD), Measure.prod_apply (hπ₀ (hA.prod hD))]
    have h_inner (tseq : ℕ → T) : Λ_t (Prod.mk tseq ⁻¹' (π₀ ⁻¹' (A ×ˢ D))) =
        ((lam : ℝ≥0∞) * (t : ℝ≥0∞)) * (νc A * μ_ei (Prod.mk tseq ⁻¹' D)) := by
      rw [Measure.restrict_apply ((hπ₀ (hA.prod hD)).preimage measurable_prodMk_left),
        show (Prod.mk tseq ⁻¹' (π₀ ⁻¹' (A ×ˢ D))) ∩ (Set.Ioc 0 t ×ˢ Set.univ) =
            Set.Ioc 0 t ×ˢ (A ×ˢ (Prod.mk tseq ⁻¹' D)) from Set.ext fun ⟨s, ec, ei⟩ ↦
          ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3, trivial⟩⟩,
        Measure.prod_prod, limitMarkMeasure_def, smul_apply, smul_eq_mul, Measure.prod_prod,
        nnvolume_Ioc, tsub_zero]
      change (t : ℝ≥0∞) * ((lam : ℝ≥0∞) * (νc A * μ_ei (Prod.mk tseq ⁻¹' D))) = _; ring
    simp_rw [h_inner, ← mul_assoc]; rw [lintegral_const_mul _ (measurable_measure_prodMk_left hD),
      ← Measure.prod_apply hD, smul_apply, smul_eq_mul]
  have hGood_null : (μ_T.prod Λ_t) Goodᶜ = 0 := by
    rw [hGood_pre, ← Set.preimage_compl, ← Measure.map_apply hπ₀ hGood0_m.compl, hmap_π₀,
      Measure.prod_apply hGood0_m.compl, lintegral_smul_measure]
    have h_ec_ae : ∀ᵐ ec ∂νc, (μ_T.prod μ_ei) (Prod.mk ec ⁻¹' Good0ᶜ) = 0 := by
      filter_upwards [hjump_int] with ec hec
      let Φ : (ℕ → T) × InfiniteIdioSpace Ei → (ℕ → T × Ei) := fun p j ↦ (p.1 j, p.2 j)
      have hΦ : Measurable Φ := Measurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      exact ae_iff.mp ((ae_of_ae_map hΦ.aemeasurable
        ((map_prod_infinitePi_eq_infinitePi_prod 𝕋 νi).symm ▸
          strong_law_ae_infinitePi (𝕋.prod νi) (f := fun q : T × Ei ↦ g q.1 ec q.2) hec)).mono
        fun p hp ↦ by simpa [Good0, Φ, smul_eq_mul, hgbar_eq ec] using hp)
    rw [(lintegral_eq_zero_iff'
      (measurable_measure_prodMk_left hGood0_m.compl).aemeasurable).mpr h_ec_ae]; simp
  rw [Measure.prod_apply hGood_m.compl] at hGood_null
  exact ⟨hGood_m,
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hGood_m.compl)).mp hGood_null⟩

private lemma ae_tendsto_poisson_jump_sum {T Ω Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {type_seq : ℕ → Ω → T}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei))}
    {lam : ℝ≥0} {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hdrv : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi)
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    {π : T → ℝ → ℝ} (hπ : Measurable (Function.uncurry π))
    (hjump_int : ∀ᵐ ec ∂νc, Integrable (fun q : T × Ei ↦
      Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2))) (𝕋.prod νi))
    (i : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i,
        ∫ p in Set.Ioc 0 t ×ˢ Set.univ,
          Real.log (1 + π (type_seq j ω) ((τ (type_seq j ω)).ζ (p.2.1, p.2.2 j)) *
            (τ (type_seq j ω)).η (p.2.1, p.2.2 j)) ∂(N ω))
      atTop (𝓝 (∫ r in Set.Ioc 0 t ×ˢ Set.univ,
        Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂(mfCommonPoisson N ω))) := by
  have hP := hdrv.isProbabilityMeasure
  let g : T → Ec → Ei → ℝ := fun t₀ ec ei ↦
    Real.log (1 + π t₀ ((τ t₀).ζ (ec, ei)) * (τ t₀).η (ec, ei))
  let gbar : Ec → ℝ := fun ec ↦ ∫ q : T × Ei, g q.1 ec q.2 ∂(𝕋.prod νi)
  have hg_m : Measurable (fun p : T × (Ec × Ei) ↦ g p.1 p.2.1 p.2.2) := Real.measurable_log.comp
    (measurable_const.add ((hπ.comp (measurable_fst.prodMk hτ.measurable_ζ)).mul hτ.measurable_η))
  have hgbar_m : Measurable gbar := ((hg_m.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))).stronglyMeasurable
    |>.integral_prod_right'.measurable
  let X_mark := ℝ≥0 × (Ec × InfiniteIdioSpace Ei); let μ_T := Measure.infinitePi fun _ : ℕ ↦ 𝕋
  let B_t : Set X_mark := Set.Ioc 0 t ×ˢ Set.univ; have hBt_m : MeasurableSet B_t :=
    measurableSet_Ioc.prod .univ
  obtain ⟨hGood_m, hGood_seq⟩ := ae_good_poisson_product (𝕋 := 𝕋) lam g hg_m gbar hgbar_m
    (fun _ ↦ rfl) hjump_int t
  let Good : Set ((ℕ → T) × X_mark) := {p | Tendsto (fun n : ℕ ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (p.1 j) p.2.2.1 (p.2.2.2 j)) atTop (𝓝 (gbar p.2.2.1))}
  let N_t : Ω → Measure X_mark := fun ω ↦ (N ω).restrict B_t
  have hNt_m : Measurable N_t :=
    (measurable_restrict_set_lim hBt_m).comp hdrv.isPoissonRandomMeasure.measurable
  have htype_m : Measurable (fun ω j ↦ type_seq j ω) :=
    measurable_pi_iff.mpr fun j ↦ (hdrv.measurable_type_seq j).mono (ℱ.le 0) le_rfl
  have hmap_joint : P.map (fun ω ↦ (fun j ↦ type_seq j ω, N_t ω)) = μ_T.prod (P.map N_t) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map htype_m.aemeasurable hNt_m.aemeasurable).mp
      ((hdrv.indepFun_type_BN.comp measurable_id measurable_snd).comp measurable_id
        (measurable_restrict_set_lim hBt_m)),
      hdrv.iIndepFun_type_seq.map_fun_eq_infinitePi_map
        fun j ↦ (hdrv.measurable_type_seq j).mono (ℱ.le 0) le_rfl]
    congr 2; funext j; exact (hdrv.hasLaw_type_seq j).map_eq
  let BadPair : Set ((ℕ → T) × Measure X_mark) :=
    {p | p.2 Set.univ < ∞ ∧ (if p.2 Set.univ < ∞ then p.2 (Prod.mk p.1 ⁻¹' Goodᶜ) else 0) ≠ 0}
  have hBadPair_m : MeasurableSet BadPair :=
    (measurableSet_lt ((Measure.measurable_coe .univ).comp measurable_snd) measurable_const).inter
      ((measurable_eval_prodMk_of_lt_top hGood_m.compl) (measurableSet_singleton 0).compl)
  have hBadPair_null : (μ_T.prod (P.map N_t)) BadPair = 0 := by
    rw [Measure.prod_apply hBadPair_m]; refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hGood_seq] with tseq htseq
    have hm_slice : MeasurableSet (Prod.mk tseq ⁻¹' Goodᶜ) :=
      hGood_m.compl.preimage measurable_prodMk_left
    have hprm := hdrv.isPoissonRandomMeasure.restrict hBt_m
    have hb := congrArg (fun m ↦ m (Prod.mk tseq ⁻¹' Goodᶜ)) hprm.bind_eq
    rw [Measure.bind_apply hm_slice hprm.measurable.aemeasurable, htseq] at hb
    have hcoe_m : MeasurableSet {ξ : Measure X_mark | ξ (Prod.mk tseq ⁻¹' Goodᶜ) ≠ 0} :=
      (Measure.measurable_coe hm_slice) (measurableSet_singleton 0).compl
    refine le_antisymm ((measure_mono (t := {ξ : Measure X_mark |
        ξ (Prod.mk tseq ⁻¹' Goodᶜ) ≠ 0}) fun ξ hξ ↦ by
      dsimp [BadPair] at hξ; simpa [hξ.1] using hξ.2).trans_eq ?_) bot_le
    rw [Measure.map_apply hNt_m hcoe_m]
    exact ae_iff.mp
      ((lintegral_eq_zero_iff ((Measure.measurable_coe hm_slice).comp hprm.measurable)).mp hb)
  have hae_fin : ∀ᵐ ω ∂P, N_t ω Set.univ < ∞ := by
    simpa [N_t, Measure.restrict_apply .univ] using hdrv.isPoissonRandomMeasure.ae_lt_top hBt_m
      (by rw [show B_t = Set.Ioc 0 t ×ˢ Set.univ from rfl, Measure.prod_prod, nnvolume_Ioc,
            tsub_zero]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))
  have hae_good_N : ∀ᵐ ω ∂P, N_t ω (Prod.mk (fun j ↦ type_seq j ω) ⁻¹' Goodᶜ) = 0 := by
    filter_upwards [ae_of_ae_map (htype_m.prodMk hNt_m).aemeasurable
      (hmap_joint ▸ compl_mem_ae_iff.mpr hBadPair_null), hae_fin] with ω hω hfinω
    by_contra hne; exact hω ⟨hfinω, by simpa [hfinω] using hne⟩
  filter_upwards [hae_good_N, hae_fin,
    hdrv.isPoissonRandomMeasure.ae_isIntegerValued.mono fun _ hω ↦ hω.restrict] with
    ω hgoodω hfinω hIntω
  have : IsFiniteMeasure (N_t ω) := ⟨hfinω⟩
  have : Finite (N_t ω).positiveSingletons :=
    (finite_positiveSingletons_of_isIntegerValued hIntω).to_subtype
  let Atom := Σ x : (N_t ω).positiveSingletons, Fin ⌊((N_t ω) {(x : X_mark)}).toNNReal⌋₊
  have : Fintype Atom := Fintype.ofFinite _
  have h_atom_good (p : Atom) : (fun j ↦ type_seq j ω, (p.1 : X_mark)) ∈ Good := by
    by_contra hbad
    have hle : N_t ω {(p.1 : X_mark)} ≤ N_t ω (Prod.mk (fun j ↦ type_seq j ω) ⁻¹' Goodᶜ) :=
      measure_mono (Set.singleton_subset_iff.mpr hbad)
    rw [hgoodω, nonpos_iff_eq_zero] at hle
    exact (Measure.mem_positiveSingletons_iff _ _).mp p.1.2 hle
  have hint_sum (f : X_mark → ℝ) : ∫ q, f q ∂(N_t ω) = ∑ p : Atom, f (p.1 : X_mark) := by
    have hIntω' : (N_t ω).IsIntegerValued := hIntω; conv_lhs => rw [hIntω'.eq_sum_dirac]
    rw [integral_sum_measure (integrable_sum_measure (fun _ ↦ integrable_dirac eNorm_lt_top)
      .of_finite), tsum_fintype]; exact Finset.sum_congr rfl fun p _ ↦ integral_dirac _ _
  have hrhs : (∫ r in Set.Ioc 0 t ×ˢ Set.univ,
      Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂(mfCommonPoisson N ω)) =
      ∑ p : Atom, gbar (p.1 : X_mark).2.1 := by
    let πc : X_mark → ℝ≥0 × Ec := fun q ↦ (q.1, q.2.1)
    have hπc : Measurable πc := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hres_map :
        (mfCommonPoisson N ω).restrict (Set.Ioc 0 t ×ˢ Set.univ) = (N_t ω).map πc := by
      ext A hA; rw [Measure.restrict_apply hA, Measure.map_apply hπc hA,
        Measure.restrict_apply (hπc hA),
        mfCommonPoisson_apply N ω (hA.inter (measurableSet_Ioc.prod .univ))]; congr 1
    have hlog_m : AEStronglyMeasurable
        (fun r : ℝ≥0 × Ec ↦ Real.log (mfMeanJump 𝕋 νi τ π r.2)) ((N_t ω).map πc) :=
      ((Real.measurable_log.comp (by rw [show mfMeanJump 𝕋 νi τ π = fun ec ↦ Real.exp (gbar ec)
        from funext fun _ ↦ mfMeanJump_def ..]; exact hgbar_m.exp)).comp
        measurable_snd).aestronglyMeasurable
    change ∫ r, Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂((mfCommonPoisson N ω).restrict _) = _
    rw [hres_map, integral_map hπc.aemeasurable hlog_m]
    simp_rw [mfMeanJump_def, Real.log_exp]; exact hint_sum (fun q ↦ gbar q.2.1)
  have heq_j (j : ℕ) : (∫ p in Set.Ioc 0 t ×ˢ Set.univ,
      Real.log (1 + π (type_seq j ω) ((τ (type_seq j ω)).ζ (p.2.1, p.2.2 j)) *
        (τ (type_seq j ω)).η (p.2.1, p.2.2 j)) ∂(N ω)) =
      ∑ p : Atom, g (type_seq j ω) (p.1 : X_mark).2.1 ((p.1 : X_mark).2.2 j) :=
    hint_sum (fun q ↦ g (type_seq j ω) q.2.1 (q.2.2 j))
  simp_rw [heq_j, Finset.sum_comm (s := (Finset.range (_ + 1)).erase i) (t := Finset.univ),
    Finset.mul_sum (s := (Finset.univ : Finset Atom)), hrhs]
  exact tendsto_finsetSum _ fun p _ ↦ tendsto_erase_div_of_tendsto_range_div (h_atom_good p) i

end LimitHelpers

/-! ### 4. Strong-Law Limit Theorem (`Lemma 2.11`) -/

/-- **Infinite-population geometric mean wealth limit (`Lemma 2.11`,
`main.tex` L579–639)**:
for any fixed investor `i : ℕ` and time `t : ℝ≥0`, under the type-distribution integrability
assumptions (`main.tex` L582–588) together with the explicit `L¹(𝕋)` idiosyncratic Brownian
integrability `Integrable (fun t₀ ↦ (τ t₀).σ * π t₀ 0) 𝕋` (`main.tex` L611–639) and Bochner
jump log-integrability
`∀ᵐ ec ∂νc, Integrable (fun q : T × Ei ↦ Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) *
(τ q.1).η (ec, q.2))) (𝕋.prod νi)` (`main.tex` L589–592), the peers' geometric mean wealth
converges `P`-almost surely as `n → ∞` to `\bar{x}_0 \exp(\overline{\tau\pi} t +
\overline{\sigma^0 \pi} W^0_t + \int_{(0,t] \times E^{\mathtt{c}}}
\log(\overline{1 + (\pi \circ \zeta)\eta}(e^{\mathtt{c}}))
N(ds, de^{\mathtt{c}}, E^{\otimes \mathtt{i}}))`, where `\bar{x}_0`, `\overline{\tau\pi}`,
`\overline{\sigma^0 \pi}` are defined in `\eqref{eq:mean_components}` (`main.tex` L598–604) and
`\overline{1 + (\pi \circ \zeta)\eta}` in `\eqref{eq:mean_jumps}` (`main.tex` L606–608). -/
theorem tendsto_peerGeometricMeanWealth_infinite {T Ω Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {type_seq : ℕ → Ω → T}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei))}
    {lam : ℝ≥0} {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hdrv : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi)
    (τ : T → InvestorType (Ec × Ei)) (hτ : IsMeasurableTypeParam τ)
    {π : T → ℝ → ℝ} (hπ : Measurable (Function.uncurry π))
    (hx0_int : Integrable (fun t₀ ↦ Real.log (τ t₀).x₀) 𝕋)
    (hdrift_int : Integrable (fun t₀ ↦ (τ t₀).r + π t₀ 0 * ((τ t₀).κ - (τ t₀).r) -
      (1 / 2 : ℝ) * ((τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2) * (π t₀ 0) ^ 2) 𝕋)
    (hσ_int : Integrable (fun t₀ ↦ (τ t₀).σ * π t₀ 0) 𝕋)
    (hσ₀_int : Integrable (fun t₀ ↦ (τ t₀).σ₀ * π t₀ 0) 𝕋)
    (hjump_int : ∀ᵐ ec ∂νc, Integrable (fun q : T × Ei ↦
      Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2))) (𝕋.prod νi))
    (i : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ limitPeerGeomMeanWealth hdrv.isFilteredIndepPreBrownian N τ type_seq π i n t ω)
      atTop (𝓝 (mfMeanX0 𝕋 τ *
        Real.exp (mfMeanDrift 𝕋 τ π * (t : ℝ) + mfMeanCommonVol 𝕋 τ π * B none t ω +
          ∫ r in Set.Ioc 0 t ×ˢ Set.univ,
            Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂(mfCommonPoisson N ω)))) := by
  have hP := hdrv.isProbabilityMeasure; have hB := hdrv.isFilteredIndepPreBrownian
  let U : Ω → ℕ → T := fun ω j ↦ type_seq j ω
  have hU_m : Measurable U :=
    measurable_pi_iff.mpr fun j ↦ (hdrv.measurable_type_seq j).mono (ℱ.le 0) le_rfl
  have hmap_U : P.map U = Measure.infinitePi fun _ : ℕ ↦ 𝕋 := by
    rw [hdrv.iIndepFun_type_seq.map_fun_eq_infinitePi_map
      fun j ↦ (hdrv.measurable_type_seq j).mono (ℱ.le 0) le_rfl]
    congr 1; funext j; exact (hdrv.hasLaw_type_seq j).map_eq
  have hslln_type {f : T → ℝ} (hf : Integrable f 𝕋) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i, f (type_seq j ω))
      atTop (𝓝 (∫ t₀, f t₀ ∂𝕋)) :=
    (ae_of_ae_map hU_m.aemeasurable (hmap_U ▸ strong_law_ae_infinitePi 𝕋 hf)).mono fun ω hω ↦
      tendsto_erase_div_of_tendsto_range_div (by simpa [U, smul_eq_mul] using hω) i
  have h3 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase i,
        ((τ (type_seq j ω)).σ * π (type_seq j ω) 0) * B (some j) t ω) atTop (𝓝 0) := by
    let V : Ω → ℕ → ℝ := fun ω j ↦ B (some j) t ω
    let V₀ : Ω → ℕ → ℝ := fun ω j ↦ B (some j) t ω - B (some j) 0 ω
    have hV_m : Measurable V :=
      measurable_pi_iff.mpr fun j ↦ (hB.2.2.1 (some j) t).mono (ℱ.le t) le_rfl
    have hUV₀ : U ⟂ᵢ[P] V₀ := by
      have hU_F0 : @Measurable Ω (ℕ → T) (ℱ 0) MeasurableSpace.pi U :=
        (@measurable_pi_iff Ω ℕ (fun _ ↦ T) (ℱ 0) _ U).mpr hdrv.measurable_type_seq
      have hV₀_le : MeasurableSpace.comap V₀ inferInstance ≤
          MeasurableSpace.comap (fun ω k ↦ B k t ω - B k 0 ω) inferInstance :=
        MeasurableSpace.comap_le_comap_of_eq_comp (fun f : Option ℕ → ℝ ↦ fun j ↦ f (some j))
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (some j)) rfl
      exact (Indep_iff _ _ P).mpr fun A C ⟨A₀, hA₀, hAeq⟩ ⟨C₀, hC₀, hCeq⟩ ↦
        (Indep_iff _ _ P).mp (indep_of_indep_of_le_left (hB.2.2.2 (zero_le (a := t))).2
          le_rfl).symm A C (hAeq ▸ hU_F0 hA₀) (hCeq ▸ hV₀_le _ ⟨C₀, hC₀, rfl⟩)
    have hV_ae : V =ᵐ[P] V₀ := (ae_all_iff.mpr fun j : ℕ ↦
      (hB.coord_isFilteredPreBrownianReal (some j)).eval_zero_ae_eq_zero).mono fun ω hω ↦
      funext fun j ↦ by simp [V, V₀, hω j]
    have hmap_V : P.map V = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 t := by
      rw [Measure.map_congr hV_ae]; change P.map (fun ω j ↦ (B (some j) t - B (some j) 0) ω) = _
      rw [((hB.2.2.2 (zero_le (a := t))).1.precomp
          (Option.some_injective ℕ)).map_fun_eq_infinitePi_map fun j ↦
            ((hB.2.2.1 (some j) t).mono (ℱ.le t) le_rfl).sub
              ((hB.2.2.1 (some j) 0).mono (ℱ.le 0) le_rfl)]
      congr 1; funext j; exact ((hB.coord_isFilteredPreBrownianReal (some j)).hasLaw_sub_of_le
        (zero_le (a := t))).map_eq.trans (by simp)
    let Φ : Ω → (ℕ → T × ℝ) := fun ω j ↦ (type_seq j ω, B (some j) t ω)
    have hΦ_m : Measurable Φ := Measurable.of_eval fun j ↦
      ((hdrv.measurable_type_seq j).mono (ℱ.le 0) le_rfl).prodMk
        ((hB.2.2.1 (some j) t).mono (ℱ.le t) le_rfl)
    have hmap_Φ : P.map Φ = Measure.infinitePi fun _ : ℕ ↦ 𝕋.prod (gaussianReal 0 t) := by
      let ψ : (ℕ → T) × (ℕ → ℝ) → (ℕ → T × ℝ) := fun p j ↦ (p.1 j, p.2 j)
      have hψ : Measurable ψ := Measurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      change P.map (ψ ∘ fun ω ↦ (U ω, V ω)) = _
      rw [← Measure.map_map hψ (hU_m.prodMk hV_m),
        (indepFun_iff_map_prod_eq_prod_map_map hU_m.aemeasurable hV_m.aemeasurable).mp
          (hUV₀.congr EventuallyEq.rfl hV_ae.symm), hmap_U, hmap_V]
      exact map_prod_infinitePi_eq_infinitePi_prod 𝕋 (gaussianReal 0 t)
    have hf_int : Integrable (fun q : T × ℝ ↦ ((τ q.1).σ * π q.1 0) * q.2)
        (𝕋.prod (gaussianReal 0 t)) :=
      hσ_int.mul_prod (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
    have hsl := strong_law_ae_infinitePi (𝕋.prod (gaussianReal 0 t)) hf_int
    rw [show ∫ q : T × ℝ, ((τ q.1).σ * π q.1 0) * q.2 ∂(𝕋.prod (gaussianReal 0 t)) = 0 by
      refine (integral_prod_mul (fun t₀ ↦ (τ t₀).σ * π t₀ 0) (id : ℝ → ℝ)).trans ?_
      change (∫ x, (τ x).σ * π x 0 ∂𝕋) * (∫ x : ℝ, x ∂gaussianReal 0 t) = 0
      rw [integral_id_gaussianReal, mul_zero]] at hsl
    exact (ae_of_ae_map hΦ_m.aemeasurable (hmap_Φ ▸ hsl)).mono fun ω hω ↦
      tendsto_erase_div_of_tendsto_range_div (by simpa only [Φ, smul_eq_mul] using hω) i
  filter_upwards [limitPeerGeomMeanWealth_eq_exp_ae hB hdrv.ae_continuous N τ hτ
      hdrv.measurable_type_seq hπ i, hslln_type hx0_int, hslln_type hdrift_int, h3,
    hslln_type hσ₀_int, ae_tendsto_poisson_jump_sum hdrv hτ hπ hjump_int i t] with
    ω hω ht1 ht2 ht3 ht4 ht5
  rw [← mfMeanDrift_def] at ht2; rw [← mfMeanCommonVol_def] at ht4
  have hlim_exp := Real.continuous_exp.continuousAt.tendsto.comp
    ((((ht1.add ((tendsto_const_nhds (x := (t : ℝ))).mul ht2)).add ht3).add
      ((tendsto_const_nhds (x := B none t ω)).mul ht4)).add ht5)
  rw [mfMeanX0_def, ← Real.exp_add]
  convert hlim_exp.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hω n hn t).symm) using 3
  ring

/-- Connection to `mfGeometricMeanWealth`: on any `Ec × Ei`-projected Poisson measure `N_proj`
whose common marginal equals `mfCommonPoisson N`, the limiting value in
`tendsto_peerGeometricMeanWealth_infinite` equals
`mfGeometricMeanWealth 𝕋 νi τ (B none) N_proj π t ω`. -/
theorem tendsto_peerGeometricMeanWealth_infinite_eq_mfGeometricMeanWealth {T Ω Ec Ei : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {type_seq : ℕ → Ω → T}
    {B : Option ℕ → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei))}
    {lam : ℝ≥0} {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hdrv : HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi)
    (τ : T → InvestorType (Ec × Ei)) (hτ : IsMeasurableTypeParam τ)
    {π : T → ℝ → ℝ} (hπ : Measurable (Function.uncurry π))
    (hx0_int : Integrable (fun t₀ ↦ Real.log (τ t₀).x₀) 𝕋)
    (hdrift_int : Integrable (fun t₀ ↦ (τ t₀).r + π t₀ 0 * ((τ t₀).κ - (τ t₀).r) -
      (1 / 2 : ℝ) * ((τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2) * (π t₀ 0) ^ 2) 𝕋)
    (hσ_int : Integrable (fun t₀ ↦ (τ t₀).σ * π t₀ 0) 𝕋)
    (hσ₀_int : Integrable (fun t₀ ↦ (τ t₀).σ₀ * π t₀ 0) 𝕋)
    (hjump_int : ∀ᵐ ec ∂νc, Integrable (fun q : T × Ei ↦
      Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2))) (𝕋.prod νi))
    (k_coord : ℕ) (i : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ limitPeerGeomMeanWealth hdrv.isFilteredIndepPreBrownian N τ type_seq π i n t ω)
      atTop (𝓝 (mfGeometricMeanWealth 𝕋 νi τ (B none)
        (fun ω' ↦ (N ω').map (fun q ↦ (q.1, (q.2.1, q.2.2 k_coord)))) π t ω)) := by
  refine (tendsto_peerGeometricMeanWealth_infinite hdrv τ hτ hπ hx0_int hdrift_int
    hσ_int hσ₀_int hjump_int i t).mono fun ω hω ↦ ?_
  have hmp : mfCommonPoisson (fun ω' ↦ (N ω').map (fun q ↦ (q.1, (q.2.1, q.2.2 k_coord)))) ω =
      mfCommonPoisson N ω := by
    rw [mfCommonPoisson_def, mfCommonPoisson_def,
      Measure.map_map (g := fun q : ℝ≥0 × (Ec × Ei) ↦ (q.1, q.2.1))
        (f := fun q : ℝ≥0 × (Ec × InfiniteIdioSpace Ei) ↦ (q.1, (q.2.1, q.2.2 k_coord)))
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_pi_apply k_coord).comp (measurable_snd.comp measurable_snd))))]; rfl
  rwa [mfGeometricMeanWealth_def, hmp]

/-! ### 5. Concrete Joint Driver Inhabitation on `Ec × (ℕ → Ei)` -/

section ConcreteLimitDrivers

private lemma indep_prod_of_indep_lim {Ω₁ Ω₂ : Type*} {m₁ n₁ : MeasurableSpace Ω₁}
    {m₂ n₂ : MeasurableSpace Ω₂} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hm₁ : m₁ ≤ mΩ₁) (hn₁ : n₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₂) (hn₂ : n₂ ≤ mΩ₂)
    (h₁ : Indep m₁ n₁ P₁) (h₂ : Indep m₂ n₂ P₂) :
    Indep (m₁.comap Prod.fst ⊔ m₂.comap Prod.snd)
      (n₁.comap Prod.fst ⊔ n₂.comap Prod.snd) (P₁.prod P₂) := by
  let R (a : MeasurableSpace Ω₁) (b : MeasurableSpace Ω₂) : Set (Set (Ω₁ × Ω₂)) :=
    {s | ∃ A B, MeasurableSet[a] A ∧ MeasurableSet[b] B ∧ s = A ×ˢ B}
  have hpi (a : MeasurableSpace Ω₁) (b : MeasurableSpace Ω₂) : IsPiSystem (R a b) := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
  have hgen (a : MeasurableSpace Ω₁) (b : MeasurableSpace Ω₂) :
      a.comap Prod.fst ⊔ b.comap Prod.snd = MeasurableSpace.generateFrom (R a b) := by
    rw [MeasurableSpace.sup_eq_generateFrom_inter_measurableSet]; congr 1; ext s; constructor
    · rintro ⟨_, _, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩
    · rintro ⟨A, B, hA, hB, rfl⟩; exact ⟨_, _, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, rfl⟩
  refine IndepSets.indep (sup_le ((MeasurableSpace.comap_mono hm₁).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hm₂).trans measurable_snd.comap_le))
    (sup_le ((MeasurableSpace.comap_mono hn₁).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hn₂).trans measurable_snd.comap_le))
    (hpi m₁ m₂) (hpi n₁ n₂) (hgen m₁ m₂) (hgen n₁ n₂) ?_
  rw [IndepSets_iff]; rintro _ _ ⟨A₁, A₂, hA₁, hA₂, rfl⟩ ⟨C₁, C₂, hC₁, hC₂, rfl⟩
  rw [Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).mp h₁ A₁ C₁ hA₁ hC₁, (Indep_iff _ _ _).mp h₂ A₂ C₂ hA₂ hC₂]; ring

private lemma iIndepFun_comp_mp {Ω₁ Ω₂ ι : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ : Measure Ω₁} {ν : Measure Ω₂} {φ : Ω₁ → Ω₂}
    (hmp : MeasurePreserving φ μ ν) {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : (i : ι) → Ω₂ → β i} (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f ν) :
    iIndepFun (fun i ↦ f i ∘ φ) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢; intro S s hs
  have hmS := Finset.measurableSet_biInter S fun i hi ↦ hf i (hs i hi)
  rw [show (⋂ i ∈ S, (f i ∘ φ) ⁻¹' s i) = φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) by ext; simp,
    hmp.measure_preimage hmS.nullMeasurableSet, hind S hs]
  exact Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (hf i (hs i hi)).nullMeasurableSet).symm

private lemma indepFun_comp_mp {Ω₁ Ω₂ β γ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω₁} {ν : Measure Ω₂} {φ : Ω₁ → Ω₂} (hmp : MeasurePreserving φ μ ν)
    {f : Ω₂ → β} {g : Ω₂ → γ} (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g ν) :
    IndepFun (f ∘ φ) (g ∘ φ) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢; intro s t hs ht
  rw [show (f ∘ φ) ⁻¹' s ∩ (g ∘ φ) ⁻¹' t = φ ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) by ext; simp,
    hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet, h s t hs ht,
    ← hmp.measure_preimage (hf hs).nullMeasurableSet,
    ← hmp.measure_preimage (hg ht).nullMeasurableSet]; rfl

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) Prod.snd (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [show (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (Ω₁ × Ω₂)) = s ×ˢ t from rfl, Measure.prod_prod,
    measurePreserving_fst.measure_preimage hs.nullMeasurableSet,
    measurePreserving_snd.measure_preimage ht.nullMeasurableSet]

private abbrev LimitWienerSpace : Type := Option ℕ → SingleWienerSpace
private def limitWienerMeasure : Measure LimitWienerSpace :=
  Measure.infinitePi fun _ : Option ℕ ↦ stdWienerInfinitePi
private instance isProbabilityMeasure_limitWienerMeasure :
    IsProbabilityMeasure limitWienerMeasure := by rw [limitWienerMeasure]; infer_instance
private def limitWienerCoord (k : Option ℕ) (t : ℝ≥0) (ω₂ : LimitWienerSpace) : ℝ :=
  gluedWienerProcess t (ω₂ k)
private lemma stronglyMeasurable_limitWienerCoord (t : ℝ≥0) :
    StronglyMeasurable (fun (ω₂ : LimitWienerSpace) (k : Option ℕ) ↦ limitWienerCoord k t ω₂) :=
  (Measurable.of_eval fun k ↦
    (measurable_gluedWienerProcess t).comp (measurable_pi_apply k)).stronglyMeasurable
private def limitWienerFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace LimitWienerSpace) :=
  Filtration.natural (fun u ω₂ (k : Option ℕ) ↦ limitWienerCoord k u ω₂)
    stronglyMeasurable_limitWienerCoord
private lemma isFilteredIndepPreBrownian_limitWienerCoord :
    IsFilteredIndepPreBrownian limitWienerFiltration limitWienerCoord limitWienerMeasure := by
  have hind : IsIndepPreBrownian limitWienerCoord limitWienerMeasure :=
    ⟨isProbabilityMeasure_limitWienerMeasure, fun k ↦ ⟨fun I ↦
      (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp (by rw [limitWienerMeasure]; exact
        (measurePreserving_eval_infinitePi (fun _ : Option ℕ ↦ stdWienerInfinitePi) k).hasLaw)⟩,
      by rw [limitWienerMeasure]
         exact (iIndepFun_eval_infinitePi (fun _ : Option ℕ ↦ stdWienerInfinitePi)).comp
           (fun _ path t ↦ gluedWienerProcess t path)
           (fun _ ↦ Measurable.of_eval fun t ↦ measurable_gluedWienerProcess t)⟩
  exact hind.isFilteredIndepPreBrownian_natural stronglyMeasurable_limitWienerCoord
private lemma measurable_limitWienerCoord (k : Option ℕ) (v : ℝ≥0) :
    Measurable (limitWienerCoord k v) :=
  (isFilteredIndepPreBrownian_limitWienerCoord.2.2.1 k v).mono (limitWienerFiltration.le v) le_rfl

private abbrev LimitDriverSpace (T X : Type*) [MeasurableSpace X] :=
  (ℕ → T) × (LimitWienerSpace × Measure (ℝ≥0 × X))

private abbrev limitRawFiltr (T X : Type*) [MeasurableSpace T] [MeasurableSpace X] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (LimitDriverSpace T X)) := Filtration.join₂
  { seq := fun _ ↦ (MeasurableSpace.pi : MeasurableSpace (ℕ → T)).comap Prod.fst
    mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ measurable_fst.comap_le } (Filtration.join₂
      { seq := fun s ↦ (limitWienerFiltration s).comap (fun ω ↦ ω.2.1)
        mono' := fun _ _ hst ↦ MeasurableSpace.comap_mono (limitWienerFiltration.mono hst)
        le' := fun s ↦ (MeasurableSpace.comap_mono (limitWienerFiltration.le s)).trans
          (measurable_fst.comp measurable_snd).comap_le }
      { seq := fun s ↦ (MeasurableSpace.comap (fun ξ : Measure (ℝ≥0 × X) ↦
          ξ.restrict (Set.Ioc 0 s ×ˢ Set.univ)) inferInstance).comap (fun ω ↦ ω.2.2)
        mono' := fun u v huv ↦ MeasurableSpace.comap_mono <|
          MeasurableSpace.comap_le_comap_of_eq_comp
            (fun ξ : Measure (ℝ≥0 × X) ↦ ξ.restrict (Set.Ioc 0 u ×ˢ Set.univ))
            (measurable_restrict_set_lim (measurableSet_Ioc.prod .univ)) <| funext fun ξ ↦ by
              simp [Measure.restrict_restrict (measurableSet_Ioc.prod .univ),
                Set.inter_eq_self_of_subset_left
                  (Set.prod_mono (Set.Ioc_subset_Ioc_right huv) .rfl)]
        le' := fun s ↦ (MeasurableSpace.comap_mono
          (measurable_restrict_set_lim (measurableSet_Ioc.prod .univ)).comap_le).trans
          (measurable_snd.comp measurable_snd).comap_le })

private def limitDriverMeasure {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (𝕋 : Measure T) (ν : Measure X) [SigmaFinite ν] : Measure (LimitDriverSpace T X) :=
  (Measure.infinitePi fun _ : ℕ ↦ 𝕋).prod (limitWienerMeasure.prod (nnvolume.prod ν).poissonLaw)
private instance isProbabilityMeasure_limitDriverMeasure {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (ν : Measure X)
    [SigmaFinite ν] : IsProbabilityMeasure (limitDriverMeasure 𝕋 ν) := by
  rw [limitDriverMeasure]; infer_instance
private def limitDriverFiltration {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (𝕋 : Measure T) (ν : Measure X) [SigmaFinite ν] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (LimitDriverSpace T X)) :=
  ((limitRawFiltr T X).ambientNullAugmentation (limitDriverMeasure 𝕋 ν)).rightCont

private lemma limitDriver_indep_sup {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (ν : Measure X) [SigmaFinite ν]
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep ((MeasurableSpace.comap (fun (ω : LimitDriverSpace T X) k ↦
        limitWienerCoord k t ω.2.1 - limitWienerCoord k s ω.2.1) inferInstance) ⊔
      (MeasurableSpace.comap (fun ω : LimitDriverSpace T X ↦
        ω.2.2.restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance))
      (limitDriverFiltration 𝕋 ν s) (limitDriverMeasure 𝕋 ν) := by
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ 𝕋; let Λ := nnvolume.prod ν
  let P := limitDriverMeasure 𝕋 ν; let ℱ_raw := limitRawFiltr T X
  let ℱ := limitDriverFiltration 𝕋 ν
  let incB (v : ℝ≥0) (ω : LimitDriverSpace T X) (k : Option ℕ) : ℝ :=
    limitWienerCoord k t ω.2.1 - limitWienerCoord k v ω.2.1
  let resN (v : ℝ≥0) (ω : LimitDriverSpace T X) : Measure (ℝ≥0 × X) :=
    ω.2.2.restrict (Set.Ioc v t ×ˢ Set.univ)
  have : IsProbabilityMeasure P₁ := by dsimp [P₁]; infer_instance
  have hm_res {u v : ℝ≥0} :
      Measurable (fun ξ : Measure (ℝ≥0 × X) ↦ ξ.restrict (Set.Ioc u v ×ˢ Set.univ)) :=
    measurable_restrict_set_lim (measurableSet_Ioc.prod .univ)
  have hind_joint_raw {u : ℝ≥0} (hut : u ≤ t) :
      Indep (MeasurableSpace.comap (incB u) inferInstance ⊔
        MeasurableSpace.comap (resN u) inferInstance)
        ((ℱ_raw.ambientNullAugmentation P) u) P := by
    let inc₂ : LimitWienerSpace → (Option ℕ → ℝ) :=
      fun ω₂ k ↦ limitWienerCoord k t ω₂ - limitWienerCoord k u ω₂
    have hm_inc₂ : Measurable inc₂ := measurable_pi_iff.mpr fun k ↦
      (measurable_limitWienerCoord k t).sub (measurable_limitWienerCoord k u)
    have hBN_ind := indep_prod_of_indep_lim hm_inc₂.comap_le (limitWienerFiltration.le u)
      hm_res.comap_le hm_res.comap_le (isFilteredIndepPreBrownian_limitWienerCoord.2.2.2 hut).2
      ((isPoissonRandomMeasure_poissonLaw Λ).indepFun_restrict
        (s := Set.Ioc u t ×ˢ Set.univ) (t := Set.Ioc 0 u ×ˢ Set.univ)
        (measurableSet_Ioc.prod .univ) (measurableSet_Ioc.prod .univ)
        (Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le le_rfl).symm)))
    have hP_ind := indep_prod_of_indep_lim (bot_le : (⊥ : MeasurableSpace (ℕ → T)) ≤ _) le_rfl
      (sup_le ((MeasurableSpace.comap_mono hm_inc₂.comap_le).trans measurable_fst.comap_le)
        ((MeasurableSpace.comap_mono hm_res.comap_le).trans measurable_snd.comap_le))
      (sup_le ((MeasurableSpace.comap_mono (limitWienerFiltration.le u)).trans
        measurable_fst.comap_le)
        ((MeasurableSpace.comap_mono hm_res.comap_le).trans measurable_snd.comap_le))
      (indep_bot_left (μ := P₁) _) hBN_ind
    simp_rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp] at hP_ind
    have hP_ind' : Indep (MeasurableSpace.comap (incB u) inferInstance ⊔
        MeasurableSpace.comap (resN u) inferInstance) (ℱ_raw u) P :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right hP_ind <| by
        rw [Filtration.join₂_apply, Filtration.join₂_apply]; dsimp only
        rw [MeasurableSpace.comap_comp]; exact le_rfl) le_sup_right
    refine indep_of_indep_of_le_right hP_ind'.eventuallyMeasurableSpace_right ?_
    rw [Filtration.ambientNullAugmentation_apply, Filtration.nullAugment_apply]
    exact inf_le_right
  rcases hst.eq_or_lt with rfl | hlt
  · change Indep (MeasurableSpace.comap (incB s) inferInstance ⊔
      MeasurableSpace.comap (resN s) inferInstance) (ℱ s) P
    rw [show incB s = fun _ _ ↦ 0 by ext; simp [incB], show resN s = fun _ ↦ 0 by
      ext; simp [resN], MeasurableSpace.comap_const, MeasurableSpace.comap_const, sup_idem]
    exact indep_bot_left _
  · have hm_B (v : ℝ≥0) : Measurable (incB v) := measurable_pi_iff.mpr fun k ↦
      ((measurable_limitWienerCoord k t).sub (measurable_limitWienerCoord k v)).comp
        (measurable_fst.comp measurable_snd)
    have hN_eval : MeasurableSpace.comap (resN s) inferInstance = MeasurableSpace.comap
        (fun ω (A : {A : Set (ℝ≥0 × X) // MeasurableSet A}) ↦ resN s ω A.1) MeasurableSpace.pi :=
      Measure.measurableSpace_comap_eq_comap_eval _
    let C_N : Set (Set (LimitDriverSpace T X)) :=
      {E | ∃ (I : Finset {A : Set (ℝ≥0 × X) // MeasurableSet A}) (S_val : Set (I → ℝ≥0∞)),
        MeasurableSet S_val ∧ (fun ω (A : I) ↦ resN s ω A.1) ⁻¹' S_val = E}
    let C_sup : Set (Set (LimitDriverSpace T X)) :=
      {E | ∃ A₁ B₁, MeasurableSet[MeasurableSpace.comap (incB s) inferInstance] A₁ ∧
        B₁ ∈ C_N ∧ E = A₁ ∩ B₁}
    have hCsup_pi : IsPiSystem C_sup := by
      rintro _ ⟨A₁, _, hA₁, ⟨I₁, T₁, hT₁, rfl⟩, rfl⟩
        _ ⟨A₂, _, hA₂, ⟨I₂, T₂, hT₂, rfl⟩, rfl⟩ _; classical
      exact ⟨A₁ ∩ A₂, _, hA₁.inter hA₂, ⟨I₁ ∪ I₂,
        (fun f : (I₁ ∪ I₂ : Finset _) → ℝ≥0∞ ↦
          fun i : I₁ ↦ f ⟨i.1, Finset.mem_union_left I₂ i.2⟩) ⁻¹' T₁ ∩
        (fun f : (I₁ ∪ I₂ : Finset _) → ℝ≥0∞ ↦
          fun i : I₂ ↦ f ⟨i.1, Finset.mem_union_right I₁ i.2⟩) ⁻¹' T₂,
        (hT₁.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).inter
          (hT₂.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)), rfl⟩,
        by ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto⟩
    have hCsup_gen : MeasurableSpace.comap (incB s) inferInstance ⊔
        MeasurableSpace.comap (resN s) inferInstance = MeasurableSpace.generateFrom C_sup := by
      refine le_antisymm (sup_le (fun A₁ hA₁ ↦ MeasurableSpace.measurableSet_generateFrom
          ⟨A₁, Set.univ, hA₁, ⟨∅, Set.univ, .univ, by ext; simp⟩, (Set.inter_univ A₁).symm⟩) ?_)
        (MeasurableSpace.generateFrom_le ?_)
      · rw [hN_eval, MeasurableSpace.comap_le_iff_le_map, ← generateFrom_squareCylinders]
        refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨I, S, hS, rfl⟩
        have hmS : MeasurableSet (Set.pi Set.univ (fun i : I ↦ S i.1)) :=
          MeasurableSet.pi (Set.to_countable _) (fun i _ ↦ hS i.1 (by trivial))
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, _, .univ, ⟨I, _, hmS, rfl⟩, by ext ω; simp⟩
      · rintro _ ⟨A₁, _, hA₁, ⟨I, S_val, hS_val, rfl⟩, rfl⟩
        refine MeasurableSet.inter (MeasurableSpace.le_def.mp le_sup_left _ hA₁)
          (MeasurableSpace.le_def.mp le_sup_right _ ?_)
        rw [hN_eval]
        exact ⟨_, hS_val.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1), rfl⟩
    refine IndepSets.indep
      (sup_le (hm_B s).comap_le (hm_res.comp (measurable_snd.comp measurable_snd)).comap_le)
      (ℱ.le s) hCsup_pi (@MeasurableSpace.isPiSystem_measurableSet _ (ℱ s)) hCsup_gen
      (@MeasurableSpace.generateFrom_measurableSet _ (ℱ s)).symm ?_
    rw [IndepSets_iff]; rintro _ F ⟨A₁, _, ⟨A₀, hA₀, rfl⟩, ⟨I, T_val, hT_val, rfl⟩, rfl⟩ hF
    have hI_ind : Indep (MeasurableSpace.comap (fun ω : LimitDriverSpace T X ↦
        (incB s ω, fun i : I ↦ resN s ω i.1)) inferInstance) (ℱ s) P := by
      obtain ⟨u, hanti, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hlt
      let Y (v : ℝ≥0) (ω : LimitDriverSpace T X) : (Option ℕ → ℝ) × (I → ℝ≥0∞) :=
        (incB v ω, fun i : I ↦ resN v ω i.1)
      have hY_meas (v : ℝ≥0) : Measurable (Y v) := (hm_B v).prodMk (measurable_pi_iff.mpr fun i ↦
        (Measure.measurable_coe i.1.2).comp (hm_res.comp (measurable_snd.comp measurable_snd)))
      have hY_ind (m : ℕ) : Indep (ℱ s) (MeasurableSpace.comap (Y (u m)) inferInstance) P := by
        refine (indep_of_indep_of_le_left (indep_of_indep_of_le_right (hind_joint_raw (hu m).2.le)
          ((ℱ_raw.ambientNullAugmentation P).rightCont_le_of_lt (hu m).1)) ?_).symm
        rw [← MeasurableSpace.comap_prodMk (incB (u m)) (resN (u m))]
        exact MeasurableSpace.comap_le_comap_of_eq_comp
          (fun p : (Option ℕ → ℝ) × Measure (ℝ≥0 × X) ↦ (p.1, fun i : I ↦ p.2 i.1.1))
          (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
            (Measure.measurable_coe i.1.2).comp measurable_snd)) rfl
      refine (indep_comap_of_ae_tendsto (ℱ.le s) (fun m ↦ (hY_meas (u m)).aemeasurable)
        (hY_meas s).aemeasurable hY_ind (Eventually.of_forall fun ω ↦ Tendsto.prodMk_nhds
          (tendsto_pi_nhds.mpr fun k ↦ tendsto_const_nhds.sub
            (((continuous_gluedWienerProcess (ω.2.1 k)).continuousAt).tendsto.comp hlim))
          (tendsto_pi_nhds.mpr fun i ↦ ?_))).symm
      simp_rw [show ∀ v, resN v ω i.1.1 = ω.2.2 (i.1.1 ∩ (Set.Ioc v t ×ˢ Set.univ)) from
        fun _ ↦ Measure.restrict_apply i.1.2]
      rw [show i.1.1 ∩ (Set.Ioc s t ×ˢ Set.univ) =
          ⋃ m : ℕ, i.1.1 ∩ (Set.Ioc (u m) t ×ˢ Set.univ) from Set.ext fun ⟨r, x⟩ ↦ by
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ,
          and_true]
        exact ⟨fun ⟨hrA, hrs, hrt⟩ ↦ let ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hrs)).exists
          ⟨m, hrA, hm, hrt⟩, fun ⟨m, hrA, hru, hrt⟩ ↦ ⟨hrA, (hu m).1.trans hru, hrt⟩⟩]
      exact tendsto_measure_iUnion_atTop fun _ _ hij ↦ Set.inter_subset_inter_right
        _ (Set.prod_mono (Set.Ioc_subset_Ioc_left (hanti.antitone hij)) Set.Subset.rfl)
    exact (Indep_iff _ _ P).mp hI_ind _ F ⟨A₀ ×ˢ T_val, hA₀.prod hT_val, by ext ω; simp⟩ hF

/-- Concrete joint inhabitation of `HasLimitDrivers` for any type distribution `𝕋` and product
mark intensity `lam • νc ⊗ νi^{⊗ℕ}` on `Ec × (ℕ → Ei)`. -/
theorem exists_limit_drivers.{u, v, w} {T : Type u} {Ec : Type v} {Ei : Type w}
    [MeasurableSpace T] [MeasurableSpace Ec] [MeasurableSpace Ei]
    (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (lam : ℝ≥0)
    (νc : Measure Ec) [IsProbabilityMeasure νc] (νi : Measure Ei) [IsProbabilityMeasure νi] :
    ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (type_seq : ℕ → Ω → T)
      (B : Option ℕ → ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × InfiniteIdioSpace Ei))),
      HasLimitDrivers P ℱ 𝕋 type_seq B N lam νc νi := by
  let X := Ec × InfiniteIdioSpace Ei; let ν := limitMarkMeasure lam νc νi
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ 𝕋; let Λ := nnvolume.prod ν
  let P_BN := limitWienerMeasure.prod Λ.poissonLaw; let P := limitDriverMeasure 𝕋 ν
  let ℱ_raw := limitRawFiltr T X; let ℱ := limitDriverFiltration 𝕋 ν
  let type_seq : ℕ → LimitDriverSpace T X → T := fun j ω ↦ ω.1 j
  let B : Option ℕ → ℝ≥0 → LimitDriverSpace T X → ℝ := fun k t ω ↦ limitWienerCoord k t ω.2.1
  let N : LimitDriverSpace T X → Measure (ℝ≥0 × X) := fun ω ↦ ω.2.2
  refine ⟨LimitDriverSpace T X, inferInstance, P, ℱ, type_seq, B, N, ?_⟩
  have hmp₁ : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hmp_BN : MeasurePreserving Prod.snd P P_BN := measurePreserving_snd
  have hmp₂ : MeasurePreserving (fun ω : LimitDriverSpace T X ↦ ω.2.1) P limitWienerMeasure :=
    measurePreserving_fst.comp hmp_BN
  have hmp₃ : MeasurePreserving N P Λ.poissonLaw := measurePreserving_snd.comp hmp_BN
  have hN : IsPoissonRandomMeasure P N Λ := (isPoissonRandomMeasure_poissonLaw Λ).of_identDistrib
    (measurable_snd.comp measurable_snd) ⟨aemeasurable_id,
      (measurable_snd.comp measurable_snd).aemeasurable, by rw [Measure.map_id, hmp₃.map_eq]⟩
  have hle_ℱ (s : ℝ≥0) : ℱ_raw s ≤ ℱ s := (ℱ_raw.le_ambientNullAugmentation P s).trans
    ((ℱ_raw.ambientNullAugmentation P).le_rightCont s)
  have h_sup : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun (ω : LimitDriverSpace T X) k ↦ B k t ω - B k s ω)
        inferInstance) ⊔ (MeasurableSpace.comap (fun ω : LimitDriverSpace T X ↦
          (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance)) (ℱ s) P :=
    fun _ _ hst ↦ limitDriver_indep_sup 𝕋 ν hst
  refine ⟨inferInstance,
    Filtration.satisfiesStandardHypotheses_rightCont_ambientNullAugmentation ℱ_raw P,
    fun j ↦ ((measurable_pi_apply j).comp (comap_measurable Prod.fst)).mono
      ((le_sup_left : _ ≤ ℱ_raw 0).trans (hle_ℱ 0)) le_rfl,
    iIndepFun_comp_mp hmp₁ (fun j ↦ measurable_pi_apply j) (iIndepFun_eval_infinitePi _),
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ 𝕋) j).hasLaw.comp hmp₁.hasLaw,
    ⟨inferInstance, fun k ↦
      ⟨fun I ↦ ((isFilteredIndepPreBrownian_limitWienerCoord.2.1 k).hasLaw I).comp hmp₂.hasLaw⟩,
      fun k t ↦ ((isFilteredIndepPreBrownian_limitWienerCoord.2.2.1 k t).comp
        (comap_measurable fun ω : LimitDriverSpace T X ↦ ω.2.1)).mono
          ((le_trans le_sup_left (le_sup_right : _ ≤ ℱ_raw t)).trans (hle_ℱ t)) le_rfl,
      fun _ _ hst ↦ ⟨iIndepFun_comp_mp hmp₂
        (fun k ↦ (measurable_limitWienerCoord k _).sub (measurable_limitWienerCoord k _))
        (isFilteredIndepPreBrownian_limitWienerCoord.2.2.2 hst).1,
        indep_of_indep_of_le_left (h_sup hst) le_sup_left⟩⟩,
    fun k ↦ Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (ω.2.1 k), hN, ?_,
    fun _ _ hst ↦ indep_of_indep_of_le_left (h_sup hst) le_sup_right, ?_, ?_, h_sup⟩
  · intro s A hA hAsub
    rw [show (fun ω : LimitDriverSpace T X ↦ N ω A) = (fun ξ : Measure (ℝ≥0 × X) ↦ ξ A) ∘
        (fun ω : LimitDriverSpace T X ↦ (N ω).restrict (Set.Ioc 0 s ×ˢ Set.univ)) by
      ext ω; simp [N, Measure.restrict_apply hA, Set.inter_eq_self_of_subset_left hAsub]]
    exact (Measure.measurable_coe hA).comp (((comap_measurable _).comp (comap_measurable
      fun ω : LimitDriverSpace T X ↦ ω.2.2)).mono
        ((le_trans le_sup_right (le_sup_right : _ ≤ ℱ_raw s)).trans (hle_ℱ s)) le_rfl)
  · exact (indepFun_comp_mp hmp_BN measurable_fst measurable_snd
      (indepFun_prod_fst_snd limitWienerMeasure Λ.poissonLaw)).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply k)) measurable_id
  · exact (indepFun_prod_fst_snd P₁ P_BN).comp measurable_id
      ((measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦
        (measurable_gluedWienerProcess t).comp
          ((measurable_pi_apply k).comp measurable_fst)).prodMk measurable_snd)

end ConcreteLimitDrivers

end Papers.arxiv_2503_16039

end
