module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Garcia, Nicole LoGiudice, Robert
   Parker, Russell Bent, "Transient Stability-Constrained OPF: Neural Network Surrogate Models
   and Pricing Stability", arXiv:2502.01844 (v1), https://arxiv.org/abs/2502.01844v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2502_01844.PricingAndIncentives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Neural Network Input Features, Pricing Structures, and Active Sampling (`arXiv:2502.01844`)

Formalizes Sections III-A, III-C, IV, V-C, and VI-D of Garcia, LoGiudice, Parker, and Bent
(`arXiv:2502.01844`):

1. **Input feature sufficiency and remaining degrees of freedom (Section III-C & Section V-C)**:
   `reconstructFromInputA`, `eq_reconstructFromInputA_of_isAcOpfFeasible`,
   `unique_remainingInputs_of_isAcOpfFeasible`, `reconstructFromInputB`,
   `eq_reconstructFromInputB_of_isAcOpfFeasible`, and reactive-power degrees of freedom under
   Input B.
2. **Input feature classes and uniform vs. discriminatory pricing (Section III-A & Table I)**:
   `IsBusZonalFeatureMap`, `IsInputBFeatureMap` (`(g, d)`), `IsInputCFeatureMap` (`(p)`), and
   `IsInputDFeatureMap` (`(p, 1ᵀ h)`), proving vanishing coordinate derivatives, locational
   real/reactive prices, system-wide reserve pricing under Input D, and Proposition 1 incentive
   alignment specializations.
3. **Outed-generator and co-located-generator pricing and profit comparison (Section VI-D)**:
   exact marginal-cost + reserve-price expressions `inputC_busRealPrice_eq` and
   `inputD_busRealPrice_eq`, strict price gap `inputC_busRealPrice_lt_inputD`, and
   co-located/outed profit comparison `inputD_profit_ge_inputC`.
4. **Active Search OPF (`\eqref{ActiveSearch}`) and Active Sampling Algorithm (`Algorithm 1`)**:
   `activeSearchObj`, `IsActiveSearchOptimal`, `[0, 1/4]` uncertainty objective bounds, steady-state
   AC-OPF feasibility of AS-OPF solutions, `C^∞` smoothness `contDiff_activeSearchObj`, and
   `ActiveSamplingTrace` (`activeSampling_all_acOpfFeasible`, `activeSampling_card`, and the
   Section V-C `30 * 500 = 15000` sample count).

## Main declarations

- `Papers.arxiv_2502_01844.reconstructFromInputA`,
  `Papers.arxiv_2502_01844.eq_reconstructFromInputA_of_isAcOpfFeasible`,
  `Papers.arxiv_2502_01844.unique_remainingInputs_of_isAcOpfFeasible`,
  `Papers.arxiv_2502_01844.reconstructFromInputB`,
  `Papers.arxiv_2502_01844.eq_reconstructFromInputB_of_isAcOpfFeasible`.
- `Papers.arxiv_2502_01844.IsBusZonalFeatureMap`,
  `Papers.arxiv_2502_01844.IsInputBFeatureMap`,
  `Papers.arxiv_2502_01844.IsInputCFeatureMap`,
  `Papers.arxiv_2502_01844.IsInputDFeatureMap`,
  `Papers.arxiv_2502_01844.IsInputCFeatureMap.uniformRealPrice`,
  `Papers.arxiv_2502_01844.IsInputCFeatureMap.incentiveAlignment`,
  `Papers.arxiv_2502_01844.IsInputDFeatureMap.systemWideReservePrice`,
  `Papers.arxiv_2502_01844.IsInputDFeatureMap.incentiveAlignment`.
- `Papers.arxiv_2502_01844.inputC_busRealPrice_eq`,
  `Papers.arxiv_2502_01844.inputD_busRealPrice_eq`,
  `Papers.arxiv_2502_01844.inputC_busRealPrice_lt_inputD`,
  `Papers.arxiv_2502_01844.inputD_profit_ge_inputC`.
- `Papers.arxiv_2502_01844.activeSearchObj`,
  `Papers.arxiv_2502_01844.IsActiveSearchOptimal`,
  `Papers.arxiv_2502_01844.ActiveSamplingTrace`,
  `Papers.arxiv_2502_01844.activeSampling_all_acOpfFeasible`,
  `Papers.arxiv_2502_01844.activeSampling_card`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section III-A & Section III-C: locational/zonal vs. discriminatory
    pricing and Input A state sufficiency.
  - Section IV: Active
    Search OPF and model-driven active sampling algorithm.
  - Section V-C (`\label{sec:inputchoice}`, `Table I`) & Section VI-D: Input A–D comparison and
    co-located/outed generator pricing and profits.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Finset

namespace Papers.arxiv_2502_01844

/-! ### 1. Input Feature Sufficiency and Degrees of Freedom (Section III-C) -/

section InputSufficiency

variable {n m z ρ : ℕ}

/-- Deterministic reconstruction of `(h, Z *ᵥ h, p, q)` from Input A `(g, d, r, l)` and fixed
problem parameters (`prob.units`, `prob.zoneMat`, `prob.genBusMat`, `prob.pLoad`, `prob.qLoad`). -/
def reconstructFromInputA (prob : TscOpfProblem n m z ρ)
    (g r : Fin m → ℝ) :
    (Fin m → ℝ) × (Fin z → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  let h : Fin m → ℝ := fun j ↦ min (prob.units j).hMax ((prob.units j).gMax - g j)
  (h, prob.zoneMat *ᵥ h, prob.genBusMat *ᵥ g - prob.pLoad, prob.genBusMat *ᵥ r - prob.qLoad)

/-- Definitional unfolding of `reconstructFromInputA`. -/
theorem reconstructFromInputA_def (prob : TscOpfProblem n m z ρ)
    (g r : Fin m → ℝ) :
    reconstructFromInputA prob g r =
      (fun j ↦ min (prob.units j).hMax ((prob.units j).gMax - g j),
       prob.zoneMat *ᵥ (fun j ↦ min (prob.units j).hMax ((prob.units j).gMax - g j)),
       prob.genBusMat *ᵥ g - prob.pLoad,
       prob.genBusMat *ᵥ r - prob.qLoad) := rfl

/-- On any AC-OPF feasible dispatch, `(h, Z *ᵥ h, p, q)` is uniquely determined by `(g, r)` and
the fixed parameters `(prob.pLoad, prob.qLoad)` (Input A sufficiency, Section III-C). -/
theorem eq_reconstructFromInputA_of_isAcOpfFeasible (prob : TscOpfProblem n m z ρ)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ}
    (hfeas : prob.IsAcOpfFeasible g r h p q) :
    (h, prob.zoneMat *ᵥ h, p, q) = reconstructFromInputA prob g r := by
  rw [TscOpfProblem.isAcOpfFeasible_iff] at hfeas
  obtain ⟨hp, hq, hgen, _⟩ := hfeas
  have hh : h = fun j ↦ min (prob.units j).hMax ((prob.units j).gMax - g j) := by
    ext j
    exact (hgen j).2.2.2.2.2
  have hp' : p = prob.genBusMat *ᵥ g - prob.pLoad := by
    ext i
    have hi := congrFun hp i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hq' : q = prob.genBusMat *ᵥ r - prob.qLoad := by
    ext i
    have hi := congrFun hq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  rw [reconstructFromInputA_def]
  simp only [Prod.mk.injEq]
  refine ⟨hh, ?_, hp', hq'⟩
  rw [hh]

/-- On any TSC-OPF feasible dispatch, `(h, Z *ᵥ h, p, q)` is uniquely determined by `(g, r)` and
`(prob.pLoad, prob.qLoad)`. -/
theorem eq_reconstructFromInputA_of_isTscOpfFeasible (prob : TscOpfProblem n m z ρ)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ}
    (hfeas : prob.IsTscOpfFeasible g r h p q) :
    (h, prob.zoneMat *ᵥ h, p, q) = reconstructFromInputA prob g r :=
  eq_reconstructFromInputA_of_isAcOpfFeasible prob hfeas.1

/-- Uniqueness of `(h, Z *ᵥ h, p, q)` across any two AC-OPF feasible dispatches sharing `(g, r)`.
-/
theorem unique_remainingInputs_of_isAcOpfFeasible (prob : TscOpfProblem n m z ρ)
    {g r h₁ h₂ : Fin m → ℝ} {p₁ q₁ p₂ q₂ : Fin n → ℝ}
    (hfeas₁ : prob.IsAcOpfFeasible g r h₁ p₁ q₁)
    (hfeas₂ : prob.IsAcOpfFeasible g r h₂ p₂ q₂) :
    h₁ = h₂ ∧ prob.zoneMat *ᵥ h₁ = prob.zoneMat *ᵥ h₂ ∧ p₁ = p₂ ∧ q₁ = q₂ := by
  have h1 := eq_reconstructFromInputA_of_isAcOpfFeasible prob hfeas₁
  have h2 := eq_reconstructFromInputA_of_isAcOpfFeasible prob hfeas₂
  have heq := h1.trans h2.symm
  simpa only [Prod.mk.injEq] using heq

/-- Deterministic reconstruction of `(h, Z *ᵥ h, p)` from Input B `(g, d)` and fixed problem
parameters (`prob.units`, `prob.zoneMat`, `prob.genBusMat`, `prob.pLoad`). -/
def reconstructFromInputB (prob : TscOpfProblem n m z ρ) (g : Fin m → ℝ) :
    (Fin m → ℝ) × (Fin z → ℝ) × (Fin n → ℝ) :=
  let h : Fin m → ℝ := fun j ↦ min (prob.units j).hMax ((prob.units j).gMax - g j)
  (h, prob.zoneMat *ᵥ h, prob.genBusMat *ᵥ g - prob.pLoad)

/-- Definitional unfolding of `reconstructFromInputB`. -/
theorem reconstructFromInputB_def (prob : TscOpfProblem n m z ρ) (g : Fin m → ℝ) :
    reconstructFromInputB prob g =
      (fun j ↦ min (prob.units j).hMax ((prob.units j).gMax - g j),
       prob.zoneMat *ᵥ (fun j ↦ min (prob.units j).hMax ((prob.units j).gMax - g j)),
       prob.genBusMat *ᵥ g - prob.pLoad) := rfl

/-- On any AC-OPF feasible dispatch, Input B `(g, d)` uniquely determines `(h, Z *ᵥ h, p)`. -/
theorem eq_reconstructFromInputB_of_isAcOpfFeasible (prob : TscOpfProblem n m z ρ)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ}
    (hfeas : prob.IsAcOpfFeasible g r h p q) :
    (h, prob.zoneMat *ᵥ h, p) = reconstructFromInputB prob g := by
  have hA := eq_reconstructFromInputA_of_isAcOpfFeasible prob hfeas
  rw [reconstructFromInputA_def] at hA
  rw [reconstructFromInputB_def]
  simp only [Prod.mk.injEq] at hA ⊢
  exact ⟨hA.1, hA.2.1, hA.2.2.1⟩

/-- While Input B `(g, d)` fixes `(h, Z *ᵥ h, p)`, reactive dispatch `(r, q)` retains independent
degrees of freedom whenever a generator `j₀` can adjust `r_{j₀}` within `[rMin_{j₀}, rMax_{j₀}]`
while keeping `(p, M *ᵥ r' - l) ∈ prob.transmissionSet`. -/
theorem exists_distinct_reactive_of_isAcOpfFeasible (prob : TscOpfProblem n m z ρ)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ}
    (hfeas : prob.IsAcOpfFeasible g r h p q)
    (j₀ : Fin m) {r' : ℝ} (hne : r' ≠ r j₀)
    (hrMin : (prob.units j₀).rMin ≤ r') (hrMax : r' ≤ (prob.units j₀).rMax)
    (htrans : (p, prob.genBusMat *ᵥ Function.update r j₀ r' - prob.qLoad) ∈
      prob.transmissionSet) :
    ∃ (rNew : Fin m → ℝ) (qNew : Fin n → ℝ),
      rNew ≠ r ∧ prob.IsAcOpfFeasible g rNew h p qNew := by
  rw [TscOpfProblem.isAcOpfFeasible_iff] at hfeas
  obtain ⟨hp, _, hgen, _⟩ := hfeas
  let rNew : Fin m → ℝ := Function.update r j₀ r'
  let qNew : Fin n → ℝ := prob.genBusMat *ᵥ rNew - prob.qLoad
  refine ⟨rNew, qNew, ?_, ?_⟩
  · intro heq
    exact hne (by simpa [rNew] using congrFun heq j₀)
  · rw [TscOpfProblem.isAcOpfFeasible_iff]
    refine ⟨hp, ?_, fun j ↦ ?_, htrans⟩
    · ext i
      simp only [qNew, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
      ring
    · rw [GeneratorUnit.mem_genFeasibleSet_iff]
      have hj := (GeneratorUnit.mem_genFeasibleSet_iff _ _).1 (hgen j)
      by_cases hjj : j = j₀
      · subst hjj
        simpa [rNew] using ⟨hj.1, hj.2.1, hrMin, hrMax, hj.2.2.2.2.1, hj.2.2.2.2.2⟩
      · simpa [rNew, hjj] using hj

end InputSufficiency

/-! ### 2. Input Feature Classes and Pricing Structures (Section III-A & Table I) -/

section PricingStructures

variable {n m z ρ : ℕ}

/-- Feature map depending only on bus-and-zonal aggregates `(Z *ᵥ h, p)` (Section III-A). -/
def IsBusZonalFeatureMap
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) : Prop :=
  ∃ φ : (Fin z → ℝ) → (Fin n → ℝ) → Fin ρ → ℝ,
    ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ zh p rIdx

/-- Definitional unfolding of `IsBusZonalFeatureMap`. -/
theorem isBusZonalFeatureMap_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) :
    IsBusZonalFeatureMap f =
      ∃ φ : (Fin z → ℝ) → (Fin n → ℝ) → Fin ρ → ℝ,
        ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ zh p rIdx := rfl

/-- Any bus-and-zonal feature map has vanishing real-generation partial derivative `partialG`. -/
theorem IsBusZonalFeatureMap.partialG_eq_zero
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    (hf : IsBusZonalFeatureMap f) (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ)
    (l : Fin n → ℝ) (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (j : Fin m) :
    partialG f g d r l zh p rIdx j = 0 := by
  obtain ⟨φ, hφ⟩ := hf
  exact partialG_eq_zero_of_indep (fun g₁ g₂ ↦ by rw [hφ, hφ]) j

/-- Any bus-and-zonal feature map has vanishing reactive-generation partial derivative `partialR`.
-/
theorem IsBusZonalFeatureMap.partialR_eq_zero
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    (hf : IsBusZonalFeatureMap f) (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ)
    (l : Fin n → ℝ) (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (j : Fin m) :
    partialR f g d r l zh p rIdx j = 0 := by
  obtain ⟨φ, hφ⟩ := hf
  exact partialR_eq_zero_of_indep (fun r₁ r₂ ↦ by rw [hφ, hφ]) j

/-- For any bus-and-zonal feature map, two generators at the same bus
(`prob.busOf j₁ = prob.busOf j₂`) receive identical uniform real-power prices
`π_{j₁} = π_{j₂} = λ_{bus}`. -/
theorem IsBusZonalFeatureMap.uniformRealPrice (prob : TscOpfProblem n m z ρ)
    (hf : IsBusZonalFeatureMap prob.stabilityMap)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    {j₁ j₂ : Fin m} (hbus : prob.busOf j₁ = prob.busOf j₂) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₁).realPrice =
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₂).realPrice := by
  simp only [tscOpfGeneratorPrices_realPrice, realPowerPrice_def, hf.partialG_eq_zero,
    zero_mul, Finset.sum_const_zero, add_zero, hbus]

/-- For any bus-and-zonal feature map, two generators at the same bus
(`prob.busOf j₁ = prob.busOf j₂`) receive identical uniform reactive-power prices
`σ_{j₁} = σ_{j₂} = μ_{bus}`. -/
theorem IsBusZonalFeatureMap.uniformReactivePrice (prob : TscOpfProblem n m z ρ)
    (hf : IsBusZonalFeatureMap prob.stabilityMap)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    {j₁ j₂ : Fin m} (hbus : prob.busOf j₁ = prob.busOf j₂) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₁).reactivePrice =
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₂).reactivePrice := by
  simp only [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, hf.partialR_eq_zero,
    zero_mul, Finset.sum_const_zero, add_zero, hbus]

/-- For any bus-and-zonal feature map, two generators in the same zone receive identical zonal
reserve prices `α_{j₁} = α_{j₂}`. -/
theorem IsBusZonalFeatureMap.zonalReservePrice (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    {j₁ j₂ : Fin m} (hzone : prob.zoneOfGen j₁ = prob.zoneOfGen j₂) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₁).reservePrice =
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₂).reservePrice := by
  simp only [tscOpfGeneratorPrices_reservePrice, reservePrice_def, hzone]

/-- **Input B (`(g, d)`) feature map** (Section V-C, Table I): depends only on generator real
outputs `g` and nodal real loads `d`. -/
def IsInputBFeatureMap
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) : Prop :=
  ∃ φ : (Fin m → ℝ) → (Fin n → ℝ) → Fin ρ → ℝ,
    ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ g d rIdx

/-- Definitional unfolding of `IsInputBFeatureMap`. -/
theorem isInputBFeatureMap_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) :
    IsInputBFeatureMap f =
      ∃ φ : (Fin m → ℝ) → (Fin n → ℝ) → Fin ρ → ℝ,
        ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ g d rIdx := rfl

/-- Input B has vanishing reactive-generation partial derivative `partialR = 0`. -/
theorem IsInputBFeatureMap.partialR_eq_zero
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    (hf : IsInputBFeatureMap f) (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ)
    (l : Fin n → ℝ) (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (j : Fin m) :
    partialR f g d r l zh p rIdx j = 0 := by
  obtain ⟨φ, hφ⟩ := hf
  exact partialR_eq_zero_of_indep (fun r₁ r₂ ↦ by rw [hφ, hφ]) j

/-- Input B has vanishing zonal-reserve partial derivative `partialZH = 0`. -/
theorem IsInputBFeatureMap.partialZH_eq_zero
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    (hf : IsInputBFeatureMap f) (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ)
    (l : Fin n → ℝ) (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (k : Fin z) :
    partialZH f g d r l zh p rIdx k = 0 := by
  obtain ⟨φ, hφ⟩ := hf
  exact partialZH_eq_zero_of_indep (fun zh₁ zh₂ ↦ by rw [hφ, hφ]) k

/-- Under Input B (`(g, d)`), reactive-power prices are uniform at each bus (`σ_{j₁} = σ_{j₂}`)
while reserve prices vanish identically (`α_j = 0`). -/
theorem IsInputBFeatureMap.pricingProperties (prob : TscOpfProblem n m z ρ)
    (hf : IsInputBFeatureMap prob.stabilityMap)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ) :
    (∀ j₁ j₂ : Fin m, prob.busOf j₁ = prob.busOf j₂ →
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₁).reactivePrice =
        (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₂).reactivePrice) ∧
    (∀ j : Fin m,
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j).reservePrice = 0) := by
  refine ⟨fun j₁ j₂ hbus ↦ ?_, fun j ↦ ?_⟩
  · simp only [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def, hf.partialR_eq_zero,
      zero_mul, Finset.sum_const_zero, add_zero, hbus]
  · simp only [tscOpfGeneratorPrices_reservePrice, reservePrice_def, hf.partialZH_eq_zero,
      zero_mul, Finset.sum_const_zero]

/-- Under Input B (`(g, d)`), `0 ≤ α_j` holds automatically (`α_j = 0`) and Proposition 1
incentive alignment holds without needing an extra reserve-price sign assumption. -/
theorem IsInputBFeatureMap.incentiveAlignment (prob : TscOpfProblem n m z ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    (hf : IsInputBFeatureMap prob.stabilityMap)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsTscOpfKktPoint prob g r h p q mult)
    (hcostConv : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2))
    (hcostDiff : ∀ j : Fin m,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) :
    ∀ j : Fin m,
      IsProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j) := by
  obtain ⟨φ, hφ⟩ := hf
  have hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    simpa only [hφ] using differentiableAt_const (φ g prob.pLoad rIdx)
  have hAlpha : ∀ j : Fin m,
      0 ≤ (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice :=
    fun j ↦ le_of_eq ((IsInputBFeatureMap.pricingProperties prob ⟨φ, hφ⟩ g r h p
      mult.lambda mult.mu mult.gamma).2 j).symm
  exact prop1_incentiveAlignment prob hM hZ hkkt hzhDiff hcostConv hcostDiff hAlpha

/-- **Input C (`(p)`) feature map** (Section V-C, Table I): depends solely on net nodal real
power injections `p`. -/
def IsInputCFeatureMap
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) : Prop :=
  ∃ φ : (Fin n → ℝ) → Fin ρ → ℝ,
    ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ p rIdx

/-- Definitional unfolding of `IsInputCFeatureMap`. -/
theorem isInputCFeatureMap_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) :
    IsInputCFeatureMap f =
      ∃ φ : (Fin n → ℝ) → Fin ρ → ℝ,
        ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ p rIdx := rfl

/-- Every Input C feature map is a bus-and-zonal feature map. -/
theorem IsInputCFeatureMap.isBusZonalFeatureMap
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    (hf : IsInputCFeatureMap f) : IsBusZonalFeatureMap f := by
  obtain ⟨φ, hφ⟩ := hf
  exact ⟨fun _ p rIdx ↦ φ p rIdx, hφ⟩

/-- Input C has vanishing zonal-reserve partial derivative `partialZH = 0`. -/
theorem IsInputCFeatureMap.partialZH_eq_zero
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    (hf : IsInputCFeatureMap f) (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ)
    (l : Fin n → ℝ) (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (k : Fin z) :
    partialZH f g d r l zh p rIdx k = 0 := by
  obtain ⟨φ, hφ⟩ := hf
  exact partialZH_eq_zero_of_indep (fun zh₁ zh₂ ↦ by rw [hφ, hφ]) k

/-- Under Input C (`(p)`), both real-power and reactive-power prices are uniform locational prices
at each bus (`π_{j₁} = π_{j₂}` and `σ_{j₁} = σ_{j₂}` when `busOf j₁ = busOf j₂`), and reserve prices
vanish identically (`α_j = 0`). -/
theorem IsInputCFeatureMap.pricingProperties (prob : TscOpfProblem n m z ρ)
    (hf : IsInputCFeatureMap prob.stabilityMap)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ) :
    (∀ j₁ j₂ : Fin m, prob.busOf j₁ = prob.busOf j₂ →
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₁).realPrice =
        (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₂).realPrice) ∧
    (∀ j₁ j₂ : Fin m, prob.busOf j₁ = prob.busOf j₂ →
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₁).reactivePrice =
        (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₂).reactivePrice) ∧
    (∀ j : Fin m,
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j).reservePrice = 0) := by
  refine ⟨fun j₁ j₂ hbus ↦
      hf.isBusZonalFeatureMap.uniformRealPrice prob g r h p lambda mu gamma hbus,
    fun j₁ j₂ hbus ↦
      hf.isBusZonalFeatureMap.uniformReactivePrice prob g r h p lambda mu gamma hbus,
    fun j ↦ ?_⟩
  simp only [tscOpfGeneratorPrices_reservePrice, reservePrice_def, hf.partialZH_eq_zero,
    zero_mul, Finset.sum_const_zero]

/-- Under Input C (`(p)`), `0 ≤ α_j` holds automatically (`α_j = 0`) and Proposition 1 incentive
alignment holds unconditionally without extra reserve-price sign hypotheses. -/
theorem IsInputCFeatureMap.incentiveAlignment (prob : TscOpfProblem n m z ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    (hf : IsInputCFeatureMap prob.stabilityMap)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsTscOpfKktPoint prob g r h p q mult)
    (hcostConv : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2))
    (hcostDiff : ∀ j : Fin m,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) :
    ∀ j : Fin m,
      IsProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j) := by
  obtain ⟨φ, hφ⟩ := hf
  have hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    simpa only [hφ] using differentiableAt_const (φ p rIdx)
  have hAlpha : ∀ j : Fin m,
      0 ≤ (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice :=
    fun j ↦ le_of_eq ((IsInputCFeatureMap.pricingProperties prob ⟨φ, hφ⟩ g r h p
      mult.lambda mult.mu mult.gamma).2.2 j).symm
  exact prop1_incentiveAlignment prob hM hZ hkkt hzhDiff hcostConv hcostDiff hAlpha

/-- **Input D (`(p, 1ᵀ h)`) feature map** (Section V-C, Table I): depends only on net nodal real
power injections `p` and total system reserve `1ᵀ h` (`z = 1`). -/
def IsInputDFeatureMap
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin 1 → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) : Prop :=
  ∃ φ : (Fin n → ℝ) → ℝ → Fin ρ → ℝ,
    ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ p (zh 0) rIdx

/-- Definitional unfolding of `IsInputDFeatureMap`. -/
theorem isInputDFeatureMap_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin 1 → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ) :
    IsInputDFeatureMap f =
      ∃ φ : (Fin n → ℝ) → ℝ → Fin ρ → ℝ,
        ∀ g d r l zh p rIdx, f g d r l zh p rIdx = φ p (zh 0) rIdx := rfl

/-- Every Input D feature map is a bus-and-zonal feature map on `z = 1`. -/
theorem IsInputDFeatureMap.isBusZonalFeatureMap
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin 1 → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    (hf : IsInputDFeatureMap f) : IsBusZonalFeatureMap f := by
  obtain ⟨φ, hφ⟩ := hf
  exact ⟨fun zh p rIdx ↦ φ p (zh 0) rIdx, hφ⟩

/-- Under Input D (`(p, 1ᵀ h)`), all generators in the system share a single uniform reserve price
`α_{j₁} = α_{j₂}` (and uniform locational real/reactive prices at each bus). -/
theorem IsInputDFeatureMap.systemWideReservePrice (prob : TscOpfProblem n m 1 ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j₁ j₂ : Fin m) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₁).reservePrice =
      (tscOpfGeneratorPrices prob g r h p lambda mu gamma j₂).reservePrice := by
  simp only [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.eq_zero]

/-- Under Input D (`(p, 1ᵀ h)`), when `prob.zoneMat = systemZoneMatrix m`, the single system-wide
reserve price equals `∑ rIdx, partialZH ... 0 * γ_{rIdx}` at total reserve `∑ j, h j`. -/
theorem IsInputDFeatureMap.systemWideReservePrice_eq_sum (prob : TscOpfProblem n m 1 ρ)
    (hZ : prob.zoneMat = systemZoneMatrix m)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j).reservePrice =
      ∑ rIdx : Fin ρ,
        partialZH prob.stabilityMap g prob.pLoad r prob.qLoad
          (fun _ : Fin 1 ↦ ∑ j' : Fin m, h j') p rIdx 0 * gamma rIdx := by
  simp only [tscOpfGeneratorPrices_reservePrice, reservePrice_def, Fin.eq_zero]
  have hzm : prob.zoneMat *ᵥ h = fun _ : Fin 1 ↦ ∑ j' : Fin m, h j' := by
    ext k
    rw [Fin.eq_zero k, hZ, systemZoneMatrix_mulVec]
  rw [hzm]

/-- Under Input D (`(p, 1ᵀ h)`), if the surrogate is differentiable in total system reserve `1ᵀ h`
with nonnegative derivative `0 ≤ ∂_{1ᵀ h} φ(p, 1ᵀ h)`, then `0 ≤ α_j` holds automatically and
Proposition 1 incentive alignment follows. -/
theorem IsInputDFeatureMap.incentiveAlignment (prob : TscOpfProblem n m 1 ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    {φ : (Fin n → ℝ) → ℝ → Fin ρ → ℝ}
    (hφ : ∀ g d r l zh p rIdx, prob.stabilityMap g d r l zh p rIdx = φ p (zh 0) rIdx)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsTscOpfKktPoint prob g r h p q mult)
    (hφDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun totH : ℝ ↦ φ p totH rIdx) ((prob.zoneMat *ᵥ h) 0))
    (hφMono : ∀ rIdx : Fin ρ,
      0 ≤ deriv (fun totH : ℝ ↦ φ p totH rIdx) ((prob.zoneMat *ᵥ h) 0))
    (hcostConv : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2))
    (hcostDiff : ∀ j : Fin m,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) :
    ∀ j : Fin m,
      IsProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j) := by
  have hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    simp_rw [hφ]
    exact (hφDiff rIdx).comp (prob.zoneMat *ᵥ h)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
  have hAlpha : ∀ j : Fin m,
      0 ≤ (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice := by
    intro j
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def]
    refine Finset.sum_nonneg fun rIdx _ ↦ mul_nonneg ?_ (hkkt.2.1 rIdx)
    rw [partialZH_def, Fin.eq_zero (prob.zoneOfGen j)]
    have heq : (fun t : ℝ ↦
        prob.stabilityMap g prob.pLoad r prob.qLoad
          (Function.update (prob.zoneMat *ᵥ h) 0 t) p rIdx) =
        fun t : ℝ ↦ φ p t rIdx := by
      ext t
      rw [hφ, Function.update_self]
    rw [heq]
    exact hφMono rIdx
  exact prop1_incentiveAlignment prob hM hZ hkkt hzhDiff hcostConv hcostDiff hAlpha

end PricingStructures

/-! ### 3. Outed-Generator and Co-Located-Generator Pricing & Profit Comparison (Section VI-D) -/

section InputCvsInputDComparison

variable {n m z ρ : ℕ}

/-- **Input C marginal-cost bus price formula (Section VI-D)**: when generator `j₀` is interior to
its real-power bounds (`gMin < g j₀ < gMax`), operates on the active headroom branch (`0 < h j₀`
and `gMax - g j₀ < hMax`), and the surrogate is Input C (`partialG = 0`, `partialZH = 0`), the bus
real-power price `λ_{busOf j₀}` equals generator `j₀`'s marginal cost `∂C_{j₀}/∂g_{j₀}`. -/
theorem inputC_busRealPrice_eq (prob : TscOpfProblem n m z ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    (hfC : IsInputCFeatureMap prob.stabilityMap)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsTscOpfKktPoint prob g r h p q mult) (j₀ : Fin m)
    (hgMin : (prob.units j₀).gMin < g j₀) (hgMax : g j₀ < (prob.units j₀).gMax)
    (hhPos : 0 < h j₀) (hhBranch : (prob.units j₀).gMax - g j₀ < (prob.units j₀).hMax) :
    mult.lambda (prob.busOf j₀) = partialCostG (prob.units j₀).cost (g j₀) (r j₀) := by
  obtain ⟨_, _, _, hclarke, _, hcompl, hsG, _, hsH⟩ := hkkt
  obtain ⟨hcGL, hcGU, _, _, hcHL⟩ := hcompl j₀
  have hgL : mult.gLower j₀ = 0 := (mul_eq_zero.mp hcGL).resolve_right (sub_pos.mpr hgMin).ne'
  have hgU : mult.gUpper j₀ = 0 := (mul_eq_zero.mp hcGU).resolve_right (sub_pos.mpr hgMax).ne'
  have hhL : mult.hLower j₀ = 0 := (mul_eq_zero.mp hcHL).resolve_right hhPos.ne'
  have hθ : mult.clarkeWeight j₀ = 1 := (hclarke j₀).2.2.2 hhBranch
  rcases hfC with ⟨φ, hφ⟩
  have hfC' : IsInputCFeatureMap prob.stabilityMap := ⟨φ, hφ⟩
  have hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h) := fun rIdx ↦ by
    simpa only [hφ] using differentiableAt_const (φ p rIdx)
  have hderivH : (∑ rIdx : Fin ρ,
      mult.gamma rIdx *
        deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ Function.update h j₀ t) p rIdx) (h j₀)) = 0 := by
    refine Finset.sum_eq_zero fun rIdx _ ↦ ?_
    rw [deriv_zoneMat_mulVec_update hZ prob.stabilityMap g prob.pLoad r prob.qLoad h p rIdx
      (hzhDiff rIdx) j₀, hfC'.partialZH_eq_zero, mul_zero]
  have hhEq : mult.hEq j₀ = 0 := by
    have hH := hsH j₀
    rw [hderivH, hhL] at hH
    linarith
  have hG := hsG j₀
  rw [hM.transpose_mulVec_apply, hgL, hgU, hhEq, hθ] at hG
  have hsumG : (∑ rIdx : Fin ρ,
      mult.gamma rIdx *
        partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j₀) = 0 :=
    Finset.sum_eq_zero fun rIdx _ ↦ by
      rw [hfC'.isBusZonalFeatureMap.partialG_eq_zero, mul_zero]
  rw [hsumG] at hG
  linarith

/-- **Input D marginal-cost + reserve-price bus price formula (Section VI-D)**: when generator `j₀`
is interior to its real-power bounds (`gMin < g j₀ < gMax`), operates on the active headroom branch
(`0 < h j₀` and `gMax - g j₀ < hMax`), and the surrogate is Input D (`partialG = 0`), the bus
real-power price `λ_{busOf j₀}` equals generator `j₀`'s marginal cost plus the system reserve
price: `λ_{busOf j₀} = ∂C_{j₀}/∂g_{j₀} + α_sys`. -/
theorem inputD_busRealPrice_eq (prob : TscOpfProblem n m 1 ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    (hfD : IsInputDFeatureMap prob.stabilityMap)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsTscOpfKktPoint prob g r h p q mult)
    (hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h))
    (j₀ : Fin m)
    (hgMin : (prob.units j₀).gMin < g j₀) (hgMax : g j₀ < (prob.units j₀).gMax)
    (hhPos : 0 < h j₀) (hhBranch : (prob.units j₀).gMax - g j₀ < (prob.units j₀).hMax) :
    let alphaSys :=
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j₀).reservePrice
    mult.lambda (prob.busOf j₀) =
      partialCostG (prob.units j₀).cost (g j₀) (r j₀) + alphaSys := by
  obtain ⟨_, _, _, hclarke, _, hcompl, hsG, _, hsH⟩ := hkkt
  obtain ⟨hcGL, hcGU, _, _, hcHL⟩ := hcompl j₀
  have hgL : mult.gLower j₀ = 0 := (mul_eq_zero.mp hcGL).resolve_right (sub_pos.mpr hgMin).ne'
  have hgU : mult.gUpper j₀ = 0 := (mul_eq_zero.mp hcGU).resolve_right (sub_pos.mpr hgMax).ne'
  have hhL : mult.hLower j₀ = 0 := (mul_eq_zero.mp hcHL).resolve_right hhPos.ne'
  have hθ : mult.clarkeWeight j₀ = 1 := (hclarke j₀).2.2.2 hhBranch
  have hchain : (∑ rIdx : Fin ρ,
      mult.gamma rIdx *
        deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ Function.update h j₀ t) p rIdx) (h j₀)) =
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j₀).reservePrice := by
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def]
    refine Finset.sum_congr rfl fun rIdx _ ↦ ?_
    rw [deriv_zoneMat_mulVec_update hZ prob.stabilityMap g prob.pLoad r prob.qLoad h p rIdx
      (hzhDiff rIdx) j₀, mul_comm]
  have hhEq : mult.hEq j₀ =
      -(tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j₀).reservePrice := by
    have hH := hsH j₀
    rw [hchain, hhL] at hH
    linarith
  have hG := hsG j₀
  rw [hM.transpose_mulVec_apply, hgL, hgU, hhEq, hθ] at hG
  have hsumG : (∑ rIdx : Fin ρ,
      mult.gamma rIdx *
        partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j₀) = 0 :=
    Finset.sum_eq_zero fun rIdx _ ↦ by
      rw [hfD.isBusZonalFeatureMap.partialG_eq_zero, mul_zero]
  rw [hsumG] at hG
  dsimp only
  linarith

/-- **Strict bus real-power price inequality between Input C and Input D (Section VI-D, Fig. 10)**:
when generator `j₀` is interior to its real-power bounds and on the active headroom branch in both
KKT solutions, has nondecreasing marginal cost `∂_{g}C(g^C, r^C) ≤ ∂_{g}C(g^D, r^D)`, and Input D
sets a strictly positive system reserve price `0 < α_sys`, the bus real-power price at `busOf j₀` is
strictly higher under Input D than under Input C: `λ^C_{busOf j₀} < λ^D_{busOf j₀}`. -/
theorem inputC_busRealPrice_lt_inputD
    (probC : TscOpfProblem n m z ρ) (probD : TscOpfProblem n m 1 ρ)
    (hunits : probD.units = probC.units) (hbus : probD.busOf = probC.busOf)
    (hMC : IsGeneratorBusMatrix probC.genBusMat probC.busOf)
    (hZC : IsZoneMatrix probC.zoneMat probC.zoneOfGen)
    (hMD : IsGeneratorBusMatrix probD.genBusMat probD.busOf)
    (hZD : IsZoneMatrix probD.zoneMat probD.zoneOfGen)
    (hfC : IsInputCFeatureMap probC.stabilityMap)
    (hfD : IsInputDFeatureMap probD.stabilityMap)
    {gC rC hC : Fin m → ℝ} {pC qC : Fin n → ℝ} {multC : TscOpfKktMultipliers n m ρ}
    {gD rD hD : Fin m → ℝ} {pD qD : Fin n → ℝ} {multD : TscOpfKktMultipliers n m ρ}
    (hkktC : IsTscOpfKktPoint probC gC rC hC pC qC multC)
    (hkktD : IsTscOpfKktPoint probD gD rD hD pD qD multD)
    (hzhDiffD : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ probD.stabilityMap gD probD.pLoad rD probD.qLoad zh' pD rIdx)
        (probD.zoneMat *ᵥ hD))
    (j₀ : Fin m)
    (hgMinC : (probC.units j₀).gMin < gC j₀) (hgMaxC : gC j₀ < (probC.units j₀).gMax)
    (hhPosC : 0 < hC j₀) (hhBranchC : (probC.units j₀).gMax - gC j₀ < (probC.units j₀).hMax)
    (hgMinD : (probD.units j₀).gMin < gD j₀) (hgMaxD : gD j₀ < (probD.units j₀).gMax)
    (hhPosD : 0 < hD j₀) (hhBranchD : (probD.units j₀).gMax - gD j₀ < (probD.units j₀).hMax)
    (hmc : partialCostG (probC.units j₀).cost (gC j₀) (rC j₀) ≤
      partialCostG (probD.units j₀).cost (gD j₀) (rD j₀))
    (hAlphaPos :
      0 < (tscOpfGeneratorPrices probD gD rD hD pD
        multD.lambda multD.mu multD.gamma j₀).reservePrice) :
    multC.lambda (probC.busOf j₀) < multD.lambda (probD.busOf j₀) := by
  have hC :=
    inputC_busRealPrice_eq probC hMC hZC hfC hkktC j₀ hgMinC hgMaxC hhPosC hhBranchC
  have hD :=
    inputD_busRealPrice_eq probD hMD hZD hfD hkktD hzhDiffD j₀ hgMinD hgMaxD hhPosD hhBranchD
  dsimp only at hD
  have hunitEq : partialCostG (probD.units j₀).cost (gD j₀) (rD j₀) =
      partialCostG (probC.units j₀).cost (gD j₀) (rD j₀) := by
    rw [hunits]
  have hbusEq : multD.lambda (probD.busOf j₀) = multD.lambda (probC.busOf j₀) := by
    rw [hbus]
  linarith

/-- **Co-located and outed generator profit gain under Input D vs. Input C (Section VI-D)**:
for any generator `j` at bus `i₀ = prob.busOf j`, if `λ^D_{i₀} = λ^C_{i₀} + α_sys` and reactive
revenue satisfies `μ^C_{i₀} r j ≤ μ^D_{i₀} r j`, then generator `j`'s profit under Input D
satisfies `Π^C_j + α_sys * (g j + h j) ≤ Π^D_j` (and for an outed generator on the headroom branch
`h j = gMax_j - g j` with `0 ≤ α_sys`, `Π^C_j + α_sys * gMax_j ≤ Π^D_j`). -/
theorem inputD_profit_ge_inputC (unit : GeneratorUnit)
    {lambdaC lambdaD muC muD alphaSys g r h : ℝ}
    (hlambda : lambdaD = lambdaC + alphaSys) (hmu : muC * r ≤ muD * r) :
    generatorProfit unit ⟨lambdaC, muC, 0⟩ (g, r, h) + alphaSys * (g + h) ≤
      generatorProfit unit ⟨lambdaD, muD, alphaSys⟩ (g, r, h) := by
  simp only [generatorProfit_apply]
  rw [hlambda]
  linarith

/-- Co-located/outed generator profit under Input D is at least profit under Input C whenever
`0 ≤ α_sys` and `0 ≤ g + h`. -/
theorem inputD_profit_le_profit (unit : GeneratorUnit)
    {lambdaC lambdaD muC muD alphaSys g r h : ℝ}
    (hlambda : lambdaD = lambdaC + alphaSys) (hAlpha : 0 ≤ alphaSys)
    (hgh : 0 ≤ g + h) (hmu : muC * r ≤ muD * r) :
    generatorProfit unit ⟨lambdaC, muC, 0⟩ (g, r, h) ≤
      generatorProfit unit ⟨lambdaD, muD, alphaSys⟩ (g, r, h) := by
  simp only [generatorProfit_apply]
  rw [hlambda]
  have hprod : 0 ≤ alphaSys * (g + h) := mul_nonneg hAlpha hgh
  linarith

/-- Strict profit gain under Input D vs. Input C when `0 < alphaSys` and `0 < g + h` (for instance,
for any generator on the headroom branch `h = gMax - g` with `0 < gMax`). -/
theorem inputD_profit_gt_inputC (unit : GeneratorUnit)
    {lambdaC lambdaD muC muD alphaSys g r h : ℝ}
    (hlambda : lambdaD = lambdaC + alphaSys) (hAlpha : 0 < alphaSys)
    (hgh : 0 < g + h) (hmu : muC * r ≤ muD * r) :
    generatorProfit unit ⟨lambdaC, muC, 0⟩ (g, r, h) <
      generatorProfit unit ⟨lambdaD, muD, alphaSys⟩ (g, r, h) := by
  simp only [generatorProfit_apply]
  rw [hlambda]
  have hprod : 0 < alphaSys * (g + h) := mul_pos hAlpha hgh
  linarith

end InputCvsInputDComparison

/-! ### 4. Active Search OPF (`\eqref{ActiveSearch}`) and Active Sampling (`Algorithm 1`) -/

section ActiveSampling

variable {n m z : ℕ}

/-- Smooth Active Search (AS-OPF) uncertainty objective `(f(g, d, r, l, Z *ᵥ h, p) - 1/2)^2`
(`\eqref{ActiveSearch}`) designed to sample feasible dispatches near the classifier stability
boundary `f(·) = 1/2`. -/
noncomputable def activeSearchObj (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) : ℝ :=
  (prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 - 1 / 2) ^ 2

/-- Definitional unfolding of `activeSearchObj`. -/
theorem activeSearchObj_def (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) :
    activeSearchObj prob g r h p =
      (prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 - 1 / 2) ^ 2 := rfl

@[simp, grind =]
theorem activeSearchObj_apply (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) :
    activeSearchObj prob g r h p =
      (prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 - 1 / 2) ^ 2 := rfl

/-- Global optimality predicate for the Active Search OPF problem `\eqref{ActiveSearch}`:
AC-OPF feasibility together with global minimality of `(f(·) - 1/2)^2` over the AC-OPF feasible
region. -/
def IsActiveSearchOptimal (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) : Prop :=
  prob.IsAcOpfFeasible g r h p q ∧
  ∀ g' r' h' p' q', prob.IsAcOpfFeasible g' r' h' p' q' →
    activeSearchObj prob g r h p ≤ activeSearchObj prob g' r' h' p'

/-- Definitional unfolding of `IsActiveSearchOptimal`. -/
theorem isActiveSearchOptimal_def (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    IsActiveSearchOptimal prob g r h p q =
      (prob.IsAcOpfFeasible g r h p q ∧
       ∀ g' r' h' p' q', prob.IsAcOpfFeasible g' r' h' p' q' →
         activeSearchObj prob g r h p ≤ activeSearchObj prob g' r' h' p') := rfl

@[simp, grind =]
theorem isActiveSearchOptimal_iff (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    IsActiveSearchOptimal prob g r h p q ↔
      prob.IsAcOpfFeasible g r h p q ∧
      ∀ g' r' h' p' q', prob.IsAcOpfFeasible g' r' h' p' q' →
        activeSearchObj prob g r h p ≤ activeSearchObj prob g' r' h' p' := Iff.rfl

/-- Every AS-OPF optimal dispatch is AC-OPF feasible (initializing dynamic simulations in steady
state). -/
theorem IsActiveSearchOptimal.isAcOpfFeasible {prob : TscOpfProblem n m z 1}
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ}
    (hopt : IsActiveSearchOptimal prob g r h p q) :
    prob.IsAcOpfFeasible g r h p q :=
  hopt.1

/-- Nonnegativity of `activeSearchObj`. -/
theorem activeSearchObj_nonneg (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) :
    0 ≤ activeSearchObj prob g r h p :=
  sq_nonneg _

/-- Exact boundary characterization: `activeSearchObj = 0` iff the surrogate output lies on the
decision boundary `f(·) = 1/2`. -/
theorem activeSearchObj_eq_zero_iff (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) :
    activeSearchObj prob g r h p = 0 ↔
      prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 = 1 / 2 := by
  rw [activeSearchObj_apply, sq_eq_zero_iff, sub_eq_zero]

/-- Any AC-OPF feasible point on the stability decision boundary `f(·) = 1/2` is globally optimal
for AS-OPF (`\eqref{ActiveSearch}`) with objective `0`. -/
theorem isActiveSearchOptimal_of_eq_half (prob : TscOpfProblem n m z 1)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ}
    (hfeas : prob.IsAcOpfFeasible g r h p q)
    (hhalf : prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 = 1 / 2) :
    IsActiveSearchOptimal prob g r h p q :=
  ⟨hfeas, fun g' r' h' p' _ _ ↦ by
    rw [(activeSearchObj_eq_zero_iff prob g r h p).2 hhalf]
    exact activeSearchObj_nonneg prob g' r' h' p'⟩

/-- Upper bound `activeSearchObj ≤ 1/4` for any `[0, 1]`-valued classifier output. -/
theorem activeSearchObj_le_quarter_of_mem_Icc (prob : TscOpfProblem n m z 1)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ)
    (hmem : prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0 ∈
      Set.Icc (0 : ℝ) 1) :
    activeSearchObj prob g r h p ≤ 1 / 4 := by
  rw [activeSearchObj_apply]
  let val := prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p 0
  have habs : |val - 1 / 2| ≤ 1 / 2 :=
    abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  nlinarith [abs_nonneg (val - 1 / 2), sq_abs (val - 1 / 2)]

/-- Smoothness (`ContDiff ℝ ord`) of `activeSearchObj` in `(g, r, h, p)` whenever the stability
surrogate is `ContDiff ℝ ord` in `(g, r, h, p)`. -/
theorem contDiff_activeSearchObj {ord : WithTop ℕ∞} (prob : TscOpfProblem n m z 1)
    (hdiff : ContDiff ℝ ord (fun x : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
      prob.stabilityMap x.1 prob.pLoad x.2.1 prob.qLoad (prob.zoneMat *ᵥ x.2.2.1) x.2.2.2 0)) :
    ContDiff ℝ ord (fun x : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
      activeSearchObj prob x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  simp only [activeSearchObj_apply]
  exact (hdiff.sub contDiff_const).pow 2

/-- A single labeled active-sampling record `(I^{(s)}, O^{(s)})` generated in Algorithm 1:
sampled loads `(d, l)`, steady-state dispatch `(g, r, h, p, q)`, and dynamic stability indicator
`label`. -/
@[ext]
structure ActiveSamplePoint (n m : ℕ) where
  /-- Real generation dispatch `g`. -/
  gGen : Fin m → ℝ
  /-- Reactive generation dispatch `r`. -/
  rGen : Fin m → ℝ
  /-- Spinning reserve dispatch `h`. -/
  hRes : Fin m → ℝ
  /-- Net real nodal bus injection `p`. -/
  pBus : Fin n → ℝ
  /-- Net reactive nodal bus injection `q`. -/
  qBus : Fin n → ℝ
  /-- Sampled real nodal load `d`. -/
  dLoad : Fin n → ℝ
  /-- Sampled reactive nodal load `l`. -/
  lLoad : Fin n → ℝ
  /-- Post-contingency stability indicator (`true` = stable, `false` = unstable). -/
  stableLabel : Bool

noncomputable instance instDecidableEqActiveSamplePoint (n m : ℕ) :
    DecidableEq (ActiveSamplePoint n m) :=
  Classical.decEq _

/-- Instantiate `baseProb` at the sampled load `(s.dLoad, s.lLoad)` of an active sample point. -/
def ActiveSamplePoint.toProblem (baseProb : TscOpfProblem n m z 1)
    (s : ActiveSamplePoint n m) : TscOpfProblem n m z 1 :=
  { baseProb with pLoad := s.dLoad, qLoad := s.lLoad }

/-- Execution trace of Algorithm 1 (`ActiveSamplingAlg`) over `numIter` iterations with batch size
`batchSize`:
- Iteration `k = 0` (`k = 1` in 1-based paper indexing) solves AC-OPF for each sampled load.
- Iteration `k + 1` (`k ≥ 2` in 1-based paper indexing) solves AS-OPF `\eqref{ActiveSearch}` using
  surrogate `surrogate k` from the previous iteration. -/
structure ActiveSamplingTrace (baseProb : TscOpfProblem n m z 1)
    (numIter batchSize : ℕ) where
  /-- Sequence of trained stability surrogate maps `f^{(k)}` indexed by iteration `k`. -/
  surrogate :
    ℕ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin 1 → ℝ
  /-- Batch of `batchSize` samples generated at each iteration `k < numIter`. -/
  batch : Fin numIter → Fin batchSize → ActiveSamplePoint n m
  /-- Iteration-1 samples solve AC-OPF (`IsAcOpfFeasible`); subsequent iterations solve AS-OPF
  (`IsActiveSearchOptimal`) with the previous iteration's surrogate. -/
  sample_spec : ∀ (k : Fin numIter) (sIdx : Fin batchSize),
    let samp := batch k sIdx
    let probK : TscOpfProblem n m z 1 :=
      { (samp.toProblem baseProb) with stabilityMap := surrogate k.1 }
    if k.1 = 0 then
      (samp.toProblem baseProb).IsAcOpfFeasible samp.gGen samp.rGen samp.hRes samp.pBus samp.qBus
    else
      IsActiveSearchOptimal probK samp.gGen samp.rGen samp.hRes samp.pBus samp.qBus

namespace ActiveSamplingTrace

variable {baseProb : TscOpfProblem n m z 1} {numIter batchSize : ℕ}

/-- Accumulated training dataset `S_t` after `t` outer iterations (`t ≤ numIter`). -/
noncomputable def dataset (trace : ActiveSamplingTrace baseProb numIter batchSize)
    (t : Fin (numIter + 1)) : Finset (ActiveSamplePoint n m) :=
  (Finset.univ.filter (fun k : Fin numIter ↦ k.1 < t.1)).biUnion
    (fun k ↦ Finset.univ.image (trace.batch k))

/-- Every sample collected in any iteration `k < numIter` of Algorithm 1 is AC-OPF feasible for its
sampled load `(d, l)` (whether from initial AC-OPF at `k = 0` or AS-OPF at `k > 0`). -/
theorem all_acOpfFeasible (trace : ActiveSamplingTrace baseProb numIter batchSize)
    (k : Fin numIter) (sIdx : Fin batchSize) :
    let samp := trace.batch k sIdx
    (samp.toProblem baseProb).IsAcOpfFeasible
      samp.gGen samp.rGen samp.hRes samp.pBus samp.qBus := by
  have hspec := trace.sample_spec k sIdx
  split_ifs at hspec with hk
  · exact hspec
  · simpa [ActiveSamplePoint.toProblem, TscOpfProblem.isAcOpfFeasible_iff] using
      hspec.isAcOpfFeasible

/-- When all generated samples across iterations `k < numIter` and batch indices `sIdx < batchSize`
are pairwise distinct (e.g., from independent random load draws), the accumulated training dataset
after `numIter` iterations has exact cardinality `numIter * batchSize`. -/
theorem card_dataset_full (trace : ActiveSamplingTrace baseProb numIter batchSize)
    (hinj : Function.Injective (fun p : Fin numIter × Fin batchSize ↦ trace.batch p.1 p.2)) :
    (trace.dataset (Fin.last numIter)).card = numIter * batchSize := by
  rw [dataset]
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ.filter (fun k : Fin numIter ↦ k.1 < (Fin.last numIter).1) : Set (Fin numIter))
      (fun k ↦ Finset.univ.image (trace.batch k)) := by
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨s₁, _, rfl⟩ := hx₁
    obtain ⟨s₂, _, hs⟩ := hx₂
    have heq : (k₁, s₁) = (k₂, s₂) := hinj hs.symm
    exact hne (congrArg Prod.fst heq)
  rw [Finset.card_biUnion hdisj]
  have hfilter : Finset.univ.filter (fun k : Fin numIter ↦ k.1 < (Fin.last numIter).1) =
      Finset.univ := by
    ext k
    simp [Fin.is_lt]
  rw [hfilter]
  have hcardK : ∀ k : Fin numIter, (Finset.univ.image (trace.batch k)).card = batchSize := by
    intro k
    have hinjK : Function.Injective (fun s : Fin batchSize ↦ trace.batch k s) :=
      fun s₁ s₂ hs ↦ congrArg Prod.snd (@hinj (k, s₁) (k, s₂) hs)
    rw [Finset.card_image_of_injective Finset.univ hinjK, Finset.card_fin]
  simp [hcardK]

/-- Instantiation for the Section V-C configuration (`k̄ = 30` iterations of `s̄ = 500` samples):
total dataset cardinality equals `15000`. -/
theorem card_dataset_sectionVC (trace : ActiveSamplingTrace baseProb 30 500)
    (hinj : Function.Injective (fun p : Fin 30 × Fin 500 ↦ trace.batch p.1 p.2)) :
    (trace.dataset (Fin.last 30)).card = 15000 :=
  trace.card_dataset_full hinj

end ActiveSamplingTrace

end ActiveSampling

end Papers.arxiv_2502_01844
