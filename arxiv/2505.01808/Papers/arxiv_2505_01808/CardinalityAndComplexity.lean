module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Vassos, Richard Lusby, Pierre Pinson,
   "Integrated optimization of operations and capacity planning under uncertainty for drayage
   procurement in container logistics", arXiv:2505.01808 (v1), https://arxiv.org/abs/2505.01808v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# State/Scenario Cardinality, Complexity Bounds, and Quadratic Capacity Parameterization

This module formalizes the discrete endogenous state space and its exact cardinality formula, the
discrete exogenous scenario space and its combinatorial upper bound, the numerical cardinality
calculations across small and illustrative drayage instances, the backward-induction and
LP-precomputation operation counts, and the quadratic capacity parameterization reducing dimension
from `|K| * τ` to `3 * |K|`.

## Main declarations

- **Discrete endogenous state space**: `DrayageProcurement.DiscreteStateSpace`,
  `DrayageProcurement.discreteStateSpace_def`, `DrayageProcurement.card_discreteStateSpace`,
  `DrayageProcurement.card_discreteStateSpace_uniform`,
  `DrayageProcurement.card_discreteStateSpace_ex_4_2`,
  `DrayageProcurement.card_discreteStateSpace_ex_6_3`,
  `DrayageProcurement.card_discreteStateSpace_illustrative`.
- **Discrete exogenous scenario space**: `DrayageProcurement.SinglePeriodExogSpace`,
  `DrayageProcurement.singlePeriodExogSpace_def`, `DrayageProcurement.ScenarioSpace`,
  `DrayageProcurement.scenarioSpace_def`, `DrayageProcurement.card_singlePeriodExogSpace`,
  `DrayageProcurement.card_scenarioSpace`, `DrayageProcurement.card_scenarioSpace_le`,
  `DrayageProcurement.card_scenarioSpace_ex_2_2_2`,
  `DrayageProcurement.card_scenarioSpace_le_ex_2_2_2`,
  `DrayageProcurement.card_scenarioSpace_illustrative`,
  `DrayageProcurement.card_discreteCapacityVectors_illustrative`.
- **Operation counts and quadratic capacity parameterization**:
  `DrayageProcurement.generalDPOps`, `DrayageProcurement.generalDPOps_def`,
  `DrayageProcurement.exogenousDPOps`, `DrayageProcurement.exogenousDPOps_def`,
  `DrayageProcurement.approxDPOps`, `DrayageProcurement.approxDPOps_def`,
  `DrayageProcurement.precomputeModelLPs`, `DrayageProcurement.precomputeModelLPs_def`,
  `DrayageProcurement.approxDPOps_le_exogenousDPOps`,
  `DrayageProcurement.exogenousDPOps_le_generalDPOps`,
  `DrayageProcurement.precomputeModelLPs_le_exogenousDPOps`,
  `DrayageProcurement.quadraticCapacityMap`, `DrayageProcurement.quadraticCapacityMap_apply`,
  `DrayageProcurement.finrank_quadraticParamSpace`, `DrayageProcurement.finrank_capacitySpace`,
  `DrayageProcurement.quadraticCapacityMap_injective_of_three_le`,
  `DrayageProcurement.not_injective_quadraticCapacityMap_of_le_two`,
  `DrayageProcurement.finrank_range_quadraticCapacityMap_of_three_le`,
  `DrayageProcurement.convex_preimage_quadraticCapacityMap`,
  `DrayageProcurement.convex_preimage_nonneg_quadraticCapacity`.

## Source correspondence

Formalizes Section 4.1.2 (`\label{sec:complexity}`, lines 347–393),
Section 5.2 (`\label{sec:numex}`, lines 463–478 and 539–540), and Section 5.3 (lines 592–604) of
`draft.tex` (`arXiv:2505.01808v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

/-! ### Discrete endogenous state space and cardinality -/

section EndogenousStateSpace

/-- Discrete endogenous state space `\mathcal{S}` consisting of integer entry stock levels in
`{0, ..., entryCap i}` for each `i : I` and integer exit inventory/backorder levels in
`{-exitLower j, ..., exitUpper j}` for each `j : J`. -/
@[expose]
def DiscreteStateSpace (I J : Type*) (entryCap : I → ℕ)
    (exitLower exitUpper : J → ℕ) : Type _ :=
  ((i : I) → Finset.Icc (0 : ℤ) (entryCap i)) ×
    ((j : J) → Finset.Icc (-(exitLower j : ℤ)) (exitUpper j))

/-- Definitional unfolding of `DiscreteStateSpace`. -/
lemma discreteStateSpace_def (I J : Type*) (entryCap : I → ℕ)
    (exitLower exitUpper : J → ℕ) :
    DiscreteStateSpace I J entryCap exitLower exitUpper =
      (((i : I) → Finset.Icc (0 : ℤ) (entryCap i)) ×
        ((j : J) → Finset.Icc (-(exitLower j : ℤ)) (exitUpper j))) :=
  rfl

/-- Canonical `Fintype` instance on `DiscreteStateSpace` when `I` and `J` are finite. -/
noncomputable instance instFintypeDiscreteStateSpace {I J : Type*} [Fintype I] [Fintype J]
    {entryCap : I → ℕ} {exitLower exitUpper : J → ℕ} :
    Fintype (DiscreteStateSpace I J entryCap exitLower exitUpper) := by
  classical
  exact inferInstanceAs
    (Fintype (((i : I) → Finset.Icc (0 : ℤ) (entryCap i)) ×
      ((j : J) → Finset.Icc (-(exitLower j : ℤ)) (exitUpper j))))

/-- Exact cardinality of the discrete endogenous state space:
`|\mathcal{S}| = \prod_{i \in I} (\overline{S}_i + 1) \prod_{j \in J} (\underline{S}_j +
\overline{S}_j + 1)`. -/
theorem card_discreteStateSpace {I J : Type*} [Fintype I] [Fintype J]
    (entryCap : I → ℕ) (exitLower exitUpper : J → ℕ) :
    Fintype.card (DiscreteStateSpace I J entryCap exitLower exitUpper) =
      (∏ i : I, (entryCap i + 1)) * (∏ j : J, (exitLower j + exitUpper j + 1)) := by
  classical
  let e : DiscreteStateSpace I J entryCap exitLower exitUpper ≃
      ((i : I) → Finset.Icc (0 : ℤ) (entryCap i)) ×
        ((j : J) → Finset.Icc (-(exitLower j : ℤ)) (exitUpper j)) := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  congr 1
  · refine Fintype.prod_congr _ _ fun i ↦ ?_
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  · refine Fintype.prod_congr _ _ fun j ↦ ?_
    rw [Fintype.card_coe, Int.card_Icc]
    omega

/-- Simplified state-space cardinality when all entry capacities equal `sI` and all exit lower and
upper bounds equal `sJL` and `sJU`. -/
theorem card_discreteStateSpace_uniform {I J : Type*} [Fintype I] [Fintype J]
    (sI sJL sJU : ℕ) :
    Fintype.card (DiscreteStateSpace I J (fun _ ↦ sI) (fun _ ↦ sJL) (fun _ ↦ sJU)) =
      (sI + 1) ^ Fintype.card I * (sJL + sJU + 1) ^ Fintype.card J := by
  rw [card_discreteStateSpace]
  simp only [Finset.prod_const, Finset.card_univ]

/-- Numerical state-space cardinality for `|I| = 4`, `|J| = 2`, `sI = sJU = 9`, and `sJL = 10`,
yielding `4 * 10 ^ 6 = 4000000`. -/
theorem card_discreteStateSpace_ex_4_2 {I J : Type*} [Fintype I] [Fintype J]
    (hI : Fintype.card I = 4) (hJ : Fintype.card J = 2) :
    Fintype.card (DiscreteStateSpace I J (fun _ ↦ 9) (fun _ ↦ 10) (fun _ ↦ 9)) = 4000000 := by
  rw [card_discreteStateSpace_uniform, hI, hJ]
  norm_num

/-- Numerical state-space cardinality for `|I| = 6`, `|J| = 3`, `sI = sJU = 9`, and `sJL = 10`,
yielding `8 * 10 ^ 9 = 8000000000`. -/
theorem card_discreteStateSpace_ex_6_3 {I J : Type*} [Fintype I] [Fintype J]
    (hI : Fintype.card I = 6) (hJ : Fintype.card J = 3) :
    Fintype.card (DiscreteStateSpace I J (fun _ ↦ 9) (fun _ ↦ 10) (fun _ ↦ 9)) = 8000000000 := by
  rw [card_discreteStateSpace_uniform, hI, hJ]
  norm_num

/-- State-space cardinality in the illustrative single-lane example with `|I| = |J| = 1` and
`sI = sJL = sJU = 10`, yielding `231` states. -/
theorem card_discreteStateSpace_illustrative {I J : Type*} [Fintype I] [Fintype J]
    (hI : Fintype.card I = 1) (hJ : Fintype.card J = 1) :
    Fintype.card (DiscreteStateSpace I J (fun _ ↦ 10) (fun _ ↦ 10) (fun _ ↦ 10)) = 231 := by
  rw [card_discreteStateSpace_uniform, hI, hJ]
  norm_num

end EndogenousStateSpace

/-! ### Discrete exogenous scenario space and cardinality bound -/

section ExogenousScenarioSpace

/-- Single-period discrete exogenous realization space `\mathcal{Z}`, comprising entry inflows
`Q_i`, exit outflows `D_j`, and spot-carrier execution rates `W_{i,j}^k` on each spot carrier's
covered lanes `lanes k`. -/
@[expose]
def SinglePeriodExogSpace {I J CO α β γ : Type*}
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (lanes : CO → Finset (I × J)) : Type _ :=
  ((i : I) → Q i) × ((j : J) → D j) × ((k : CO) → lanes k → W)

/-- Definitional unfolding of `SinglePeriodExogSpace`. -/
lemma singlePeriodExogSpace_def {I J CO α β γ : Type*}
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (lanes : CO → Finset (I × J)) :
    SinglePeriodExogSpace Q D W lanes =
      (((i : I) → Q i) × ((j : J) → D j) × ((k : CO) → lanes k → W)) :=
  rfl

/-- Canonical `Fintype` instance on `SinglePeriodExogSpace` when `I`, `J`, and `CO` are finite. -/
noncomputable instance instFintypeSinglePeriodExogSpace {I J CO α β γ : Type*}
    [Fintype I] [Fintype J] [Fintype CO]
    {Q : I → Finset α} {D : J → Finset β} {W : Finset γ}
    {lanes : CO → Finset (I × J)} :
    Fintype (SinglePeriodExogSpace Q D W lanes) := by
  classical
  exact inferInstanceAs
    (Fintype (((i : I) → Q i) × ((j : J) → D j) × ((k : CO) → lanes k → W)))

/-- `t`-period discrete scenario space `\mathcal{Z}^t` of sequences of single-period exogenous
realizations over `Fin t`. -/
@[expose]
def ScenarioSpace {I J CO α β γ : Type*}
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (lanes : CO → Finset (I × J)) (t : ℕ) : Type _ :=
  Fin t → SinglePeriodExogSpace Q D W lanes

/-- Definitional unfolding of `ScenarioSpace`. -/
lemma scenarioSpace_def {I J CO α β γ : Type*}
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (lanes : CO → Finset (I × J)) (t : ℕ) :
    ScenarioSpace Q D W lanes t = (Fin t → SinglePeriodExogSpace Q D W lanes) :=
  rfl

/-- Canonical `Fintype` instance on `ScenarioSpace` when `I`, `J`, and `CO` are finite. -/
noncomputable instance instFintypeScenarioSpace {I J CO α β γ : Type*}
    [Fintype I] [Fintype J] [Fintype CO]
    {Q : I → Finset α} {D : J → Finset β} {W : Finset γ}
    {lanes : CO → Finset (I × J)} {t : ℕ} :
    Fintype (ScenarioSpace Q D W lanes t) := by
  classical
  exact inferInstanceAs (Fintype (Fin t → SinglePeriodExogSpace Q D W lanes))

/-- Exact cardinality of the single-period exogenous realization space `\mathcal{Z}`. -/
theorem card_singlePeriodExogSpace {I J CO α β γ : Type*}
    [Fintype I] [Fintype J] [Fintype CO]
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (lanes : CO → Finset (I × J)) :
    Fintype.card (SinglePeriodExogSpace Q D W lanes) =
      (∏ i : I, (Q i).card) * (∏ j : J, (D j).card) *
        ∏ k : CO, W.card ^ (lanes k).card := by
  classical
  let e : SinglePeriodExogSpace Q D W lanes ≃
      ((i : I) → Q i) × ((j : J) → D j) × ((k : CO) → lanes k → W) := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
  congr 1
  · congr 1
    · rw [Fintype.card_pi]
      refine Fintype.prod_congr _ _ fun i ↦ Fintype.card_coe (Q i)
    · rw [Fintype.card_pi]
      refine Fintype.prod_congr _ _ fun j ↦ Fintype.card_coe (D j)
  · rw [Fintype.card_pi]
    refine Fintype.prod_congr _ _ fun k ↦ ?_
    rw [Fintype.card_fun, Fintype.card_coe W, Fintype.card_coe (lanes k)]

/-- Exact cardinality of the `t`-period scenario space `\mathcal{Z}^t`. -/
theorem card_scenarioSpace {I J CO α β γ : Type*}
    [Fintype I] [Fintype J] [Fintype CO]
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (lanes : CO → Finset (I × J)) (t : ℕ) :
    Fintype.card (ScenarioSpace Q D W lanes t) =
      ((∏ i : I, (Q i).card) * (∏ j : J, (D j).card) *
        ∏ k : CO, W.card ^ (lanes k).card) ^ t := by
  classical
  let e : ScenarioSpace Q D W lanes t ≃ (Fin t → SinglePeriodExogSpace Q D W lanes) :=
    ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, card_singlePeriodExogSpace]

/-- Upper bound on the `t`-period scenario space cardinality in terms of the union supports
`\mathcal{Q} = \bigcup_i \mathcal{Q}_i`, `\mathcal{D} = \bigcup_j \mathcal{D}_j`, and the
ambient lane set `I × J`, assuming `W` is nonempty so `W.card ^ (lanes k).card` is monotone in
the exponent. -/
theorem card_scenarioSpace_le {I J CO α β γ : Type*}
    [Fintype I] [Fintype J] [Fintype CO] [DecidableEq α] [DecidableEq β]
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (lanes : CO → Finset (I × J)) (t : ℕ) (hW : W.Nonempty) :
    Fintype.card (ScenarioSpace Q D W lanes t) ≤
      ((Finset.univ.biUnion Q).card ^ Fintype.card I *
        (Finset.univ.biUnion D).card ^ Fintype.card J *
        W.card ^ (Fintype.card CO * Fintype.card (I × J))) ^ t := by
  rw [card_scenarioSpace]
  refine Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) t
  · calc
      ∏ i : I, (Q i).card
        ≤ ∏ _i : I, (Finset.univ.biUnion Q).card :=
          Finset.prod_le_prod fun i _ ↦
            Finset.card_le_card (Finset.subset_biUnion_of_mem Q (Finset.mem_univ i))
      _ = (Finset.univ.biUnion Q).card ^ Fintype.card I := by
          simp only [Finset.prod_const, Finset.card_univ]
  · calc
      ∏ j : J, (D j).card
        ≤ ∏ _j : J, (Finset.univ.biUnion D).card :=
          Finset.prod_le_prod fun j _ ↦
            Finset.card_le_card (Finset.subset_biUnion_of_mem D (Finset.mem_univ j))
      _ = (Finset.univ.biUnion D).card ^ Fintype.card J := by
          simp only [Finset.prod_const, Finset.card_univ]
  · calc
      ∏ k : CO, W.card ^ (lanes k).card
        ≤ ∏ _k : CO, W.card ^ Fintype.card (I × J) :=
          Finset.prod_le_prod fun k _ ↦
            Nat.pow_le_pow_right hW.card_pos (Finset.card_le_univ (lanes k))
      _ = (W.card ^ Fintype.card (I × J)) ^ Fintype.card CO := by
          simp only [Finset.prod_const, Finset.card_univ]
      _ = W.card ^ (Fintype.card CO * Fintype.card (I × J)) := by
          rw [← pow_mul, mul_comm]

/-- Numerical evaluation of the scenario-space upper bound for `|I| = |J| = |CO| = 2` and
`|Q_union| = |D_union| = |W| = 10`, yielding `10 ^ (12 * t)`. -/
theorem card_scenarioSpace_ex_2_2_2 {I J CO α β γ : Type*}
    [Fintype I] [Fintype J] [Fintype CO] [DecidableEq α] [DecidableEq β]
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ)
    (hI : Fintype.card I = 2) (hJ : Fintype.card J = 2) (hCO : Fintype.card CO = 2)
    (hQ : (Finset.univ.biUnion Q).card = 10) (hD : (Finset.univ.biUnion D).card = 10)
    (hW : W.card = 10) (t : ℕ) :
    ((Finset.univ.biUnion Q).card ^ Fintype.card I *
      (Finset.univ.biUnion D).card ^ Fintype.card J *
      W.card ^ (Fintype.card CO * Fintype.card (I × J))) ^ t = 10 ^ (12 * t) := by
  rw [Fintype.card_prod, hI, hJ, hCO, hQ, hD, hW]
  have hbase : 10 ^ 2 * 10 ^ 2 * 10 ^ (2 * (2 * 2)) = 10 ^ 12 := by norm_num
  rw [hbase, ← pow_mul]

/-- Consequent `10 ^ (12 * t)` upper bound on `Fintype.card (ScenarioSpace Q D W lanes t)` when
`|I| = |J| = |CO| = 2` and `|Q_union| = |D_union| = |W| = 10`. -/
theorem card_scenarioSpace_le_ex_2_2_2 {I J CO α β γ : Type*}
    [Fintype I] [Fintype J] [Fintype CO] [DecidableEq α] [DecidableEq β]
    (Q : I → Finset α) (D : J → Finset β) (W : Finset γ) (lanes : CO → Finset (I × J))
    (hI : Fintype.card I = 2) (hJ : Fintype.card J = 2) (hCO : Fintype.card CO = 2)
    (hQ : (Finset.univ.biUnion Q).card = 10) (hD : (Finset.univ.biUnion D).card = 10)
    (hW : W.card = 10) (t : ℕ) :
    Fintype.card (ScenarioSpace Q D W lanes t) ≤ 10 ^ (12 * t) := by
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  exact (card_scenarioSpace_le Q D W lanes t hWne).trans_eq
    (card_scenarioSpace_ex_2_2_2 Q D W hI hJ hCO hQ hD hW t)

/-- Scenario-space cardinalities in the illustrative 4-period example (`|I| = |J| = |CO| = 1`,
`Q_1 = D_2 = {0, 4, 8}`, `W = {7, 22}`): single-period support cardinality `18` and 4-period
scenario space cardinality `104976`. -/
theorem card_scenarioSpace_illustrative :
    Fintype.card
      (SinglePeriodExogSpace (fun _ : Fin 1 ↦ ({0, 4, 8} : Finset ℕ))
        (fun _ : Fin 1 ↦ ({0, 4, 8} : Finset ℕ)) ({7, 22} : Finset ℕ)
        (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 1 × Fin 1)))) = 18 ∧
    Fintype.card
      (ScenarioSpace (fun _ : Fin 1 ↦ ({0, 4, 8} : Finset ℕ))
        (fun _ : Fin 1 ↦ ({0, 4, 8} : Finset ℕ)) ({7, 22} : Finset ℕ)
        (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 1 × Fin 1))) 4) = 104976 := by
  have hQ : ({0, 4, 8} : Finset ℕ).card = 3 := by decide
  have hW : ({7, 22} : Finset ℕ).card = 2 := by decide
  constructor
  · rw [card_singlePeriodExogSpace]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, hQ, hW]
    norm_num
  · rw [card_scenarioSpace]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, hQ, hW]
    norm_num

/-- Number of discrete integer capacity vectors over 4 time periods, 2 sources, and capacity
values `{0, ..., 10}` per source and period: `(11 ^ 2) ^ 4 = 11 ^ 8 = 214358881`. -/
theorem card_discreteCapacityVectors_illustrative :
    Fintype.card (Fin 4 → Fin 2 → Fin 11) = 214358881 := by
  rw [Fintype.card_fun, Fintype.card_fun]
  simp only [Fintype.card_fin]
  norm_num

end ExogenousScenarioSpace

/-! ### Backward induction operation counts and quadratic capacity parameterization -/

section OperationCounts

/-- Backward-induction operation count `τ * |A| * |S|^2` for a general finite-state MDP. -/
@[expose]
def generalDPOps (τ cardA cardS : ℕ) : ℕ :=
  τ * cardA * cardS ^ 2

/-- Definitional unfolding of `generalDPOps`. -/
lemma generalDPOps_def (τ cardA cardS : ℕ) :
    generalDPOps τ cardA cardS = τ * cardA * cardS ^ 2 :=
  rfl

/-- Backward-induction operation count `τ * |A| * |S| * |Z|` exploiting exogenous transitions. -/
@[expose]
def exogenousDPOps (τ cardA cardS cardZ : ℕ) : ℕ :=
  τ * cardA * cardS * cardZ

/-- Definitional unfolding of `exogenousDPOps`. -/
lemma exogenousDPOps_def (τ cardA cardS cardZ : ℕ) :
    exogenousDPOps τ cardA cardS cardZ = τ * cardA * cardS * cardZ :=
  rfl

/-- Approximate backward-induction operation count `τ * |A| * |S| * N` using `N` sampled
scenarios. -/
@[expose]
def approxDPOps (τ cardA cardS N : ℕ) : ℕ :=
  τ * cardA * cardS * N

/-- Definitional unfolding of `approxDPOps`. -/
lemma approxDPOps_def (τ cardA cardS N : ℕ) :
    approxDPOps τ cardA cardS N = τ * cardA * cardS * N :=
  rfl

/-- Number of immediate-cost linear programs `τ * |S| * |A| * |W| * |Q|` required to precompute
the transition and cost model. -/
@[expose]
def precomputeModelLPs (τ cardS cardA cardW cardQ : ℕ) : ℕ :=
  τ * cardS * cardA * cardW * cardQ

/-- Definitional unfolding of `precomputeModelLPs`. -/
lemma precomputeModelLPs_def (τ cardS cardA cardW cardQ : ℕ) :
    precomputeModelLPs τ cardS cardA cardW cardQ = τ * cardS * cardA * cardW * cardQ :=
  rfl

/-- Sample-average approximate DP uses at most as many operations as exact exogenous DP whenever
`N ≤ cardZ`. -/
theorem approxDPOps_le_exogenousDPOps (τ cardA cardS : ℕ) {N cardZ : ℕ} (hN : N ≤ cardZ) :
    approxDPOps τ cardA cardS N ≤ exogenousDPOps τ cardA cardS cardZ :=
  Nat.mul_le_mul_left (τ * cardA * cardS) hN

/-- Exogenous-transition DP uses at most as many operations as general finite-state DP whenever
`cardZ ≤ cardS`. -/
theorem exogenousDPOps_le_generalDPOps (τ cardA : ℕ) {cardS cardZ : ℕ} (hZ : cardZ ≤ cardS) :
    exogenousDPOps τ cardA cardS cardZ ≤ generalDPOps τ cardA cardS := by
  simpa only [exogenousDPOps_def, generalDPOps_def, sq, mul_assoc] using
    Nat.mul_le_mul_left (τ * cardA * cardS) hZ

/-- Precomputing all immediate-cost LPs takes at most as many evaluations as one exact exogenous DP
pass whenever `cardW * cardQ ≤ cardZ`. -/
theorem precomputeModelLPs_le_exogenousDPOps (τ cardS cardA : ℕ) {cardW cardQ cardZ : ℕ}
    (hWQ : cardW * cardQ ≤ cardZ) :
    precomputeModelLPs τ cardS cardA cardW cardQ ≤ exogenousDPOps τ cardA cardS cardZ := by
  have hrearr : precomputeModelLPs τ cardS cardA cardW cardQ =
      τ * cardA * cardS * (cardW * cardQ) := by
    rw [precomputeModelLPs_def]
    ring
  rw [hrearr, exogenousDPOps_def]
  exact Nat.mul_le_mul_left (τ * cardA * cardS) hWQ

end OperationCounts

section QuadraticCapacity

/-- Linear parameterization mapping quadratic coefficients `β : K → Fin 3 → ℝ` to capacity
schedules `x_t^k = β_0^k + β_1^k * t + β_2^k * t^2` over periods `t = 1, ..., τ` (indexed by
`Fin τ` shifted by `+1`). -/
@[expose]
def quadraticCapacityMap (K : Type*) (τ : ℕ) :
    (K → Fin 3 → ℝ) →ₗ[ℝ] (K → Fin τ → ℝ) where
  toFun β k t := β k 0 + β k 1 * ((t : ℕ) + 1 : ℝ) + β k 2 * (((t : ℕ) + 1 : ℝ) ^ 2)
  map_add' β₁ β₂ := by
    ext k t
    simp only [Pi.add_apply, add_mul, add_assoc]
    ac_rfl
  map_smul' c β := by
    ext k t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

/-- Evaluation of `quadraticCapacityMap` at source `k` and period index `t : Fin τ`. -/
@[simp]
theorem quadraticCapacityMap_apply (K : Type*) (τ : ℕ) (β : K → Fin 3 → ℝ) (k : K) (t : Fin τ) :
    quadraticCapacityMap K τ β k t =
      β k 0 + β k 1 * ((t : ℕ) + 1 : ℝ) + β k 2 * (((t : ℕ) + 1 : ℝ) ^ 2) :=
  rfl

/-- Dimension of the quadratic capacity parameter space `K → Fin 3 → ℝ` over `ℝ` is `3 * |K|`. -/
theorem finrank_quadraticParamSpace (K : Type*) [Fintype K] :
    Module.finrank ℝ (K → Fin 3 → ℝ) = 3 * Fintype.card K := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

/-- Dimension of the unrestricted capacity schedule space `K → Fin τ → ℝ` over `ℝ` is
`|K| * τ`. -/
theorem finrank_capacitySpace (K : Type*) [Fintype K] (τ : ℕ) :
    Module.finrank ℝ (K → Fin τ → ℝ) = Fintype.card K * τ := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The quadratic capacity parameterization `quadraticCapacityMap K τ` is injective whenever
`3 ≤ τ` (since three distinct time points `1, 2, 3` uniquely determine a degree-2 polynomial). -/
theorem quadraticCapacityMap_injective_of_three_le {K : Type*} {τ : ℕ} (hτ : 3 ≤ τ) :
    Function.Injective (quadraticCapacityMap K τ) := by
  intro β₁ β₂ h
  ext k i
  have h0 := congr_fun (congr_fun h k) ⟨0, by omega⟩
  have h1 := congr_fun (congr_fun h k) ⟨1, by omega⟩
  have h2 := congr_fun (congr_fun h k) ⟨2, by omega⟩
  simp only [quadraticCapacityMap_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  fin_cases i <;> dsimp <;> linarith

/-- Sharpness of the `3 ≤ τ` hypothesis: when `K` is nonempty and `τ ≤ 2`,
`quadraticCapacityMap K τ` is not injective. -/
theorem not_injective_quadraticCapacityMap_of_le_two {K : Type*} [Nonempty K] {τ : ℕ}
    (hτ : τ ≤ 2) :
    ¬ Function.Injective (quadraticCapacityMap K τ) := by
  intro hinj
  let β : K → Fin 3 → ℝ := fun _ i ↦ if i = 0 then 2 else if i = 1 then -3 else 1
  have hker : quadraticCapacityMap K τ β = quadraticCapacityMap K τ 0 := by
    ext k t
    simp only [quadraticCapacityMap_apply, Pi.zero_apply, zero_mul, add_zero]
    have ht : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
    rcases ht with ht | ht <;>
      · dsimp only [β]
        rw [ht]
        norm_num
  have hβ0 : β = 0 := hinj hker
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hval := congr_fun (congr_fun hβ0 k₀) 0
  dsimp only [β] at hval
  norm_num at hval

/-- When `[Fintype K]` and `3 ≤ τ`, the image of `quadraticCapacityMap K τ` has dimension
`3 * |K|` inside `K → Fin τ → ℝ`. -/
theorem finrank_range_quadraticCapacityMap_of_three_le (K : Type*) [Fintype K] {τ : ℕ}
    (hτ : 3 ≤ τ) :
    Module.finrank ℝ (LinearMap.range (quadraticCapacityMap K τ)) = 3 * Fintype.card K := by
  rw [LinearMap.finrank_range_of_inj (quadraticCapacityMap_injective_of_three_le hτ),
    finrank_quadraticParamSpace]

/-- The preimage of any convex feasible capacity set `X ⊆ (K → Fin τ → ℝ)` under
`quadraticCapacityMap K τ` is convex in the parameter space `K → Fin 3 → ℝ`. -/
theorem convex_preimage_quadraticCapacityMap {K : Type*} {τ : ℕ}
    {X : Set (K → Fin τ → ℝ)} (hX : Convex ℝ X) :
    Convex ℝ ((quadraticCapacityMap K τ) ⁻¹' X) :=
  hX.linear_preimage (quadraticCapacityMap K τ)

/-- The set of quadratic parameter vectors inducing nonnegative capacities `x_t^k ≥ 0` across all
sources `k` and periods `t` is convex. -/
theorem convex_preimage_nonneg_quadraticCapacity (K : Type*) (τ : ℕ) :
    Convex ℝ ((quadraticCapacityMap K τ) ⁻¹' {x : K → Fin τ → ℝ | ∀ k t, 0 ≤ x k t}) := by
  refine convex_preimage_quadraticCapacityMap ?_
  intro x hx y hy a b ha hb _ k t
  exact add_nonneg (mul_nonneg ha (hx k t)) (mul_nonneg hb (hy k t))

end QuadraticCapacity

end Papers.arxiv_2505_01808.DrayageProcurement

end
