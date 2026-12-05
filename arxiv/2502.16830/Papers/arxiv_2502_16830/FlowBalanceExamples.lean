module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2502_16830.ColumnGeneration
public import «Papers».arxiv_2502_16830.RidgeBasis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Connecting-Flight Non-Vacuity Witnesses for Proposition 1 and Theorem 1

Concrete two-leg, three-itinerary connecting-flight Network Revenue Management example verifying
exact dynamic programming values and joint hypothesis satisfiability for Proposition 1
(`strict_apObj_reduction_of_unique_dual_opt`, `sInf_apObj_extendBeta_lt_of_unique_dual_opt`) and
Theorem 1 (`exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid`) on canonical `expRidgeBasis`
approximations from Sections 3.4 and 6 of `arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz,
and Alba V. Olivares-Nadal, *Dynamic Basis Function Generation for Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».smallConnectingNetwork`, `smallConnectingNetwork_isBinaryConsumption`,
  `smallConnectingNetwork_isValidArrivalProb`, `smallConnectingNetwork_optValue_zero_cap`
- `Papers.«arxiv-2502.16830».smallConnectingDualStar`, `smallConnectingConstBeta`,
  `smallConnectingInitBeta`
- `Papers.«arxiv-2502.16830».isDualOptimal_smallConnectingDualStar_const`,
  `unique_isDualOptimal_smallConnectingDualStar_const`
- `Papers.«arxiv-2502.16830».prop1_connecting_flight_witness`, `thm1_connecting_flight_witness`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.4 & Section 6 (Proposition 1 `\label{lemma:reducebound}`, Theorem 1
  `\label{lemma:column_generation}`, exponential ridge basis `\phi(\vx;\vbeta) =
  \exp(-\vx^\top \vbeta)`): `smallConnectingNetwork`, `prop1_connecting_flight_witness`,
  `thm1_connecting_flight_witness`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

/-! ### 1. Two-Leg Connecting-Flight Network and Exact Dynamic Programming Values -/

section SmallConnectingNetwork

/-- Two-leg (`0 = AB`, `1 = BC`), three-itinerary (`0 = AB`, `1 = BC`, `2 = AC`), two-period
connecting-flight NRM network with unit leg capacities `c = (1, 1)`, stationary arrival
probabilities `1 / 4` (`noArrivalProb = 1 / 4`), and fares `(3, 1, 5)` exhibiting nontrivial
period-1 capacity protection (rejecting low-fare itinerary `BC` to preserve leg `BC` for connecting
itinerary `AC`). -/
noncomputable def smallConnectingNetwork : NRMNetwork (Fin 2) (Fin 3) 2 where
  cap := fun _ ↦ 1
  consumption := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 2 => 1
    | 1, 1 | 1, 2 => 1
    | _, _ => 0
  arrivalProb := fun _ _ ↦ 1 / 4
  fare := ![3, 1, 5]

@[simp, grind =]
lemma smallConnectingNetwork_cap (i : Fin 2) : smallConnectingNetwork.cap i = 1 := by rfl

@[simp, grind =]
lemma smallConnectingNetwork_arrivalProb (t : Fin 2) (j : Fin 3) :
    smallConnectingNetwork.arrivalProb t j = 1 / 4 := by rfl

/-- The consumption matrix of `smallConnectingNetwork` is binary (`0` or `1`). -/
theorem smallConnectingNetwork_isBinaryConsumption :
    smallConnectingNetwork.IsBinaryConsumption := by
  rw [NRMNetwork.isBinaryConsumption_iff]
  intro i j; fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]

/-- The arrival probabilities of `smallConnectingNetwork` are valid (`p_{t,j} ≥ 0` and
`∑_j p_{t,j} ≤ 1`). -/
theorem smallConnectingNetwork_isValidArrivalProb :
    smallConnectingNetwork.IsValidArrivalProb := by
  rw [NRMNetwork.isValidArrivalProb_iff]
  refine ⟨fun _ _ ↦ by norm_num [smallConnectingNetwork], fun _ ↦ ?_⟩
  simp only [Fin.sum_univ_three, smallConnectingNetwork]
  norm_num

lemma smallConnecting_noArrivalProb (t : Fin 2) :
    smallConnectingNetwork.noArrivalProb t = 1 / 4 := by
  simp only [NRMNetwork.noArrivalProb_apply, Fin.sum_univ_three, smallConnectingNetwork]
  norm_num

lemma smallConnecting_binary_le_one {u : Fin 3 → ℕ} (hb : NRMNetwork.IsBinaryAction u)
    (j : Fin 3) : (u j : ℝ) ≤ 1 := by
  rcases NRMNetwork.isBinaryAction_iff.mp hb j with h | h <;> simp [h]

private lemma smallConnecting_optValue_terminal_eq (x : Fin 2 → ℕ) {r : ℝ}
    {uStar : Fin 3 → ℕ} (huFeas : smallConnectingNetwork.IsFeasibleAction x uStar)
    (huVal : (3 * (uStar 0 : ℝ) + 1 * (uStar 1 : ℝ) + 5 * (uStar 2 : ℝ)) / 4 = r)
    (hBound : ∀ u, smallConnectingNetwork.IsFeasibleAction x u →
      (3 * (u 0 : ℝ) + 1 * (u 1 : ℝ) + 5 * (u 2 : ℝ)) / 4 ≤ r) :
    smallConnectingNetwork.optValue 1 x = r := by
  rw [smallConnectingNetwork.optValue_eq_sup' 1 x]
  have hFormula : ∀ u : Fin 3 → ℕ,
      smallConnectingNetwork.bellmanRHS smallConnectingNetwork.optValue 1 x u =
        (3 * (u 0 : ℝ) + 1 * (u 1 : ℝ) + 5 * (u 2 : ℝ)) / 4 := fun u ↦ by
    rw [smallConnectingNetwork.bellmanRHS_of_not_lt _ (by decide)]
    simp only [Fin.sum_univ_three, smallConnectingNetwork, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine le_antisymm (Finset.sup'_le _ _ fun u hu ↦ ?_) ?_
  · rw [hFormula]
    exact hBound u (smallConnectingNetwork.mem_feasibleActions_iff.mp hu)
  · rw [← huVal, ← hFormula uStar]
    exact Finset.le_sup'
      (f := smallConnectingNetwork.bellmanRHS smallConnectingNetwork.optValue 1 x)
      (smallConnectingNetwork.mem_feasibleActions_iff.mpr huFeas)

lemma smallConnectingNetwork_optValue_one_00 :
    smallConnectingNetwork.optValue 1 ![0, 0] = 0 := by
  refine smallConnecting_optValue_terminal_eq ![0, 0] (uStar := ![0, 0, 0]) ?_ (by norm_num) ?_
  · rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  · intro u hu
    obtain ⟨_, hle⟩ := smallConnectingNetwork.isFeasibleAction_iff.mp hu
    have h0 : u 0 = 0 := by simpa [smallConnectingNetwork] using hle 0 0
    have h1 : u 1 = 0 := by simpa [smallConnectingNetwork] using hle 1 1
    have h2 : u 2 = 0 := by simpa [smallConnectingNetwork] using hle 0 2
    simp [h0, h1, h2]

lemma smallConnectingNetwork_optValue_one_10 :
    smallConnectingNetwork.optValue 1 ![1, 0] = 3 / 4 := by
  refine smallConnecting_optValue_terminal_eq ![1, 0] (uStar := ![1, 0, 0]) ?_ (by norm_num) ?_
  · rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]⟩
  · intro u hu
    obtain ⟨hb, hle⟩ := smallConnectingNetwork.isFeasibleAction_iff.mp hu
    have h0 : (u 0 : ℝ) ≤ 1 := smallConnecting_binary_le_one hb 0
    have h1 : u 1 = 0 := by simpa [smallConnectingNetwork] using hle 1 1
    have h2 : u 2 = 0 := by simpa [smallConnectingNetwork] using hle 1 2
    simp only [h1, h2, Nat.cast_zero]; linarith

lemma smallConnectingNetwork_optValue_one_01 :
    smallConnectingNetwork.optValue 1 ![0, 1] = 1 / 4 := by
  refine smallConnecting_optValue_terminal_eq ![0, 1] (uStar := ![0, 1, 0]) ?_ (by norm_num) ?_
  · rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]⟩
  · intro u hu
    obtain ⟨hb, hle⟩ := smallConnectingNetwork.isFeasibleAction_iff.mp hu
    have h0 : u 0 = 0 := by simpa [smallConnectingNetwork] using hle 0 0
    have h1 : (u 1 : ℝ) ≤ 1 := smallConnecting_binary_le_one hb 1
    have h2 : u 2 = 0 := by simpa [smallConnectingNetwork] using hle 0 2
    simp only [h0, h2, Nat.cast_zero]; linarith

lemma smallConnectingNetwork_optValue_one_11 :
    smallConnectingNetwork.optValue 1 ![1, 1] = 9 / 4 := by
  refine smallConnecting_optValue_terminal_eq ![1, 1] (uStar := ![1, 1, 1]) ?_ (by norm_num) ?_
  · rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]⟩
  · intro u hu
    obtain ⟨hb, _⟩ := smallConnectingNetwork.isFeasibleAction_iff.mp hu
    linarith [smallConnecting_binary_le_one hb 0, smallConnecting_binary_le_one hb 1,
      smallConnecting_binary_le_one hb 2]

private lemma cap_eq_11 : smallConnectingNetwork.cap = ![1, 1] := by
  ext i; fin_cases i <;> rfl

/-- Exact initial-state optimal expected revenue `v_1^*(c) = 51 / 16` of `smallConnectingNetwork`,
attained by accepting itineraries `AB` and `AC` while rejecting low-fare itinerary `BC` at
`t = 1`. -/
theorem smallConnectingNetwork_optValue_zero_cap :
    smallConnectingNetwork.optValue 0 smallConnectingNetwork.cap = 51 / 16 := by
  rw [smallConnectingNetwork.optValue_eq_sup' 0 smallConnectingNetwork.cap]
  have hTerm (u : Fin 3 → ℕ) (hb : NRMNetwork.IsBinaryAction u) :
      smallConnectingNetwork.bellmanRHS smallConnectingNetwork.optValue 0
          smallConnectingNetwork.cap u ≤ 51 / 16 := by
    have hb' := NRMNetwork.isBinaryAction_iff.mp hb
    rw [smallConnectingNetwork.bellmanRHS_of_lt _ (by decide), smallConnecting_noArrivalProb]
    simp only [Fin.sum_univ_three, Fin.val_zero, zero_add, Fin.mk_one]
    have hp0 : smallConnectingNetwork.arrivalProb 0 0 * (smallConnectingNetwork.fare 0 * (u 0 : ℝ) +
        smallConnectingNetwork.optValue 1
          (smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 0 u)) ≤ 13 / 16 := by
      rcases hb' 0 with h0 | h0
      · have hps :
            smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 0 u = ![1, 1] := by
          ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork, h0]
        rw [h0, hps, smallConnectingNetwork_optValue_one_11]; norm_num [smallConnectingNetwork]
      · have hps :
            smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 0 u = ![0, 1] := by
          ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork, h0]
        rw [h0, hps, smallConnectingNetwork_optValue_one_01]; norm_num [smallConnectingNetwork]
    have hp1 : smallConnectingNetwork.arrivalProb 0 1 * (smallConnectingNetwork.fare 1 * (u 1 : ℝ) +
        smallConnectingNetwork.optValue 1
          (smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 1 u)) ≤ 9 / 16 := by
      rcases hb' 1 with h1 | h1
      · have hps :
            smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 1 u = ![1, 1] := by
          ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork, h1]
        rw [h1, hps, smallConnectingNetwork_optValue_one_11]; norm_num [smallConnectingNetwork]
      · have hps :
            smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 1 u = ![1, 0] := by
          ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork, h1]
        rw [h1, hps, smallConnectingNetwork_optValue_one_10]; norm_num [smallConnectingNetwork]
    have hp2 : smallConnectingNetwork.arrivalProb 0 2 * (smallConnectingNetwork.fare 2 * (u 2 : ℝ) +
        smallConnectingNetwork.optValue 1
          (smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 2 u)) ≤ 20 / 16 := by
      rcases hb' 2 with h2 | h2
      · have hps :
            smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 2 u = ![1, 1] := by
          ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork, h2]
        rw [h2, hps, smallConnectingNetwork_optValue_one_11]; norm_num [smallConnectingNetwork]
      · have hps :
            smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 2 u = ![0, 0] := by
          ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork, h2]
        rw [h2, hps, smallConnectingNetwork_optValue_one_00]; norm_num [smallConnectingNetwork]
    have hno : (1 : ℝ) / 4 * smallConnectingNetwork.optValue 1 smallConnectingNetwork.cap =
        9 / 16 := by
      rw [cap_eq_11, smallConnectingNetwork_optValue_one_11]; norm_num
    linarith
  refine le_antisymm (Finset.sup'_le _ _ fun u hu ↦
    hTerm u (smallConnectingNetwork.isFeasibleAction_iff.mp
      (smallConnectingNetwork.mem_feasibleActions_iff.mp hu)).1) ?_
  have huFeas : smallConnectingNetwork.IsFeasibleAction smallConnectingNetwork.cap ![1, 0, 1] := by
    rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]⟩
  have hEq : smallConnectingNetwork.bellmanRHS smallConnectingNetwork.optValue 0
      smallConnectingNetwork.cap ![1, 0, 1] = 51 / 16 := by
    rw [smallConnectingNetwork.bellmanRHS_of_lt _ (by decide), smallConnecting_noArrivalProb]
    simp only [Fin.sum_univ_three, Fin.val_zero, zero_add, Fin.mk_one]
    have hps0 : smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 0 ![1, 0, 1] =
        ![0, 1] := by
      ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork]
    have hps1 : smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 1 ![1, 0, 1] =
        ![1, 1] := by
      ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork]
    have hps2 : smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 2 ![1, 0, 1] =
        ![0, 0] := by
      ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork]
    rw [hps0, hps1, hps2, cap_eq_11, smallConnectingNetwork_optValue_one_01,
      smallConnectingNetwork_optValue_one_11, smallConnectingNetwork_optValue_one_00]
    norm_num [smallConnectingNetwork]
  rw [← hEq]
  exact Finset.le_sup'
    (f := smallConnectingNetwork.bellmanRHS smallConnectingNetwork.optValue 0
      smallConnectingNetwork.cap)
    (smallConnectingNetwork.mem_feasibleActions_iff.mpr huFeas)

end SmallConnectingNetwork

/-! ### 2. Joint Intended-Domain Witnesses for Proposition 1 and Theorem 1 -/

section Proposition1AndTheorem1Witnesses

/-- Dual multiplier concentrating unit mass at `(cap, ![1, 1, 1])` in both periods of
`smallConnectingNetwork`. -/
noncomputable def smallConnectingDualStar :
    Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ := by
  classical
  exact fun _ p ↦ if p = (smallConnectingNetwork.cap, ![1, 1, 1]) then 1 else 0

private lemma cap_all_mem_feasiblePairs (t : Fin 2) :
    (smallConnectingNetwork.cap, ![1, 1, 1]) ∈ smallConnectingNetwork.feasiblePairs t := by
  rw [smallConnectingNetwork.mem_feasiblePairs_iff]
  refine ⟨smallConnectingNetwork.cap_mem_stateSpace t, ?_⟩
  rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
  exact ⟨fun j ↦ by fin_cases j <;> simp,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]⟩

private lemma dualStepCoeff_smallConnecting (t : Fin 2) (x : Fin 2 → ℕ) (u : Fin 3 → ℕ) :
    dualStepCoeff smallConnectingNetwork 0 t x u =
      (3 * (u 0 : ℝ) + 1 * (u 1 : ℝ) + 5 * (u 2 : ℝ)) / 4 := by
  rw [dualStepCoeff_def]
  fin_cases t
  · rw [smallConnectingNetwork.bellmanRHS_of_lt _ (by decide)]
    simp only [Fin.sum_univ_three, smallConnectingNetwork, Pi.zero_apply, add_zero, mul_zero,
      sub_zero, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [smallConnectingNetwork.bellmanRHS_of_not_lt _ (by decide)]
    simp only [Fin.sum_univ_three, smallConnectingNetwork, Pi.zero_apply, sub_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma dualStepCoeff_le_nine_fourths {t : Fin 2} {p : (Fin 2 → ℕ) × (Fin 3 → ℕ)}
    (hp : p ∈ smallConnectingNetwork.feasiblePairs t) :
    dualStepCoeff smallConnectingNetwork 0 t p.1 p.2 ≤ 9 / 4 := by
  have hb := (smallConnectingNetwork.isFeasibleAction_iff.mp
    (smallConnectingNetwork.mem_feasiblePairs_iff.mp hp).2).1
  rw [dualStepCoeff_smallConnecting]
  linarith [smallConnecting_binary_le_one hb 0, smallConnecting_binary_le_one hb 1,
    smallConnecting_binary_le_one hb 2]

private lemma dualStepCoeff_le_two_of_ne {t : Fin 2} {p : (Fin 2 → ℕ) × (Fin 3 → ℕ)}
    (hp : p ∈ smallConnectingNetwork.feasiblePairs t)
    (hne : p ≠ (smallConnectingNetwork.cap, ![1, 1, 1])) :
    dualStepCoeff smallConnectingNetwork 0 t p.1 p.2 ≤ 2 := by
  rcases p with ⟨x, u⟩
  obtain ⟨hxSpace, huFeas⟩ := smallConnectingNetwork.mem_feasiblePairs_iff.mp hp
  dsimp only at hxSpace huFeas ⊢
  obtain ⟨hb, hle⟩ := smallConnectingNetwork.isFeasibleAction_iff.mp huFeas
  have hb' := NRMNetwork.isBinaryAction_iff.mp hb
  have hxGrid := smallConnectingNetwork.stateSpace_subset_stateGrid t hxSpace
  rw [dualStepCoeff_smallConnecting]
  rcases hb' 0 with h0 | h0
  · simp only [h0, Nat.cast_zero]
    linarith [smallConnecting_binary_le_one hb 1, smallConnecting_binary_le_one hb 2]
  · rcases hb' 1 with h1 | h1
    · simp only [h1, Nat.cast_zero]
      linarith [smallConnecting_binary_le_one hb 0, smallConnecting_binary_le_one hb 2]
    · rcases hb' 2 with h2 | h2
      · simp only [h2, Nat.cast_zero]
        linarith [smallConnecting_binary_le_one hb 0, smallConnecting_binary_le_one hb 1]
      · exfalso; apply hne
        have hu : u = ![1, 1, 1] := by ext j; fin_cases j <;> simp [h0, h1, h2]
        have hx0_ge : 1 ≤ x 0 := by simpa [h2, smallConnectingNetwork] using hle 0 2
        have hx1_ge : 1 ≤ x 1 := by simpa [h2, smallConnectingNetwork] using hle 1 2
        have hx0_le : x 0 ≤ 1 := smallConnectingNetwork.mem_stateGrid_iff.mp hxGrid 0
        have hx1_le : x 1 ≤ 1 := smallConnectingNetwork.mem_stateGrid_iff.mp hxGrid 1
        have hx : x = smallConnectingNetwork.cap := by
          ext i; fin_cases i <;> simp [smallConnectingNetwork] <;> omega
        exact Prod.ext hx hu

private lemma sum_smallConnectingDualStar (t : Fin 2)
    (f : (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ) :
    ∑ p ∈ smallConnectingNetwork.feasiblePairs t, smallConnectingDualStar t p * f p =
      f (smallConnectingNetwork.cap, ![1, 1, 1]) := by
  classical
  rw [Finset.sum_eq_single (smallConnectingNetwork.cap, ![1, 1, 1])]
  · simp [smallConnectingDualStar]
  · intro p _ hne; simp [smallConnectingDualStar, hne]
  · intro habs; exact absurd (cap_all_mem_feasiblePairs t) habs

private lemma dualObj_smallConnectingDualStar :
    dualObj smallConnectingNetwork 0 smallConnectingDualStar = 9 / 2 := by
  rw [dualObj_def, Fin.sum_univ_two, sum_smallConnectingDualStar, sum_smallConnectingDualStar,
    dualStepCoeff_smallConnecting, dualStepCoeff_smallConnecting]
  norm_num

private lemma period_dualObj_le {lam : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ}
    (hlam0 : ∀ t, ∀ p ∈ smallConnectingNetwork.feasiblePairs t, 0 ≤ lam t p)
    (hmass : IsDualMassConserved smallConnectingNetwork lam) (t : Fin 2) :
    ∑ p ∈ smallConnectingNetwork.feasiblePairs t,
        lam t p * dualStepCoeff smallConnectingNetwork 0 t p.1 p.2 ≤ 9 / 4 := by
  calc ∑ p ∈ smallConnectingNetwork.feasiblePairs t,
          lam t p * dualStepCoeff smallConnectingNetwork 0 t p.1 p.2
      ≤ ∑ p ∈ smallConnectingNetwork.feasiblePairs t, lam t p * (9 / 4) :=
        Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_left (dualStepCoeff_le_nine_fourths hp) (hlam0 t p hp)
    _ = (∑ p ∈ smallConnectingNetwork.feasiblePairs t, lam t p) * (9 / 4) :=
        (Finset.sum_mul _ _ _).symm
    _ = 9 / 4 := by rw [hmass.sum_eq_one t, one_mul]

/-- Constant-one exponential ridge basis collection (`β = 0`, `K = 1`) on
`smallConnectingNetwork`. -/
def smallConnectingConstBeta : Fin 1 → Fin 2 → ℝ := fun _ ↦ 0

/-- Single-element unit-norm exponential ridge basis collection (`K = 1`) using
`defaultInitBeta smallConnectingNetwork.cap`. -/
noncomputable def smallConnectingInitBeta : Fin 1 → Fin 2 → ℝ :=
  fun _ ↦ defaultInitBeta smallConnectingNetwork.cap

@[simp, grind =]
lemma smallConnectingInitBeta_apply (k : Fin 1) (i : Fin 2) :
    smallConnectingInitBeta k i = defaultInitBeta smallConnectingNetwork.cap i := by rfl

lemma defaultInitBeta_smallConnecting_apply (i : Fin 2) :
    defaultInitBeta smallConnectingNetwork.cap i = 1 / 2 := by
  rw [defaultInitBeta_apply, smallConnectingNetwork_cap, Fintype.card_fin]
  norm_num

private lemma flowImbalance_const_zero {lam : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ}
    (hmass : IsDualMassConserved smallConnectingNetwork lam) (t : Fin 2) :
    flowImbalance smallConnectingNetwork expRidgeBasis lam t 0 = 0 := by
  by_cases ht : t = 0
  · subst ht
    exact flowImbalance_zero_eq_zero_of_isDualMassConserved hmass expRidgeBasis 0
  · have ht1 : t = 1 := by omega
    subst ht1
    rw [flowImbalance_of_pos _ _ _ (by decide)]
    simp only [Fin.val_one, Nat.sub_self, Fin.zero_eta]
    have hexp : ∀ x u, expectedNextBasis smallConnectingNetwork expRidgeBasis 0 x u 0 = 1 := by
      intro x u
      rw [expectedNextBasis_def, smallConnecting_noArrivalProb]
      simp only [Fin.sum_univ_three, expRidgeBasis_apply, zero_dotProduct, neg_zero, Real.exp_zero,
        smallConnectingNetwork]
      norm_num
    have h1 : (∑ p ∈ smallConnectingNetwork.feasiblePairs 1,
        expRidgeBasis (realVec p.1) 0 * lam 1 p) = 1 := by
      simpa [expRidgeBasis_apply] using hmass.sum_eq_one 1
    have h0 : (∑ p ∈ smallConnectingNetwork.feasiblePairs 0,
        expectedNextBasis smallConnectingNetwork expRidgeBasis 0 p.1 p.2 0 * lam 0 p) = 1 := by
      simpa [hexp] using hmass.sum_eq_one 0
    rw [h1, h0, sub_self]

/-- `smallConnectingDualStar` is dual optimal for `smallConnectingConstBeta` (`K = 1`). -/
theorem isDualOptimal_smallConnectingDualStar_const :
    IsDualOptimal smallConnectingNetwork 0 expRidgeBasis
      smallConnectingConstBeta smallConnectingDualStar := by
  classical
  have hmass : IsDualMassConserved smallConnectingNetwork smallConnectingDualStar := by
    rw [isDualMassConserved_def, isRestrictedDualMassConserved_def]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simpa [mul_one] using sum_smallConnectingDualStar 0 fun _ ↦ (1 : ℝ)
    · have ht1 : t = 1 := by omega
      subst ht1
      have lhs := sum_smallConnectingDualStar 1 fun _ ↦ (1 : ℝ)
      have rhs := sum_smallConnectingDualStar 0 fun _ ↦ (1 : ℝ)
      simp only [mul_one] at lhs rhs
      exact lhs.trans rhs.symm
  rw [isDualOptimal_iff, isDualFeasible_iff, isDualFlowBalanced_iff]
  refine ⟨⟨fun t p _ ↦ by simp only [smallConnectingDualStar]; split_ifs <;> norm_num, hmass,
    fun t k ↦ ?_⟩, fun lam' hFeas' ↦ ?_⟩
  · fin_cases k
    exact flowImbalance_const_zero hmass t
  · obtain ⟨hlam0', hmass', _⟩ := isDualFeasible_iff.mp hFeas'
    rw [dualObj_smallConnectingDualStar, dualObj_def, Fin.sum_univ_two]
    linarith [period_dualObj_le hlam0' hmass' 0, period_dualObj_le hlam0' hmass' 1]

/-- `smallConnectingDualStar` is the unique dual optimal solution on `feasiblePairs` for
`smallConnectingConstBeta` (`K = 1`). -/
theorem unique_isDualOptimal_smallConnectingDualStar_const
    (lam' : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ)
    (hOpt : IsDualOptimal smallConnectingNetwork 0 expRidgeBasis smallConnectingConstBeta lam')
    (t : Fin 2) (p : (Fin 2 → ℕ) × (Fin 3 → ℕ))
    (hp : p ∈ smallConnectingNetwork.feasiblePairs t) :
    lam' t p = smallConnectingDualStar t p := by
  classical
  obtain ⟨hFeas', hMax'⟩ := isDualOptimal_iff.mp hOpt
  obtain ⟨hlam0', hmass', _⟩ := isDualFeasible_iff.mp hFeas'
  have hGe := hMax' smallConnectingDualStar
    (isDualOptimal_iff.mp isDualOptimal_smallConnectingDualStar_const).1
  rw [dualObj_smallConnectingDualStar, dualObj_def, Fin.sum_univ_two] at hGe
  have h0 := period_dualObj_le hlam0' hmass' 0
  have h1 := period_dualObj_le hlam0' hmass' 1
  have hEqPeriod : ∑ q ∈ smallConnectingNetwork.feasiblePairs t,
      lam' t q * dualStepCoeff smallConnectingNetwork 0 t q.1 q.2 = 9 / 4 := by
    by_cases ht : t = 0
    · subst ht; linarith
    · have ht1 : t = 1 := by omega
      subst ht1; linarith
  have hGapSum : ∑ q ∈ smallConnectingNetwork.feasiblePairs t,
      lam' t q * (9 / 4 - dualStepCoeff smallConnectingNetwork 0 t q.1 q.2) = 0 := by
    have hexpand : ∑ q ∈ smallConnectingNetwork.feasiblePairs t,
        lam' t q * (9 / 4 - dualStepCoeff smallConnectingNetwork 0 t q.1 q.2) =
        (∑ q ∈ smallConnectingNetwork.feasiblePairs t, lam' t q) * (9 / 4) -
          ∑ q ∈ smallConnectingNetwork.feasiblePairs t,
            lam' t q * dualStepCoeff smallConnectingNetwork 0 t q.1 q.2 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hexpand, hmass'.sum_eq_one t, one_mul, hEqPeriod, sub_self]
  have hTermZero : ∀ q ∈ smallConnectingNetwork.feasiblePairs t,
      lam' t q * (9 / 4 - dualStepCoeff smallConnectingNetwork 0 t q.1 q.2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      mul_nonneg (hlam0' t q hq) (sub_nonneg.mpr (dualStepCoeff_le_nine_fourths hq))).mp hGapSum
  have hZeroOther : ∀ q ∈ smallConnectingNetwork.feasiblePairs t,
      q ≠ (smallConnectingNetwork.cap, ![1, 1, 1]) → lam' t q = 0 := by
    intro q hq hne
    have hmul := hTermZero q hq
    have hpos : 0 < 9 / 4 - dualStepCoeff smallConnectingNetwork 0 t q.1 q.2 := by
      linarith [dualStepCoeff_le_two_of_ne hq hne]
    exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
  by_cases hEqP : p = (smallConnectingNetwork.cap, ![1, 1, 1])
  · subst hEqP
    have hsum1 := hmass'.sum_eq_one t
    rw [Finset.sum_eq_single (smallConnectingNetwork.cap, ![1, 1, 1])
      (fun q hq hne ↦ hZeroOther q hq hne)
      (fun habs ↦ absurd (cap_all_mem_feasiblePairs t) habs)] at hsum1
    simp [smallConnectingDualStar, hsum1]
  · simp [smallConnectingDualStar, hEqP, hZeroOther p hp hEqP]

private lemma flowImbalance_smallConnectingDualStar_defaultInitBeta_pos :
    |flowImbalance smallConnectingNetwork expRidgeBasis smallConnectingDualStar 1
        (defaultInitBeta smallConnectingNetwork.cap)| > 0 := by
  let βNew : Fin 2 → ℝ := defaultInitBeta smallConnectingNetwork.cap
  have hβ0 : βNew 0 = 1 / 2 := defaultInitBeta_smallConnecting_apply 0
  have hβ1 : βNew 1 = 1 / 2 := defaultInitBeta_smallConnecting_apply 1
  rw [flowImbalance_of_pos _ _ _ (by decide)]
  simp only [Fin.val_one, Nat.sub_self, Fin.zero_eta]
  have h1 : (∑ p ∈ smallConnectingNetwork.feasiblePairs 1,
      expRidgeBasis (realVec p.1) βNew * smallConnectingDualStar 1 p) = Real.exp (-1) := by
    have hs := sum_smallConnectingDualStar 1 fun p ↦ expRidgeBasis (realVec p.1) βNew
    have heq : (∑ p ∈ smallConnectingNetwork.feasiblePairs 1,
        expRidgeBasis (realVec p.1) βNew * smallConnectingDualStar 1 p) =
        ∑ p ∈ smallConnectingNetwork.feasiblePairs 1,
          smallConnectingDualStar 1 p * expRidgeBasis (realVec p.1) βNew :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [heq, hs, expRidgeBasis_apply]
    congr 1
    simp only [dotProduct, Fin.sum_univ_two, realVec_apply, smallConnectingNetwork_cap, hβ0, hβ1]
    norm_num
  have h0 : (∑ p ∈ smallConnectingNetwork.feasiblePairs 0,
      expectedNextBasis smallConnectingNetwork expRidgeBasis 0 p.1 p.2 βNew *
        smallConnectingDualStar 0 p) =
      expectedNextBasis smallConnectingNetwork expRidgeBasis 0
        smallConnectingNetwork.cap ![1, 1, 1] βNew := by
    have hs := sum_smallConnectingDualStar 0 fun p ↦
      expectedNextBasis smallConnectingNetwork expRidgeBasis 0 p.1 p.2 βNew
    have heq : (∑ p ∈ smallConnectingNetwork.feasiblePairs 0,
        expectedNextBasis smallConnectingNetwork expRidgeBasis 0 p.1 p.2 βNew *
          smallConnectingDualStar 0 p) =
        ∑ p ∈ smallConnectingNetwork.feasiblePairs 0,
          smallConnectingDualStar 0 p *
            expectedNextBasis smallConnectingNetwork expRidgeBasis 0 p.1 p.2 βNew :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact heq.trans hs
  rw [h1, h0, expectedNextBasis_def, smallConnecting_noArrivalProb]
  simp only [Fin.sum_univ_three]
  have hpArr : ∀ j : Fin 3, smallConnectingNetwork.arrivalProb 0 j = 1 / 4 := fun _ ↦ rfl
  simp only [hpArr]
  have hps0 : expRidgeBasis
      (realVec (smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 0 ![1, 1, 1]))
      βNew = Real.exp (-1 / 2) := by
    rw [expRidgeBasis_apply]; congr 1
    simp only [dotProduct, Fin.sum_univ_two, realVec_apply, NRMNetwork.postSaleState_apply,
      smallConnectingNetwork, hβ0, hβ1]; norm_num
  have hps1 : expRidgeBasis
      (realVec (smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 1 ![1, 1, 1]))
      βNew = Real.exp (-1 / 2) := by
    rw [expRidgeBasis_apply]; congr 1
    simp only [dotProduct, Fin.sum_univ_two, realVec_apply, NRMNetwork.postSaleState_apply,
      smallConnectingNetwork, hβ0, hβ1]; norm_num
  have hps2 : expRidgeBasis
      (realVec (smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 2 ![1, 1, 1]))
      βNew = 1 := by
    rw [expRidgeBasis_apply]
    have hz : -(βNew ⬝ᵥ realVec
        (smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 2 ![1, 1, 1])) = 0 := by
      simp only [dotProduct, Fin.sum_univ_two, realVec_apply, NRMNetwork.postSaleState_apply,
        smallConnectingNetwork, hβ0, hβ1]; norm_num
    rw [hz, Real.exp_zero]
  have hcap : expRidgeBasis (realVec smallConnectingNetwork.cap) βNew = Real.exp (-1) := by
    rw [expRidgeBasis_apply]; congr 1
    simp only [dotProduct, Fin.sum_univ_two, realVec_apply, smallConnectingNetwork_cap, hβ0, hβ1]
    norm_num
  rw [hps0, hps1, hps2, hcap]
  have he1 : Real.exp (-1) < Real.exp (-1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
  have he2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact abs_pos.mpr (by linarith)

/-- Joint intended-domain non-vacuity witness for Proposition 1
(`strict_apObj_reduction_of_unique_dual_opt` and `sInf_apObj_extendBeta_lt_of_unique_dual_opt`) on
`smallConnectingNetwork` (`K = 1 → K = 2`) with canonical `expRidgeBasis` and unit
capacity-weighted norm direction `defaultInitBeta`. -/
theorem prop1_connecting_flight_witness :
    let N := smallConnectingNetwork
    let β0 := smallConnectingConstBeta
    let βNew := defaultInitBeta N.cap
    N.IsBinaryConsumption ∧
      N.IsValidArrivalProb ∧
      capWeightedNorm N.cap βNew = 1 ∧
      IsDualOptimal N 0 expRidgeBasis β0 smallConnectingDualStar ∧
      (∀ lam', IsDualOptimal N 0 expRidgeBasis β0 lam' →
        ∀ t, ∀ p ∈ N.feasiblePairs t, lam' t p = smallConnectingDualStar t p) ∧
      |flowImbalance N expRidgeBasis smallConnectingDualStar 1 βNew| > 0 ∧
      sInf {z : ℝ | ∃ ξ V, IsAPFeasible N 0 expRidgeBasis ξ V (extendBeta β0 βNew) ∧
          apObj N 0 expRidgeBasis ξ V (extendBeta β0 βNew) = z} <
        sInf {z : ℝ | ∃ ξ V, IsAPFeasible N 0 expRidgeBasis ξ V β0 ∧
          apObj N 0 expRidgeBasis ξ V β0 = z} := by
  refine ⟨smallConnectingNetwork_isBinaryConsumption, smallConnectingNetwork_isValidArrivalProb,
    capWeightedNorm_defaultInitBeta (c := smallConnectingNetwork.cap)
      (fun i ↦ by simp [smallConnectingNetwork_cap]),
    isDualOptimal_smallConnectingDualStar_const,
    unique_isDualOptimal_smallConnectingDualStar_const,
    flowImbalance_smallConnectingDualStar_defaultInitBeta_pos,
    sInf_apObj_extendBeta_lt_of_unique_dual_opt
      isDualOptimal_smallConnectingDualStar_const
      unique_isDualOptimal_smallConnectingDualStar_const
      ⟨1, flowImbalance_smallConnectingDualStar_defaultInitBeta_pos⟩⟩

private lemma apObj_ge_53_sixteenths_of_smallConnectingInitBeta
    {ξ : Fin 2 → ℝ} {V : Fin 2 → Fin 1 → ℝ}
    (hFeas : IsAPFeasible smallConnectingNetwork 0 expRidgeBasis ξ V smallConnectingInitBeta) :
    53 / 16 ≤ apObj smallConnectingNetwork 0 expRidgeBasis ξ V smallConnectingInitBeta := by
  let vHat := discreteApproxValue (0 : Fin 2 → (Fin 2 → ℝ) → ℝ) expRidgeBasis ξ V
    smallConnectingInitBeta
  have hSymm : vHat 1 ![0, 1] = vHat 1 ![1, 0] := by
    have hβ0 : smallConnectingInitBeta 0 0 = 1 / 2 := defaultInitBeta_smallConnecting_apply 0
    have hβ1 : smallConnectingInitBeta 0 1 = 1 / 2 := defaultInitBeta_smallConnecting_apply 1
    simp only [vHat, discreteApproxValue_apply, Pi.zero_apply, zero_add, Fin.sum_univ_one,
      expRidgeBasis_apply]
    congr 3
    simp only [dotProduct, Fin.sum_univ_two, realVec_apply, hβ0, hβ1]; norm_num
  have hp10 : ((![1, 0] : Fin 2 → ℕ), (![1, 0, 0] : Fin 3 → ℕ)) ∈
      smallConnectingNetwork.feasiblePairs 1 := by
    rw [smallConnectingNetwork.mem_feasiblePairs_iff]
    refine ⟨?_, ?_⟩
    · rw [smallConnectingNetwork.stateSpace_of_pos (by decide)]
      exact smallConnectingNetwork.mem_stateGrid_iff.mpr fun i ↦ by
        fin_cases i <;> simp [smallConnectingNetwork]
    · rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
      exact ⟨fun j ↦ by fin_cases j <;> simp,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]⟩
  have hp11 : ((![1, 1] : Fin 2 → ℕ), (![1, 1, 1] : Fin 3 → ℕ)) ∈
      smallConnectingNetwork.feasiblePairs 1 := by
    have h := cap_all_mem_feasiblePairs 1
    rwa [cap_eq_11] at h
  have hp00 : ((![0, 0] : Fin 2 → ℕ), (![0, 0, 0] : Fin 3 → ℕ)) ∈
      smallConnectingNetwork.feasiblePairs 1 := by
    rw [smallConnectingNetwork.mem_feasiblePairs_iff]
    refine ⟨?_, ?_⟩
    · rw [smallConnectingNetwork.stateSpace_of_pos (by decide)]
      exact smallConnectingNetwork.mem_stateGrid_iff.mpr fun i ↦ by
        fin_cases i <;> simp [smallConnectingNetwork]
    · rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
      exact ⟨fun j ↦ by fin_cases j <;> simp, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  have hp0Cap : (smallConnectingNetwork.cap, (![1, 0, 1] : Fin 3 → ℕ)) ∈
      smallConnectingNetwork.feasiblePairs 0 := by
    rw [smallConnectingNetwork.mem_feasiblePairs_iff]
    refine ⟨smallConnectingNetwork.cap_mem_stateSpace 0, ?_⟩
    rw [smallConnectingNetwork.isFeasibleAction_iff, NRMNetwork.isBinaryAction_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [smallConnectingNetwork]⟩
  have hs10 := isAPFeasible_iff.mp hFeas 1 _ hp10
  have hs11 := isAPFeasible_iff.mp hFeas 1 _ hp11
  have hs00 := isAPFeasible_iff.mp hFeas 1 _ hp00
  have hs0Cap := isAPFeasible_iff.mp hFeas 0 _ hp0Cap
  rw [apSlack_def, smallConnectingNetwork.bellmanRHS_of_not_lt _ (by decide)] at hs10 hs11 hs00
  simp only [Fin.sum_univ_three] at hs10 hs11 hs00
  rw [apSlack_def, smallConnectingNetwork.bellmanRHS_of_lt _ (by decide),
    smallConnecting_noArrivalProb] at hs0Cap
  simp only [Fin.sum_univ_three, Fin.val_zero, zero_add] at hs0Cap
  have hps0 : smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 0 ![1, 0, 1] =
      ![0, 1] := by
    ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork]
  have hps1 : smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 1 ![1, 0, 1] =
      ![1, 1] := by
    ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork]
  have hps2 : smallConnectingNetwork.postSaleState smallConnectingNetwork.cap 2 ![1, 0, 1] =
      ![0, 0] := by
    ext i; fin_cases i <;> simp [NRMNetwork.postSaleState_apply, smallConnectingNetwork]
  rw [hps0, hps1, hps2] at hs0Cap
  have hCapV : vHat 1 smallConnectingNetwork.cap = vHat 1 ![1, 1] := by rw [cap_eq_11]
  have hev10 : vHat 1 ![1, 0] ≥ 3 / 4 := by
    change 0 ≤ vHat 1 ![1, 0] - _ at hs10
    norm_num [smallConnectingNetwork] at hs10; linarith
  have hev11 : vHat 1 ![1, 1] ≥ 9 / 4 := by
    change 0 ≤ vHat 1 ![1, 1] - _ at hs11
    norm_num [smallConnectingNetwork] at hs11; linarith
  have hev00 : vHat 1 ![0, 0] ≥ 0 := by
    change 0 ≤ vHat 1 ![0, 0] - _ at hs00
    norm_num [smallConnectingNetwork] at hs00; linarith
  have hev0Cap : vHat 0 smallConnectingNetwork.cap ≥
      1 / 4 * (3 + vHat 1 ![0, 1]) + 1 / 4 * vHat 1 ![1, 1] +
        1 / 4 * (5 + vHat 1 ![0, 0]) + 1 / 4 * vHat 1 smallConnectingNetwork.cap := by
    have hpArr : ∀ j : Fin 3, smallConnectingNetwork.arrivalProb 0 j = 1 / 4 := fun _ ↦ rfl
    have hf0 : smallConnectingNetwork.fare 0 = 3 := rfl
    have hf1 : smallConnectingNetwork.fare 1 = 1 := rfl
    have hf2 : smallConnectingNetwork.fare 2 = 5 := rfl
    simp only [hpArr, hf0, hf1, hf2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_add] at hs0Cap
    change 0 ≤ vHat 0 smallConnectingNetwork.cap -
      ((1 / 4 * (3 + vHat 1 ![0, 1]) + 1 / 4 * vHat 1 ![1, 1] +
        1 / 4 * (5 + vHat 1 ![0, 0])) + 1 / 4 * vHat 1 smallConnectingNetwork.cap) at hs0Cap
    linarith
  rw [apObj_def]
  change 53 / 16 ≤ vHat 0 smallConnectingNetwork.cap
  linarith

/-- Joint intended-domain non-vacuity witness for Theorem 1
(`exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid`) on `smallConnectingNetwork` at
`KHat = 1` with unit-norm initial basis `smallConnectingInitBeta`, canonical `expRidgeBasis`, exact
finite-grid representability (`exists_expRidge_exact_representation`), and strict optimality gap
`v_1^*(c) = 51 / 16 < 53 / 16 ≤ \hat{v}_1(c)`. -/
theorem thm1_connecting_flight_witness :
    let N := smallConnectingNetwork
    let βInit := smallConnectingInitBeta
    ∃ (KStar : ℕ) (ξStar : Fin 2 → ℝ) (VStar : Fin 2 → Fin KStar → ℝ)
      (βStar : Fin KStar → Fin 2 → ℝ)
      (ξHat : Fin 2 → ℝ) (VHat : Fin 2 → Fin 1 → ℝ)
      (lamHat : Fin 2 → (Fin 2 → ℕ) × (Fin 3 → ℕ) → ℝ),
      N.IsBinaryConsumption ∧
      N.IsValidArrivalProb ∧
      (∀ k, capWeightedNorm N.cap (βInit k) = 1) ∧
      (∀ k, capWeightedNorm N.cap (βStar k) ≤ 1) ∧
      (∀ t, ∀ x ∈ N.stateGrid,
        N.optValue t x = discreteApproxValue 0 expRidgeBasis ξStar VStar βStar t x) ∧
      IsLinearizedAPOptimal N 0 expRidgeBasis βInit ξHat VHat ∧
      IsDualOptimal N 0 expRidgeBasis βInit lamHat ∧
      N.optValue 0 N.cap < discreteApproxValue 0 expRidgeBasis ξHat VHat βInit 0 N.cap ∧
      ∃ (k : Fin KStar) (t : Fin 2),
        0 < t.val ∧ |flowImbalance N expRidgeBasis lamHat t (βStar k)| > 0 := by
  let N := smallConnectingNetwork
  let βInit := smallConnectingInitBeta
  obtain ⟨KStar, ξStar, VStar, βStar, hNormStar, hRepStar⟩ :=
    exists_expRidge_exact_representation N 0
  obtain ⟨ξHat, VHat, lamHat, hPrimalHat, hDualHat, _⟩ :=
    exists_isLinearizedAPOptimal_and_isDualOptimal N 0 expRidgeBasis βInit
  have hGe53 : 53 / 16 ≤ discreteApproxValue 0 expRidgeBasis ξHat VHat βInit 0 N.cap := by
    rw [← apObj_def]
    exact apObj_ge_53_sixteenths_of_smallConnectingInitBeta
      (isLinearizedAPOptimal_iff.mp hPrimalHat).1
  have hGap : N.optValue 0 N.cap <
      discreteApproxValue 0 expRidgeBasis ξHat VHat βInit 0 N.cap := by
    linarith [smallConnectingNetwork_optValue_zero_cap, hGe53]
  refine ⟨KStar, ξStar, VStar, βStar, ξHat, VHat, lamHat,
    smallConnectingNetwork_isBinaryConsumption, smallConnectingNetwork_isValidArrivalProb,
    fun _ ↦ capWeightedNorm_defaultInitBeta (c := smallConnectingNetwork.cap)
      (fun i ↦ by simp [smallConnectingNetwork_cap]),
    hNormStar, hRepStar, hPrimalHat, hDualHat, hGap,
    exists_pos_period_flowImbalance_pos_of_gap_on_stateGrid N 0 expRidgeBasis
      hRepStar hPrimalHat hDualHat hGap⟩

end Proposition1AndTheorem1Witnesses

end Papers.arxiv_2502_16830
