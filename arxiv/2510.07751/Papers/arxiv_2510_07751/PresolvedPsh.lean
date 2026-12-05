module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoze Li, Junhao Wu, Zhibin Deng,
   "Variable aggregation-based formulations for pumped storage hydro model in the day-ahead unit
   commitment problem", arXiv:2510.07751, https://arxiv.org/abs/2510.07751v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Merge
public import Papers.arxiv_2510_07751.StandardPsh

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Presolved Pumped Storage Hydro Formulation

Formalization of Section 3.2 (the presolved pumped storage hydro formulation via greedy interval
merging, strict separation of merged operating intervals, common-point compactness bound, MILP
indicator encoding, equivalence with the standard formulation under partial symmetric structure,
and day-ahead unit commitment coupling) of Li, Wu, and Deng (`arXiv:2510.07751`) in Lean with
standard axioms.

## Main declarations

- **Active unit modes and feasible load sets**: `Papers.arxiv_2510_07751.ActiveUnitModes`,
  `Papers.arxiv_2510_07751.card_activeUnitModes`,
  `Papers.arxiv_2510_07751.possiblePumpLoad`,
  `Papers.arxiv_2510_07751.possibleGenLoad`,
  `Papers.arxiv_2510_07751.pumpInterval`, `Papers.arxiv_2510_07751.genInterval`,
  `Papers.arxiv_2510_07751.possiblePumpLoad_iff_exists_subset`,
  `Papers.arxiv_2510_07751.possibleGenLoad_iff_exists_subset`.
- **Interval merging and compactness bounds**: `Papers.arxiv_2510_07751.rawPumpIntervals`,
  `Papers.arxiv_2510_07751.mergedPumpIntervals`,
  `Papers.arxiv_2510_07751.rawGenIntervals`,
  `Papers.arxiv_2510_07751.mergedGenIntervals`,
  `Papers.arxiv_2510_07751.mergedPumpIntervals_chain`,
  `Papers.arxiv_2510_07751.mergedGenIntervals_chain`,
  `Papers.arxiv_2510_07751.possiblePumpLoad_iff_mem_merged`,
  `Papers.arxiv_2510_07751.possibleGenLoad_iff_mem_merged`,
  `Papers.arxiv_2510_07751.length_mergedPumpIntervals_le`,
  `Papers.arxiv_2510_07751.length_mergedGenIntervals_le`,
  `Papers.arxiv_2510_07751.mem_pumpInterval_of_common_point`,
  `Papers.arxiv_2510_07751.length_mergedPumpIntervals_le_card_of_common_point`,
  `Papers.arxiv_2510_07751.mem_genInterval_of_common_point`,
  `Papers.arxiv_2510_07751.length_mergedGenIntervals_le_card_of_common_point`.
- **MILP indicator encoding and presolved PSH feasibility**:
  `Papers.arxiv_2510_07751.PresolvedPshVars`,
  `Papers.arxiv_2510_07751.PresolvedIntervalConstraint`,
  `Papers.arxiv_2510_07751.presolvedIntervalConstraint_iff`,
  `Papers.arxiv_2510_07751.presolvedIntervalConstraint_unique`,
  `Papers.arxiv_2510_07751.prevPresolvedPower`,
  `Papers.arxiv_2510_07751.IsPresolvedPshFeasible`.
- **Equivalence with the standard formulation and UC coupling**:
  `Papers.arxiv_2510_07751.exists_presolved_of_isStandardPshFeasible`,
  `Papers.arxiv_2510_07751.exists_standard_of_isPresolvedPshFeasible`,
  `Papers.arxiv_2510_07751.exists_presolved_iff_exists_standard`,
  `Papers.arxiv_2510_07751.IsPresolvedUcFeasible`,
  `Papers.arxiv_2510_07751.ucStandard_iff_ucPresolved`,
  `Papers.arxiv_2510_07751.ucStandard_objImage_eq_ucPresolved`.

## Source correspondence

- Section 3.2 (`\label{sec3}`, Subsection `A Formulation via Presolving`):
  - Active unit commitment modes (`\mathcal{U}^{\textrm{pump}}_{r,t}`,
    `\mathcal{U}^{\textrm{gen}}_{r,t}`) -> `ActiveUnitModes`, `card_activeUnitModes`.
  - Feasible aggregate pumping/generating load sets (`\mathcal{P}^{\textrm{pump}}_r`,
    `\mathcal{P}^{\textrm{gen}}_r`) -> `possiblePumpLoad`, `possibleGenLoad`,
    `pumpInterval`, `genInterval`, `possiblePumpLoad_iff_exists_subset`,
    `possibleGenLoad_iff_exists_subset`.
  - Algorithm 1 & Proposition 1 (greedy interval merging and strict separation) ->
    `rawPumpIntervals`, `mergedPumpIntervals`, `rawGenIntervals`, `mergedGenIntervals`,
    `mergedPumpIntervals_chain`, `mergedGenIntervals_chain`,
    `possiblePumpLoad_iff_mem_merged`, `possibleGenLoad_iff_mem_merged`,
    `length_mergedPumpIntervals_le`, `length_mergedGenIntervals_le`.
  - Common-point compactness bound -> `mem_pumpInterval_of_common_point`,
    `length_mergedPumpIntervals_le_card_of_common_point`, `mem_genInterval_of_common_point`,
    `length_mergedGenIntervals_le_card_of_common_point`.
  - MILP interval indicator constraints and presolved PSH formulation (`\mathcal{S}''_r`) ->
    `PresolvedPshVars`, `PresolvedIntervalConstraint`, `presolvedIntervalConstraint_iff`,
    `presolvedIntervalConstraint_unique`, `prevPresolvedPower`, `IsPresolvedPshFeasible`,
    `exists_presolved_of_isStandardPshFeasible`,
    `exists_standard_of_isPresolvedPshFeasible`, `exists_presolved_iff_exists_standard`.
  - Presolved Day-Ahead Unit Commitment problem -> `IsPresolvedUcFeasible`,
    `ucStandard_iff_ucPresolved`, `ucStandard_objImage_eq_ucPresolved`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_07751

/-! ### Active unit commitment modes and feasible aggregate load sets -/

/-- Nonempty subsets of PSH units in a reservoir, representing the `2 ^ |G| - 1` active
commitment patterns in pumping or generating mode. -/
abbrev ActiveUnitModes (G : Type*) :=
  { S : Finset G // S.Nonempty }

/-- There are `2 ^ |G| - 1` active unit commitment patterns on a finite unit set `G`. -/
theorem card_activeUnitModes {G : Type*} [Fintype G] :
    Fintype.card (ActiveUnitModes G) = 2 ^ Fintype.card G - 1 := by
  classical
  have hfilter :
      (Finset.univ : Finset (Finset G)).filter Finset.Nonempty =
        (Finset.univ : Finset (Finset G)).erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [Fintype.card_subtype, hfilter,
    Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset]

/-- Predicate asserting that `P` is a realizable total pumping load across `units` when at least
one PSH unit is active in pumping mode. -/
def possiblePumpLoad {G : Type*} [Fintype G] (units : G → PshUnit) (P : ℝ) : Prop :=
  ∃ u p : G → ℝ, P = ∑ g : G, p g ∧
    (∀ g, (units g).pPumpMin * u g ≤ p g ∧ p g ≤ (units g).pPumpMax * u g) ∧
    1 ≤ (∑ g : G, u g) ∧ ∀ g, IsBinaryVal (u g)

theorem possiblePumpLoad_def {G : Type*} [Fintype G] (units : G → PshUnit) (P : ℝ) :
    possiblePumpLoad units P ↔ ∃ u p : G → ℝ, P = ∑ g : G, p g ∧
      (∀ g, (units g).pPumpMin * u g ≤ p g ∧ p g ≤ (units g).pPumpMax * u g) ∧
      1 ≤ (∑ g : G, u g) ∧ ∀ g, IsBinaryVal (u g) := Iff.rfl

@[simp, grind =]
theorem possiblePumpLoad_iff {G : Type*} [Fintype G] (units : G → PshUnit) (P : ℝ) :
    possiblePumpLoad units P ↔ ∃ u p : G → ℝ, P = ∑ g : G, p g ∧
      (∀ g, (units g).pPumpMin * u g ≤ p g ∧ p g ≤ (units g).pPumpMax * u g) ∧
      1 ≤ (∑ g : G, u g) ∧ ∀ g, IsBinaryVal (u g) := Iff.rfl

/-- Predicate asserting that `P` is a realizable total generating power across `units` when at
least one PSH unit is active in generating mode. -/
def possibleGenLoad {G : Type*} [Fintype G] (units : G → PshUnit) (P : ℝ) : Prop :=
  ∃ u p : G → ℝ, P = ∑ g : G, p g ∧
    (∀ g, (units g).pGenMin * u g ≤ p g ∧ p g ≤ (units g).pGenMax * u g) ∧
    1 ≤ (∑ g : G, u g) ∧ ∀ g, IsBinaryVal (u g)

theorem possibleGenLoad_def {G : Type*} [Fintype G] (units : G → PshUnit) (P : ℝ) :
    possibleGenLoad units P ↔ ∃ u p : G → ℝ, P = ∑ g : G, p g ∧
      (∀ g, (units g).pGenMin * u g ≤ p g ∧ p g ≤ (units g).pGenMax * u g) ∧
      1 ≤ (∑ g : G, u g) ∧ ∀ g, IsBinaryVal (u g) := Iff.rfl

@[simp, grind =]
theorem possibleGenLoad_iff {G : Type*} [Fintype G] (units : G → PshUnit) (P : ℝ) :
    possibleGenLoad units P ↔ ∃ u p : G → ℝ, P = ∑ g : G, p g ∧
      (∀ g, (units g).pGenMin * u g ≤ p g ∧ p g ≤ (units g).pGenMax * u g) ∧
      1 ≤ (∑ g : G, u g) ∧ ∀ g, IsBinaryVal (u g) := Iff.rfl

/-- Closed pumping-power operating interval associated with an active subset `S` of PSH units. -/
def pumpInterval {G : Type*} (units : G → PshUnit) (S : Finset G) : Order.ClosedInterval ℝ :=
  ⟨∑ g ∈ S, (units g).pPumpMin, ∑ g ∈ S, (units g).pPumpMax⟩

@[simp]
theorem pumpInterval_lo {G : Type*} (units : G → PshUnit) (S : Finset G) :
    (pumpInterval units S).lo = ∑ g ∈ S, (units g).pPumpMin := rfl

@[simp]
theorem pumpInterval_hi {G : Type*} (units : G → PshUnit) (S : Finset G) :
    (pumpInterval units S).hi = ∑ g ∈ S, (units g).pPumpMax := rfl

/-- Closed generating-power operating interval associated with an active subset `S` of PSH
units. -/
def genInterval {G : Type*} (units : G → PshUnit) (S : Finset G) : Order.ClosedInterval ℝ :=
  ⟨∑ g ∈ S, (units g).pGenMin, ∑ g ∈ S, (units g).pGenMax⟩

@[simp]
theorem genInterval_lo {G : Type*} (units : G → PshUnit) (S : Finset G) :
    (genInterval units S).lo = ∑ g ∈ S, (units g).pGenMin := rfl

@[simp]
theorem genInterval_hi {G : Type*} (units : G → PshUnit) (S : Finset G) :
    (genInterval units S).hi = ∑ g ∈ S, (units g).pGenMax := rfl

private lemma possibleLoad_iff_exists_subset_aux {G : Type*} [Fintype G]
    (pMin pMax : G → ℝ) (hbounds : ∀ g, pMin g ≤ pMax g) (P : ℝ) :
    (∃ u p : G → ℝ, P = ∑ g : G, p g ∧
        (∀ g : G, pMin g * u g ≤ p g ∧ p g ≤ pMax g * u g) ∧
        1 ≤ (∑ g : G, u g) ∧ ∀ g : G, IsBinaryVal (u g)) ↔
      ∃ S : Finset G, S.Nonempty ∧
        P ∈ (⟨∑ g ∈ S, pMin g, ∑ g ∈ S, pMax g⟩ : Order.ClosedInterval ℝ).toSet := by
  classical
  constructor
  · rintro ⟨u, p, rfl, hp, hsum, hu⟩
    let S : Finset G := Finset.univ.filter fun g ↦ u g = 1
    have hu0 : ∀ g ∉ S, u g = 0 := fun g hgS ↦
      (isBinaryVal_iff.mp (hu g)).resolve_right (by simpa [S] using hgS)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : (∑ g : G, u g) = 0 :=
        Finset.sum_eq_zero fun g _ ↦ hu0 g (hempty ▸ Finset.notMem_empty g)
      linarith
    have hp_out : ∀ g ∉ S, p g = 0 := fun g hgS ↦ by
      have hpg := hp g
      rw [hu0 g hgS, mul_zero, mul_zero] at hpg
      exact le_antisymm hpg.2 hpg.1
    have hsum_eq : (∑ g : G, p g) = ∑ g ∈ S, p g :=
      (Finset.sum_subset (Finset.subset_univ S) fun g _ hgS ↦ hp_out g hgS).symm
    refine ⟨S, hS, Order.ClosedInterval.mem_toSet_iff.mpr ⟨?_, ?_⟩⟩ <;> rw [hsum_eq] <;>
      refine Finset.sum_le_sum fun g hgS ↦ ?_
    · simpa [(Finset.mem_filter.mp hgS).2] using (hp g).1
    · simpa [(Finset.mem_filter.mp hgS).2] using (hp g).2
  · rintro ⟨S, hS, hP⟩
    rw [Order.ClosedInterval.mem_toSet_iff] at hP
    obtain ⟨pS, hpS, hsumS⟩ := Order.exists_mem_Icc_sum_eq (fun g : S ↦ hbounds g.1)
      (by simpa [Finset.sum_attach] using hP.1) (by simpa [Finset.sum_attach] using hP.2)
    refine ⟨fun g ↦ if g ∈ S then 1 else 0, fun g ↦ if h : g ∈ S then pS ⟨g, h⟩ else 0,
      ?_, ?_, ?_, ?_⟩
    · rw [← hsumS, ← (Finset.sum_subset (Finset.subset_univ S)
        fun g _ hgS ↦ dite_eq_right hgS), ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [dite_eq_left g.2]
    · intro g; dsimp only; split_ifs with hgS
      · simpa using hpS ⟨g, hgS⟩
      · simp
    · have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
      simpa [Finset.sum_ite_mem] using hcard
    · intro g; dsimp only; split_ifs <;> simp

/-- Characterization of `possiblePumpLoad` as the union of operating intervals over all nonempty
subsets of PSH units. -/
theorem possiblePumpLoad_iff_exists_subset {G : Type*} [Fintype G] (units : G → PshUnit)
    (hbounds : ∀ g, (units g).pPumpMin ≤ (units g).pPumpMax) (P : ℝ) :
    possiblePumpLoad units P ↔
      ∃ S : Finset G, S.Nonempty ∧ P ∈ (pumpInterval units S).toSet := by
  rw [possiblePumpLoad_iff]
  exact possibleLoad_iff_exists_subset_aux
    (fun g ↦ (units g).pPumpMin) (fun g ↦ (units g).pPumpMax) hbounds P

/-- Characterization of `possibleGenLoad` as the union of operating intervals over all nonempty
subsets of PSH units. -/
theorem possibleGenLoad_iff_exists_subset {G : Type*} [Fintype G] (units : G → PshUnit)
    (hbounds : ∀ g, (units g).pGenMin ≤ (units g).pGenMax) (P : ℝ) :
    possibleGenLoad units P ↔
      ∃ S : Finset G, S.Nonempty ∧ P ∈ (genInterval units S).toSet := by
  rw [possibleGenLoad_iff]
  exact possibleLoad_iff_exists_subset_aux
    (fun g ↦ (units g).pGenMin) (fun g ↦ (units g).pGenMax) hbounds P

/-! ### Greedy interval merging and common-point compactness bound -/

/-- Unmerged list of closed pumping-power intervals over all active unit subsets. -/
noncomputable def rawPumpIntervals {G : Type*} [Fintype G] [DecidableEq G] (units : G → PshUnit) :
    List (Order.ClosedInterval ℝ) :=
  ((Finset.univ : Finset (Finset G)).erase ∅).toList.map (pumpInterval units)

/-- Merged list of strictly separated closed pumping-power intervals obtained by coalescing
overlapping or touching intervals in `rawPumpIntervals units`. -/
noncomputable def mergedPumpIntervals {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) : List (Order.ClosedInterval ℝ) :=
  Order.mergeIntervals (rawPumpIntervals units)

/-- Unmerged list of closed generating-power intervals over all active unit subsets. -/
noncomputable def rawGenIntervals {G : Type*} [Fintype G] [DecidableEq G] (units : G → PshUnit) :
    List (Order.ClosedInterval ℝ) :=
  ((Finset.univ : Finset (Finset G)).erase ∅).toList.map (genInterval units)

/-- Merged list of strictly separated closed generating-power intervals obtained by coalescing
overlapping or touching intervals in `rawGenIntervals units`. -/
noncomputable def mergedGenIntervals {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) : List (Order.ClosedInterval ℝ) :=
  Order.mergeIntervals (rawGenIntervals units)

private lemma isNonempty_mergeIntervals_map {G : Type*} [Fintype G] [DecidableEq G]
    (f : Finset G → Order.ClosedInterval ℝ) (hf : ∀ S : Finset G, (f S).IsNonempty) :
    ∀ I ∈ Order.mergeIntervals (((Finset.univ : Finset (Finset G)).erase ∅).toList.map f),
      I.IsNonempty := by
  intro I hI
  refine Order.isNonempty_of_mem_mergeIntervals (fun J hJ ↦ ?_) hI
  rcases List.mem_map.mp hJ with ⟨S, -, rfl⟩
  exact hf S

private lemma mem_mergeIntervals_map_iff {G : Type*} [Fintype G] [DecidableEq G]
    (f : Finset G → Order.ClosedInterval ℝ) (P : ℝ) :
    (∃ I ∈ Order.mergeIntervals (((Finset.univ : Finset (Finset G)).erase ∅).toList.map f),
        P ∈ I.toSet) ↔
      ∃ S : Finset G, S.Nonempty ∧ P ∈ (f S).toSet := by
  rw [Order.mem_mergeIntervals_iff_mem_input]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true,
    ← Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hP⟩ ↦ ⟨S, hS, hP⟩, fun ⟨S, hS, hP⟩ ↦ ⟨f S, ⟨S, hS, rfl⟩, hP⟩⟩

private lemma length_mergeIntervals_map_le_card_of_common_point {G : Type*} [Fintype G]
    [DecidableEq G] (pMin pMax : G → ℝ)
    (hcommon : ∃ pStar, ∀ g, pMin g ≤ pStar ∧ pStar ≤ pMax g) :
    (Order.mergeIntervals (((Finset.univ : Finset (Finset G)).erase ∅).toList.map
      (fun S : Finset G ↦ (⟨∑ g ∈ S, pMin g, ∑ g ∈ S, pMax g⟩ : Order.ClosedInterval ℝ)))).length ≤
      Fintype.card G := by
  classical
  rcases hcommon with ⟨pStar, hp⟩
  let H : Finset ℝ := (Finset.Icc 1 (Fintype.card G)).image fun k : ℕ ↦ (k : ℝ) * pStar
  refine (Order.length_mergeIntervals_le_of_hittingSet (H := H) fun I hI ↦ ?_).trans
    (Finset.card_image_le.trans (by simp))
  rcases List.mem_map.mp hI with ⟨S, hS, rfl⟩
  have hSne : S.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_toList.mp hS)).1
  have hconst : (∑ _g ∈ S, pStar) = (S.card : ℝ) * pStar := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨(S.card : ℝ) * pStar, Finset.mem_image.mpr ⟨S.card, Finset.mem_Icc.mpr
    ⟨hSne.card_pos, Finset.card_le_univ S⟩, rfl⟩, Order.ClosedInterval.mem_toSet_iff.mpr
    ⟨hconst ▸ Finset.sum_le_sum fun g _ ↦ (hp g).1,
      hconst ▸ Finset.sum_le_sum fun g _ ↦ (hp g).2⟩⟩

/-- Consecutive intervals in `mergedPumpIntervals units` are strictly separated (`A.hi < B.lo`). -/
theorem mergedPumpIntervals_chain {G : Type*} [Fintype G] [DecidableEq G] (units : G → PshUnit) :
    List.IsChain (fun A B ↦ A.hi < B.lo) (mergedPumpIntervals units) :=
  Order.chain_hi_lt_lo_mergeIntervals (rawPumpIntervals units)

/-- Any two elements of `mergedPumpIntervals units` at indices `i < j` are strictly separated. -/
theorem mergedPumpIntervals_getElem_hi_lt_lo {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) {i j : ℕ} (hi : i < (mergedPumpIntervals units).length)
    (hj : j < (mergedPumpIntervals units).length) (hij : i < j) :
    (mergedPumpIntervals units)[i].hi < (mergedPumpIntervals units)[j].lo :=
  Order.getElem_hi_lt_lo_mergeIntervals hi hj hij

/-- Intervals in `mergedPumpIntervals units` have pairwise disjoint underlying sets. -/
theorem mergedPumpIntervals_pairwise_disjoint {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) :
    (mergedPumpIntervals units).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) :=
  Order.pairwise_disjoint_mergeIntervals (rawPumpIntervals units)

/-- Every interval in `mergedPumpIntervals units` is nonempty when unit bounds are valid. -/
theorem mergedPumpIntervals_isNonempty {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) (hbounds : ∀ g, (units g).pPumpMin ≤ (units g).pPumpMax) :
    ∀ I ∈ mergedPumpIntervals units, I.IsNonempty :=
  isNonempty_mergeIntervals_map (pumpInterval units) fun S ↦ by
    rw [Order.ClosedInterval.isNonempty_iff, pumpInterval_lo, pumpInterval_hi]
    exact Finset.sum_le_sum fun g _ ↦ hbounds g

/-- Consecutive intervals in `mergedGenIntervals units` are strictly separated (`A.hi < B.lo`). -/
theorem mergedGenIntervals_chain {G : Type*} [Fintype G] [DecidableEq G] (units : G → PshUnit) :
    List.IsChain (fun A B ↦ A.hi < B.lo) (mergedGenIntervals units) :=
  Order.chain_hi_lt_lo_mergeIntervals (rawGenIntervals units)

/-- Any two elements of `mergedGenIntervals units` at indices `i < j` are strictly separated. -/
theorem mergedGenIntervals_getElem_hi_lt_lo {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) {i j : ℕ} (hi : i < (mergedGenIntervals units).length)
    (hj : j < (mergedGenIntervals units).length) (hij : i < j) :
    (mergedGenIntervals units)[i].hi < (mergedGenIntervals units)[j].lo :=
  Order.getElem_hi_lt_lo_mergeIntervals hi hj hij

/-- Intervals in `mergedGenIntervals units` have pairwise disjoint underlying sets. -/
theorem mergedGenIntervals_pairwise_disjoint {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) :
    (mergedGenIntervals units).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) :=
  Order.pairwise_disjoint_mergeIntervals (rawGenIntervals units)

/-- Every interval in `mergedGenIntervals units` is nonempty when unit bounds are valid. -/
theorem mergedGenIntervals_isNonempty {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) (hbounds : ∀ g, (units g).pGenMin ≤ (units g).pGenMax) :
    ∀ I ∈ mergedGenIntervals units, I.IsNonempty :=
  isNonempty_mergeIntervals_map (genInterval units) fun S ↦ by
    rw [Order.ClosedInterval.isNonempty_iff, genInterval_lo, genInterval_hi]
    exact Finset.sum_le_sum fun g _ ↦ hbounds g

/-- A pumping load `P` is realizable if and only if it belongs to some merged interval in
`mergedPumpIntervals units`. -/
theorem possiblePumpLoad_iff_mem_merged {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) (hbounds : ∀ g, (units g).pPumpMin ≤ (units g).pPumpMax) (P : ℝ) :
    possiblePumpLoad units P ↔ ∃ I ∈ mergedPumpIntervals units, P ∈ I.toSet := by
  rw [possiblePumpLoad_iff_exists_subset units hbounds P]
  exact (mem_mergeIntervals_map_iff (pumpInterval units) P).symm

/-- A generating power `P` is realizable if and only if it belongs to some merged interval in
`mergedGenIntervals units`. -/
theorem possibleGenLoad_iff_mem_merged {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) (hbounds : ∀ g, (units g).pGenMin ≤ (units g).pGenMax) (P : ℝ) :
    possibleGenLoad units P ↔ ∃ I ∈ mergedGenIntervals units, P ∈ I.toSet := by
  rw [possibleGenLoad_iff_exists_subset units hbounds P]
  exact (mem_mergeIntervals_map_iff (genInterval units) P).symm

/-- Worst-case upper bound: the number of merged pumping intervals is at most `2 ^ |G| - 1`. -/
theorem length_mergedPumpIntervals_le {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) :
    (mergedPumpIntervals units).length ≤ 2 ^ Fintype.card G - 1 := by
  refine (Order.length_mergeIntervals_le (rawPumpIntervals units)).trans_eq ?_
  rw [rawPumpIntervals, List.length_map, Finset.length_toList,
    Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset]

/-- Worst-case upper bound: the number of merged generating intervals is at most `2 ^ |G| - 1`. -/
theorem length_mergedGenIntervals_le {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit) :
    (mergedGenIntervals units).length ≤ 2 ^ Fintype.card G - 1 := by
  refine (Order.length_mergeIntervals_le (rawGenIntervals units)).trans_eq ?_
  rw [rawGenIntervals, List.length_map, Finset.length_toList,
    Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset]

/-- If `pStar` lies in every unit's pumping interval, then `(S.card : ℝ) * pStar` lies in
`pumpInterval units S`. -/
theorem mem_pumpInterval_of_common_point {G : Type*} (units : G → PshUnit) {pStar : ℝ}
    (hp : ∀ g, (units g).pPumpMin ≤ pStar ∧ pStar ≤ (units g).pPumpMax) (S : Finset G) :
    (S.card : ℝ) * pStar ∈ (pumpInterval units S).toSet := by
  rw [Order.ClosedInterval.mem_toSet_iff, pumpInterval_lo, pumpInterval_hi]
  have hconst : (∑ _g ∈ S, pStar) = (S.card : ℝ) * pStar := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hconst ▸ Finset.sum_le_sum fun g _ ↦ (hp g).1,
    hconst ▸ Finset.sum_le_sum fun g _ ↦ (hp g).2⟩

/-- Common-point compactness bound: if all units share a common pumping operating point `pStar`,
the number of merged pumping intervals is at most `|G|`. -/
theorem length_mergedPumpIntervals_le_card_of_common_point {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit)
    (hcommon : ∃ pStar, ∀ g, (units g).pPumpMin ≤ pStar ∧ pStar ≤ (units g).pPumpMax) :
    (mergedPumpIntervals units).length ≤ Fintype.card G :=
  length_mergeIntervals_map_le_card_of_common_point
    (fun g ↦ (units g).pPumpMin) (fun g ↦ (units g).pPumpMax) hcommon

/-- If `pStar` lies in every unit's generating interval, then `(S.card : ℝ) * pStar` lies in
`genInterval units S`. -/
theorem mem_genInterval_of_common_point {G : Type*} (units : G → PshUnit) {pStar : ℝ}
    (hp : ∀ g, (units g).pGenMin ≤ pStar ∧ pStar ≤ (units g).pGenMax) (S : Finset G) :
    (S.card : ℝ) * pStar ∈ (genInterval units S).toSet := by
  rw [Order.ClosedInterval.mem_toSet_iff, genInterval_lo, genInterval_hi]
  have hconst : (∑ _g ∈ S, pStar) = (S.card : ℝ) * pStar := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hconst ▸ Finset.sum_le_sum fun g _ ↦ (hp g).1,
    hconst ▸ Finset.sum_le_sum fun g _ ↦ (hp g).2⟩

/-- Common-point compactness bound: if all units share a common generating operating point `pStar`,
the number of merged generating intervals is at most `|G|`. -/
theorem length_mergedGenIntervals_le_card_of_common_point {G : Type*} [Fintype G] [DecidableEq G]
    (units : G → PshUnit)
    (hcommon : ∃ pStar, ∀ g, (units g).pGenMin ≤ pStar ∧ pStar ≤ (units g).pGenMax) :
    (mergedGenIntervals units).length ≤ Fintype.card G :=
  length_mergeIntervals_map_le_card_of_common_point
    (fun g ↦ (units g).pGenMin) (fun g ↦ (units g).pGenMax) hcommon

/-! ### MILP indicator encoding and presolved PSH feasibility -/

/-- Decision variables of the presolved PSH formulation over horizon `T` with `kPump` merged
pumping intervals and `kGen` merged generating intervals. -/
@[ext]
structure PresolvedPshVars (T kPump kGen : ℕ) where
  /-- Total generating power output [MW]. -/
  pGen : Fin T → ℝ
  /-- Total pumping power load [MW]. -/
  pPump : Fin T → ℝ
  /-- Disaggregated pumping power on each merged pumping interval [MW]. -/
  xPump : Fin T → Fin kPump → ℝ
  /-- Disaggregated generating power on each merged generating interval [MW]. -/
  xGen : Fin T → Fin kGen → ℝ
  /-- Binary selector for each merged pumping interval. -/
  zPump : Fin T → Fin kPump → ℝ
  /-- Binary selector for each merged generating interval. -/
  zGen : Fin T → Fin kGen → ℝ
  /-- Reservoir state of charge at period boundaries [MWh]. -/
  soc : Fin (T + 1) → ℝ
  /-- Binary plant-level generating-mode indicator. -/
  wGen : Fin T → ℝ
  /-- Binary plant-level pumping-mode indicator. -/
  wPump : Fin T → ℝ

/-- Mixed-integer linear indicator constraint encoding `P ∈ ⋃ I ∈ intervals, I.toSet` when
`w = 1` and `P = 0` when `w = 0`, using continuous disaggregation variables `x` and binary
interval selectors `z`. -/
def PresolvedIntervalConstraint (intervals : List (Order.ClosedInterval ℝ))
    (w P : ℝ) (x z : Fin intervals.length → ℝ) : Prop :=
  P = ∑ i, x i ∧ (∀ i, intervals[i].lo * z i ≤ x i ∧ x i ≤ intervals[i].hi * z i) ∧
    (∑ i, z i) = w ∧ (∀ i, IsBinaryVal (z i))

theorem presolvedIntervalConstraint_def (intervals : List (Order.ClosedInterval ℝ))
    (w P : ℝ) (x z : Fin intervals.length → ℝ) :
    PresolvedIntervalConstraint intervals w P x z ↔
      P = ∑ i, x i ∧ (∀ i, intervals[i].lo * z i ≤ x i ∧ x i ≤ intervals[i].hi * z i) ∧
        (∑ i, z i) = w ∧ (∀ i, IsBinaryVal (z i)) := Iff.rfl

@[simp, grind =]
theorem presolvedIntervalConstraint_eq (intervals : List (Order.ClosedInterval ℝ))
    (w P : ℝ) (x z : Fin intervals.length → ℝ) :
    PresolvedIntervalConstraint intervals w P x z ↔
      P = ∑ i, x i ∧ (∀ i, intervals[i].lo * z i ≤ x i ∧ x i ≤ intervals[i].hi * z i) ∧
        (∑ i, z i) = w ∧ (∀ i, IsBinaryVal (z i)) := Iff.rfl

private lemma presolvedIntervalConstraint_cases (intervals : List (Order.ClosedInterval ℝ))
    {w P : ℝ} {x z : Fin intervals.length → ℝ} (hw : IsBinaryVal w) :
    PresolvedIntervalConstraint intervals w P x z ↔
      (w = 0 ∧ P = 0 ∧ (∀ i, x i = 0) ∧ (∀ i, z i = 0)) ∨
        (w = 1 ∧ ∃ i : Fin intervals.length,
          P ∈ intervals[i].toSet ∧ x i = P ∧ z i = 1 ∧ (∀ j ≠ i, x j = 0 ∧ z j = 0)) := by
  classical
  constructor
  · rintro ⟨hP, hbounds, hsumz, hzbin⟩
    rcases isBinaryVal_iff.mp hw with rfl | rfl
    · have hz0 : ∀ i, z i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hzbin j).nonneg).mp hsumz i (Finset.mem_univ i)
      have hx0 : ∀ i, x i = 0 := fun i ↦ by
        have hi := hbounds i; rw [hz0 i, mul_zero, mul_zero] at hi; exact le_antisymm hi.2 hi.1
      exact Or.inl ⟨rfl, hP ▸ Finset.sum_eq_zero fun i _ ↦ hx0 i, hx0, hz0⟩
    · let S : Finset (Fin intervals.length) := Finset.univ.filter fun i ↦ z i = 1
      have hsumS : (∑ i ∈ S, z i) = ∑ i : Fin intervals.length, z i :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦
          (isBinaryVal_iff.mp (hzbin i)).resolve_right (by simpa [S] using hiS)
      have hcard_real : (S.card : ℝ) = 1 := by
        have hconst : (∑ _i ∈ S, (1 : ℝ)) = ∑ i ∈ S, z i :=
          Finset.sum_congr rfl fun i hiS ↦ (Finset.mem_filter.mp hiS).2.symm
        simpa [Finset.sum_const, nsmul_eq_mul, hsumS, hsumz] using hconst
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (Nat.cast_eq_one.mp hcard_real)
      have hzi₀ : z i₀ = 1 := by
        have hmem : i₀ ∈ S := hi₀ ▸ Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp hmem).2
      have hother : ∀ j ≠ i₀, x j = 0 ∧ z j = 0 := fun j hj ↦ by
        have hjS : j ∉ S := fun hmem ↦ hj (Finset.mem_singleton.mp (hi₀ ▸ hmem))
        have hzj : z j = 0 := (isBinaryVal_iff.mp (hzbin j)).resolve_right (by simpa [S] using hjS)
        have hxj := hbounds j; rw [hzj, mul_zero, mul_zero] at hxj
        exact ⟨le_antisymm hxj.2 hxj.1, hzj⟩
      have hxi₀ : P = x i₀ := hP ▸ Finset.sum_eq_single i₀ (fun j _ hj ↦ (hother j hj).1)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)
      have hmemP : P ∈ intervals[i₀].toSet :=
        Order.ClosedInterval.mem_toSet_iff.mpr (by simpa [hxi₀, hzi₀] using hbounds i₀)
      exact Or.inr ⟨rfl, i₀, hmemP, hxi₀.symm, hzi₀, hother⟩
  · rintro (⟨rfl, rfl, hx0, hz0⟩ | ⟨rfl, i₀, hmemP, hxi₀, hzi₀, hother⟩)
    · exact ⟨by simp [hx0], fun i ↦ by simp [hx0 i, hz0 i], by simp [hz0],
        fun i ↦ by rw [hz0 i]; exact isBinaryVal_zero⟩
    · rw [Order.ClosedInterval.mem_toSet_iff] at hmemP
      refine ⟨hxi₀.symm.trans (Finset.sum_eq_single i₀ (fun j _ hj ↦ (hother j hj).1)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)).symm, fun i ↦ ?_,
        (Finset.sum_eq_single i₀ (fun j _ hj ↦ (hother j hj).2)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)).trans hzi₀, fun i ↦ ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simpa [hxi₀, hzi₀] using hmemP
        · simp [(hother i hi).1, (hother i hi).2]
      · by_cases hi : i = i₀
        · subst hi; rw [hzi₀]; exact isBinaryVal_one
        · rw [(hother i hi).2]; exact isBinaryVal_zero

/-- MILP equivalence: for binary plant mode `w` and finite interval list `intervals`, there exist
disaggregation and selector variables `(x, z)` satisfying `PresolvedIntervalConstraint` if and
only if either `w = 0 ∧ P = 0` or `w = 1` and `P` belongs to at least one interval in `intervals`.
-/
theorem presolvedIntervalConstraint_iff (intervals : List (Order.ClosedInterval ℝ))
    {w P : ℝ} (hw : IsBinaryVal w) :
    (∃ x z : Fin intervals.length → ℝ, PresolvedIntervalConstraint intervals w P x z) ↔
      (w = 0 ∧ P = 0) ∨ (w = 1 ∧ ∃ I ∈ intervals, P ∈ I.toSet) := by
  simp_rw [presolvedIntervalConstraint_cases intervals hw]
  constructor
  · rintro ⟨x, z, ⟨rfl, rfl, -, -⟩ | ⟨rfl, i₀, hmem, -⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, intervals[i₀], List.getElem_mem i₀.isLt, hmem⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, I, hI, hmem⟩)
    · exact ⟨fun _ ↦ 0, fun _ ↦ 0, Or.inl ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hI
      let idx : Fin intervals.length := ⟨i₀, hi₀⟩
      refine ⟨fun j ↦ if j = idx then P else 0, fun j ↦ if j = idx then 1 else 0,
        Or.inr ⟨rfl, idx, hmem, ite_eq_left rfl, ite_eq_left rfl,
          fun j hj ↦ ⟨ite_eq_right hj, ite_eq_right hj⟩⟩⟩

/-- Uniqueness of `(x, z)` in `PresolvedIntervalConstraint` when `intervals` are pairwise
disjoint and `w` is binary. -/
theorem presolvedIntervalConstraint_unique (intervals : List (Order.ClosedInterval ℝ))
    (hdisj : intervals.Pairwise (fun A B ↦ Disjoint A.toSet B.toSet))
    {w P : ℝ} (hw : IsBinaryVal w) {x₁ z₁ x₂ z₂ : Fin intervals.length → ℝ}
    (h₁ : PresolvedIntervalConstraint intervals w P x₁ z₁)
    (h₂ : PresolvedIntervalConstraint intervals w P x₂ z₂) :
    x₁ = x₂ ∧ z₁ = z₂ := by
  rw [presolvedIntervalConstraint_cases intervals hw] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl, hx₁, hz₁⟩ | ⟨rfl, i₁, hmem₁, hxi₁, hzi₁, hother₁⟩ <;>
    rcases h₂ with ⟨h01, -, hx₂, hz₂⟩ | ⟨h10, i₂, hmem₂, hxi₂, hzi₂, hother₂⟩
  · exact ⟨funext fun i ↦ (hx₁ i).trans (hx₂ i).symm, funext fun i ↦ (hz₁ i).trans (hz₂ i).symm⟩
  · norm_num at h10
  · norm_num at h01
  · have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hp := List.pairwise_iff_getElem.mp hdisj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Set.disjoint_left.mp (hp i₁.val i₂.val i₁.isLt i₂.isLt hlt) hmem₁ hmem₂
      · exact Set.disjoint_left.mp (hp i₂.val i₁.val i₂.isLt i₁.isLt hgt) hmem₂ hmem₁
    subst hi_eq
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩ <;> by_cases hj : j = i₁
    · subst hj; exact hxi₁.trans hxi₂.symm
    · exact (hother₁ j hj).1.trans (hother₂ j hj).1.symm
    · subst hj; exact hzi₁.trans hzi₂.symm
    · exact (hother₁ j hj).2.trans (hother₂ j hj).2.symm

/-- Previous-period aggregated power of a presolved PSH plant, returning `pInit` at period `0`
and `p k` at period `k + 1`. -/
def prevPresolvedPower {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) (t : Fin T) : ℝ :=
  match t with
  | ⟨0, _⟩ => pInit
  | ⟨k + 1, hk⟩ => p ⟨k, Nat.lt_of_succ_lt hk⟩

theorem prevPresolvedPower_def {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) (t : Fin T) :
    prevPresolvedPower pInit p t =
      match t with | ⟨0, _⟩ => pInit | ⟨k + 1, hk⟩ => p ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

@[simp]
theorem prevPresolvedPower_zero {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) (h : 0 < T) :
    prevPresolvedPower pInit p ⟨0, h⟩ = pInit := rfl

@[simp]
theorem prevPresolvedPower_zero_eq {n : ℕ} (pInit : ℝ) (p : Fin (n + 1) → ℝ) :
    prevPresolvedPower pInit p 0 = pInit := rfl

@[simp]
theorem prevPresolvedPower_succ {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) {k : ℕ}
    (hk : k + 1 < T) :
    prevPresolvedPower pInit p ⟨k + 1, hk⟩ = p ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

section PresolvedFeasibility
variable {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ} (units : G → PshUnit)
  (res : Reservoir) (pGenInit pPumpInit : ℝ)
  (sol : PresolvedPshVars T (mergedPumpIntervals units).length
    (mergedGenIntervals units).length)

/-- Feasibility of `sol` in the presolved PSH formulation: interval indicator constraints for
aggregated pumping and generating power, plant-level mode exclusivity, SOC state recursion,
initial/final SOC conditions, tightened SOC limits, and binary plant modes. -/
def IsPresolvedPshFeasible : Prop :=
  (∀ t : Fin T, PresolvedIntervalConstraint (mergedPumpIntervals units)
      (sol.wPump t) (sol.pPump t) (sol.xPump t) (sol.zPump t)) ∧
    (∀ t : Fin T, PresolvedIntervalConstraint (mergedGenIntervals units)
      (sol.wGen t) (sol.pGen t) (sol.xGen t) (sol.zGen t)) ∧
    (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      ((∑ g : G, (units g).alpha) / (Fintype.card G : ℝ)) *
        prevPresolvedPower pPumpInit sol.pPump t -
      ((∑ g : G, (units g).beta) / (Fintype.card G : ℝ)) *
        prevPresolvedPower pGenInit sol.pGen t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
        ((∑ g : G, (units g).alpha) / (Fintype.card G : ℝ)) *
          prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        ((∑ g : G, (units g).beta) / (Fintype.card G : ℝ)) *
          prevPresolvedPower pGenInit sol.pGen t) ∧
    (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧ (∀ t : Fin T, IsBinaryVal (sol.wPump t))

theorem isPresolvedPshFeasible_def :
    IsPresolvedPshFeasible units res pGenInit pPumpInit sol ↔
      (∀ t, PresolvedIntervalConstraint (mergedPumpIntervals units)
          (sol.wPump t) (sol.pPump t) (sol.xPump t) (sol.zPump t)) ∧
        (∀ t, PresolvedIntervalConstraint (mergedGenIntervals units)
          (sol.wGen t) (sol.pGen t) (sol.xGen t) (sol.zGen t)) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ((∑ g : G, (units g).alpha) / (Fintype.card G : ℝ)) *
            prevPresolvedPower pPumpInit sol.pPump t -
          ((∑ g : G, (units g).beta) / (Fintype.card G : ℝ)) *
            prevPresolvedPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
            ((∑ g : G, (units g).alpha) / (Fintype.card G : ℝ)) *
              prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            ((∑ g : G, (units g).beta) / (Fintype.card G : ℝ)) *
              prevPresolvedPower pGenInit sol.pGen t) ∧
        (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t)) := Iff.rfl

@[simp, grind =]
theorem isPresolvedPshFeasible_iff :
    IsPresolvedPshFeasible units res pGenInit pPumpInit sol ↔
      (∀ t, PresolvedIntervalConstraint (mergedPumpIntervals units)
          (sol.wPump t) (sol.pPump t) (sol.xPump t) (sol.zPump t)) ∧
        (∀ t, PresolvedIntervalConstraint (mergedGenIntervals units)
          (sol.wGen t) (sol.pGen t) (sol.xGen t) (sol.zGen t)) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ((∑ g : G, (units g).alpha) / (Fintype.card G : ℝ)) *
            prevPresolvedPower pPumpInit sol.pPump t -
          ((∑ g : G, (units g).beta) / (Fintype.card G : ℝ)) *
            prevPresolvedPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
            ((∑ g : G, (units g).alpha) / (Fintype.card G : ℝ)) *
              prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            ((∑ g : G, (units g).beta) / (Fintype.card G : ℝ)) *
              prevPresolvedPower pGenInit sol.pGen t) ∧
        (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t)) := Iff.rfl

end PresolvedFeasibility

/-! ### Equivalence with the standard formulation and day-ahead UC coupling -/

private lemma sum_weighted_prevUnitPower_eq {G : Type*} [Fintype G] {T : ℕ}
    {w : G → ℝ} {c : ℝ} (hw : ∀ g, w g = c) (pInit : G → ℝ) (p : G → Fin T → ℝ) (t : Fin T) :
    (∑ g : G, w g * prevUnitPower pInit p g t) =
      ((∑ g : G, w g) / (Fintype.card G : ℝ)) *
        prevPresolvedPower (∑ g : G, pInit g) (fun s ↦ ∑ g : G, p g s) t := by
  by_cases hG : Nonempty G
  · have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have havg : ((∑ g : G, w g) / (Fintype.card G : ℝ)) = c := by
      have hconst : (∑ g : G, w g) = (Fintype.card G : ℝ) * c := by
        rw [Finset.sum_congr rfl fun g _ ↦ hw g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hconst, mul_div_cancel_left₀ c hcard]
    have hsum : (∑ g : G, w g * prevUnitPower pInit p g t) =
        c * ∑ g : G, prevUnitPower pInit p g t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [hw g]
    rw [havg, hsum]
    congr 1
    rcases t with ⟨k, hk⟩
    cases k with
    | zero => simp [prevUnitPower_zero, prevPresolvedPower_zero]
    | succ k => simp [prevUnitPower_succ, prevPresolvedPower_succ]
  · rw [not_nonempty_iff] at hG
    simp

private lemma exists_interval_sol_of_mode {G : Type*} [Fintype G]
    (pMin pMax : G → ℝ) (intervals : List (Order.ClosedInterval ℝ))
    (hmem_iff : ∀ P : ℝ, (∃ u p : G → ℝ, P = ∑ g : G, p g ∧
      (∀ g : G, pMin g * u g ≤ p g ∧ p g ≤ pMax g * u g) ∧
      1 ≤ (∑ g : G, u g) ∧ ∀ g : G, IsBinaryVal (u g)) ↔ ∃ I ∈ intervals, P ∈ I.toSet)
    (u p : G → ℝ) (hp : ∀ g : G, pMin g * u g ≤ p g ∧ p g ≤ pMax g * u g)
    (hu : ∀ g : G, IsBinaryVal (u g)) :
    ∃ x z : Fin intervals.length → ℝ,
      PresolvedIntervalConstraint intervals (if ∃ g : G, u g = 1 then 1 else 0)
        (∑ g : G, p g) x z := by
  classical
  have hwbin : IsBinaryVal (if ∃ g : G, u g = 1 then 1 else 0) := by split_ifs <;> simp
  rw [presolvedIntervalConstraint_iff intervals hwbin]
  split_ifs with hex
  · refine Or.inr ⟨rfl, (hmem_iff (∑ g : G, p g)).mp ⟨u, p, rfl, hp, ?_, hu⟩⟩
    rcases hex with ⟨g₀, hg₀⟩
    have hle : u g₀ ≤ ∑ g : G, u g :=
      Finset.single_le_sum (fun g _ ↦ (hu g).nonneg) (Finset.mem_univ g₀)
    linarith
  · refine Or.inl ⟨rfl, Finset.sum_eq_zero fun g _ ↦ ?_⟩
    have hu0 : u g = 0 := (isBinaryVal_iff.mp (hu g)).resolve_right fun h1 ↦ hex ⟨g, h1⟩
    have hpg := hp g
    rw [hu0, mul_zero, mul_zero] at hpg
    exact le_antisymm hpg.2 hpg.1

/-- Forward equivalence: every feasible standard PSH trajectory projects to a feasible presolved
PSH trajectory preserving aggregated powers and reservoir state-of-charge. -/
theorem exists_presolved_of_isStandardPshFeasible
    {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {alpha beta : ℝ} (hsymm : ∀ g, (units g).alpha = alpha ∧ (units g).beta = beta)
    (hbounds : ∀ g, (units g).pGenMin ≤ (units g).pGenMax ∧
      (units g).pPumpMin ≤ (units g).pPumpMax)
    {sol : StandardPshVars G T}
    (h : IsStandardPshFeasible units res pGenInit pPumpInit sol) :
    ∃ presol : PresolvedPshVars T (mergedPumpIntervals units).length
        (mergedGenIntervals units).length,
      IsPresolvedPshFeasible units res (∑ g : G, pGenInit g) (∑ g : G, pPumpInit g) presol ∧
        (∀ t : Fin T, presol.pGen t = ∑ g : G, sol.pGen g t) ∧
        (∀ t : Fin T, presol.pPump t = ∑ g : G, sol.pPump g t) ∧
        presol.soc = sol.soc := by
  classical
  rw [isStandardPshFeasible_iff] at h
  rcases h with
    ⟨_, hpGen, hpPump, hwExcl, huLe, hrec, hinitEnd, htight, huGenBin, huPumpBin, _, hwGenBin,
      hwPumpBin⟩
  have hpumpEx : ∀ t : Fin T, ∃ x z : Fin (mergedPumpIntervals units).length → ℝ,
      PresolvedIntervalConstraint (mergedPumpIntervals units)
        (if ∃ g : G, sol.uPump g t = 1 then 1 else 0) (∑ g : G, sol.pPump g t) x z := fun t ↦
    exists_interval_sol_of_mode (fun g ↦ (units g).pPumpMin) (fun g ↦ (units g).pPumpMax)
      (mergedPumpIntervals units)
      (fun P ↦ (possiblePumpLoad_iff units P).symm.trans
        (possiblePumpLoad_iff_mem_merged units (fun g ↦ (hbounds g).2) P))
      (fun g ↦ sol.uPump g t) (fun g ↦ sol.pPump g t) (fun g ↦ hpPump g t)
      (fun g ↦ huPumpBin g t)
  have hgenEx : ∀ t : Fin T, ∃ x z : Fin (mergedGenIntervals units).length → ℝ,
      PresolvedIntervalConstraint (mergedGenIntervals units)
        (if ∃ g : G, sol.uGen g t = 1 then 1 else 0) (∑ g : G, sol.pGen g t) x z := fun t ↦
    exists_interval_sol_of_mode (fun g ↦ (units g).pGenMin) (fun g ↦ (units g).pGenMax)
      (mergedGenIntervals units)
      (fun P ↦ (possibleGenLoad_iff units P).symm.trans
        (possibleGenLoad_iff_mem_merged units (fun g ↦ (hbounds g).1) P))
      (fun g ↦ sol.uGen g t) (fun g ↦ sol.pGen g t) (fun g ↦ hpGen g t) (fun g ↦ huGenBin g t)
  let presol : PresolvedPshVars T (mergedPumpIntervals units).length
      (mergedGenIntervals units).length :=
    { pGen := fun t ↦ ∑ g : G, sol.pGen g t, pPump := fun t ↦ ∑ g : G, sol.pPump g t
      xPump := fun t ↦ Classical.choose (hpumpEx t), xGen := fun t ↦ Classical.choose (hgenEx t)
      zPump := fun t ↦ Classical.choose (Classical.choose_spec (hpumpEx t))
      zGen := fun t ↦ Classical.choose (Classical.choose_spec (hgenEx t)), soc := sol.soc
      wGen := fun t ↦ if ∃ g : G, sol.uGen g t = 1 then 1 else 0
      wPump := fun t ↦ if ∃ g : G, sol.uPump g t = 1 then 1 else 0 }
  refine ⟨presol, ?_, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩
  rw [isPresolvedPshFeasible_iff]
  refine ⟨fun t ↦ Classical.choose_spec (Classical.choose_spec (hpumpEx t)),
    fun t ↦ Classical.choose_spec (Classical.choose_spec (hgenEx t)),
    fun t ↦ ?_, fun t ↦ ?_, hinitEnd, fun t ↦ ?_,
    fun t ↦ by dsimp only [presol]; split_ifs <;> simp,
    fun t ↦ by dsimp only [presol]; split_ifs <;> simp⟩
  · dsimp only [presol]
    split_ifs with hp hg
    · rcases hp with ⟨g₁, hg₁⟩; rcases hg with ⟨g₂, hg₂⟩
      have hwp1 : sol.wPump t = 1 := le_antisymm (hwPumpBin t).le_one (hg₁ ▸ (huLe g₁ t).1)
      have hwg1 : sol.wGen t = 1 := le_antisymm (hwGenBin t).le_one (hg₂ ▸ (huLe g₂ t).2)
      linarith [hwExcl t]
    · norm_num
    · norm_num
    · norm_num
  · have hα := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).1) pPumpInit sol.pPump t
    have hβ := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).2) pGenInit sol.pGen t
    simpa [presol, hα, hβ] using hrec t
  · have hα := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).1) pPumpInit sol.pPump t
    have hβ := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).2) pGenInit sol.pGen t
    simpa [presol, hα, hβ] using htight t

private lemma exists_unit_mode_of_constraint {G : Type*} [Fintype G]
    (pMin pMax : G → ℝ) (intervals : List (Order.ClosedInterval ℝ))
    (hmem_iff : ∀ P : ℝ, (∃ u p : G → ℝ, P = ∑ g : G, p g ∧
      (∀ g : G, pMin g * u g ≤ p g ∧ p g ≤ pMax g * u g) ∧
      1 ≤ (∑ g : G, u g) ∧ ∀ g : G, IsBinaryVal (u g)) ↔ ∃ I ∈ intervals, P ∈ I.toSet)
    {w P : ℝ} {x z : Fin intervals.length → ℝ} (hw : IsBinaryVal w)
    (hc : PresolvedIntervalConstraint intervals w P x z) :
    ∃ u p : G → ℝ, P = ∑ g : G, p g ∧
      (∀ g : G, pMin g * u g ≤ p g ∧ p g ≤ pMax g * u g) ∧
      (∀ g : G, u g ≤ w) ∧ ∀ g : G, IsBinaryVal (u g) := by
  have hex : ∃ x' z', PresolvedIntervalConstraint intervals w P x' z' := ⟨x, z, hc⟩
  rw [presolvedIntervalConstraint_iff intervals hw] at hex
  rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, I, hI, hmem⟩
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, fun _ ↦ by simp, fun _ ↦ le_rfl,
      fun _ ↦ isBinaryVal_zero⟩
  · rcases (hmem_iff P).mpr ⟨I, hI, hmem⟩ with ⟨u, p, hsum, hpb, _, hub⟩
    exact ⟨u, p, hsum, hpb, fun g ↦ (hub g).le_one, hub⟩

/-- Backward disaggregation with prescribed unit initial powers: any feasible presolved PSH
trajectory whose initial powers equal `∑ g, pGenInit g` and `∑ g, pPumpInit g` lifts to a
feasible standard PSH trajectory with those exact unit initial powers. -/
theorem exists_standard_of_isPresolvedPshFeasible_of_sum
    {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} (pGenInit pPumpInit : G → ℝ)
    {alpha beta : ℝ} (hsymm : ∀ g, (units g).alpha = alpha ∧ (units g).beta = beta)
    (hbounds : ∀ g, (units g).pGenMin ≤ (units g).pGenMax ∧
      (units g).pPumpMin ≤ (units g).pPumpMax)
    {presol : PresolvedPshVars T (mergedPumpIntervals units).length
      (mergedGenIntervals units).length}
    (h : IsPresolvedPshFeasible units res (∑ g : G, pGenInit g) (∑ g : G, pPumpInit g) presol) :
    ∃ sol : StandardPshVars G T,
      IsStandardPshFeasible units res pGenInit pPumpInit sol ∧
        (∀ t : Fin T, ∑ g : G, sol.pGen g t = presol.pGen t) ∧
        (∀ t : Fin T, ∑ g : G, sol.pPump g t = presol.pPump t) ∧
        sol.soc = presol.soc := by
  classical
  rw [isPresolvedPshFeasible_iff] at h
  rcases h with ⟨hcPump, hcGen, hwExcl, hrec, hinitEnd, htight, hwGenBin, hwPumpBin⟩
  have hpumpUnit : ∀ t : Fin T, ∃ u p : G → ℝ, presol.pPump t = ∑ g : G, p g ∧
      (∀ g : G, (units g).pPumpMin * u g ≤ p g ∧ p g ≤ (units g).pPumpMax * u g) ∧
      (∀ g : G, u g ≤ presol.wPump t) ∧ ∀ g : G, IsBinaryVal (u g) := fun t ↦
    exists_unit_mode_of_constraint (fun g ↦ (units g).pPumpMin) (fun g ↦ (units g).pPumpMax)
      (mergedPumpIntervals units)
      (fun P ↦ (possiblePumpLoad_iff units P).symm.trans
        (possiblePumpLoad_iff_mem_merged units (fun g ↦ (hbounds g).2) P))
      (hwPumpBin t) (hcPump t)
  have hgenUnit : ∀ t : Fin T, ∃ u p : G → ℝ, presol.pGen t = ∑ g : G, p g ∧
      (∀ g : G, (units g).pGenMin * u g ≤ p g ∧ p g ≤ (units g).pGenMax * u g) ∧
      (∀ g : G, u g ≤ presol.wGen t) ∧ ∀ g : G, IsBinaryVal (u g) := fun t ↦
    exists_unit_mode_of_constraint (fun g ↦ (units g).pGenMin) (fun g ↦ (units g).pGenMax)
      (mergedGenIntervals units)
      (fun P ↦ (possibleGenLoad_iff units P).symm.trans
        (possibleGenLoad_iff_mem_merged units (fun g ↦ (hbounds g).1) P))
      (hwGenBin t) (hcGen t)
  let uG : G → Fin T → ℝ := fun g t ↦ Classical.choose (hgenUnit t) g
  let pG : G → Fin T → ℝ := fun g t ↦ Classical.choose (Classical.choose_spec (hgenUnit t)) g
  let uP : G → Fin T → ℝ := fun g t ↦ Classical.choose (hpumpUnit t) g
  let pP : G → Fin T → ℝ := fun g t ↦ Classical.choose (Classical.choose_spec (hpumpUnit t)) g
  let sol : StandardPshVars G T :=
    { uGen := uG, uPump := uP, uOff := fun g t ↦ 1 - uG g t - uP g t, pGen := pG, pPump := pP,
      soc := presol.soc, wGen := presol.wGen, wPump := presol.wPump }
  have hpG_sum : ∀ t : Fin T, (∑ g : G, sol.pGen g t) = presol.pGen t :=
    fun t ↦ (Classical.choose_spec (Classical.choose_spec (hgenUnit t))).1.symm
  have hpP_sum : ∀ t : Fin T, (∑ g : G, sol.pPump g t) = presol.pPump t :=
    fun t ↦ (Classical.choose_spec (Classical.choose_spec (hpumpUnit t))).1.symm
  refine ⟨sol, ?_, hpG_sum, hpP_sum, rfl⟩
  rw [isStandardPshFeasible_iff]
  have huG_spec : ∀ g t, (units g).pGenMin * uG g t ≤ pG g t ∧
      pG g t ≤ (units g).pGenMax * uG g t ∧ uG g t ≤ presol.wGen t ∧ IsBinaryVal (uG g t) :=
    fun g t ↦ let hs := (Classical.choose_spec (Classical.choose_spec (hgenUnit t))).2
      ⟨(hs.1 g).1, (hs.1 g).2, hs.2.1 g, hs.2.2 g⟩
  have huP_spec : ∀ g t, (units g).pPumpMin * uP g t ≤ pP g t ∧
      pP g t ≤ (units g).pPumpMax * uP g t ∧ uP g t ≤ presol.wPump t ∧ IsBinaryVal (uP g t) :=
    fun g t ↦ let hs := (Classical.choose_spec (Classical.choose_spec (hpumpUnit t))).2
      ⟨(hs.1 g).1, (hs.1 g).2, hs.2.1 g, hs.2.2 g⟩
  refine ⟨fun _ _ ↦ by dsimp only [sol]; ring,
    fun g t ↦ ⟨(huG_spec g t).1, (huG_spec g t).2.1⟩,
    fun g t ↦ ⟨(huP_spec g t).1, (huP_spec g t).2.1⟩, hwExcl,
    fun g t ↦ ⟨(huP_spec g t).2.2.1, (huG_spec g t).2.2.1⟩,
    fun t ↦ ?_, hinitEnd, fun t ↦ ?_,
    fun g t ↦ (huG_spec g t).2.2.2, fun g t ↦ (huP_spec g t).2.2.2,
    fun g t ↦ ?_, hwGenBin, hwPumpBin⟩
  · have hα := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).1) pPumpInit sol.pPump t
    have hβ := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).2) pGenInit sol.pGen t
    simp_rw [hpP_sum, hpG_sum] at hα hβ
    simpa [sol, hα, hβ] using hrec t
  · have hα := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).1) pPumpInit sol.pPump t
    have hβ := sum_weighted_prevUnitPower_eq (fun g ↦ (hsymm g).2) pGenInit sol.pGen t
    simp_rw [hpP_sum, hpG_sum] at hα hβ
    simpa [sol, hα, hβ] using htight t
  · dsimp only [sol]
    rcases isBinaryVal_iff.mp (huG_spec g t).2.2.2 with hG0 | hG1 <;>
      rcases isBinaryVal_iff.mp (huP_spec g t).2.2.2 with hP0 | hP1
    · rw [hG0, hP0]; norm_num
    · rw [hG0, hP1]; norm_num
    · rw [hG1, hP0]; norm_num
    · exfalso; linarith [(huG_spec g t).2.2.1, (huP_spec g t).2.2.1, hwExcl t]

/-- Backward disaggregation: every feasible presolved PSH trajectory lifts to a feasible standard
PSH trajectory for suitable unit initial powers, preserving aggregated powers and SOC. -/
theorem exists_standard_of_isPresolvedPshFeasible
    {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} {pGenInit pPumpInit : ℝ}
    {alpha beta : ℝ} (hsymm : ∀ g, (units g).alpha = alpha ∧ (units g).beta = beta)
    (hbounds : ∀ g, (units g).pGenMin ≤ (units g).pGenMax ∧
      (units g).pPumpMin ≤ (units g).pPumpMax)
    {presol : PresolvedPshVars T (mergedPumpIntervals units).length
      (mergedGenIntervals units).length}
    (h : IsPresolvedPshFeasible units res pGenInit pPumpInit presol) :
    ∃ (pGenInitUnit pPumpInitUnit : G → ℝ) (sol : StandardPshVars G T),
      IsStandardPshFeasible units res pGenInitUnit pPumpInitUnit sol ∧
        (∀ t : Fin T, ∑ g : G, sol.pGen g t = presol.pGen t) ∧
        (∀ t : Fin T, ∑ g : G, sol.pPump g t = presol.pPump t) ∧
        sol.soc = presol.soc := by
  classical
  by_cases hG : Nonempty G
  · obtain ⟨g₀⟩ := hG
    let pGenInitUnit : G → ℝ := fun g ↦ if g = g₀ then pGenInit else 0
    let pPumpInitUnit : G → ℝ := fun g ↦ if g = g₀ then pPumpInit else 0
    rw [← (by simp [pGenInitUnit] : (∑ g : G, pGenInitUnit g) = pGenInit),
      ← (by simp [pPumpInitUnit] : (∑ g : G, pPumpInitUnit g) = pPumpInit)] at h
    obtain ⟨sol, hstd, hpG, hpP, hsoc⟩ :=
      exists_standard_of_isPresolvedPshFeasible_of_sum pGenInitUnit pPumpInitUnit hsymm hbounds h
    exact ⟨pGenInitUnit, pPumpInitUnit, sol, hstd, hpG, hpP, hsoc⟩
  · rw [not_nonempty_iff] at hG
    let pGenInitUnit : G → ℝ := fun g ↦ IsEmpty.elim hG g
    let pPumpInitUnit : G → ℝ := fun g ↦ IsEmpty.elim hG g
    have hpres0 : IsPresolvedPshFeasible units res (∑ g : G, pGenInitUnit g)
        (∑ g : G, pPumpInitUnit g) presol := by
      rw [isPresolvedPshFeasible_iff] at h ⊢
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, h3, fun t ↦ by simpa using h4 t, h5, fun t ↦ by simpa using h6 t, h7, h8⟩
    obtain ⟨sol, hstd, hpG, hpP, hsoc⟩ :=
      exists_standard_of_isPresolvedPshFeasible_of_sum pGenInitUnit pPumpInitUnit hsymm hbounds
        hpres0
    exact ⟨pGenInitUnit, pPumpInitUnit, sol, hstd, hpG, hpP, hsoc⟩

/-- Equivalence of feasibility between the presolved and standard PSH formulations under partial
symmetric structure and valid operating bounds. -/
theorem exists_presolved_iff_exists_standard
    {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} (pGenInit pPumpInit : G → ℝ)
    {alpha beta : ℝ} (hsymm : ∀ g, (units g).alpha = alpha ∧ (units g).beta = beta)
    (hbounds : ∀ g, (units g).pGenMin ≤ (units g).pGenMax ∧
      (units g).pPumpMin ≤ (units g).pPumpMax) :
    (∃ presol : PresolvedPshVars T (mergedPumpIntervals units).length
        (mergedGenIntervals units).length,
      IsPresolvedPshFeasible units res (∑ g : G, pGenInit g) (∑ g : G, pPumpInit g) presol) ↔
    (∃ sol : StandardPshVars G T,
      IsStandardPshFeasible units res pGenInit pPumpInit sol) :=
  ⟨fun ⟨_, h⟩ ↦ let ⟨sol, hstd, _⟩ :=
      exists_standard_of_isPresolvedPshFeasible_of_sum pGenInit pPumpInit hsymm hbounds h
    ⟨sol, hstd⟩,
   fun ⟨_, h⟩ ↦ let ⟨presol, hpres, _⟩ :=
      exists_presolved_of_isStandardPshFeasible hsymm hbounds h
    ⟨presol, hpres⟩⟩

section PresolvedUc
variable {GTherm R : Type*} [Fintype GTherm] [Fintype R]
  {G : R → Type*} [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]
  {T : ℕ} (thermalUnits : GTherm → ThermalUnit) (pshUnits : ∀ r, G r → PshUnit)
  (reservoirs : R → Reservoir) (pGenInit pPumpInit : R → ℝ) (demand : Fin T → ℝ)
  (thermalSol : GTherm → ThermalUnitVars T)
  (pshSol : ∀ r, PresolvedPshVars T (mergedPumpIntervals (pshUnits r)).length
    (mergedGenIntervals (pshUnits r)).length)

/-- System-wide feasibility of the day-ahead unit commitment problem with presolved PSH plants:
system power balance at every period, reservoir-by-reservoir presolved PSH feasibility, and
unit-by-unit 3-bin thermal feasibility. -/
def IsPresolvedUcFeasible : Prop :=
  (∀ t : Fin T, (∑ g : GTherm, (thermalSol g).q t) +
      (∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t)) = demand t) ∧
    (∀ r : R,
      IsPresolvedPshFeasible (pshUnits r) (reservoirs r) (pGenInit r) (pPumpInit r) (pshSol r)) ∧
    (∀ g : GTherm, IsThermalUnitFeasible (thermalUnits g) (thermalSol g))

theorem isPresolvedUcFeasible_def :
    IsPresolvedUcFeasible thermalUnits pshUnits reservoirs pGenInit pPumpInit demand thermalSol
      pshSol ↔
      (∀ t, (∑ g : GTherm, (thermalSol g).q t) +
          (∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t)) = demand t) ∧
        (∀ r, IsPresolvedPshFeasible (pshUnits r) (reservoirs r) (pGenInit r) (pPumpInit r)
          (pshSol r)) ∧
        (∀ g, IsThermalUnitFeasible (thermalUnits g) (thermalSol g)) := Iff.rfl

@[simp, grind =]
theorem isPresolvedUcFeasible_iff :
    IsPresolvedUcFeasible thermalUnits pshUnits reservoirs pGenInit pPumpInit demand thermalSol
      pshSol ↔
      (∀ t, (∑ g : GTherm, (thermalSol g).q t) +
          (∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t)) = demand t) ∧
        (∀ r, IsPresolvedPshFeasible (pshUnits r) (reservoirs r) (pGenInit r) (pPumpInit r)
          (pshSol r)) ∧
        (∀ g, IsThermalUnitFeasible (thermalUnits g) (thermalSol g)) := Iff.rfl

end PresolvedUc

private lemma ucStandard_exists_psh_iff_ucPresolved
    {GTherm R : Type*} [Fintype GTherm] [Fintype R]
    {G : R → Type*} [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]
    {T : ℕ} (thermalUnits : GTherm → ThermalUnit) (pshUnits : ∀ r, G r → PshUnit)
    (reservoirs : R → Reservoir) (pGenInit pPumpInit : ∀ r, G r → ℝ) (demand : Fin T → ℝ)
    (hsymm : ∀ r : R, ∃ alpha beta : ℝ,
      ∀ g : G r, (pshUnits r g).alpha = alpha ∧ (pshUnits r g).beta = beta)
    (hbounds : ∀ (r : R) (g : G r),
      (pshUnits r g).pGenMin ≤ (pshUnits r g).pGenMax ∧
      (pshUnits r g).pPumpMin ≤ (pshUnits r g).pPumpMax)
    (thermalSol : GTherm → ThermalUnitVars T) :
    (∃ pshSol : ∀ r, StandardPshVars (G r) T,
      IsStandardUcFeasible thermalUnits pshUnits reservoirs pGenInit pPumpInit demand
        thermalSol pshSol) ↔
    (∃ pshSol : ∀ r, PresolvedPshVars T (mergedPumpIntervals (pshUnits r)).length
        (mergedGenIntervals (pshUnits r)).length,
      IsPresolvedUcFeasible thermalUnits pshUnits reservoirs
        (fun r ↦ ∑ g : G r, pGenInit r g) (fun r ↦ ∑ g : G r, pPumpInit r g)
        demand thermalSol pshSol) := by
  classical
  constructor
  · rintro ⟨stdSol, hbal, hpsh, htherm⟩
    have hex : ∀ r : R, ∃ pres : PresolvedPshVars T (mergedPumpIntervals (pshUnits r)).length
        (mergedGenIntervals (pshUnits r)).length,
        IsPresolvedPshFeasible (pshUnits r) (reservoirs r)
          (∑ g : G r, pGenInit r g) (∑ g : G r, pPumpInit r g) pres ∧
          (∀ t, pres.pGen t = ∑ g : G r, (stdSol r).pGen g t) ∧
          (∀ t, pres.pPump t = ∑ g : G r, (stdSol r).pPump g t) ∧
          pres.soc = (stdSol r).soc := fun r ↦
      let ⟨_, _, hr⟩ := hsymm r
      exists_presolved_of_isStandardPshFeasible hr (hbounds r) (hpsh r)
    refine ⟨fun r ↦ Classical.choose (hex r), fun t ↦ ?_,
      fun r ↦ (Classical.choose_spec (hex r)).1, htherm⟩
    have hsum_eq : (∑ r : R, ((Classical.choose (hex r)).pGen t -
        (Classical.choose (hex r)).pPump t)) =
        ∑ r : R, ∑ g : G r, ((stdSol r).pGen g t - (stdSol r).pPump g t) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [(Classical.choose_spec (hex r)).2.1 t, (Classical.choose_spec (hex r)).2.2.1 t,
          Finset.sum_sub_distrib]
    exact hsum_eq ▸ hbal t
  · rintro ⟨presSol, hbal, hpsh, htherm⟩
    have hex : ∀ r : R, ∃ std : StandardPshVars (G r) T,
        IsStandardPshFeasible (pshUnits r) (reservoirs r) (pGenInit r) (pPumpInit r) std ∧
          (∀ t, ∑ g : G r, std.pGen g t = (presSol r).pGen t) ∧
          (∀ t, ∑ g : G r, std.pPump g t = (presSol r).pPump t) ∧
          std.soc = (presSol r).soc := fun r ↦
      let ⟨_, _, hr⟩ := hsymm r
      exists_standard_of_isPresolvedPshFeasible_of_sum
        (pGenInit r) (pPumpInit r) hr (hbounds r) (hpsh r)
    refine ⟨fun r ↦ Classical.choose (hex r), fun t ↦ ?_,
      fun r ↦ (Classical.choose_spec (hex r)).1, htherm⟩
    have hsum_eq : (∑ r : R, ∑ g : G r, ((Classical.choose (hex r)).pGen g t -
        (Classical.choose (hex r)).pPump g t)) =
        ∑ r : R, ((presSol r).pGen t - (presSol r).pPump t) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.sum_sub_distrib, (Classical.choose_spec (hex r)).2.1 t,
          (Classical.choose_spec (hex r)).2.2.1 t]
    exact hsum_eq ▸ hbal t

/-- Exact feasible-set equivalence between the standard day-ahead unit commitment problem and the
presolved day-ahead unit commitment problem under partial symmetric structure and valid PSH
operating bounds. -/
theorem ucStandard_iff_ucPresolved
    {GTherm R : Type*} [Fintype GTherm] [Fintype R]
    {G : R → Type*} [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]
    {T : ℕ} (thermalUnits : GTherm → ThermalUnit) (pshUnits : ∀ r, G r → PshUnit)
    (reservoirs : R → Reservoir) (pGenInit pPumpInit : ∀ r, G r → ℝ) (demand : Fin T → ℝ)
    (hsymm : ∀ r : R, ∃ alpha beta : ℝ,
      ∀ g : G r, (pshUnits r g).alpha = alpha ∧ (pshUnits r g).beta = beta)
    (hbounds : ∀ (r : R) (g : G r),
      (pshUnits r g).pGenMin ≤ (pshUnits r g).pGenMax ∧
      (pshUnits r g).pPumpMin ≤ (pshUnits r g).pPumpMax) :
    (∃ (thermalSol : GTherm → ThermalUnitVars T) (pshSol : ∀ r, StandardPshVars (G r) T),
      IsStandardUcFeasible thermalUnits pshUnits reservoirs pGenInit pPumpInit demand
        thermalSol pshSol) ↔
    (∃ (thermalSol : GTherm → ThermalUnitVars T)
        (pshSol : ∀ r, PresolvedPshVars T (mergedPumpIntervals (pshUnits r)).length
          (mergedGenIntervals (pshUnits r)).length),
      IsPresolvedUcFeasible thermalUnits pshUnits reservoirs
        (fun r ↦ ∑ g : G r, pGenInit r g) (fun r ↦ ∑ g : G r, pPumpInit r g)
        demand thermalSol pshSol) :=
  exists_congr fun thermalSol ↦
    ucStandard_exists_psh_iff_ucPresolved thermalUnits pshUnits reservoirs pGenInit pPumpInit
      demand hsymm hbounds thermalSol

/-- Exact objective-value image equality between the standard day-ahead unit commitment problem
and the presolved day-ahead unit commitment problem. -/
theorem ucStandard_objImage_eq_ucPresolved
    {GTherm R : Type*} [Fintype GTherm] [Fintype R]
    {G : R → Type*} [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]
    {T : ℕ} (thermalUnits : GTherm → ThermalUnit) (pshUnits : ∀ r, G r → PshUnit)
    (reservoirs : R → Reservoir) (pGenInit pPumpInit : ∀ r, G r → ℝ) (demand : Fin T → ℝ)
    (hsymm : ∀ r : R, ∃ alpha beta : ℝ,
      ∀ g : G r, (pshUnits r g).alpha = alpha ∧ (pshUnits r g).beta = beta)
    (hbounds : ∀ (r : R) (g : G r),
      (pshUnits r g).pGenMin ≤ (pshUnits r g).pGenMax ∧
      (pshUnits r g).pPumpMin ≤ (pshUnits r g).pPumpMax) :
    { c : ℝ | ∃ (thermalSol : GTherm → ThermalUnitVars T)
        (pshSol : ∀ r, StandardPshVars (G r) T),
      IsStandardUcFeasible thermalUnits pshUnits reservoirs pGenInit pPumpInit demand
        thermalSol pshSol ∧ ucTotalCost thermalUnits thermalSol = c } =
    { c : ℝ | ∃ (thermalSol : GTherm → ThermalUnitVars T)
        (pshSol : ∀ r, PresolvedPshVars T (mergedPumpIntervals (pshUnits r)).length
          (mergedGenIntervals (pshUnits r)).length),
      IsPresolvedUcFeasible thermalUnits pshUnits reservoirs
        (fun r ↦ ∑ g : G r, pGenInit r g) (fun r ↦ ∑ g : G r, pPumpInit r g)
        demand thermalSol pshSol ∧ ucTotalCost thermalUnits thermalSol = c } := by
  ext c
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun thermalSol ↦ ?_
  have hiff := ucStandard_exists_psh_iff_ucPresolved thermalUnits pshUnits reservoirs
    pGenInit pPumpInit demand hsymm hbounds thermalSol
  exact ⟨fun ⟨s, hs, hc⟩ ↦ let ⟨p, hp⟩ := hiff.mp ⟨s, hs⟩; ⟨p, hp, hc⟩,
    fun ⟨p, hp, hc⟩ ↦ let ⟨s, hs⟩ := hiff.mpr ⟨p, hp⟩; ⟨s, hs, hc⟩⟩

end Papers.arxiv_2510_07751
