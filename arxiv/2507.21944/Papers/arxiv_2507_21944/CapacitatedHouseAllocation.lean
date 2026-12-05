module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Juan de Dios
   Jaime-Alcántara, "Stable formulations for the Capacitated Facility Location Problem with
   Customer Preferences", arXiv:2507.21944 (arXiv:2507.21944v1),
   https://arxiv.org/abs/2507.21944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21944.RoundFillFormulation

import PaperLib.Combinatorics.Digraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Capacitated House Allocation Model `(CHA)_PO^R`

Formalizes the reduced round-indexed formulation `(CHA)_PO^R` (`\eqref{CHArounds}`) from
Section 6.3 of Domínguez and Jaime-Alcántara (*Stable formulations for the Capacitated Facility
Location Problem with Customer Preferences*, `arXiv:2507.21944v1`), together with its
bidirectional equivalence with maximum-cardinality Pareto optimal partial matchings:

- Matching definitions and `{0, 1}` indicator matrices: `IsPartialMatchingFeasible`,
  `IsParetoOptimalMatching`, `IsMaxCardParetoOptimalMatching`, `partialAssignIndicator`,
  `existsUnique_partialAssign_of_isBinary_rowSum_le_one`, `chaObj`.
- Formulation `(CHA)_PO^R` (`\eqref{CHArounds}`): `IsCHAPORRelaxedFeasible`, `IsCHAPORFeasible`,
  `isCHAPOR_x_relaxation_integral` (TU integrality of the `x`-relaxation),
  `exists_isCHAPORFeasible_ge_of_relaxed`, `existsUnique_partialAssign_of_isCHAPORFeasible`,
  `IsCHAPORFeasible.isParetoOptimalMatching`, `exists_isCHAPORFeasible_of_isParetoOptimalMatching`,
  and `exists_isCHAPORFeasible_iff_isParetoOptimalMatching`.
- Bidirectional maximum-cardinality Pareto optimal matching characterization:
  `exists_paretoOptimalMatching_ge_card`,
  `IsMaxCardParetoOptimalMatching.card_le_of_isPartialMatchingFeasible`,
  `IsCHAPORFeasible.isMaxCardParetoOptimalMatching_of_isMax`,
  `exists_isCHAPORFeasible_isMax_iff_isMaxCardParetoOptimalMatching`, and
  `exists_max_card_paretoOptimalMatching_of_cha`.
- Non-degenerate strictly partial matching witness: `cha_partial_nondegenerate_witness`.

## Source correspondence

`CFLP_with_preferences-FINAL.tex`, Section 6.3 (`L646-662`).
## Formalization notes: None.
-/

public section

namespace Papers.arxiv_2507_21944

open Optimization
open scoped Matrix

/-! ### Partial matching feasibility, Pareto optimality, and indicator matrices -/

section MatchingDefs

variable {I J : Type*} [DecidableEq J]

/-- Partial matching feasibility for Capacitated House Allocation (`CHA`): each facility `j`
receives at most `c j` assigned customers. -/
def IsPartialMatchingFeasible [Fintype I] (c : J → ℕ) (assign : I → Option J) : Prop :=
  ∀ j, (Finset.univ.filter fun i ↦ assign i = some j).card ≤ c j

lemma isPartialMatchingFeasible_def [Fintype I] (c : J → ℕ) (assign : I → Option J) :
    IsPartialMatchingFeasible c assign =
      (∀ j, (Finset.univ.filter fun i ↦ assign i = some j).card ≤ c j) := by rfl

@[simp, grind =]
lemma isPartialMatchingFeasible_iff [Fintype I] {c : J → ℕ} {assign : I → Option J} :
    IsPartialMatchingFeasible c assign ↔
      ∀ j, (Finset.univ.filter fun i ↦ assign i = some j).card ≤ c j := Iff.rfl

/-- Pareto optimality of a partial matching `assign : I → Option J`: `assign` is capacity-feasible
and admits no feasible partial matching `assign'` weakly improving every assigned customer and
strictly improving at least one customer. -/
def IsParetoOptimalMatching [Fintype I] (c : J → ℕ) (pref : I → LinearOrder J)
    (assign : I → Option J) : Prop :=
  IsPartialMatchingFeasible c assign ∧ ¬ ∃ assign' : I → Option J,
    IsPartialMatchingFeasible c assign' ∧ (∀ i j, assign i = some j → ∃ j',
      assign' i = some j' ∧ (pref i).le j' j) ∧ ∃ i, (assign i = none ∧ (assign' i).isSome) ∨
        ∃ j j', assign i = some j ∧ assign' i = some j' ∧ (pref i).lt j' j

lemma isParetoOptimalMatching_def [Fintype I] (c : J → ℕ) (pref : I → LinearOrder J)
    (assign : I → Option J) : IsParetoOptimalMatching c pref assign =
      (IsPartialMatchingFeasible c assign ∧ ¬ ∃ assign' : I → Option J,
        IsPartialMatchingFeasible c assign' ∧ (∀ i j, assign i = some j → ∃ j',
          assign' i = some j' ∧ (pref i).le j' j) ∧ ∃ i, (assign i = none ∧
            (assign' i).isSome) ∨ ∃ j j', assign i = some j ∧ assign' i = some j' ∧
            (pref i).lt j' j) := by rfl

@[simp, grind =]
lemma isParetoOptimalMatching_iff [Fintype I] {c : J → ℕ} {pref : I → LinearOrder J}
    {assign : I → Option J} : IsParetoOptimalMatching c pref assign ↔
      IsPartialMatchingFeasible c assign ∧ ¬ ∃ assign' : I → Option J,
        IsPartialMatchingFeasible c assign' ∧ (∀ i j, assign i = some j → ∃ j',
          assign' i = some j' ∧ (pref i).le j' j) ∧ ∃ i, (assign i = none ∧
            (assign' i).isSome) ∨ ∃ j j', assign i = some j ∧ assign' i = some j' ∧
            (pref i).lt j' j := Iff.rfl

/-- Maximum-cardinality Pareto optimal partial matching for Capacitated House Allocation:
`assign` is Pareto optimal and matches at least as many customers as any other Pareto optimal
partial matching. -/
def IsMaxCardParetoOptimalMatching [Fintype I] (c : J → ℕ) (pref : I → LinearOrder J)
    (assign : I → Option J) : Prop :=
  IsParetoOptimalMatching c pref assign ∧ ∀ assign' : I → Option J,
    IsParetoOptimalMatching c pref assign' →
    (Finset.univ.filter fun i ↦ (assign' i).isSome).card ≤
      (Finset.univ.filter fun i ↦ (assign i).isSome).card

lemma isMaxCardParetoOptimalMatching_def [Fintype I] (c : J → ℕ)
    (pref : I → LinearOrder J) (assign : I → Option J) :
    IsMaxCardParetoOptimalMatching c pref assign = (IsParetoOptimalMatching c pref assign ∧
      ∀ assign' : I → Option J, IsParetoOptimalMatching c pref assign' →
        (Finset.univ.filter fun i ↦ (assign' i).isSome).card ≤
          (Finset.univ.filter fun i ↦ (assign i).isSome).card) := by rfl

@[simp, grind =]
lemma isMaxCardParetoOptimalMatching_iff [Fintype I] {c : J → ℕ}
    {pref : I → LinearOrder J} {assign : I → Option J} :
    IsMaxCardParetoOptimalMatching c pref assign ↔ IsParetoOptimalMatching c pref assign ∧
      ∀ assign' : I → Option J, IsParetoOptimalMatching c pref assign' →
        (Finset.univ.filter fun i ↦ (assign' i).isSome).card ≤
          (Finset.univ.filter fun i ↦ (assign i).isSome).card := Iff.rfl

/-- Binary `{0, 1}` indicator matrix for a partial matching `assign : I → Option J`. -/
def partialAssignIndicator (assign : I → Option J) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ if assign i = some j then 1 else 0

lemma partialAssignIndicator_def (assign : I → Option J) :
    partialAssignIndicator assign =
      Matrix.of fun i j ↦ if assign i = some j then 1 else 0 := by rfl

@[simp, grind =]
lemma partialAssignIndicator_apply (assign : I → Option J) (i : I) (j : J) :
    partialAssignIndicator assign i j = if assign i = some j then 1 else 0 := by rfl

lemma partialAssignIndicator_apply_some (assign : I → Option J) {i : I} {j : J}
    (h : assign i = some j) : partialAssignIndicator assign i j = 1 := by simp [h]

lemma partialAssignIndicator_apply_ne (assign : I → Option J) {i : I} {j : J}
    (h : assign i ≠ some j) : partialAssignIndicator assign i j = 0 := by simp [h]

theorem isBinaryVec_partialAssignIndicator (assign : I → Option J) (i : I) :
    IsBinaryVec (partialAssignIndicator assign i) := fun j ↦ by
  by_cases h : assign i = some j <;> simp [h]

theorem rowSum_partialAssignIndicator_le_one [Fintype J] (assign : I → Option J) (i : I) :
    ∑ j, partialAssignIndicator assign i j ≤ 1 := by
  cases h : assign i with
  | none => simp [h]
  | some j₀ => rw [Finset.sum_eq_single j₀ (fun _ _ hne ↦ by simp [h, hne.symm])
      fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [h]

theorem colSum_partialAssignIndicator [Fintype I] (assign : I → Option J) (j : J) :
    ∑ i, partialAssignIndicator assign i j =
      ((Finset.univ.filter fun i ↦ assign i = some j).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : assign i = some j <;> simp [h]

theorem existsUnique_partialAssign_of_isBinary_rowSum_le_one [Fintype J] {x : I → J → ℝ}
    (hx : ∀ i, IsBinaryVec (x i)) (hrow : ∀ i, ∑ j, x i j ≤ 1) :
    ∃! assign : I → Option J, partialAssignIndicator assign = x := by
  classical
  have hex (i : I) :
      ∃ o : Option J, ∀ j : J, (if o = some j then (1 : ℝ) else 0) = x i j := by
    rcases sum_binary_eq_zero_or_one Finset.univ (fun j _ ↦ hx i j) (hrow i) with h0 | h1
    · exact ⟨none, fun j ↦ by simpa using (le_antisymm ((Finset.single_le_sum
        (fun j' _ ↦ (hx i j').nonneg) (Finset.mem_univ j)).trans h0.le) (hx i j).nonneg).symm⟩
    · obtain ⟨j₀, -, hj1, hj0⟩ :=
        existsUnique_of_sum_binary_eq_one Finset.univ (fun j _ ↦ hx i j) h1
      refine ⟨some j₀, fun j ↦ ?_⟩
      by_cases heq : j₀ = j
      · subst heq; simp [hj1]
      · simp [heq, hj0 j (Finset.mem_univ j) (Ne.symm heq)]
  choose assign hassign using hex
  refine ⟨assign, funext fun i ↦ funext fun j ↦ hassign i j, fun a' ha' ↦ funext fun i ↦ ?_⟩
  rcases h : a' i with _ | j <;> rcases h' : assign i with _ | j'
  · rfl
  · have := congrFun (congrFun ha' i) j'; rw [← hassign i j'] at this; simp [h, h'] at this
  · have := congrFun (congrFun ha' i) j; rw [← hassign i j] at this; simp [h, h'] at this
  · have := congrFun (congrFun ha' i) j; rw [← hassign i j] at this; by_contra hne
    simp [h, h', show j' ≠ j from fun e ↦ hne (congrArg some e.symm)] at this

end MatchingDefs

/-! ### Reduced Capacitated House Allocation model `(CHA)_PO^R` (`\eqref{CHArounds}`) -/

section ModelCHAPO

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Cardinality objective `\eqref{CHArounds_OF1}` for `(CHA)_PO^R`. -/
def chaObj (x : I → J → ℝ) : ℝ := ∑ i, ∑ j, x i j

lemma chaObj_def (x : I → J → ℝ) : chaObj x = ∑ i, ∑ j, x i j := by rfl

@[simp, grind =]
lemma chaObj_apply (x : I → J → ℝ) : chaObj x = ∑ i, ∑ j, x i j := by rfl

theorem chaObj_partialAssignIndicator [DecidableEq J] (assign : I → Option J) :
    chaObj (partialAssignIndicator assign) =
      ((Finset.univ.filter fun i ↦ (assign i).isSome).card : ℝ) := by
  rw [chaObj_def (partialAssignIndicator assign), Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ match h : assign i with
    | none => by simp [h]
    | some j => by rw [Finset.sum_eq_single j (fun _ _ hne ↦ by simp [h, hne.symm])
        fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [h]

/-- `x`-relaxation feasibility for `(CHA)_PO^R` (`\eqref{CHArounds_allocation}`–
`\eqref{CHArounds_binarias}`). -/
def IsCHAPORRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ j, IsBinaryVec (u j)) ∧ (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j ≤ 1) ∧
    (∀ j, ∑ r, u j r ≤ 1) ∧ (∀ r : Fin (Fintype.card J), r.1 = 0 → ∑ j, u j r ≤ 1) ∧
    (∀ r : Fin (Fintype.card J), 0 < r.1 →
      ∑ j, u j r ≤ ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) ∧
    (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) + ∑ r, u j r) ∧
    (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r,
      u j r' + (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 2) ∧
    ∀ i j, 1 - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j')

lemma isCHAPORRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) :
    IsCHAPORRelaxedFeasible c pref u x = ((∀ j, IsBinaryVec (u j)) ∧ (∀ i j, 0 ≤ x i j) ∧
      (∀ i, ∑ j, x i j ≤ 1) ∧ (∀ j, ∑ r, u j r ≤ 1) ∧
      (∀ r : Fin (Fintype.card J), r.1 = 0 → ∑ j, u j r ≤ 1) ∧ (∀ r : Fin (Fintype.card J),
        0 < r.1 → ∑ j, u j r ≤ ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) + ∑ r, u j r) ∧
      (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r,
        u j r' + (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 2) ∧
      ∀ i j, 1 - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j')) := by rfl

@[simp, grind =]
lemma isCHAPORRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ} :
    IsCHAPORRelaxedFeasible c pref u x ↔ (∀ j, IsBinaryVec (u j)) ∧ (∀ i j, 0 ≤ x i j) ∧
      (∀ i, ∑ j, x i j ≤ 1) ∧ (∀ j, ∑ r, u j r ≤ 1) ∧
      (∀ r : Fin (Fintype.card J), r.1 = 0 → ∑ j, u j r ≤ 1) ∧ (∀ r : Fin (Fintype.card J),
        0 < r.1 → ∑ j, u j r ≤ ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) + ∑ r, u j r) ∧
      (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r,
        u j r' + (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 2) ∧
      ∀ i j, 1 - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j') := Iff.rfl

/-- Full binary feasibility for `(CHA)_PO^R` (`\eqref{CHArounds_allocation}`–
`\eqref{CHArounds_binarias}` together with integrality of `x`). -/
def IsCHAPORFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i, IsBinaryVec (x i)) ∧ IsCHAPORRelaxedFeasible c pref u x

lemma isCHAPORFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) : IsCHAPORFeasible c pref u x =
      ((∀ i, IsBinaryVec (x i)) ∧ IsCHAPORRelaxedFeasible c pref u x) := by rfl

@[simp, grind =]
lemma isCHAPORFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ} : IsCHAPORFeasible c pref u x ↔
      (∀ i, IsBinaryVec (x i)) ∧ IsCHAPORRelaxedFeasible c pref u x := Iff.rfl

/-- Integrality of the `x`-relaxation of `(CHA)_PO^R` for any fixed binary `u`: maximizing
`chaObj` over relaxed `x` attains a binary allocation `x` satisfying `IsCHAPORFeasible`. -/
theorem isCHAPOR_x_relaxation_integral {c : J → ℕ} {pref : I → LinearOrder J}
    {u : J → Fin (Fintype.card J) → ℝ} (hu : ∀ j, IsBinaryVec (u j))
    (hne : ∃ x₀ : I → J → ℝ, IsCHAPORRelaxedFeasible c pref u x₀) :
    ∃ x : I → J → ℝ, IsCHAPORFeasible c pref u x ∧
      ∀ x' : I → J → ℝ, IsCHAPORRelaxedFeasible c pref u x' → chaObj x' ≤ chaObj x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨-, -, -, hu_open, hu_r0, hu_rs, -, -, -, -⟩ := isCHAPORRelaxedFeasible_iff.mp hx₀
  let toRPR (w : I → J → ℝ) (hw : IsCHAPORRelaxedFeasible c pref u w) :
      RoundPrefRelaxed false c pref (fun _ ↦ 1) u w := by
    obtain ⟨-, hw_nn, hw_row, -, -, -, hw_c0, hw_c1, hw_pf, hw_pe⟩ :=
      isCHAPORRelaxedFeasible_iff.mp hw
    have hle1 (i j) : w i j ≤ 1 :=
      (Finset.single_le_sum (fun j' _ ↦ hw_nn i j') (Finset.mem_univ j)).trans (hw_row i)
    exact roundPrefRelaxed_iff.mpr ⟨fun i j ↦ ⟨hw_nn i j, hle1 i j⟩, hw_row, hle1,
      fun j ↦ by simpa using hw_c0 j, hw_c1, fun i j r ↦ by norm_num; exact hw_pf i j r, hw_pe⟩
  obtain ⟨x, hxbin, hrel_x, hx_min⟩ :=
    exists_binary_min_roundPref_box false c pref (fun _ ↦ isBinary_one) hu hu_open
      (sum_u_le_one hu_r0 hu_rs) ⟨x₀, toRPR x₀ hx₀⟩ (fun _ _ ↦ -1)
  obtain ⟨-, hrow, -, hc0, hc1, hpf, hpe⟩ := roundPrefRelaxed_iff.mp hrel_x
  refine ⟨x, isCHAPORFeasible_iff.mpr ⟨hxbin, hu, fun i j ↦ (hxbin i j).nonneg, hrow,
    hu_open, hu_r0, hu_rs, fun j ↦ by simpa using hc0 j, hc1,
    fun i j r ↦ by simpa [one_add_one_eq_two] using hpf i j r, hpe⟩, fun x' hx' ↦ ?_⟩
  have hmin := hx_min x' (toRPR x' hx')
  simp only [neg_one_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hmin
  simpa [chaObj_def] using hmin

/-- Corollary: any relaxed feasible `(u, x')` of `(CHA)_PO^R` is dominated in `chaObj` by a binary
feasible `(u, x)`. -/
theorem exists_isCHAPORFeasible_ge_of_relaxed {c : J → ℕ} {pref : I → LinearOrder J}
    {u : J → Fin (Fintype.card J) → ℝ} {x' : I → J → ℝ}
    (h : IsCHAPORRelaxedFeasible c pref u x') :
    ∃ x : I → J → ℝ, IsCHAPORFeasible c pref u x ∧ chaObj x' ≤ chaObj x :=
  let ⟨x, hx, hmax⟩ := isCHAPOR_x_relaxation_integral (isCHAPORRelaxedFeasible_iff.mp h).1 ⟨x', h⟩
  ⟨x, hx, hmax x' h⟩

/-- Every feasible solution `(u, x)` of `(CHA)_PO^R` encodes a unique capacity-feasible partial
matching `assign : I → Option J` (`partialAssignIndicator assign = x`). -/
theorem existsUnique_partialAssign_of_isCHAPORFeasible [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ}
    (h : IsCHAPORFeasible c pref u x) :
    ∃! assign : I → Option J,
      partialAssignIndicator assign = x ∧ IsPartialMatchingFeasible c assign := by
  obtain ⟨hxbin, -, -, hrow, hopen, -, -, hcap0, -, -, -⟩ := isCHAPORFeasible_iff.mp h
  obtain ⟨assign, hassign, huniq⟩ := existsUnique_partialAssign_of_isBinary_rowSum_le_one hxbin hrow
  refine ⟨assign, ⟨hassign, fun j ↦ ?_⟩, fun a' ha' ↦ huniq a' ha'.1⟩
  have hle : ∑ i, x i j ≤ (c j : ℝ) := by linarith [hcap0 j, hopen j]
  rw [← hassign, colSum_partialAssignIndicator] at hle; exact_mod_cast hle

/-- Soundness of `(CHA)_PO^R` (for all `c : J → ℕ`): every feasible `(u, x)` induces a Pareto
optimal matching `assign` with `partialAssignIndicator assign = x`. -/
theorem IsCHAPORFeasible.isParetoOptimalMatching [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ}
    (h : IsCHAPORFeasible c pref u x) :
    ∃ assign : I → Option J,
      partialAssignIndicator assign = x ∧ IsParetoOptimalMatching c pref assign := by
  classical
  obtain ⟨assign, ⟨hassign, hfeas⟩, -⟩ := existsUnique_partialAssign_of_isCHAPORFeasible h
  obtain ⟨-, hu, -, -, hopen, hur0, hurs, -, hcap1, hprefFull, hprefEmpty⟩ :=
    isCHAPORFeasible_iff.mp h
  refine ⟨assign, hassign, isParetoOptimalMatching_iff.mpr ⟨hfeas, ?_⟩⟩
  rintro ⟨assign', hfeas', hweak, i₀, himp⟩
  let S : Finset I := Finset.univ.filter fun i ↦ assign' i ≠ assign i
  have hS_imp {i} (hi : i ∈ S) : ∃ j' : J, assign' i = some j' ∧
      (assign i = none ∨ ∃ j, assign i = some j ∧ (pref i).lt j' j) := by
    have hne := (Finset.mem_filter.mp hi).2; rcases h0 : assign i with _ | j
    · rcases h1 : assign' i with _ | j' <;>
        [exact absurd (h1.trans h0.symm) hne; exact ⟨j', rfl, Or.inl rfl⟩]
    · obtain ⟨j', hj', hle⟩ := hweak i j h0; let _ := pref i
      exact ⟨j', hj', Or.inr ⟨j, rfl, lt_of_le_of_ne hle fun e ↦ hne (hj'.trans (e ▸ h0.symm))⟩⟩
  have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ by
    rcases himp with ⟨h0, hs⟩ | ⟨_, _, h0, h1, hlt⟩
    exacts [by simp [heq, h0] at hs,
      @lt_irrefl J (pref i₀).toPreorder _ (Option.some.inj (h1.symm.trans (heq ▸ h0)) ▸ hlt)]⟩
  let T : Finset J := Finset.univ.filter fun j ↦ ∃ i ∈ S, assign' i = some j
  obtain ⟨j₀, hj₀, _⟩ := hS_imp hi₀_mem
  have hT_full (j) (hj : j ∈ T) : ∑ r, u j r = 1 := by
    obtain ⟨i, hiS, hai'⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨j', hj', hcase⟩ := hS_imp hiS; obtain rfl : j' = j :=
      Option.some.inj (hj'.symm.trans hai')
    refine (sum_binary_eq_zero_or_one Finset.univ (fun r _ ↦ hu j' r) (hopen j')).resolve_left
      fun h0 ↦ by
        have hpe := hprefEmpty i j'; rw [h0, sub_zero] at hpe; let _ := pref i
        have hsum0 : ∑ j'' with j'' ≤ j', x i j'' = 0 := by
          rw [← hassign]; refine Finset.sum_eq_zero fun j'' hj'' ↦
            partialAssignIndicator_apply_ne assign fun e ↦ by
              rcases hcase with hnone | ⟨_, hsome, hlt⟩
              exacts [absurd (hnone.symm.trans e) (by simp), @not_le_of_gt J (pref i).toPreorder
                _ _ hlt (Option.some.inj (hsome.symm.trans e) ▸ (Finset.mem_filter.mp hj'').2)]
        linarith
  refine round_prefFull_contra (y := fun _ ↦ 1) hu (sum_u_le_one hur0 hurs)
    (fun i j r ↦ by simpa [one_add_one_eq_two] using hprefFull i j r)
    T ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, hi₀_mem, hj₀⟩⟩ hT_full fun j hj ↦ ?_
  obtain ⟨i₁, hi₁S, hi₁'⟩ := (Finset.mem_filter.mp hj).2
  have ⟨i, hai, hne'⟩ : ∃ i, assign i = some j ∧ assign' i ≠ some j := by_contra fun hall ↦ by
    push Not at hall
    have hlt : (Finset.univ.filter fun i ↦ assign i = some j).card <
        (Finset.univ.filter fun i ↦ assign' i = some j).card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hall i (Finset.mem_filter.mp hi).2⟩).mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hi₁'⟩, fun hm ↦ (Finset.mem_filter.mp hi₁S).2
          (hi₁'.trans (Finset.mem_filter.mp hm).2.symm)⟩)
    have hca := hcap1 j
    rw [hT_full j hj, mul_one, ← hassign, colSum_partialAssignIndicator] at hca
    have hle_a : c j ≤ (Finset.univ.filter fun i ↦ assign i = some j).card := by exact_mod_cast hca
    have := hfeas' j; omega
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦ hne' (e.trans hai)⟩
  obtain ⟨j', hj', hnone | ⟨j₁, hj₁, hlt⟩⟩ := hS_imp hiS
  exacts [absurd (hnone.symm.trans hai) (by simp),
    ⟨i, j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, hj'⟩,
      by rw [← hassign, partialAssignIndicator_apply_some assign hai], rfl,
      Option.some.inj (hj₁.symm.trans hai) ▸ hlt⟩]

/-- Completeness of `(CHA)_PO^R` (for all `c : J → ℕ`): every Pareto optimal partial matching
`assign` admits fill-round indicators `u` making `(u, partialAssignIndicator assign)` feasible for
`(CHA)_PO^R`. -/
theorem exists_isCHAPORFeasible_of_isParetoOptimalMatching [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {assign : I → Option J}
    (h : IsParetoOptimalMatching c pref assign) :
    ∃ u : J → Fin (Fintype.card J) → ℝ,
      IsCHAPORFeasible c pref u (partialAssignIndicator assign) := by
  classical
  let x : I → J → ℝ := partialAssignIndicator assign
  let J_full : Finset J :=
    Finset.univ.filter fun j ↦ (Finset.univ.filter fun i ↦ assign i = some j).card = c j
  let D : Digraph J_full :=
    ⟨fun j₁ j₂ ↦ ∃ i : I, assign i = some j₂.1 ∧ (pref i).lt j₁.1 j₂.1⟩
  have hD_acyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_not_exists_isCycle]; rintro ⟨v₀, cwalk, hcyc⟩
    let L : List J_full := cwalk.vertices.tail
    have hL_nodup : L.Nodup := (TauCeti.ArrowWalk.isCycle_def cwalk).mp hcyc |>.2
    have hveq : cwalk.vertices = v₀ :: L := by
      have hv := cwalk.vertices_eq_cons_map_target_arrows
      rwa [cwalk.map_target_arrows] at hv
    have hL_pos : 0 < L.length := by
      have h1 := (TauCeti.ArrowWalk.isCycle_def cwalk).mp hcyc |>.1
      rw [← cwalk.length_arrows] at h1; dsimp [L]
      rw [cwalk.vertices_eq_cons_map_target_arrows, List.tail_cons, List.length_map]; exact h1
    have hchain := (List.isChain_iff_getElem).mp (hveq ▸ Digraph.isChain_vertices cwalk)
    have hL_last : L[L.length - 1]'(Nat.sub_lt hL_pos Nat.one_pos) = v₀ := by
      have hne := List.ne_nil_of_length_pos hL_pos; have hg := cwalk.vertices_getLast?
      rw [hveq, List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_some_getLast hne,
        Option.some.injEq] at hg; rwa [← List.getLast_eq_getElem]
    let next : Equiv.Perm (Fin L.length) :=
      ⟨fun t ↦ ⟨if t.1 + 1 < L.length then t.1 + 1 else 0, by split_ifs <;> omega⟩,
       fun t ↦ ⟨if t.1 = 0 then L.length - 1 else t.1 - 1, by split_ifs <;> omega⟩,
       fun t ↦ Fin.ext (by dsimp; split_ifs at * <;> omega),
       fun t ↦ Fin.ext (by dsimp; split_ifs at * <;> omega)⟩
    have hL_adj (t : Fin L.length) : D.Adj L[t.1] L[(next t).1] := by
      by_cases hlt : t.1 + 1 < L.length
      · exact (congrArg (fun k : Fin L.length ↦ D.Adj L[t.1] L[k.1])
          (Fin.ext (by simp [next, hlt]) : next t = ⟨t.1 + 1, hlt⟩)).mpr
          (hchain (t.1 + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hlt))
      · have h1 : t.1 = L.length - 1 := by have := t.2; omega
        have h2 : (next t).1 = 0 := by simp [next, hlt]
        simpa [h1, h2, hL_last] using hchain 0 (by simp [hL_pos])
    choose f hf_assign hf_lt using hL_adj
    have hf_inj : Function.Injective f := fun t₁ t₂ heq ↦ by
      have ha := (hf_assign t₁).symm.trans ((congrArg assign heq).trans (hf_assign t₂))
      simpa using congrArg next.symm (Fin.ext
        ((List.Nodup.getElem_inj_iff hL_nodup).mp (Subtype.ext (Option.some.inj ha))))
    let π : I → I := fun i ↦ if hc : ∃ t, f t = i then f (next.symm hc.choose) else i
    have hπ_f (t) : π (f t) = f (next.symm t) := by
      dsimp only [π]; split_ifs with hc
      exacts [congrArg (f ∘ next.symm) (hf_inj hc.choose_spec), absurd ⟨t, rfl⟩ hc]
    have hπ_inj : Function.Injective π := Function.LeftInverse.injective
      (g := fun i ↦ if hc : ∃ t, f t = i then f (next hc.choose) else i) fun i ↦ by
        by_cases hc : ∃ t, f t = i
        · obtain ⟨t, rfl⟩ := hc; rw [hπ_f]; dsimp only; split_ifs with hc'
          exacts [by rw [hf_inj hc'.choose_spec, next.apply_symm_apply], absurd ⟨_, rfl⟩ hc']
        · simp [π, hc]
    refine h.2 ⟨assign ∘ π, fun j ↦ (Finset.card_le_card_of_injOn π
      (fun _ hi ↦ by simpa using hi) hπ_inj.injOn).trans (h.1 j), fun i j hai ↦ ?_,
      f ⟨0, hL_pos⟩, Or.inr ⟨L[(next ⟨0, hL_pos⟩).1].1, L[0].1, hf_assign ⟨0, hL_pos⟩,
        by simp [hπ_f, hf_assign], hf_lt ⟨0, hL_pos⟩⟩⟩
    by_cases hex : ∃ t, f t = i
    · obtain ⟨t, rfl⟩ := hex
      exact ⟨L[t.1].1, by simp [hπ_f, hf_assign], (Option.some.inj ((hf_assign t).symm.trans hai))
        ▸ @le_of_lt J (pref (f t)).toPreorder _ _ (hf_lt t)⟩
    · exact ⟨j, by simp [π, hex, hai], @le_refl J (pref i).toPreorder j⟩
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD_acyc
  have hxbin : ∀ i, IsBinaryVec (x i) := isBinaryVec_partialAssignIndicator assign
  obtain ⟨hrel, huseab⟩ := roundIndicator_roundPrefRelaxed false c pref J_full σ hxbin
    (fun _ ↦ isBinary_one) (rowSum_partialAssignIndicator_le_one assign)
    (fun i j ↦ (hxbin i j).le_one) (fun _ _ ↦ rfl)
    (fun j _ ↦ by rw [colSum_partialAssignIndicator, Nat.cast_inj]; simp [J_full])
    (fun j _ ↦ by rw [colSum_partialAssignIndicator]; exact Nat.cast_le.mpr (h.1 j))
    (fun i j _ j' _ _ hlt_j ↦ hσ ⟨i, by
      by_contra hne; linarith [partialAssignIndicator_apply_ne assign hne], hlt_j⟩)
    fun i j _ hj ↦ by
      have hlt_c := Nat.lt_of_le_of_ne (h.1 j) fun heq ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hle_pref : ∃ j₀, assign i = some j₀ ∧ (pref i).le j₀ j := by_contra fun hnot ↦ by
        let a' := Function.update assign i (some j)
        refine h.2 ⟨a', fun j' ↦ ?_, fun i' j' ha' ↦ ?_, i, ?_⟩
        · by_cases heq : j' = j
          · refine (Finset.card_le_card (t := insert i (Finset.univ.filter fun i' ↦
              assign i' = some j')) fun i' hi' ↦ ?_).trans
              ((Finset.card_insert_le _ _).trans (heq ▸ hlt_c))
            rcases eq_or_ne i' i with rfl | hii
            exacts [Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [a', hii] using (Finset.mem_filter.mp hi').2⟩)]
          · refine (Finset.card_le_card fun i' hi' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              ).trans (h.1 j')
            have hup := (Finset.mem_filter.mp hi').2; rcases eq_or_ne i' i with rfl | hii
            exacts [absurd (Option.some.inj (by simpa [a'] using hup)) (Ne.symm heq),
              by simpa [a', hii] using hup]
        · rcases eq_or_ne i' i with rfl | hii
          exacts [⟨j, Function.update_self .., @le_of_lt J (pref i').toPreorder _ _
            (@lt_of_not_ge J (pref i') _ _ fun hle ↦ hnot ⟨j', ha', hle⟩)⟩,
            ⟨j', by simp [a', hii, ha'], @le_refl J (pref i').toPreorder j'⟩]
        · rcases hai : assign i with _ | j₀
          exacts [Or.inl ⟨rfl, by simp [a']⟩, Or.inr ⟨j₀, j, rfl, Function.update_self ..,
            @lt_of_not_ge J (pref i) _ _ fun hle ↦ hnot ⟨j₀, hai, hle⟩⟩]
      obtain ⟨j₀, hj₀, hle⟩ := hle_pref; let _ := pref i
      exact (partialAssignIndicator_apply_some assign hj₀).symm.trans_le
        (Finset.single_le_sum (fun j' _ ↦ (hxbin i j').nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  obtain ⟨-, hrow, -, hc0, hc1, hpf, hpe⟩ := roundPrefRelaxed_iff.mp hrel
  exact ⟨roundIndicator J_full σ, hxbin, roundIndicator_binary J_full σ,
    fun i j ↦ (hxbin i j).nonneg, hrow, huseab, roundIndicator_r0 J_full σ,
    roundIndicator_rs J_full σ, fun j ↦ by simpa only [mul_one] using hc0 j, hc1,
    fun i j r ↦ by simpa only [one_add_one_eq_two] using hpf i j r, hpe⟩

/-- Exact characterization of Pareto optimal partial matchings via `(CHA)_PO^R`. -/
theorem exists_isCHAPORFeasible_iff_isParetoOptimalMatching [DecidableEq J] (c : J → ℕ)
    (pref : I → LinearOrder J) (assign : I → Option J) :
    (∃ u : J → Fin (Fintype.card J) → ℝ,
        IsCHAPORFeasible c pref u (partialAssignIndicator assign)) ↔
      IsParetoOptimalMatching c pref assign := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, exists_isCHAPORFeasible_of_isParetoOptimalMatching⟩
  obtain ⟨a', ha', hpo⟩ := hu.isParetoOptimalMatching
  obtain ⟨_, -, huniq⟩ := existsUnique_partialAssign_of_isBinary_rowSum_le_one
    (isBinaryVec_partialAssignIndicator assign) (rowSum_partialAssignIndicator_le_one assign)
  exact (huniq a' ha' |>.trans (huniq assign rfl).symm) ▸ hpo

end ModelCHAPO

/-! ### Bi-directional maximum-cardinality Pareto optimal matching optimality -/

section MaxCardParetoOptimal

/-- Every capacity-feasible partial matching `assign` is dominated in matched cardinality by a
Pareto optimal partial matching `assignOpt`. -/
theorem exists_paretoOptimalMatching_ge_card {I J : Type*} [Fintype I] [Finite J] [DecidableEq J]
    {c : J → ℕ} (pref : I → LinearOrder J) {assign : I → Option J}
    (hfeas : IsPartialMatchingFeasible c assign) :
    ∃ assignOpt : I → Option J, IsParetoOptimalMatching c pref assignOpt ∧
      (Finset.univ.filter fun i ↦ (assign i).isSome).card ≤
        (Finset.univ.filter fun i ↦ (assignOpt i).isSome).card := by
  classical
  let _ := Fintype.ofFinite J
  let rank (i : I) : Option J → ℕ := fun
    | none => 0 | some j => let _ := pref i; (Finset.univ.filter (j ≤ ·)).card
  have hrank_mono (i j₁ j₂) (hle : (pref i).le j₁ j₂) : rank i (some j₂) ≤ rank i (some j₁) :=
    let _ := pref i; Finset.card_le_card fun j' hj' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans (Finset.mem_filter.mp hj').2⟩
  have hrank_lt (i j₁ j₂) (hlt : (pref i).lt j₁ j₂) : rank i (some j₂) < rank i (some j₁) :=
    let _ := pref i; Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j' hj' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le.trans (Finset.mem_filter.mp hj').2⟩).mpr
      ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        fun hm ↦ not_le_of_gt hlt (Finset.mem_filter.mp hm).2⟩)
  let cardMatch (a : I → Option J) := (Finset.univ.filter fun i ↦ (a i).isSome).card
  let S : Finset (I → Option J) :=
    Finset.univ.filter fun a ↦ IsPartialMatchingFeasible c a ∧ cardMatch assign ≤ cardMatch a
  obtain ⟨assignOpt, ha_mem, ha_max⟩ := Finset.exists_max_image S (fun a ↦ ∑ i, rank i (a i))
    ⟨assign, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas, le_rfl⟩⟩
  obtain ⟨hfeasOpt, hcardOpt⟩ := (Finset.mem_filter.mp ha_mem).2
  refine ⟨assignOpt, isParetoOptimalMatching_iff.mpr
    ⟨hfeasOpt, fun ⟨assign', hfeas', hweak, i₀, himp⟩ ↦ ?_⟩, hcardOpt⟩
  have hcm_le : cardMatch assignOpt ≤ cardMatch assign' := Finset.card_le_card fun i hi ↦ by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    obtain ⟨j', hj', _⟩ := hweak i j hj; simp [hj']
  have hrank_sum_lt : ∑ i, rank i (assignOpt i) < ∑ i, rank i (assign' i) :=
    Finset.sum_lt_sum
      (fun i _ ↦ by
        rcases h0 : assignOpt i with _ | j
        · exact Nat.zero_le _
        · obtain ⟨j', hj', hle⟩ := hweak i j h0
          rw [hj']; exact hrank_mono i j' j hle)
      ⟨i₀, Finset.mem_univ _, by
      rcases himp with ⟨h0, hs⟩ | ⟨j, j', h0, h1, hlt⟩
      · obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hs; rw [h0, hj']
        exact Finset.card_pos.mpr
          ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, @le_refl J (pref i₀).toPreorder j'⟩⟩
      · rw [h0, h1]; exact hrank_lt i₀ j' j hlt⟩
  exact not_le_of_gt hrank_sum_lt (ha_max assign'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas', hcardOpt.trans hcm_le⟩))

/-- Every maximum-cardinality Pareto optimal partial matching also maximizes matched cardinality
over all capacity-feasible partial matchings. -/
theorem IsMaxCardParetoOptimalMatching.card_le_of_isPartialMatchingFeasible {I J : Type*}
    [Fintype I] [Finite J] [DecidableEq J] {c : J → ℕ} {pref : I → LinearOrder J}
    {assign : I → Option J} (hmax : IsMaxCardParetoOptimalMatching c pref assign)
    {assign' : I → Option J} (hfeas' : IsPartialMatchingFeasible c assign') :
    (Finset.univ.filter fun i ↦ (assign' i).isSome).card ≤
      (Finset.univ.filter fun i ↦ (assign i).isSome).card :=
  let ⟨assignOpt, hpoOpt, hcardOpt⟩ := exists_paretoOptimalMatching_ge_card pref hfeas'
  hcardOpt.trans (hmax.2 assignOpt hpoOpt)

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Soundness of `(CHA)_PO^R` optimality: any binary feasible `(u, x)` maximizing `chaObj` over
all feasible `(u', x')` of `(CHA)_PO^R` projects to a unique partial matching `assign` with
`partialAssignIndicator assign = x` and `IsMaxCardParetoOptimalMatching c pref assign`. -/
theorem IsCHAPORFeasible.isMaxCardParetoOptimalMatching_of_isMax [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ}
    (h : IsCHAPORFeasible c pref u x)
    (hmax : ∀ (u' : J → Fin (Fintype.card J) → ℝ) (x' : I → J → ℝ),
      IsCHAPORFeasible c pref u' x' → chaObj x' ≤ chaObj x) :
    ∃! assign : I → Option J,
      partialAssignIndicator assign = x ∧ IsMaxCardParetoOptimalMatching c pref assign := by
  obtain ⟨assign, hassign, hpo⟩ := h.isParetoOptimalMatching
  obtain ⟨_, -, huniq⟩ := existsUnique_partialAssign_of_isBinary_rowSum_le_one
    (isBinaryVec_partialAssignIndicator assign) (rowSum_partialAssignIndicator_le_one assign)
  refine ⟨assign, ⟨hassign, isMaxCardParetoOptimalMatching_iff.mpr ⟨hpo, fun assign' hpo' ↦ ?_⟩⟩,
    fun a' ha' ↦ (huniq a' (ha'.1.trans hassign.symm)).trans (huniq assign rfl).symm⟩
  obtain ⟨u', hu'⟩ := exists_isCHAPORFeasible_of_isParetoOptimalMatching hpo'
  have hle : chaObj (partialAssignIndicator assign') ≤ chaObj x := hmax u' _ hu'
  rw [← hassign, chaObj_partialAssignIndicator, chaObj_partialAssignIndicator] at hle
  exact_mod_cast hle

/-- Relaxed-LP optimality corollary for `(CHA)_PO^R`: any binary feasible `(u, x)` maximizing
`chaObj` over all relaxed feasible `(u', x')` projects to a unique maximum-cardinality Pareto
optimal partial matching `assign`. -/
theorem IsCHAPORFeasible.isMaxCardParetoOptimalMatching_of_relaxed_isMax [DecidableEq J]
    {c : J → ℕ} {pref : I → LinearOrder J} {u : J → Fin (Fintype.card J) → ℝ}
    {x : I → J → ℝ} (h : IsCHAPORFeasible c pref u x)
    (hmax : ∀ (u' : J → Fin (Fintype.card J) → ℝ) (x' : I → J → ℝ),
      IsCHAPORRelaxedFeasible c pref u' x' → chaObj x' ≤ chaObj x) :
    ∃! assign : I → Option J,
      partialAssignIndicator assign = x ∧ IsMaxCardParetoOptimalMatching c pref assign :=
  h.isMaxCardParetoOptimalMatching_of_isMax fun u' x' hx' ↦ hmax u' x' hx'.2

/-- Exact bidirectional characterization of maximum-cardinality Pareto optimal partial matchings
via `(CHA)_PO^R` optimality: `assign` is a maximum-cardinality Pareto optimal partial matching if
and only if `partialAssignIndicator assign` extends to a feasible solution of `(CHA)_PO^R`
maximizing `chaObj` over the `x`-relaxation. -/
theorem exists_isCHAPORFeasible_isMax_iff_isMaxCardParetoOptimalMatching [DecidableEq J]
    (c : J → ℕ) (pref : I → LinearOrder J) (assign : I → Option J) :
    (∃ u : J → Fin (Fintype.card J) → ℝ,
        IsCHAPORFeasible c pref u (partialAssignIndicator assign) ∧
        ∀ (u' : J → Fin (Fintype.card J) → ℝ) (x' : I → J → ℝ),
          IsCHAPORRelaxedFeasible c pref u' x' →
            chaObj x' ≤ chaObj (partialAssignIndicator assign)) ↔
      IsMaxCardParetoOptimalMatching c pref assign := by
  constructor
  · rintro ⟨u, hu, hmax⟩
    obtain ⟨a', ⟨ha', hmax_po⟩, -⟩ := hu.isMaxCardParetoOptimalMatching_of_relaxed_isMax hmax
    obtain ⟨_, -, huniq⟩ := existsUnique_partialAssign_of_isBinary_rowSum_le_one
      (isBinaryVec_partialAssignIndicator assign) (rowSum_partialAssignIndicator_le_one assign)
    exact ((huniq a' ha').trans (huniq assign rfl).symm) ▸ hmax_po
  · intro hmax_po
    obtain ⟨u, hu⟩ := exists_isCHAPORFeasible_of_isParetoOptimalMatching hmax_po.1
    refine ⟨u, hu, fun u' x' hx' ↦ ?_⟩
    obtain ⟨x'', hx'', hge⟩ := exists_isCHAPORFeasible_ge_of_relaxed hx'
    obtain ⟨assign'', hassign'', hpo''⟩ := hx''.isParetoOptimalMatching
    calc chaObj x' ≤ chaObj x'' := hge
      _ = ((Finset.univ.filter fun i ↦ (assign'' i).isSome).card : ℝ) := by
        rw [← hassign'', chaObj_partialAssignIndicator]
      _ ≤ ((Finset.univ.filter fun i ↦ (assign i).isSome).card : ℝ) :=
        Nat.cast_le.mpr (hmax_po.2 assign'' hpo'')
      _ = chaObj (partialAssignIndicator assign) := (chaObj_partialAssignIndicator assign).symm

/-- Existence and LP-optimality of a maximum-cardinality Pareto optimal matching in CHA via
`(CHA)_PO^R`. -/
theorem exists_max_card_paretoOptimalMatching_of_cha [DecidableEq J] (c : J → ℕ)
    (pref : I → LinearOrder J) :
    ∃ (assign : I → Option J) (u : J → Fin (Fintype.card J) → ℝ),
      IsCHAPORFeasible c pref u (partialAssignIndicator assign) ∧
        IsParetoOptimalMatching c pref assign ∧
        ∀ (u' : J → Fin (Fintype.card J) → ℝ) (x' : I → J → ℝ),
          IsCHAPORRelaxedFeasible c pref u' x' →
            chaObj x' ≤ chaObj (partialAssignIndicator assign) := by
  classical
  let cardMatch (a : I → Option J) := (Finset.univ.filter fun i ↦ (a i).isSome).card
  obtain ⟨assign₀, ha₀_mem, ha₀_max⟩ := Finset.exists_max_image
    (Finset.univ.filter (IsPartialMatchingFeasible c)) cardMatch
    ⟨fun _ ↦ none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by simp⟩⟩
  obtain ⟨assign, hpo, hcard_ge⟩ :=
    exists_paretoOptimalMatching_ge_card pref (Finset.mem_filter.mp ha₀_mem).2
  obtain ⟨u, hu⟩ := exists_isCHAPORFeasible_of_isParetoOptimalMatching hpo
  refine ⟨assign, u, hu, hpo, fun u' x' hx' ↦ ?_⟩
  obtain ⟨x'', hx'', hge⟩ := exists_isCHAPORFeasible_ge_of_relaxed hx'
  obtain ⟨assign'', ⟨hassign'', hfeas''⟩, -⟩ := existsUnique_partialAssign_of_isCHAPORFeasible hx''
  calc chaObj x' ≤ chaObj x'' := hge
    _ = (cardMatch assign'' : ℝ) := by rw [← hassign'', chaObj_partialAssignIndicator]
    _ ≤ (cardMatch assign₀ : ℝ) := Nat.cast_le.mpr
      (ha₀_max assign'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas''⟩))
    _ ≤ (cardMatch assign : ℝ) := Nat.cast_le.mpr hcard_ge
    _ = chaObj (partialAssignIndicator assign) := (chaObj_partialAssignIndicator assign).symm

end MaxCardParetoOptimal

/-! ### Non-degenerate strictly partial CHA witness -/

section NondegenerateWitness

private def chaWitnessCap : Fin 2 → ℕ := fun _ ↦ 1

private def chaWitnessRank : Fin 3 → Fin 2 → Fin 2 := ![![0, 1], ![0, 1], ![1, 0]]

private lemma chaWitnessRank_injective (i : Fin 3) :
    Function.Injective (chaWitnessRank i) := fun a b h ↦ by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

@[instance_reducible]
private def chaWitnessPref (i : Fin 3) : LinearOrder (Fin 2) :=
  LinearOrder.lift' (chaWitnessRank i) (chaWitnessRank_injective i)

private lemma chaWitnessPref_lt_iff (i : Fin 3) (j₁ j₂ : Fin 2) :
    (chaWitnessPref i).lt j₁ j₂ ↔ chaWitnessRank i j₁ < chaWitnessRank i j₂ := by
  change (chaWitnessRank i j₁ < chaWitnessRank i j₂) ↔ _; rfl

private def chaWitnessAssign : Fin 3 → Option (Fin 2) := ![some 0, some 1, none]

private def chaWitnessU : Fin 2 → Fin (Fintype.card (Fin 2)) → ℝ :=
  fun j r ↦ if j.1 = r.1 then 1 else 0

private lemma chaWitness_sum_u (j : Fin 2) :
    ∑ r : Fin (Fintype.card (Fin 2)), chaWitnessU j r = 1 := by
  rw [show (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  fin_cases j <;> simp [chaWitnessU, Fintype.card_fin]

private lemma chaWitness_chapo_feasible :
    IsCHAPORFeasible chaWitnessCap chaWitnessPref chaWitnessU
      (partialAssignIndicator chaWitnessAssign) := by
  have hcol (j : Fin 2) : ∑ i : Fin 3, partialAssignIndicator chaWitnessAssign i j = 1 := by
    rw [colSum_partialAssignIndicator, show (Finset.univ.filter fun i : Fin 3 ↦
      chaWitnessAssign i = some j).card = 1 by fin_cases j <;> decide]; norm_num
  refine isCHAPORFeasible_iff.mpr
    ⟨isBinaryVec_partialAssignIndicator chaWitnessAssign, isCHAPORRelaxedFeasible_iff.mpr
      ⟨fun j r ↦ by dsimp [chaWitnessU]; split_ifs <;> simp [isBinary_iff],
        fun i j ↦ (isBinaryVec_partialAssignIndicator chaWitnessAssign i j).nonneg,
        rowSum_partialAssignIndicator_le_one chaWitnessAssign, fun j ↦ (chaWitness_sum_u j).le,
        fun r _ ↦ by
          rw [Fin.sum_univ_two]
          rcases (by decide : ∀ x : Fin (Fintype.card (Fin 2)), x = 0 ∨ x = 1) r with
            rfl | rfl <;> simp [chaWitnessU, Fintype.card_fin],
        fun r hr ↦ by
          rcases (by decide : ∀ x : Fin (Fintype.card (Fin 2)), x = 0 ∨ x = 1) r with
            rfl | rfl
          · simp at hr
          · rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [chaWitnessU, Fintype.card_fin],
        fun j ↦ by rw [hcol j, chaWitness_sum_u j]; simp [chaWitnessCap],
        fun j ↦ by rw [hcol j, chaWitness_sum_u j]; simp [chaWitnessCap],
        fun i j r ↦ ?_, fun i j ↦ ?_⟩⟩
  · rw [partialAssignIndicator_apply, Finset.sum_filter, Fin.sum_univ_two]
    simp only [chaWitnessPref_lt_iff]
    rcases (by decide : ∀ x : Fin (Fintype.card (Fin 2)), x = 0 ∨ x = 1) r with rfl | rfl
    · rw [show Finset.Iio (0 : Fin (Fintype.card (Fin 2))) = ∅ by decide, Finset.sum_empty]
      (fin_cases i <;> fin_cases j <;>
        simp [chaWitnessAssign, chaWitnessU, chaWitnessRank, Fintype.card_fin]); norm_num
    · rw [show Finset.Iio (1 : Fin (Fintype.card (Fin 2))) = {0} by decide, Finset.sum_singleton]
      fin_cases i <;> fin_cases j <;>
        simp [chaWitnessAssign, chaWitnessU, chaWitnessRank, Fintype.card_fin] <;> norm_num
  · rw [chaWitness_sum_u j, sub_self]
    exact Finset.sum_nonneg fun j' _ ↦
      (isBinaryVec_partialAssignIndicator chaWitnessAssign i j').nonneg

/-- Non-degenerate strictly partial matching witness for `(CHA)_PO^R` on `I = Fin 3`,
`J = Fin 2` with unit capacities `c = ![1, 1]` and distinct customer preferences:
`assign = ![some 0, some 1, none]` is maximum-cardinality Pareto optimal of cardinality `2` while
leaving customer `2` unmatched. -/
theorem cha_partial_nondegenerate_witness :
    ∃ (c : Fin 2 → ℕ) (pref : Fin 3 → LinearOrder (Fin 2))
      (assign : Fin 3 → Option (Fin 2)),
      IsMaxCardParetoOptimalMatching c pref assign ∧
        (∃ u : Fin 2 → Fin 2 → ℝ,
          IsCHAPORFeasible c pref u (partialAssignIndicator assign)) ∧
        chaObj (partialAssignIndicator assign) = 2 ∧
        assign 2 = none := by
  have hu := chaWitness_chapo_feasible
  have hobj : chaObj (partialAssignIndicator chaWitnessAssign) = 2 := by
    rw [chaObj_partialAssignIndicator, show (Finset.univ.filter fun i : Fin 3 ↦
      (chaWitnessAssign i).isSome).card = 2 by decide]; norm_num
  have hmax : ∀ (u' : Fin 2 → Fin 2 → ℝ) (x' : Fin 3 → Fin 2 → ℝ),
      IsCHAPORRelaxedFeasible chaWitnessCap chaWitnessPref u' x' →
        chaObj x' ≤ chaObj (partialAssignIndicator chaWitnessAssign) := by
    intro u' x' hx'
    obtain ⟨-, -, -, hu_open, -, -, hcap0, -, -, -⟩ := isCHAPORRelaxedFeasible_iff.mp hx'
    have hcol_le (j : Fin 2) : ∑ i : Fin 3, x' i j ≤ 1 := by
      have h1 := hcap0 j; have h2 := hu_open j
      have hc1 : (chaWitnessCap j : ℝ) = 1 := by simp [chaWitnessCap]
      linarith
    calc chaObj x' = ∑ j : Fin 2, ∑ i : Fin 3, x' i j := by rw [chaObj_apply, Finset.sum_comm]
      _ ≤ ∑ _ : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcol_le j
      _ = 2 := by simp
      _ = chaObj (partialAssignIndicator chaWitnessAssign) := hobj.symm
  exact ⟨chaWitnessCap, chaWitnessPref, chaWitnessAssign,
    (exists_isCHAPORFeasible_isMax_iff_isMaxCardParetoOptimalMatching
      chaWitnessCap chaWitnessPref chaWitnessAssign).mp ⟨chaWitnessU, hu, hmax⟩,
    ⟨chaWitnessU, hu⟩, hobj, rfl⟩

end NondegenerateWitness

end Papers.arxiv_2507_21944
