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

public import Papers.arxiv_2507_21944.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Calvete Bilevel Stability and Example 1

Formalizes Remark 1, Example 1 (Tables 1a and 1b), and Remark 2 from Sections 2 and 3 of
Domínguez and Jaime-Alcántara, *Stable formulations for the Capacitated Facility Location Problem
with Customer Preferences* (`arXiv:2507.21944v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_21944.calveteSecondLevelObj_assignIndicator`,
  `Papers.arxiv_2507_21944.isFeasibleAlloc_comp_perm`,
  `Papers.arxiv_2507_21944.IsCalveteFeasible.isCyclicCoalitionStableSol`,
  `Papers.arxiv_2507_21944.IsCalveteFeasible.isPairwiseStableSol`,
  `Papers.arxiv_2507_21944.IsCalveteFeasible.isCustomerStableSol`: Remark 1 (bilevel feasibility
  implies cyclic-coalition, pairwise, and customer stability).
- `Papers.arxiv_2507_21944.rankLinearOrder`: injective-ranking linear order on `Fin n`.
- `Papers.arxiv_2507_21944.ex1Cap`, `Papers.arxiv_2507_21944.ex1PrefMatA`,
  `Papers.arxiv_2507_21944.ex1PrefA`, `Papers.arxiv_2507_21944.isPrefMatrix_ex1A`,
  `Papers.arxiv_2507_21944.ex1_table1a_all_feasible_cyclicStable`,
  `Papers.arxiv_2507_21944.ex1_table1a_all_feasible_cyclicStableSol`,
  `Papers.arxiv_2507_21944.ex1_table1a_unique_optimal`: Example 1 (Table 1a).
- `Papers.arxiv_2507_21944.ex1RankB`, `Papers.arxiv_2507_21944.ex1PrefMatB`,
  `Papers.arxiv_2507_21944.ex1PrefB`, `Papers.arxiv_2507_21944.isPrefMatrix_ex1B`,
  `Papers.arxiv_2507_21944.ex1Y01`, `Papers.arxiv_2507_21944.ex1Assign7a`,
  `Papers.arxiv_2507_21944.ex1Assign7b`, `Papers.arxiv_2507_21944.ex1Assign8`,
  `Papers.arxiv_2507_21944.ex1_table1b_plants01`,
  `Papers.arxiv_2507_21944.ex1_table1b_plants01_opt_iff`, `Papers.arxiv_2507_21944.ex1Y02`,
  `Papers.arxiv_2507_21944.ex1Assign6`, `Papers.arxiv_2507_21944.ex1_table1b_plants02_unique`,
  `Papers.arxiv_2507_21944.ex1_bilevel_two_plants_open`: Example 1 (Table 1b & plant count).
- `Papers.arxiv_2507_21944.exists_cyclicCoalitionStableSol_not_isCalveteFeasible`: Remark 2.

## Source correspondence

Corresponds to `CFLP_with_preferences-FINAL.tex`:
- Section 2, Tables 1a & 1b, Example 1: `ex1Cap`, `ex1PrefMatA`,
  `ex1PrefA`, `isPrefMatrix_ex1A`, `ex1_table1a_all_feasible_cyclicStable`,
  `ex1_table1a_unique_optimal`, `ex1PrefMatB`, `ex1PrefB`, `isPrefMatrix_ex1B`,
  `ex1_table1b_plants01`, `ex1_table1b_plants01_opt_iff`, `ex1_table1b_plants02_unique`,
  `ex1_bilevel_two_plants_open`.
- Section 3, Remarks 1–2: `isFeasibleAlloc_comp_perm`,
  `IsCalveteFeasible.isCyclicCoalitionStableSol`, `IsCalveteFeasible.isPairwiseStableSol`,
  `IsCalveteFeasible.isCustomerStableSol`, `exists_cyclicCoalitionStableSol_not_isCalveteFeasible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_21944

open Optimization

/-! ### Remark 1: Calvete bilevel feasibility implies cyclic-coalition stability -/

section Remark1

/-- Evaluation of `calveteSecondLevelObj` on `assignIndicator` equals `∑ i, p i (assign i)`. -/
theorem calveteSecondLevelObj_assignIndicator {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (p : I → J → ℝ) (assign : I → J) :
    calveteSecondLevelObj p (assignIndicator (R := ℝ) assign) = ∑ i, p i (assign i) := by
  rw [calveteSecondLevelObj_def p (assignIndicator (R := ℝ) assign)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [assignIndicator_apply]

/-- Permuting customers via `σ : Equiv.Perm I` preserves `IsFeasibleAlloc`. -/
theorem isFeasibleAlloc_comp_perm {I J : Type*} [Fintype I] [DecidableEq J]
    {c : J → ℕ} {openPlants : J → Prop} {assign : I → J}
    (h : IsFeasibleAlloc c openPlants assign) (σ : Equiv.Perm I) :
    IsFeasibleAlloc c openPlants (assign ∘ σ) := by
  rw [isFeasibleAlloc_iff] at h ⊢
  refine ⟨fun i ↦ h.1 (σ i), fun j ↦ ?_⟩
  have hcard : (Finset.univ.filter fun i : I ↦ assign (σ i) = j).card =
      (Finset.univ.filter fun i : I ↦ assign i = j).card :=
    Finset.card_bij (fun i _ ↦ σ i)
      (fun _ hi ↦ by simpa using (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ heq ↦ σ.injective heq)
      (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
  change (Finset.univ.filter fun i : I ↦ assign (σ i) = j).card ≤ c j
  rw [hcard]; exact h.2 j

private lemma isCalveteSecondLevelFeasible_assignIndicator {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {c : J → ℕ} {y : J → ℝ} (hy : IsBinaryVec y) {assign : I → J}
    (h : IsFeasibleAlloc c (fun j ↦ y j = 1) assign) :
    IsCalveteSecondLevelFeasible c y (assignIndicator (R := ℝ) assign) := by
  have hloc := (isBinaryLocAlloc_assignIndicator_iff assign).mpr ⟨hy, h⟩
  have hloc' :=
    (isBinaryLocAlloc_iff (c := c) (y := y) (x := assignIndicator (R := ℝ) assign)).mp hloc
  rw [isCalveteSecondLevelFeasible_iff (c := c) (y := y) (x := assignIndicator (R := ℝ) assign)]
  exact ⟨hloc'.2.1, hloc'.2.2.1, hloc'.2.2.2.1⟩

/-- **Remark 1:** Every solution `(y, x)` feasible for `\eqref{BMCalvete}` is cyclic-coalition
stable. -/
theorem IsCalveteFeasible.isCyclicCoalitionStableSol {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {c : J → ℕ} {pref : I → LinearOrder J} {p : I → J → ℝ}
    (hp : IsPrefMatrix pref p) {y : J → ℝ} {x : I → J → ℝ}
    (hfeas : IsCalveteFeasible c p y x) :
    IsCyclicCoalitionStableSol c pref y x := by
  classical
  rw [isCalveteFeasible_iff] at hfeas; rcases hfeas with ⟨h1, h2⟩
  rw [isCalveteFirstLevelFeasible_iff] at h1; rw [isCalveteSecondLevelOptimal_iff] at h2
  have hy := h1.1; have hmin := h2.2
  have hxloc := h2.1.isBinaryLocAlloc hy
  obtain ⟨assign, ⟨hassign_eq, hassign_feas⟩, -⟩ := existsUnique_assign_of_isBinaryLocAlloc hxloc
  have hobj_x : calveteSecondLevelObj p x = ∑ i, p i (assign i) := by
    rw [← hassign_eq, calveteSecondLevelObj_assignIndicator]
  rw [isCyclicCoalitionStableSol_iff]
  refine ⟨assign, hassign_eq, hxloc, ?_⟩
  rw [isCyclicCoalitionStable_iff, isPairwiseStable_iff, isCustomerStable_iff]
  refine ⟨⟨⟨hassign_feas, ?_⟩, ?_⟩, ?_⟩
  · intro i hbc; rw [isBlockingCustomer_iff] at hbc; rcases hbc with ⟨j', hj'lt, hj'open, hj'cap⟩
    let assign' : I → J := Function.update assign i j'
    have hfeas' : IsFeasibleAlloc c (fun j ↦ y j = 1) assign' := by
      rw [isFeasibleAlloc_iff] at hassign_feas ⊢
      refine ⟨fun k ↦ by by_cases hk : k = i <;> simp [assign', hk, hj'open, hassign_feas.1],
        fun j ↦ ?_⟩
      by_cases hj : j = j'
      · rw [hj]
        have hne : assign i ≠ j' := (@ne_of_lt J (pref i).toPreorder _ _ hj'lt).symm
        have hsub : Finset.univ.filter (fun k : I ↦ assign' k = j') ⊆
            insert i (Finset.univ.filter fun k : I ↦ assign k = j') := fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          by_cases hki : k = i
          · simp [hki]
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k,
              by simpa [assign', hki] using hk.2⟩)
        calc (Finset.univ.filter fun k : I ↦ assign' k = j').card
            ≤ (insert i (Finset.univ.filter fun k : I ↦ assign k = j')).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter fun k : I ↦ assign k = j').card + 1 :=
              Finset.card_insert_of_notMem (by simp [hne])
          _ ≤ c j' := hj'cap
      · exact (Finset.card_le_card fun k hk ↦ by
          rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ k, ?_⟩
          by_cases hki : k = i
          · exact absurd (by simpa [assign', hki] using hk.2.symm) hj
          · simpa [assign', hki] using hk.2).trans (hassign_feas.2 j)
    have hx' := isCalveteSecondLevelFeasible_assignIndicator hy hfeas'
    have hplt : p i j' < p i (assign i) := (isPrefMatrix_iff.mp hp i j' (assign i)).mpr hj'lt
    have hlt_obj : calveteSecondLevelObj p (assignIndicator (R := ℝ) assign') <
        calveteSecondLevelObj p x := by
      rw [calveteSecondLevelObj_assignIndicator, hobj_x]
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, by simpa [assign'] using hplt⟩
      by_cases hki : k = i
      · subst hki; simpa [assign'] using hplt.le
      · simp [assign', hki]
    exact not_lt_of_ge (hmin _ hx') hlt_obj
  · intro i₁ i₂ hbp; rw [isBlockingPair_iff] at hbp; rcases hbp with ⟨-, hlt1, hlt2⟩
    let assign' : I → J := assign ∘ Equiv.swap i₁ i₂
    have hx' := isCalveteSecondLevelFeasible_assignIndicator hy
      (isFeasibleAlloc_comp_perm hassign_feas (Equiv.swap i₁ i₂))
    have hp1 := (isPrefMatrix_iff.mp hp i₁ (assign i₂) (assign i₁)).mpr hlt1
    have hp2 := (isPrefMatrix_iff.mp hp i₂ (assign i₁) (assign i₂)).mpr hlt2
    have hlt_obj : calveteSecondLevelObj p (assignIndicator (R := ℝ) assign') <
        calveteSecondLevelObj p x := by
      rw [calveteSecondLevelObj_assignIndicator, hobj_x]
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, by simpa [assign'] using hp1⟩
      by_cases hk1 : k = i₁
      · subst hk1; simpa [assign'] using hp1.le
      · by_cases hk2 : k = i₂
        · subst hk2; simpa [assign'] using hp2.le
        · simp [assign', Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    exact not_lt_of_ge (hmin _ hx') hlt_obj
  · intro S hbs; rw [isBlockingSet_iff] at hbs; rcases hbs with ⟨hcard, γ, hγ⟩
    let σ : Equiv.Perm I :=
      { toFun := fun i ↦ if hi : i ∈ S then (γ ⟨i, hi⟩).1 else i
        invFun := fun i ↦ if hi : i ∈ S then (γ.symm ⟨i, hi⟩).1 else i
        left_inv := fun i ↦ if hi : i ∈ S then by simp [hi, (γ ⟨i, hi⟩).2] else by simp [hi]
        right_inv := fun i ↦
          if hi : i ∈ S then by simp [hi, (γ.symm ⟨i, hi⟩).2] else by simp [hi] }
    have hx' := isCalveteSecondLevelFeasible_assignIndicator hy
      (isFeasibleAlloc_comp_perm hassign_feas σ)
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hplt₀ := (isPrefMatrix_iff.mp hp i₀ (assign (γ ⟨i₀, hi₀⟩).1) (assign i₀)).mpr
      (hγ ⟨i₀, hi₀⟩)
    have hlt_obj : calveteSecondLevelObj p (assignIndicator (R := ℝ) (assign ∘ σ)) <
        calveteSecondLevelObj p x := by
      rw [calveteSecondLevelObj_assignIndicator, hobj_x]
      refine Finset.sum_lt_sum (fun k _ ↦ ?_)
        ⟨i₀, Finset.mem_univ i₀, by simpa [σ, hi₀] using hplt₀⟩
      by_cases hk : k ∈ S
      · have hplt := (isPrefMatrix_iff.mp hp k (assign (γ ⟨k, hk⟩).1) (assign k)).mpr (hγ ⟨k, hk⟩)
        simpa [σ, hk] using hplt.le
      · simp [σ, hk]
    exact not_lt_of_ge (hmin _ hx') hlt_obj

/-- **Remark 1 (pairwise stability corollary):** Every solution feasible for `\eqref{BMCalvete}`
is pairwise stable. -/
theorem IsCalveteFeasible.isPairwiseStableSol {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {c : J → ℕ} {pref : I → LinearOrder J} {p : I → J → ℝ}
    (hp : IsPrefMatrix pref p) {y : J → ℝ} {x : I → J → ℝ}
    (hfeas : IsCalveteFeasible c p y x) : IsPairwiseStableSol c pref y x := by
  obtain ⟨assign, hassign, hxloc, hstable⟩ :=
    isCyclicCoalitionStableSol_iff.mp (hfeas.isCyclicCoalitionStableSol hp)
  exact isPairwiseStableSol_iff.mpr ⟨assign, hassign, hxloc, hstable.isPairwiseStable⟩

/-- **Remark 1 (customer stability corollary):** Every solution feasible for `\eqref{BMCalvete}`
is customer stable. -/
theorem IsCalveteFeasible.isCustomerStableSol {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {c : J → ℕ} {pref : I → LinearOrder J} {p : I → J → ℝ}
    (hp : IsPrefMatrix pref p) {y : J → ℝ} {x : I → J → ℝ}
    (hfeas : IsCalveteFeasible c p y x) : IsCustomerStableSol c pref y x := by
  obtain ⟨assign, hassign, hxloc, hstable⟩ :=
    isPairwiseStableSol_iff.mp (hfeas.isPairwiseStableSol hp)
  exact isCustomerStableSol_iff.mpr ⟨assign, hassign, hxloc, hstable.isCustomerStable⟩

end Remark1

/-! ### Ranking-induced linear preferences on `Fin n` -/

section RankOrder

/-- Linear order on `Fin n` induced by an injective ranking `rank : Fin n → ℕ`, where smaller
`rank` values correspond to strictly preferred elements. -/
@[instance_reducible]
noncomputable def rankLinearOrder {n : ℕ} (rank : Fin n → ℕ) (hinj : Function.Injective rank) :
    LinearOrder (Fin n) :=
  LinearOrder.lift' rank hinj

lemma rankLinearOrder_def {n : ℕ} (rank : Fin n → ℕ) (hinj : Function.Injective rank) :
    rankLinearOrder rank hinj = LinearOrder.lift' rank hinj := by rfl

lemma rankLinearOrder_lt_iff {n : ℕ} (rank : Fin n → ℕ) (hinj : Function.Injective rank)
    (j₁ j₂ : Fin n) : (rankLinearOrder rank hinj).lt j₁ j₂ ↔ rank j₁ < rank j₂ := by rfl

end RankOrder

/-! ### Example 1 (Tables 1a & 1b) and Remark 2 -/

section Example1

/-- Plant capacities `c j = 2` in Example 1 (`|I| = |J| = 4`). -/
def ex1Cap : Fin 4 → ℕ := fun _ ↦ 2

lemma ex1Cap_def : ex1Cap = fun _ ↦ 2 := by rfl

@[simp, grind =] lemma ex1Cap_apply (j : Fin 4) : ex1Cap j = 2 := by rfl

/-- Preference matrix `(p i j)` from Table 1a. -/
def ex1PrefMatA : Fin 4 → Fin 4 → ℝ :=
  ![![1, 2, 3, 4], ![1, 3, 9, 27], ![1, 4, 16, 64], ![1, 10, 100, 1000]]

lemma ex1PrefMatA_def :
    ex1PrefMatA = ![![1, 2, 3, 4], ![1, 3, 9, 27], ![1, 4, 16, 64], ![1, 10, 100, 1000]] := by rfl

@[simp, grind =]
lemma ex1PrefMatA_apply (i j : Fin 4) :
    ex1PrefMatA i j =
      (![![1, 2, 3, 4], ![1, 3, 9, 27], ![1, 4, 16, 64], ![1, 10, 100, 1000]] :
        Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- Strict preference rankings in Table 1a: every customer shares `0 ≺ 1 ≺ 2 ≺ 3`. -/
@[instance_reducible]
def ex1PrefA : Fin 4 → LinearOrder (Fin 4) := fun _ ↦ inferInstance

lemma ex1PrefA_def : ex1PrefA = fun _ ↦ (inferInstance : LinearOrder (Fin 4)) := by rfl

lemma ex1PrefA_lt_iff (i j₁ j₂ : Fin 4) : (ex1PrefA i).lt j₁ j₂ ↔ j₁ < j₂ := by rfl

private lemma ex1PrefMatA_strictMono (i : Fin 4) : StrictMono (ex1PrefMatA i) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [ex1PrefMatA_apply] <;> norm_num

/-- `ex1PrefMatA` faithfully represents `ex1PrefA`. -/
theorem isPrefMatrix_ex1A : IsPrefMatrix ex1PrefA ex1PrefMatA := by
  rw [isPrefMatrix_iff]; intro i j j'; rw [ex1PrefA_lt_iff]
  exact (ex1PrefMatA_strictMono i).lt_iff_lt

private lemma ex1_two_open_card_eq_two {j₁ j₂ : Fin 4} (hlt : j₁ < j₂) {assign : Fin 4 → Fin 4}
    (hfeas : IsFeasibleAlloc ex1Cap (fun j ↦ j = j₁ ∨ j = j₂) assign) :
    (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₁).card = 2 ∧
      (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₂).card = 2 := by
  rw [isFeasibleAlloc_iff] at hfeas
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₁)
      (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₂) :=
    Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
      (ne_of_lt hlt) (((Finset.mem_filter.mp hi₁).2.symm).trans (Finset.mem_filter.mp hi₂).2)
  have hunion : (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₁) ∪
      (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₂) = Finset.univ := by
    ext i; simpa using hfeas.1 i
  have hsum := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hsum
  have hc₁ : (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₁).card ≤ 2 := hfeas.2 j₁
  have hc₂ : (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₂).card ≤ 2 := hfeas.2 j₂
  omega

/-- **Example 1 (Table 1a, stability of all feasible allocations):** When any two plants
`j₁ < j₂` are open, every feasible allocation is cyclic-coalition stable. -/
theorem ex1_table1a_all_feasible_cyclicStable {j₁ j₂ : Fin 4} (hlt : j₁ < j₂)
    {assign : Fin 4 → Fin 4}
    (hfeas : IsFeasibleAlloc ex1Cap (fun j ↦ j = j₁ ∨ j = j₂) assign) :
    IsCyclicCoalitionStable ex1Cap ex1PrefA (fun j ↦ j = j₁ ∨ j = j₂) assign := by
  have hcards := ex1_two_open_card_eq_two hlt hfeas
  rw [isCyclicCoalitionStable_iff, isPairwiseStable_iff, isCustomerStable_iff]
  refine ⟨⟨⟨hfeas, ?_⟩, ?_⟩, ?_⟩
  · intro i hbc; rw [isBlockingCustomer_iff] at hbc; rcases hbc with ⟨j', -, hj'open, hj'lt⟩
    rcases hj'open with rfl | rfl
    · rw [hcards.1, ex1Cap_apply] at hj'lt; omega
    · rw [hcards.2, ex1Cap_apply] at hj'lt; omega
  · intro i₁ i₂ hbp; rw [isBlockingPair_iff] at hbp; rcases hbp with ⟨-, h1, h2⟩
    rw [ex1PrefA_lt_iff] at h1 h2; exact lt_asymm h1 h2
  · intro S hbs; rw [isBlockingSet_iff] at hbs; rcases hbs with ⟨hcard, γ, hγ⟩
    have hsum_le : (∑ i : S, ((assign (γ i).1 : ℕ) + 1)) ≤ ∑ i : S, (assign i.1 : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ Nat.succ_le_of_lt ((ex1PrefA_lt_iff _ _ _).mp (hγ i))
    have hperm : ∑ i : S, (assign (γ i).1 : ℕ) = ∑ i : S, (assign i.1 : ℕ) :=
      Equiv.sum_comp γ (fun i : S ↦ (assign i.1 : ℕ))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one, hperm] at hsum_le
    omega

/-- Matrix-solution form of `ex1_table1a_all_feasible_cyclicStable` for two open plants. -/
theorem ex1_table1a_all_feasible_cyclicStableSol {j₁ j₂ : Fin 4} (hlt : j₁ < j₂)
    {x : Fin 4 → Fin 4 → ℝ}
    (hfeas : IsCalveteSecondLevelFeasible ex1Cap
      (fun j ↦ if j = j₁ ∨ j = j₂ then 1 else 0) x) :
    IsCyclicCoalitionStableSol ex1Cap ex1PrefA
      (fun j ↦ if j = j₁ ∨ j = j₂ then 1 else 0) x := by
  let y : Fin 4 → ℝ := fun j ↦ if j = j₁ ∨ j = j₂ then 1 else 0
  have hy : IsBinaryVec y := isBinaryVec_iff.mpr fun j ↦ by
    by_cases h : j = j₁ ∨ j = j₂ <;> simp [y, h]
  have hxloc := hfeas.isBinaryLocAlloc hy
  obtain ⟨assign, ⟨hassign_eq, hassign_feas⟩, -⟩ := existsUnique_assign_of_isBinaryLocAlloc hxloc
  have hopen : (fun j ↦ y j = 1) = fun j ↦ j = j₁ ∨ j = j₂ := by
    ext j; by_cases h : j = j₁ ∨ j = j₂ <;> simp [y, h]
  exact isCyclicCoalitionStableSol_iff.mpr ⟨assign, hassign_eq, hxloc,
    hopen ▸ ex1_table1a_all_feasible_cyclicStable hlt (hopen ▸ hassign_feas)⟩

private lemma ex1_two_open_firstLevel {j₁ j₂ : Fin 4} (hlt : j₁ < j₂) :
    IsCalveteFirstLevelFeasible (Fin 4) ex1Cap (fun j ↦ if j = j₁ ∨ j = j₂ then 1 else 0) := by
  let y : Fin 4 → ℝ := fun j ↦ if j = j₁ ∨ j = j₂ then 1 else 0
  have hy : IsBinaryVec y := isBinaryVec_iff.mpr fun j ↦ by
    by_cases h : j = j₁ ∨ j = j₂ <;> simp [y, h]
  rw [isCalveteFirstLevelFeasible_iff]
  refine ⟨hy, ?_⟩
  have hsum : ∑ j : Fin 4, (ex1Cap j : ℝ) * y j = 4 := by
    fin_cases j₁ <;> fin_cases j₂
    all_goals try (exfalso; revert hlt; decide)
    all_goals simp [y, Fin.sum_univ_four, ex1Cap_apply]; norm_num
  rw [hsum, Fintype.card_fin]; norm_num

private lemma ex1_two_open_sum_decomp (p : Fin 4 → Fin 4 → ℝ) {j₁ j₂ : Fin 4}
    {assign : Fin 4 → Fin 4} (hfeas : IsFeasibleAlloc ex1Cap (fun j ↦ j = j₁ ∨ j = j₂) assign) :
    ∑ i : Fin 4, p i (assign i) = (∑ i : Fin 4, p i j₁) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ assign i = j₂), (p i j₂ - p i j₁) := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h2 : assign i = j₂
  · simp [h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero,
      ((isFeasibleAlloc_iff.mp hfeas).1 i).resolve_right h2]

private lemma ex1PrefMatA_diff_strictMono {j₁ j₂ : Fin 4} (hlt : j₁ < j₂) :
    StrictMono (fun i : Fin 4 ↦ ex1PrefMatA i j₂ - ex1PrefMatA i j₁) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases j₁ <;> fin_cases j₂
  all_goals try (exfalso; revert hlt; decide)
  all_goals fin_cases i <;> simp [ex1PrefMatA_apply] <;> norm_num

/-- **Example 1 (Table 1a, uniqueness of bilevel optimum):** For any two open plants `j₁ < j₂`,
the unique second-level optimal (and bilevel feasible) allocation assigns customers 3 and 4
(`i ≥ 2`) to their preferred plant `j₁` and customers 1 and 2 (`i < 2`) to `j₂`. -/
theorem ex1_table1a_unique_optimal {j₁ j₂ : Fin 4} (hlt : j₁ < j₂) :
    let y : Fin 4 → ℝ := fun j ↦ if j = j₁ ∨ j = j₂ then 1 else 0
    let xStar : Fin 4 → Fin 4 → ℝ :=
      assignIndicator (R := ℝ) (fun i : Fin 4 ↦ if i.1 < 2 then j₂ else j₁)
    IsCalveteFeasible ex1Cap ex1PrefMatA y xStar ∧
      IsCalveteSecondLevelOptimal ex1Cap ex1PrefMatA y xStar ∧
      ∀ x, IsCalveteSecondLevelOptimal ex1Cap ex1PrefMatA y x → x = xStar := by
  intro y xStar
  let assignStar : Fin 4 → Fin 4 := fun i ↦ if i.1 < 2 then j₂ else j₁
  have hy1 := ex1_two_open_firstLevel hlt
  have hy := ((isCalveteFirstLevelFeasible_iff (Fin 4)).mp hy1).1
  have hopen : (fun j ↦ y j = 1) = fun j ↦ j = j₁ ∨ j = j₂ := by
    ext j; by_cases h : j = j₁ ∨ j = j₂ <;> simp [y, h]
  have hne := ne_of_lt hlt
  have hfeasStar_alloc : IsFeasibleAlloc ex1Cap (fun j ↦ j = j₁ ∨ j = j₂) assignStar := by
    rw [isFeasibleAlloc_iff]
    refine ⟨fun i ↦ by by_cases hi : i.1 < 2 <;> simp [assignStar, hi], fun j ↦ ?_⟩
    fin_cases j₁ <;> fin_cases j₂ <;>
      first | (exfalso; revert hlt; decide) | (fin_cases j <;> simp only [assignStar,
        ex1Cap_apply] <;> decide)
  have hxStar_feas :=
    isCalveteSecondLevelFeasible_assignIndicator hy (hopen.symm ▸ hfeasStar_alloc)
  let Δ : Fin 4 → ℝ := fun i ↦ ex1PrefMatA i j₂ - ex1PrefMatA i j₁
  have hΔ := ex1PrefMatA_diff_strictMono hlt
  have hsStar : (Finset.univ.filter fun i : Fin 4 ↦ assignStar i = j₂) = {0, 1} := by
    ext i; fin_cases i <;> simp [assignStar, hne]
  have hsumStar : ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ assignStar i = j₂), Δ i =
      Δ 0 + Δ 1 := by rw [hsStar, Finset.sum_pair (by decide)]
  have hstrict_lt : ∀ {x : Fin 4 → Fin 4 → ℝ},
      IsCalveteSecondLevelFeasible ex1Cap y x → x ≠ xStar →
      calveteSecondLevelObj ex1PrefMatA xStar < calveteSecondLevelObj ex1PrefMatA x := by
    intro x hx hne_x
    obtain ⟨assign, ⟨hassign_eq, hassign_feas⟩, -⟩ :=
      existsUnique_assign_of_isBinaryLocAlloc (hx.isBinaryLocAlloc hy)
    have hfeas' : IsFeasibleAlloc ex1Cap (fun j ↦ j = j₁ ∨ j = j₂) assign := hopen ▸ hassign_feas
    have hcard₂ := (ex1_two_open_card_eq_two hlt hfeas').2
    have hne_s₂ : (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₂) ≠ {0, 1} := by
      intro heq; apply hne_x; rw [← hassign_eq]; congr 1; ext i
      have hi2 : assign i = j₂ ↔ i.1 < 2 := by
        have hmem : i ∈ Finset.univ.filter (fun i : Fin 4 ↦ assign i = j₂) ↔
            i ∈ ({0, 1} : Finset (Fin 4)) := by rw [heq]
        fin_cases i <;> simpa using hmem
      by_cases hi : i.1 < 2
      · simp [hi, hi2.mpr hi]
      · simp [hi, ((isFeasibleAlloc_iff.mp hfeas').1 i).resolve_right (fun h ↦ hi (hi2.mp h))]
    obtain ⟨a, b, hab, hs₂_eq⟩ := Finset.card_eq_two.mp hcard₂
    have hlt_Δ : Δ 0 + Δ 1 <
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ assign i = j₂), Δ i := by
      rw [hs₂_eq, Finset.sum_pair hab]
      have hpair : ∀ {u v : Fin 4}, u < v → ({u, v} : Finset (Fin 4)) ≠ {0, 1} →
          Δ 0 + Δ 1 < Δ u + Δ v := fun {u v} _ _ ↦ by
        have hv : (1 : Fin 4) < v := by fin_cases v <;> fin_cases u <;> simp_all
        linarith [hΔ.monotone (Fin.zero_le u), hΔ hv]
      rcases lt_or_gt_of_ne hab with h | h
      · exact hpair h (hs₂_eq ▸ hne_s₂)
      · linarith [hpair h (by rw [Finset.pair_comm]; exact hs₂_eq ▸ hne_s₂)]
    have hstar_eq : calveteSecondLevelObj ex1PrefMatA xStar =
        (∑ i : Fin 4, ex1PrefMatA i j₁) + (Δ 0 + Δ 1) := by
      rw [calveteSecondLevelObj_assignIndicator,
        ex1_two_open_sum_decomp ex1PrefMatA hfeasStar_alloc, hsumStar]
    have hx_eq : calveteSecondLevelObj ex1PrefMatA x = (∑ i : Fin 4, ex1PrefMatA i j₁) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ assign i = j₂), Δ i := by
      rw [← hassign_eq, calveteSecondLevelObj_assignIndicator,
        ex1_two_open_sum_decomp ex1PrefMatA hfeas']
    linarith
  have hopt := isCalveteSecondLevelOptimal_iff.mpr ⟨hxStar_feas, fun x hx ↦ by
    by_cases hxeq : x = xStar
    · rw [hxeq]
    · exact (hstrict_lt hx hxeq).le⟩
  have huniq : ∀ x, IsCalveteSecondLevelOptimal ex1Cap ex1PrefMatA y x → x = xStar :=
    fun x hxopt ↦ by
      rw [isCalveteSecondLevelOptimal_iff] at hxopt; by_contra hne_x
      exact not_lt_of_ge (hxopt.2 xStar hxStar_feas) (hstrict_lt hxopt.1 hne_x)
  exact ⟨isCalveteFeasible_iff.mpr ⟨hy1, hopt⟩, hopt, huniq⟩

/-- Numeric ranking table from Table 1b. -/
def ex1RankB : Fin 4 → Fin 4 → ℕ :=
  ![![1, 2, 3, 4], ![1, 2, 4, 3], ![2, 4, 3, 1], ![3, 2, 1, 4]]

lemma ex1RankB_def :
    ex1RankB = ![![1, 2, 3, 4], ![1, 2, 4, 3], ![2, 4, 3, 1], ![3, 2, 1, 4]] := by rfl

@[simp, grind =]
lemma ex1RankB_apply (i j : Fin 4) :
    ex1RankB i j =
      (![![1, 2, 3, 4], ![1, 2, 4, 3], ![2, 4, 3, 1], ![3, 2, 1, 4]] :
        Fin 4 → Fin 4 → ℕ) i j := by rfl

/-- Every customer's ranking row in `ex1RankB` is injective. -/
theorem ex1RankB_injective (i : Fin 4) : Function.Injective (ex1RankB i) := by
  intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> revert h <;> simp [ex1RankB_apply]

/-- Preference matrix `(p i j)` from Table 1b. -/
def ex1PrefMatB : Fin 4 → Fin 4 → ℝ := fun i j ↦ (ex1RankB i j : ℝ)

lemma ex1PrefMatB_def : ex1PrefMatB = fun i j ↦ (ex1RankB i j : ℝ) := by rfl

@[simp, grind =]
lemma ex1PrefMatB_apply (i j : Fin 4) : ex1PrefMatB i j = (ex1RankB i j : ℝ) := by rfl

/-- Strict preference rankings in Table 1b induced by `ex1RankB` via `rankLinearOrder`. -/
@[instance_reducible]
noncomputable def ex1PrefB : Fin 4 → LinearOrder (Fin 4) :=
  fun i ↦ rankLinearOrder (ex1RankB i) (ex1RankB_injective i)

lemma ex1PrefB_def :
    ex1PrefB = fun i ↦ rankLinearOrder (ex1RankB i) (ex1RankB_injective i) := by rfl

lemma ex1PrefB_lt_iff (i j₁ j₂ : Fin 4) :
    (ex1PrefB i).lt j₁ j₂ ↔ ex1PrefMatB i j₁ < ex1PrefMatB i j₂ := by
  rw [ex1PrefMatB_apply, ex1PrefMatB_apply, Nat.cast_lt]
  exact rankLinearOrder_lt_iff (ex1RankB i) (ex1RankB_injective i) j₁ j₂

/-- `ex1PrefMatB` faithfully represents `ex1PrefB`. -/
theorem isPrefMatrix_ex1B : IsPrefMatrix ex1PrefB ex1PrefMatB :=
  isPrefMatrix_iff.mpr fun i j j' ↦ (ex1PrefB_lt_iff i j j').symm

/-- Location vector opening plants 1 and 2 (`j = 0, 1`) in Example 1. -/
def ex1Y01 : Fin 4 → ℝ := fun j ↦ if j.1 < 2 then 1 else 0

lemma ex1Y01_def : ex1Y01 = fun j ↦ if j.1 < 2 then 1 else 0 := by rfl

@[simp, grind =] lemma ex1Y01_apply (j : Fin 4) : ex1Y01 j = if j.1 < 2 then 1 else 0 := by rfl

/-- First optimal assignment for `{0, 1}` in Table 1b (`0, 2 ↦ 0; 1, 3 ↦ 1`, obj `7`). -/
def ex1Assign7a : Fin 4 → Fin 4 := ![0, 1, 0, 1]

lemma ex1Assign7a_def : ex1Assign7a = ![0, 1, 0, 1] := by rfl

@[simp, grind =]
lemma ex1Assign7a_apply (i : Fin 4) : ex1Assign7a i = (![0, 1, 0, 1] : Fin 4 → Fin 4) i := by rfl

/-- Second optimal assignment for `{0, 1}` in Table 1b (`1, 2 ↦ 0; 0, 3 ↦ 1`, obj `7`). -/
def ex1Assign7b : Fin 4 → Fin 4 := ![1, 0, 0, 1]

lemma ex1Assign7b_def : ex1Assign7b = ![1, 0, 0, 1] := by rfl

@[simp, grind =]
lemma ex1Assign7b_apply (i : Fin 4) : ex1Assign7b i = (![1, 0, 0, 1] : Fin 4 → Fin 4) i := by rfl

/-- Suboptimal yet cyclic-coalition stable assignment for `{0, 1}` (`0, 1 ↦ 0; 2, 3 ↦ 1`,
obj `8`). -/
def ex1Assign8 : Fin 4 → Fin 4 := ![0, 0, 1, 1]

lemma ex1Assign8_def : ex1Assign8 = ![0, 0, 1, 1] := by rfl

@[simp, grind =]
lemma ex1Assign8_apply (i : Fin 4) : ex1Assign8 i = (![0, 0, 1, 1] : Fin 4 → Fin 4) i := by rfl

private lemma ex1_assign_eq_of_pair {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂)
    {assign assign' : Fin 4 → Fin 4}
    (hfeas : IsFeasibleAlloc ex1Cap (fun j ↦ j = j₁ ∨ j = j₂) assign)
    (ha' : ∀ i, assign' i = j₁ ∨ assign' i = j₂)
    {a b : Fin 4} (hs : (Finset.univ.filter fun i : Fin 4 ↦ assign i = j₂) = {a, b})
    {s : Finset (Fin 4)} (hab : ({a, b} : Finset (Fin 4)) = s)
    (hiff : ∀ i, i ∈ s ↔ assign' i = j₂) :
    assignIndicator (R := ℝ) assign = assignIndicator (R := ℝ) assign' := by
  congr 1; funext i
  have hi : assign i = j₂ ↔ assign' i = j₂ := by
    have hm : i ∈ Finset.univ.filter (fun i : Fin 4 ↦ assign i = j₂) ↔ i ∈ s := by rw [hs, hab]
    simpa using hm.trans (hiff i)
  rcases (isFeasibleAlloc_iff.mp hfeas).1 i with h1 | h2
  · exact h1.trans ((ha' i).resolve_right fun h ↦ hne (h1.symm.trans (hi.mpr h))).symm
  · exact h2.trans (hi.mp h2).symm

private lemma ex1_table1b_plants01_trichotomy {x : Fin 4 → Fin 4 → ℝ}
    (hx : IsCalveteSecondLevelFeasible ex1Cap ex1Y01 x) :
    x = assignIndicator (R := ℝ) ex1Assign7a ∨
      x = assignIndicator (R := ℝ) ex1Assign7b ∨
      8 ≤ calveteSecondLevelObj ex1PrefMatB x := by
  have hy : IsBinaryVec ex1Y01 :=
    isBinaryVec_iff.mpr fun j ↦ by fin_cases j <;> simp [ex1Y01_apply]
  obtain ⟨assign, ⟨hassign_eq, hassign_feas⟩, -⟩ :=
    existsUnique_assign_of_isBinaryLocAlloc (hx.isBinaryLocAlloc hy)
  have hopen : (fun j : Fin 4 ↦ ex1Y01 j = 1) = fun j ↦ j = 0 ∨ j = 1 := by
    ext j; fin_cases j <;> simp [ex1Y01_apply]
  have hfeas' : IsFeasibleAlloc ex1Cap (fun j ↦ j = 0 ∨ j = 1) assign := hopen ▸ hassign_feas
  have hcard₁ := (ex1_two_open_card_eq_two (by decide : (0 : Fin 4) < 1) hfeas').2
  obtain ⟨a, b, hab, hs₁_eq⟩ := Finset.card_eq_two.mp hcard₁
  have hbase : ∑ i : Fin 4, ex1PrefMatB i 0 = 7 := by
    simp [Fin.sum_univ_four, ex1PrefMatB_apply, ex1RankB_apply]; norm_num
  have htarget : ∀ (assign' : Fin 4 → Fin 4) (s : Finset (Fin 4)),
      (∀ i, assign' i = 0 ∨ assign' i = 1) → (∀ i, i ∈ s ↔ assign' i = 1) →
      ({a, b} : Finset (Fin 4)) = s → x = assignIndicator (R := ℝ) assign' :=
    fun assign' s ha' hiff huv ↦ hassign_eq ▸
      ex1_assign_eq_of_pair (by decide) hfeas' ha' hs₁_eq huv hiff
  fin_cases a <;> fin_cases b
  all_goals try (exfalso; exact hab rfl)
  all_goals try exact Or.inl (htarget ex1Assign7a {1, 3}
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) (by decide))
  all_goals try exact Or.inr (Or.inl (htarget ex1Assign7b {0, 3}
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) (by decide)))
  all_goals
    right; right
    rw [← hassign_eq, calveteSecondLevelObj_assignIndicator,
      ex1_two_open_sum_decomp ex1PrefMatB hfeas', hbase, hs₁_eq, Finset.sum_pair hab]
    simp [ex1PrefMatB_apply, ex1RankB_apply]; norm_num

/-- **Example 1 (Table 1b, plants 1 and 2 open):** For `ex1Y01`: `ex1Assign7a` and `ex1Assign7b`
have objective `7` and are bilevel feasible; `ex1Assign8` has objective `8` and is not bilevel
feasible yet is cyclic-coalition stable. -/
theorem ex1_table1b_plants01 :
    let x7a : Fin 4 → Fin 4 → ℝ := assignIndicator (R := ℝ) ex1Assign7a
    let x7b : Fin 4 → Fin 4 → ℝ := assignIndicator (R := ℝ) ex1Assign7b
    let x8 : Fin 4 → Fin 4 → ℝ := assignIndicator (R := ℝ) ex1Assign8
    calveteSecondLevelObj ex1PrefMatB x7a = 7 ∧
      IsCalveteFeasible ex1Cap ex1PrefMatB ex1Y01 x7a ∧
      calveteSecondLevelObj ex1PrefMatB x7b = 7 ∧
      IsCalveteFeasible ex1Cap ex1PrefMatB ex1Y01 x7b ∧
      calveteSecondLevelObj ex1PrefMatB x8 = 8 ∧
      ¬ IsCalveteSecondLevelOptimal ex1Cap ex1PrefMatB ex1Y01 x8 ∧
      ¬ IsCalveteFeasible ex1Cap ex1PrefMatB ex1Y01 x8 ∧
      IsCyclicCoalitionStable ex1Cap ex1PrefB (fun j ↦ ex1Y01 j = 1) ex1Assign8 ∧
      IsCyclicCoalitionStableSol ex1Cap ex1PrefB ex1Y01 x8 := by
  intro x7a x7b x8
  have hy1 : IsCalveteFirstLevelFeasible (Fin 4) ex1Cap ex1Y01 := by
    have heq : ex1Y01 = fun j : Fin 4 ↦ if j = 0 ∨ j = 1 then 1 else 0 := by
      ext j; fin_cases j <;> simp [ex1Y01_apply]
    rw [heq]; exact ex1_two_open_firstLevel (by decide : (0 : Fin 4) < 1)
  have hy := ((isCalveteFirstLevelFeasible_iff (Fin 4)).mp hy1).1
  have hopen : (fun j : Fin 4 ↦ ex1Y01 j = 1) = fun j ↦ j = 0 ∨ j = 1 := by
    ext j; fin_cases j <;> simp [ex1Y01_apply]
  have hfeas7a : IsFeasibleAlloc ex1Cap (fun j ↦ ex1Y01 j = 1) ex1Assign7a :=
    isFeasibleAlloc_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [ex1Assign7a_apply, ex1Y01_apply],
      fun j ↦ by fin_cases j <;> rw [ex1Cap_apply] <;> decide⟩
  have hfeas7b : IsFeasibleAlloc ex1Cap (fun j ↦ ex1Y01 j = 1) ex1Assign7b :=
    isFeasibleAlloc_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [ex1Assign7b_apply, ex1Y01_apply],
      fun j ↦ by fin_cases j <;> rw [ex1Cap_apply] <;> decide⟩
  have hfeas8 : IsFeasibleAlloc ex1Cap (fun j ↦ ex1Y01 j = 1) ex1Assign8 :=
    isFeasibleAlloc_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [ex1Assign8_apply, ex1Y01_apply],
      fun j ↦ by fin_cases j <;> rw [ex1Cap_apply] <;> decide⟩
  have hx7a_feas := isCalveteSecondLevelFeasible_assignIndicator hy hfeas7a
  have hx7b_feas := isCalveteSecondLevelFeasible_assignIndicator hy hfeas7b
  have hobj7a : calveteSecondLevelObj ex1PrefMatB x7a = 7 := by
    rw [calveteSecondLevelObj_assignIndicator]; norm_num [Fin.sum_univ_four, ex1Assign7a_apply]
  have hobj7b : calveteSecondLevelObj ex1PrefMatB x7b = 7 := by
    rw [calveteSecondLevelObj_assignIndicator]; norm_num [Fin.sum_univ_four, ex1Assign7b_apply]
  have hobj8 : calveteSecondLevelObj ex1PrefMatB x8 = 8 := by
    rw [calveteSecondLevelObj_assignIndicator]; norm_num [Fin.sum_univ_four, ex1Assign8_apply]
  have hlower : ∀ {x'}, IsCalveteSecondLevelFeasible ex1Cap ex1Y01 x' →
      7 ≤ calveteSecondLevelObj ex1PrefMatB x' := fun hx' ↦ by
    rcases ex1_table1b_plants01_trichotomy hx' with rfl | rfl | h8 <;> linarith
  have hopt7a := isCalveteSecondLevelOptimal_iff.mpr
    ⟨hx7a_feas, fun _ hx' ↦ hobj7a.symm ▸ hlower hx'⟩
  have hopt7b := isCalveteSecondLevelOptimal_iff.mpr
    ⟨hx7b_feas, fun _ hx' ↦ hobj7b.symm ▸ hlower hx'⟩
  have hnot_opt8 : ¬ IsCalveteSecondLevelOptimal ex1Cap ex1PrefMatB ex1Y01 x8 := fun hopt8 ↦ by
    linarith [(isCalveteSecondLevelOptimal_iff.mp hopt8).2 x7a hx7a_feas]
  have hnot_feas8 : ¬ IsCalveteFeasible ex1Cap ex1PrefMatB ex1Y01 x8 :=
    fun hf8 ↦ hnot_opt8 (isCalveteFeasible_iff.mp hf8).2
  have hcards8 := ex1_two_open_card_eq_two (by decide : (0 : Fin 4) < 1) (hopen ▸ hfeas8)
  have hstable8 : IsCyclicCoalitionStable ex1Cap ex1PrefB (fun j ↦ ex1Y01 j = 1) ex1Assign8 := by
    rw [isCyclicCoalitionStable_iff, isPairwiseStable_iff, isCustomerStable_iff]
    refine ⟨⟨⟨hfeas8, ?_⟩, ?_⟩, ?_⟩
    · intro i hbc; rw [isBlockingCustomer_iff] at hbc; rcases hbc with ⟨j', -, hj'open, hj'lt⟩
      have hj'01 : j' = 0 ∨ j' = 1 := by fin_cases j' <;> simp_all [ex1Y01_apply]
      rcases hj'01 with rfl | rfl
      · rw [hcards8.1, ex1Cap_apply] at hj'lt; omega
      · rw [hcards8.2, ex1Cap_apply] at hj'lt; omega
    · intro i₁ i₂ hbp; rw [isBlockingPair_iff] at hbp; rcases hbp with ⟨hne, hlt1, hlt2⟩
      rw [ex1PrefB_lt_iff] at hlt1 hlt2
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [ex1Assign8_apply, ex1PrefMatB_apply, ex1RankB_apply] at hne hlt1 hlt2
    · intro S hbs; rw [isBlockingSet_iff] at hbs; rcases hbs with ⟨hcard, γ, hγ⟩
      have hsub : S ⊆ ({2} : Finset (Fin 4)) := fun i hi ↦ by
        have hlt_i := (ex1PrefB_lt_iff _ _ _).mp (hγ ⟨i, hi⟩)
        generalize (γ ⟨i, hi⟩).1 = k at hlt_i
        fin_cases i <;> fin_cases k <;>
          simp [ex1Assign8_apply, ex1PrefMatB_apply, ex1RankB_apply] at hlt_i ⊢
        all_goals norm_num at hlt_i
      have hcard_le : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by decide)
      omega
  have hstableSol8 : IsCyclicCoalitionStableSol ex1Cap ex1PrefB ex1Y01 x8 :=
    isCyclicCoalitionStableSol_iff.mpr
      ⟨ex1Assign8, rfl, (isBinaryLocAlloc_assignIndicator_iff ex1Assign8).mpr ⟨hy, hfeas8⟩,
        hstable8⟩
  exact ⟨hobj7a, isCalveteFeasible_iff.mpr ⟨hy1, hopt7a⟩,
    hobj7b, isCalveteFeasible_iff.mpr ⟨hy1, hopt7b⟩,
    hobj8, hnot_opt8, hnot_feas8, hstable8, hstableSol8⟩

/-- **Example 1 (Table 1b, characterization of second-level optima for plants 1 and 2):** For
`ex1Y01`, an allocation matrix `x` is second-level optimal if and only if it is the indicator of
`ex1Assign7a` or `ex1Assign7b`. -/
theorem ex1_table1b_plants01_opt_iff :
    ∀ x : Fin 4 → Fin 4 → ℝ,
      IsCalveteSecondLevelOptimal ex1Cap ex1PrefMatB ex1Y01 x ↔
        x = assignIndicator (R := ℝ) ex1Assign7a ∨
          x = assignIndicator (R := ℝ) ex1Assign7b := by
  refine fun x ↦ ⟨fun hxopt ↦ ?_, ?_⟩
  · have hx7a := (isCalveteSecondLevelOptimal_iff.mp
      (isCalveteFeasible_iff.mp ex1_table1b_plants01.2.1).2).1
    have hle7 : calveteSecondLevelObj ex1PrefMatB x ≤ 7 := by
      linarith [(isCalveteSecondLevelOptimal_iff.mp hxopt).2 _ hx7a, ex1_table1b_plants01.1]
    rcases ex1_table1b_plants01_trichotomy (isCalveteSecondLevelOptimal_iff.mp hxopt).1 with
      rfl | rfl | h8
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; linarith
  · rintro (rfl | rfl)
    · exact (isCalveteFeasible_iff.mp ex1_table1b_plants01.2.1).2
    · exact (isCalveteFeasible_iff.mp ex1_table1b_plants01.2.2.2.1).2

/-- Location vector opening plants 1 and 3 (`j = 0, 2`) in Example 1. -/
def ex1Y02 : Fin 4 → ℝ := fun j ↦ if j = 0 ∨ j = 2 then 1 else 0

lemma ex1Y02_def : ex1Y02 = fun j ↦ if j = 0 ∨ j = 2 then 1 else 0 := by rfl

@[simp, grind =]
lemma ex1Y02_apply (j : Fin 4) : ex1Y02 j = if j = 0 ∨ j = 2 then 1 else 0 := by rfl

/-- Unique optimal assignment for `{0, 2}` in Table 1b (`0, 1 ↦ 0; 2, 3 ↦ 2`, obj `6`). -/
def ex1Assign6 : Fin 4 → Fin 4 := ![0, 0, 2, 2]

lemma ex1Assign6_def : ex1Assign6 = ![0, 0, 2, 2] := by rfl

@[simp, grind =]
lemma ex1Assign6_apply (i : Fin 4) : ex1Assign6 i = (![0, 0, 2, 2] : Fin 4 → Fin 4) i := by rfl

/-- **Example 1 (Table 1b, plants 1 and 3 open):** For `ex1Y02`, `ex1Assign6` (objective `6`) is
the unique allocation feasible for the Calvete et al. (2020) bilevel model. -/
theorem ex1_table1b_plants02_unique :
    let x6 : Fin 4 → Fin 4 → ℝ := assignIndicator (R := ℝ) ex1Assign6
    calveteSecondLevelObj ex1PrefMatB x6 = 6 ∧
      IsCalveteFeasible ex1Cap ex1PrefMatB ex1Y02 x6 ∧
      ∀ x, IsCalveteFeasible ex1Cap ex1PrefMatB ex1Y02 x → x = x6 := by
  intro x6
  have hy1 := ex1_two_open_firstLevel (by decide : (0 : Fin 4) < 2)
  have hy := ((isCalveteFirstLevelFeasible_iff (Fin 4)).mp hy1).1
  have hopen : (fun j : Fin 4 ↦ ex1Y02 j = 1) = fun j ↦ j = 0 ∨ j = 2 := by
    ext j; fin_cases j <;> simp [ex1Y02_apply]
  have hfeas6 : IsFeasibleAlloc ex1Cap (fun j ↦ ex1Y02 j = 1) ex1Assign6 :=
    isFeasibleAlloc_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [ex1Assign6_apply, ex1Y02_apply],
      fun j ↦ by fin_cases j <;> rw [ex1Cap_apply] <;> decide⟩
  have hx6_feas := isCalveteSecondLevelFeasible_assignIndicator hy hfeas6
  have hobj6 : calveteSecondLevelObj ex1PrefMatB x6 = 6 := by
    rw [calveteSecondLevelObj_assignIndicator, Fin.sum_univ_four]
    simp [ex1Assign6_apply, ex1PrefMatB_apply, ex1RankB_apply]; norm_num
  have hstrict : ∀ {x : Fin 4 → Fin 4 → ℝ},
      IsCalveteSecondLevelFeasible ex1Cap ex1Y02 x → x ≠ x6 →
      6 < calveteSecondLevelObj ex1PrefMatB x := by
    intro x hx hne_x
    obtain ⟨assign, ⟨hassign_eq, hassign_feas⟩, -⟩ :=
      existsUnique_assign_of_isBinaryLocAlloc (hx.isBinaryLocAlloc hy)
    have hfeas' : IsFeasibleAlloc ex1Cap (fun j ↦ j = 0 ∨ j = 2) assign := hopen ▸ hassign_feas
    have hcard₂ := (ex1_two_open_card_eq_two (by decide : (0 : Fin 4) < 2) hfeas').2
    obtain ⟨a, b, hab, hs₂_eq⟩ := Finset.card_eq_two.mp hcard₂
    have hbase : ∑ i : Fin 4, ex1PrefMatB i 0 = 7 := by
      simp [Fin.sum_univ_four, ex1PrefMatB_apply, ex1RankB_apply]; norm_num
    have h23 : ∀ {u v : Fin 4}, ({u, v} : Finset (Fin 4)) = {2, 3} →
        (Finset.univ.filter fun i : Fin 4 ↦ assign i = 2) = {u, v} → x = x6 := fun huv hs ↦
      hassign_eq ▸ ex1_assign_eq_of_pair (by decide) hfeas' (fun i ↦ by fin_cases i <;> decide)
        hs huv (fun i ↦ by fin_cases i <;> decide)
    fin_cases a <;> fin_cases b
    all_goals try (exfalso; exact hab rfl)
    all_goals try exact absurd (h23 (by decide) hs₂_eq) hne_x
    all_goals
      rw [← hassign_eq, calveteSecondLevelObj_assignIndicator,
        ex1_two_open_sum_decomp ex1PrefMatB hfeas', hbase, hs₂_eq, Finset.sum_pair hab]
      simp [ex1PrefMatB_apply, ex1RankB_apply]; norm_num
  have hopt6 := isCalveteSecondLevelOptimal_iff.mpr ⟨hx6_feas, fun x' hx' ↦ by
    by_cases hxeq : x' = x6
    · rw [hxeq, hobj6]
    · rw [hobj6]; exact (hstrict hx' hxeq).le⟩
  have huniq : ∀ x, IsCalveteFeasible ex1Cap ex1PrefMatB ex1Y02 x → x = x6 := fun x hfx ↦ by
    by_contra hne_x
    have hopt := (isCalveteFeasible_iff.mp hfx).2
    linarith [(isCalveteSecondLevelOptimal_iff.mp hopt).2 x6 hx6_feas,
      hstrict (isCalveteSecondLevelOptimal_iff.mp hopt).1 hne_x]
  exact ⟨hobj6, isCalveteFeasible_iff.mpr ⟨hy1, hopt6⟩, huniq⟩

/-- **Remark 2:** Not every cyclic-coalition stable allocation is feasible for `\eqref{BMCalvete}`,
witnessed by `ex1Assign8` on Table 1b with plants 1 and 2 open (`ex1Y01`). -/
theorem exists_cyclicCoalitionStableSol_not_isCalveteFeasible :
    ∃ (c : Fin 4 → ℕ) (pref : Fin 4 → LinearOrder (Fin 4)) (p : Fin 4 → Fin 4 → ℝ)
      (y : Fin 4 → ℝ) (x : Fin 4 → Fin 4 → ℝ),
      IsPrefMatrix pref p ∧
      IsCyclicCoalitionStableSol c pref y x ∧
      ¬ IsCalveteFeasible c p y x :=
  ⟨ex1Cap, ex1PrefB, ex1PrefMatB, ex1Y01, assignIndicator (R := ℝ) ex1Assign8,
    isPrefMatrix_ex1B, ex1_table1b_plants01.2.2.2.2.2.2.2.2,
    ex1_table1b_plants01.2.2.2.2.2.2.1⟩

/-- **Example 1 (two open plants under dominant opening costs):** When facility opening costs `f`
strictly dominate total customer allocation costs `∑ i, ∑ j, g i j`, any bilevel optimal solution
opens exactly two plants. -/
theorem ex1_bilevel_two_plants_open {f : Fin 4 → ℝ} {g : Fin 4 → Fin 4 → ℝ}
    {p : Fin 4 → Fin 4 → ℝ} (hg_nn : ∀ i j, 0 ≤ g i j)
    (hf_dom : ∀ j₀ : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, g i j < f j₀)
    {y : Fin 4 → ℝ} {x : Fin 4 → Fin 4 → ℝ}
    (hopt : IsCalveteBilevelOptimal ex1Cap f g p y x) :
    (Finset.univ.filter fun j : Fin 4 ↦ y j = 1).card = 2 := by
  let S : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ y j = 1
  change S.card = 2
  have hf_pos : ∀ j : Fin 4, 0 < f j := fun j ↦ lt_of_le_of_lt
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg_nn i j) (hf_dom j)
  rcases isCalveteBilevelOptimal_iff.mp hopt with ⟨hfeas, hmin⟩
  rcases isCalveteFeasible_iff.mp hfeas with ⟨h1, h2⟩
  rcases (isCalveteFirstLevelFeasible_iff (Fin 4)).mp h1 with ⟨hy, hcut⟩
  have hx_feas := (isCalveteSecondLevelOptimal_iff.mp h2).1
  have hsum_cap : ∑ j : Fin 4, (ex1Cap j : ℝ) * y j = (S.card : ℝ) * 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by rcases hy j with hj | hj <;> simp [ex1Cap_apply, hj]
  rw [Fintype.card_fin, hsum_cap] at hcut; norm_num at hcut
  have hS_ge : 2 ≤ S.card := by exact_mod_cast (by linarith : (2 : ℝ) ≤ S.card)
  by_contra hne2
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) u
  obtain ⟨d, hdE, hdv⟩ := Finset.exists_mem_ne
    (by rw [Finset.card_erase_of_mem hu]; omega : 1 < (S.erase u).card) v
  rcases Finset.mem_erase.mp hdE with ⟨hdu, hdS⟩
  obtain ⟨a, b, hab, haS, hbS, hda, hdb⟩ :
      ∃ a b : Fin 4, a < b ∧ a ∈ S ∧ b ∈ S ∧ d ≠ a ∧ d ≠ b := by
    rcases lt_or_gt_of_ne huv.symm with h | h <;>
      [exact ⟨u, v, h, hu, hv, hdu, hdv⟩; exact ⟨v, u, h, hv, hu, hdv, hdu⟩]
  let y' : Fin 4 → ℝ := fun j ↦ if j = a ∨ j = b then 1 else 0
  have hy'1 : IsCalveteFirstLevelFeasible (Fin 4) ex1Cap y' := ex1_two_open_firstLevel hab
  have hy' : IsBinaryVec y' := ((isCalveteFirstLevelFeasible_iff (Fin 4)).mp hy'1).1
  have hopen' : (fun j : Fin 4 ↦ y' j = 1) = fun j ↦ j = a ∨ j = b := by
    ext j; by_cases h : j = a ∨ j = b <;> simp [y', h]
  classical
  let A : Finset (Fin 4 → Fin 4) :=
    Finset.univ.filter (IsFeasibleAlloc ex1Cap (fun j ↦ j = a ∨ j = b))
  obtain ⟨x₀, hx₀⟩ := (exists_calveteSecondLevelFeasible_iff ex1Cap hy').mpr hy'1
  obtain ⟨assign₀, ⟨-, hfeas₀⟩, -⟩ :=
    existsUnique_assign_of_isBinaryLocAlloc (hx₀.isBinaryLocAlloc hy')
  obtain ⟨assign', hassign'_mem, hassign'_min⟩ := Finset.exists_min_image A
    (fun σ ↦ ∑ i : Fin 4, p i (σ i))
    ⟨assign₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopen' ▸ hfeas₀⟩⟩
  let x' : Fin 4 → Fin 4 → ℝ := assignIndicator (R := ℝ) assign'
  have hx'_feas := isCalveteSecondLevelFeasible_assignIndicator hy'
    (hopen' ▸ (Finset.mem_filter.mp hassign'_mem).2)
  have hx'_opt : IsCalveteSecondLevelOptimal ex1Cap p y' x' :=
    isCalveteSecondLevelOptimal_iff.mpr ⟨hx'_feas, fun x'' hx'' ↦ by
      obtain ⟨σ, ⟨hσ_eq, hσ_feas⟩, -⟩ :=
        existsUnique_assign_of_isBinaryLocAlloc (hx''.isBinaryLocAlloc hy')
      rw [calveteSecondLevelObj_assignIndicator, ← hσ_eq, calveteSecondLevelObj_assignIndicator]
      exact hassign'_min σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopen' ▸ hσ_feas⟩)⟩
  have hfy' : ∑ j : Fin 4, f j * y' j = f a + f b := by
    fin_cases a <;> fin_cases b <;>
      first | (exfalso; revert hab; decide) | simp [y', Fin.sum_univ_four]
  have hgx' : ∑ i : Fin 4, ∑ j : Fin 4, g i j * x' i j ≤ ∑ i : Fin 4, ∑ j : Fin 4, g i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (hg_nn i j)
        ((isCalveteSecondLevelFeasible_iff.mp hx'_feas).1 i j).le_one
  have hfy : f a + f b + f d ≤ ∑ j : Fin 4, f j * y j := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a, b, d} : Finset (Fin 4)))
      fun j _ _ ↦ mul_nonneg (hf_pos j).le (hy j).nonneg
    rw [Finset.sum_insert (by simp [ne_of_lt hab, hda.symm]),
      Finset.sum_insert (by simp [hdb.symm]), Finset.sum_singleton,
      (Finset.mem_filter.mp haS).2, (Finset.mem_filter.mp hbS).2,
      (Finset.mem_filter.mp hdS).2] at hsub
    linarith
  have hgx : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, g i j * x i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hg_nn i j) ((isCalveteSecondLevelFeasible_iff.mp hx_feas).1 i j).nonneg
  exact not_lt_of_ge (hmin y' x' (isCalveteFeasible_iff.mpr ⟨hy'1, hx'_opt⟩))
    (by rw [cflcpObj_def, cflcpObj_def, hfy']; linarith [hf_dom d])

end Example1

end Papers.arxiv_2507_21944
