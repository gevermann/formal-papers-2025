module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27574.Defs
public import Papers.arxiv_2510_27574.FubiniPartitions
public import Papers.arxiv_2510_27574.UnitFubiniSums
public import PaperLib.Combinatorics.Enumerative.WeakComposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weakly Increasing Unit Fubini Rankings: Bijection, Counts, Polynomials, and EGFs

This module formalizes Section 3.1 of `arXiv:2510.27574` (*Lucky Cars in Fubini Rankings and
Unit Fubini Rankings*, lines 933–1122 of `main.tex`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `weaklyIncUfrEquivCompositions`: explicit bijection between `weaklyIncUnitFubiniRankings n`
  (`UFR_n^↑`) and `{1, 2}`-compositions of `n`.
* `weakIncUfrLuckyCount_eq_zero_of_lt`, `weakIncUfrLuckyCount_eq_zero_of_two_mul_lt`,
  `weakIncUfrLuckyCount_eq_choose`, `card_weaklyIncUnitFubiniRankings`,
  `weakIncUfrLuckyCount_rec`: exact lucky-car counts `f_UFR^↑(n, k) = C(k, n - k)`, total count
  `|UFR_n^↑| = F_{n+1}`, and two-term recurrence.
* `luckyPoly_weaklyIncUnitFubiniRankings_eq`, `luckyPoly_weaklyIncUnitFubiniRankings_zero`,
  `luckyPoly_weaklyIncUnitFubiniRankings_add_two`, `eval_luckyPoly_weaklyIncUnitFubiniRankings`:
  lucky polynomial formula, `n = 0` erratum repair, recurrence, and Binet-type closed form.
* `expectedLucky_weaklyIncUnitFubiniRankings_eq`,
  `expectedLucky_weaklyIncUnitFubiniRankings_eq_fib`,
  `isEquivalent_expectedLucky_weaklyIncUnitFubiniRankings`: expected number of lucky cars and its
  linear asymptotic.
* `hasSum_weakIncUfrLuckyCount_div_factorial`, `hasSum_weakIncUfrLuckyCount_prod_div_factorial`,
  `hasSum_card_weaklyIncUnitFubiniRankings_div_factorial`: univariate and bivariate exponential
  generating functions.

## Formalization Notes

* `main.tex:997`: writes $L_{\UFR_0^\uparrow}(q) = 0$, whereas
  `weaklyIncUnitFubiniRankings 0` is the singleton of the empty ranking with `0` lucky cars, so
  `luckyPoly R (weaklyIncUnitFubiniRankings 0) = 1`.
-/

public section

namespace Papers.arxiv_2510_27574

open Finset Filter
open scoped Asymptotics Topology

/-! ### 1. Bijection with `{1, 2}`-compositions, `numWIFRb`, `numWIFR`, and `recWFRI` -/

section CompositionBijectionAndCounts

private lemma sum_take_succ {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).sum = (L.take i).sum + L[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]

private lemma sum_take_mono (L : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (L.take i).sum ≤ (L.take j).sum := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · calc (L.take i).sum ≤ (L.take j).sum := ih (by omega)
        _ ≤ (L.take (j + 1)).sum := by
          rw [List.take_add_one, List.sum_append]; exact Nat.le_add_right _ _

private lemma sum_take_le_sum (L : List ℕ) (i : ℕ) : (L.take i).sum ≤ L.sum := by
  by_cases hi : i ≤ L.length
  · simpa [List.take_of_length_le le_rfl] using sum_take_mono L hi
  · rw [List.take_of_length_le (Nat.le_of_not_ge hi)]

private lemma sum_take_eq_sum_filter {L : List ℕ} :
    ∀ (m : ℕ), m ≤ L.length →
      (L.take m).sum = ∑ j : Fin L.length, if j.1 < m then L[j.1] else 0
  | 0, _ => by simp
  | m + 1, hm => by
    rw [sum_take_succ (by omega), sum_take_eq_sum_filter m (by omega)]
    have hsplit : (∑ j : Fin L.length, if j.1 < m + 1 then L[j.1] else 0) =
        (∑ j : Fin L.length, if j.1 < m then L[j.1] else 0) +
          ∑ j : Fin L.length, if j = ⟨m, hm⟩ then L[m] else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h2 : j = ⟨m, hm⟩
      · subst h2; simp
      · have hne : j.1 ≠ m := fun h ↦ h2 (Fin.ext h)
        by_cases h1 : j.1 < m <;>
          simp [h1, h2, show j.1 < m + 1 ↔ j.1 < m by omega]
    rw [hsplit]; simp [Finset.sum_ite_eq']

private lemma sum_take_ofFn {k : ℕ} (f : Fin k → ℕ) (m : Fin k) :
    ((List.ofFn f).take m.1).sum = ∑ j ∈ Finset.univ.filter (· < m), f j := by
  rw [sum_take_eq_sum_filter m.1 (by simp [m.2.le])]
  refine (Fintype.sum_equiv (finCongr List.length_ofFn) _
    (fun j : Fin k ↦ if j < m then f j else 0) fun j ↦ ?_).trans
      (Finset.sum_filter _ _).symm
  simp only [finCongr_apply, Fin.lt_def, Fin.val_cast, List.getElem_ofFn]; rfl

private def compBlocks (L : List ℕ) (n : ℕ) : Fin L.length → Finset (Fin n) :=
  fun ℓ ↦ Finset.univ.filter fun i : Fin n ↦
    (L.take ℓ.1).sum ≤ i.1 ∧ i.1 < (L.take (ℓ.1 + 1)).sum

private lemma isOrderedSetPartition_compBlocks {L : List ℕ} {n : ℕ}
    (hpos : ∀ c ∈ L, 1 ≤ c) (hsum : L.sum = n) :
    IsOrderedSetPartition (compBlocks L n) := by
  rw [isOrderedSetPartition_iff]
  refine ⟨fun ℓ ↦ ?_, fun ℓ₁ ℓ₂ hne ↦ ?_, ?_⟩
  · have hle : (L.take (ℓ.1 + 1)).sum ≤ n := hsum ▸ sum_take_le_sum L (ℓ.1 + 1)
    have hsucc := sum_take_succ ℓ.2
    have hc : 1 ≤ L[ℓ.1] := hpos _ (List.getElem_mem ℓ.2)
    refine ⟨⟨(L.take ℓ.1).sum, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
    dsimp only; rw [hsucc]; exact Nat.lt_add_of_pos_right hc
  · rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      have hm := sum_take_mono L (Nat.add_one_le_iff.mpr (Fin.lt_def.mp hlt)) <;> omega
  · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hi_lt := i.2
    have hLne : L ≠ [] := by rintro rfl; simp at hsum; omega
    have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hLne
    let S : Finset (Fin L.length) := Finset.univ.filter fun ℓ ↦ i.1 < (L.take (ℓ.1 + 1)).sum
    have hS : S.Nonempty := ⟨⟨L.length - 1, Nat.sub_lt hlen_pos Nat.zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only; rw [Nat.sub_add_cancel hlen_pos, List.take_length, hsum]; exact hi_lt⟩⟩
    let ℓ := S.min' hS
    refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      (Finset.mem_filter.mp (S.min'_mem hS)).2⟩⟩
    by_cases h0 : ℓ.1 = 0
    · rw [h0]; simp
    · have hm : ⟨ℓ.1 - 1, by omega⟩ ∉ S := fun hmem ↦ not_le_of_gt
        (Fin.lt_def.mpr (by dsimp only; omega) : (⟨ℓ.1 - 1, by omega⟩ : Fin L.length) < ℓ)
        (S.min'_le _ hmem)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hm

private lemma card_compBlocks {L : List ℕ} {n : ℕ} (hsum : L.sum = n) (ℓ : Fin L.length) :
    (compBlocks L n ℓ).card = L[ℓ.1] := by
  rw [← Finset.card_range L[ℓ.1]]
  refine Finset.card_bij (fun i _ ↦ i.1 - (L.take ℓ.1).sum) ?_ ?_ ?_
  · intro i hi; have h := (Finset.mem_filter.mp hi).2
    rw [sum_take_succ ℓ.2] at h; exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_filter.mp hi₁).2.1; have h2 := (Finset.mem_filter.mp hi₂).2.1
    exact Fin.ext (by omega)
  · intro d hd; have hdl : d < L[ℓ.1] := Finset.mem_range.mp hd
    have hle : (L.take (ℓ.1 + 1)).sum ≤ n := hsum ▸ sum_take_le_sum L (ℓ.1 + 1)
    rw [sum_take_succ ℓ.2] at hle
    refine ⟨⟨(L.take ℓ.1).sum + d, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, ?_⟩, by simp⟩
    dsimp only; rw [sum_take_succ ℓ.2]; omega

private lemma sum_filter_card_compBlocks {L : List ℕ} {n : ℕ} (hsum : L.sum = n)
    (ℓ : Fin L.length) :
    ∑ m ∈ Finset.univ.filter (· < ℓ), (compBlocks L n m).card = (L.take ℓ.1).sum := by
  have hL : (List.ofFn fun m : Fin L.length ↦ (compBlocks L n m).card) = L :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      have hjl : j < L.length := by simpa using hj
      simp [card_compBlocks hsum ⟨j, hjl⟩]
  rw [← sum_take_ofFn _ ℓ, hL]

private lemma mem_posCompositions_of_fubini {n : ℕ} (x : Fin n → Fin n) :
    (List.ofFn fun ℓ : Fin (Finset.univ.image x).card ↦
      (fubiniToOrderedSetPartition x rfl ℓ).card) ∈ Combinatorics.posCompositions n := by
  have hpart := isOrderedSetPartition_iff.mp
    (isOrderedSetPartition_fubiniToOrderedSetPartition x rfl)
  refine Combinatorics.mem_posCompositions_iff.mpr ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp hc
    exact Finset.card_pos.mpr (hpart.1 ℓ)
  · rw [List.sum_ofFn, ← Finset.card_biUnion fun _ _ _ _ h ↦ hpart.2.1 h, hpart.2.2,
      Finset.card_univ, Fintype.card_fin]

private lemma ofFn_card_fubini_congr {n k₁ k₂ : ℕ} (y : Fin n → Fin n)
    (h₁ : (Finset.univ.image y).card = k₁) (h₂ : (Finset.univ.image y).card = k₂) :
    (List.ofFn fun ℓ : Fin k₁ ↦ (fubiniToOrderedSetPartition y h₁ ℓ).card) =
      List.ofFn fun ℓ : Fin k₂ ↦ (fubiniToOrderedSetPartition y h₂ ℓ).card := by
  cases h₁.symm.trans h₂; rfl

private lemma mem_fubiniToOrderedSetPartition_iff_take {n k : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) (hmono : Monotone x) (hk : (Finset.univ.image x).card = k)
    (j : Fin n) (ℓ : Fin k) :
    let B := fubiniToOrderedSetPartition x hk
    let L := List.ofFn fun m : Fin k ↦ (B m).card
    j ∈ B ℓ ↔ (L.take ℓ.1).sum ≤ j.1 ∧ j.1 < (L.take (ℓ.1 + 1)).sum := by
  intro B L
  have htake : ∀ m : Fin k, (L.take m.1).sum = ∑ r ∈ Finset.univ.filter (· < m), (B r).card :=
    fun m ↦ sum_take_ofFn _ m
  have hfwd : ∀ (i : Fin n) (m : Fin k), i ∈ B m →
      (L.take m.1).sum ≤ i.1 ∧ i.1 < (L.take (m.1 + 1)).sum := fun i m hi ↦ by
    have hxi : x i = (Finset.univ.image x).orderEmbOfFin hk m :=
      (mem_fubiniToOrderedSetPartition x hk).mp hi
    have hlt_sub : (Finset.univ.filter fun u : Fin n ↦ x u < x i) ⊆ Finset.univ.filter (· < i) :=
      fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hge
        exact not_lt_of_ge (hmono (not_lt.mp hge)) (Finset.mem_filter.mp hu).2⟩
    have hcard_lt : (Finset.univ.filter fun u : Fin n ↦ x u < x i).card = (L.take m.1).sum := by
      rw [isFubiniRanking_iff.mp hx i]
      have hi' : i ∈ fubiniToOrderedSetPartition x hk m := hi
      rw [fubiniToOrderedSetPartition_eq_filter_sum hx hk m, Finset.mem_filter] at hi'
      rw [hi'.2, htake m]
    have hcard_Iio : (Finset.univ.filter (· < i)).card = i.1 := by
      rw [show Finset.univ.filter (· < i) = Finset.Iio i from by ext; simp, Fin.card_Iio]
    have hle1 : (L.take m.1).sum ≤ i.1 :=
      hcard_lt ▸ hcard_Iio ▸ Finset.card_le_card hlt_sub
    have hle_sub : Finset.univ.filter (· ≤ i) ⊆ (Finset.univ.filter (· ≤ m)).biUnion B :=
      fun u hu ↦ by
        obtain ⟨r, hr⟩ := Set.mem_range.mp (by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem x (Finset.mem_univ u) :
          x u ∈ Set.range ((Finset.univ.image x).orderEmbOfFin hk))
        have hr_le : r ≤ m := ((Finset.univ.image x).orderEmbOfFin hk).le_iff_le.mp
          (hr.symm ▸ hxi ▸ hmono (Finset.mem_filter.mp hu).2)
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_le⟩,
          (mem_fubiniToOrderedSetPartition x hk).mpr hr.symm⟩
    have hcard_biUnion :
        ((Finset.univ.filter (· ≤ m)).biUnion B).card = (L.take (m.1 + 1)).sum := by
      have hpart := isOrderedSetPartition_fubiniToOrderedSetPartition x hk
      rw [Finset.card_biUnion fun _ _ _ _ h ↦ (isOrderedSetPartition_iff.mp hpart).2.1 h]
      have hsplit : Finset.univ.filter (· ≤ m) = insert m (Finset.univ.filter (· < m)) := by
        ext r; simp [le_iff_eq_or_lt, eq_comm]
      rw [hsplit, Finset.sum_insert (by simp), sum_take_succ (by simp [L]), List.getElem_ofFn,
        htake m, add_comm]
    have hcard_Iic : (Finset.univ.filter (· ≤ i)).card = i.1 + 1 := by
      rw [show Finset.univ.filter (· ≤ i) = Finset.Iic i from by ext; simp, Fin.card_Iic]
    have hlt2 : i.1 < (L.take (m.1 + 1)).sum := by
      have := Finset.card_le_card hle_sub; omega
    exact ⟨hle1, hlt2⟩
  refine ⟨hfwd j ℓ, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨m, hm, _⟩ :=
    existsUnique_mem_block (isOrderedSetPartition_fubiniToOrderedSetPartition x hk) j
  have hm_int := hfwd j m hm
  rcases lt_trichotomy m ℓ with hlt | rfl | hgt
  · have := sum_take_mono L (Nat.add_one_le_iff.mpr (Fin.lt_def.mp hlt)); omega
  · exact hm
  · have := sum_take_mono L (Nat.add_one_le_iff.mpr (Fin.lt_def.mp hgt)); omega

private lemma monotone_orderedSetPartitionToFubini_compBlocks {L : List ℕ} {n : ℕ}
    (hpos : ∀ c ∈ L, 1 ≤ c) (hsum : L.sum = n) :
    Monotone (orderedSetPartitionToFubini (compBlocks L n)
      (isOrderedSetPartition_compBlocks hpos hsum)) := by
  let hB := isOrderedSetPartition_compBlocks hpos hsum
  intro i j hij
  let ℓ₁ := orderedSetPartitionBlock (compBlocks L n) hB i
  let ℓ₂ := orderedSetPartitionBlock (compBlocks L n) hB j
  have hi₁ : i ∈ compBlocks L n ℓ₁ := (orderedSetPartitionBlock_eq_iff hB).mp rfl
  have hj₂ : j ∈ compBlocks L n ℓ₂ := (orderedSetPartitionBlock_eq_iff hB).mp rfl
  have hℓ : ℓ₁ ≤ ℓ₂ := by
    by_contra hnot
    have hlt : ℓ₂ < ℓ₁ := lt_of_not_ge hnot
    have hbi := (Finset.mem_filter.mp hi₁).2; have hbj := (Finset.mem_filter.mp hj₂).2
    have hm := sum_take_mono L (Nat.add_one_le_iff.mpr (Fin.lt_def.mp hlt))
    have hij_val : i.1 ≤ j.1 := Fin.le_def.mp hij
    omega
  rw [Fin.le_def, orderedSetPartitionToFubini_eq_of_mem hB hi₁,
    orderedSetPartitionToFubini_eq_of_mem hB hj₂]
  exact Finset.sum_le_sum_of_subset fun m hm ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hm).2 hℓ⟩

private lemma occupationCount_orderedSetPartitionToFubini_compBlocks_le {L : List ℕ} {n : ℕ}
    (hpos : ∀ c ∈ L, 1 ≤ c) (hsum : L.sum = n) (hle2 : ∀ c ∈ L, c ≤ 2) (r : Fin n) :
    Combinatorics.occupationCount
      (orderedSetPartitionToFubini (compBlocks L n) (isOrderedSetPartition_compBlocks hpos hsum))
      r ≤ 2 := by
  let hB := isOrderedSetPartition_compBlocks hpos hsum
  let x := orderedSetPartitionToFubini (compBlocks L n) hB
  rw [Combinatorics.occupationCount_apply]
  let T := Finset.univ.filter fun i : Fin n ↦ x i = r
  change T.card ≤ 2
  by_cases hT : T.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hT
    let ℓ₀ := orderedSetPartitionBlock (compBlocks L n) hB i₀
    have hsub : T ⊆ compBlocks L n ℓ₀ := fun i hi ↦ by
      let ℓ := orderedSetPartitionBlock (compBlocks L n) hB i
      have hi_mem : i ∈ compBlocks L n ℓ := (orderedSetPartitionBlock_eq_iff hB).mp rfl
      have hi₀_mem : i₀ ∈ compBlocks L n ℓ₀ := (orderedSetPartitionBlock_eq_iff hB).mp rfl
      have hval : (x i).1 = (x i₀).1 := congrArg Fin.val
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi₀).2.symm)
      dsimp only [x] at hval
      rw [orderedSetPartitionToFubini_eq_of_mem hB hi_mem,
        orderedSetPartitionToFubini_eq_of_mem hB hi₀_mem,
        sum_filter_card_compBlocks hsum ℓ, sum_filter_card_compBlocks hsum ℓ₀] at hval
      have hℓ_eq : ℓ = ℓ₀ := by
        rcases lt_trichotomy ℓ ℓ₀ with hlt | heq | hgt
        · have hm := sum_take_mono L (Nat.add_one_le_iff.mpr (Fin.lt_def.mp hlt))
          have h1 := sum_take_succ ℓ.2
          have hpos_b : 1 ≤ L[ℓ.1] := hpos _ (List.getElem_mem ℓ.2)
          omega
        · exact heq
        · have hm := sum_take_mono L (Nat.add_one_le_iff.mpr (Fin.lt_def.mp hgt))
          have h1 := sum_take_succ ℓ₀.2
          have hpos_b : 1 ≤ L[ℓ₀.1] := hpos _ (List.getElem_mem ℓ₀.2)
          omega
      exact hℓ_eq ▸ hi_mem
    exact (Finset.card_le_card hsub).trans
      ((card_compBlocks hsum ℓ₀).le.trans (hle2 _ (List.getElem_mem ℓ₀.2)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]; omega

/-- Explicit bijection between `weaklyIncUnitFubiniRankings n` (`UFR_n^↑`) and integer
compositions of `n` whose parts all lie in `{1, 2}`. -/
def weaklyIncUfrEquivCompositions (n : ℕ) :
    {x : Fin n → Fin n // x ∈ weaklyIncUnitFubiniRankings n} ≃
      {L : List ℕ // L ∈ Combinatorics.posCompositions n ∧ ∀ c ∈ L, c ≤ 2} where
  toFun x :=
    let hx := mem_weaklyIncUnitFubiniRankings.mp x.2
    ⟨List.ofFn fun ℓ ↦ (fubiniToOrderedSetPartition x.1 rfl ℓ).card,
      mem_posCompositions_of_fubini x.1,
      fun c hc ↦ by
        obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp hc
        rw [fubiniToOrderedSetPartition_apply, ← Combinatorics.occupationCount_apply]
        exact (isUnitFubiniRanking_iff.mp hx.1).2 _⟩
  invFun L :=
    let hL := Combinatorics.mem_posCompositions_iff.mp L.2.1
    let hB := isOrderedSetPartition_compBlocks hL.1 hL.2
    ⟨orderedSetPartitionToFubini (compBlocks L.1 n) hB,
      mem_weaklyIncUnitFubiniRankings.mpr
        ⟨isUnitFubiniRanking_iff.mpr
          ⟨isFubiniRanking_orderedSetPartitionToFubini _ hB,
            occupationCount_orderedSetPartitionToFubini_compBlocks_le hL.1 hL.2 L.2.2⟩,
          monotone_orderedSetPartitionToFubini_compBlocks hL.1 hL.2⟩⟩
  left_inv x := Subtype.ext <| funext fun i ↦ Fin.ext <| by
    have hx := mem_weaklyIncUnitFubiniRankings.mp x.2
    have hxF := (isUnitFubiniRanking_iff.mp hx.1).1
    let L := List.ofFn fun ℓ : Fin (Finset.univ.image x.1).card ↦
      (fubiniToOrderedSetPartition x.1 rfl ℓ).card
    have hL := Combinatorics.mem_posCompositions_iff.mp (mem_posCompositions_of_fubini x.1)
    let hBL := isOrderedSetPartition_compBlocks hL.1 hL.2
    obtain ⟨ℓ, hiℓ, _⟩ :=
      existsUnique_mem_block (isOrderedSetPartition_fubiniToOrderedSetPartition x.1 rfl) i
    let ℓ' : Fin L.length := ⟨ℓ.1, by simp [L]⟩
    have hi_comp : i ∈ compBlocks L n ℓ' := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_fubiniToOrderedSetPartition_iff_take hxF hx.2 rfl i ℓ).mp hiℓ⟩
    rw [orderedSetPartitionToFubini_eq_of_mem hBL hi_comp, sum_filter_card_compBlocks hL.2 ℓ']
    have hi_eq : (x.1 i).1 = ∑ m ∈ Finset.univ.filter (· < ℓ),
        (fubiniToOrderedSetPartition x.1 rfl m).card := by
      have hi' := hiℓ
      rw [fubiniToOrderedSetPartition_eq_filter_sum hxF rfl ℓ, Finset.mem_filter] at hi'
      exact hi'.2
    rw [hi_eq, ← sum_take_ofFn _ ℓ]
  right_inv L := Subtype.ext <| by
    have hL := Combinatorics.mem_posCompositions_iff.mp L.2.1
    let hB := isOrderedSetPartition_compBlocks hL.1 hL.2
    let y := orderedSetPartitionToFubini (compBlocks L.1 n) hB
    have hk : (Finset.univ.image y).card = L.1.length := by
      rw [← luckyCount_of_isFubiniRanking (isFubiniRanking_orderedSetPartitionToFubini _ hB),
        luckyCount_orderedSetPartitionToFubini _ hB]
    have hpart_eq :=
      fubiniToOrderedSetPartition_orderedSetPartitionToFubini (compBlocks L.1 n) hB hk
    change (List.ofFn fun ℓ ↦ (fubiniToOrderedSetPartition y rfl ℓ).card) = L.1
    rw [ofFn_card_fubini_congr y rfl hk, hpart_eq]
    exact List.ext_getElem (by simp) fun i hi _ ↦ by
      have hiL : i < L.1.length := by simpa using hi
      simp [card_compBlocks hL.2 ⟨i, hiL⟩]

/-- Under `weaklyIncUfrEquivCompositions`, the length of the `{1, 2}`-composition equals
`luckyCount x`. -/
theorem weaklyIncUfrEquivCompositions_apply_length (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ weaklyIncUnitFubiniRankings n}) :
    (weaklyIncUfrEquivCompositions n x).1.length = luckyCount x.1 := by
  have hx := mem_weaklyIncUnitFubiniRankings.mp x.2
  have hxF := (isUnitFubiniRanking_iff.mp hx.1).1
  change (List.ofFn fun ℓ : Fin (Finset.univ.image x.1).card ↦
    (fubiniToOrderedSetPartition x.1 rfl ℓ).card).length = luckyCount x.1
  rw [List.length_ofFn, luckyCount_of_isFubiniRanking hxF]

/-- Vanishing of `f_UFR^↑(n, k)` when `n < k`. -/
theorem weakIncUfrLuckyCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    weakIncUfrLuckyCount n k = 0 := by
  rw [weakIncUfrLuckyCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx; rw [Finset.mem_filter] at hx
  have hle := luckyCount_le x
  omega

/-- Vanishing of `f_UFR^↑(n, k)` when `2 * k < n`. -/
theorem weakIncUfrLuckyCount_eq_zero_of_two_mul_lt {n k : ℕ} (h : 2 * k < n) :
    weakIncUfrLuckyCount n k = 0 := by
  rw [weakIncUfrLuckyCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx; rw [Finset.mem_filter] at hx
  let L := (weaklyIncUfrEquivCompositions n ⟨x, hx.1⟩).1
  have hL := (weaklyIncUfrEquivCompositions n ⟨x, hx.1⟩).2
  have hsum : L.sum = n := (Combinatorics.mem_posCompositions_iff.mp hL.1).2
  have hlen : L.length = k := (weaklyIncUfrEquivCompositions_apply_length n ⟨x, hx.1⟩).trans hx.2
  have hsum_le : ∀ M : List ℕ, (∀ c ∈ M, c ≤ 2) → M.sum ≤ 2 * M.length := fun M hM ↦ by
    induction M with
    | nil => simp
    | cons a M ih =>
      simp only [List.sum_cons, List.length_cons]
      have ha : a ≤ 2 := hM a (by simp)
      have ih' := ih fun c hc ↦ hM c (by simp [hc])
      omega
  have := hsum_le L hL.2
  omega

/-- Exact binomial formula `f_UFR^↑(n, k) = C(k, n - k)` for `k ≤ n`. -/
theorem weakIncUfrLuckyCount_eq_choose {n k : ℕ} (hk : k ≤ n) :
    weakIncUfrLuckyCount n k = k.choose (n - k) := by
  classical
  let e1 :
      {x : Fin n → Fin n // x ∈ weaklyIncUnitFubiniRankings n ∧ luckyCount x = k} ≃
        {L : List ℕ // L ∈ Combinatorics.posCompositionsOfLength k n ∧ ∀ c ∈ L, c ≤ 2} :=
    { toFun := fun x ↦ ⟨(weaklyIncUfrEquivCompositions n ⟨x.1, x.2.1⟩).1,
        Combinatorics.mem_posCompositionsOfLength_iff.mpr
          ⟨(weaklyIncUfrEquivCompositions_apply_length n ⟨x.1, x.2.1⟩).trans x.2.2,
            Combinatorics.mem_posCompositions_iff.mp
              (weaklyIncUfrEquivCompositions n ⟨x.1, x.2.1⟩).2.1⟩,
        (weaklyIncUfrEquivCompositions n ⟨x.1, x.2.1⟩).2.2⟩
      invFun := fun L ↦
        let p : {M : List ℕ // M ∈ Combinatorics.posCompositions n ∧ ∀ c ∈ M, c ≤ 2} :=
          ⟨L.1, Combinatorics.mem_posCompositions_iff.mpr
            (Combinatorics.mem_posCompositionsOfLength_iff.mp L.2.1).2, L.2.2⟩
        let y := (weaklyIncUfrEquivCompositions n).symm p
        ⟨y.1, y.2, by
          rw [← weaklyIncUfrEquivCompositions_apply_length n y,
            (weaklyIncUfrEquivCompositions n).apply_symm_apply p]
          exact (Combinatorics.mem_posCompositionsOfLength_iff.mp L.2.1).1⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; rw [Subtype.coe_eta]
        exact congrArg Subtype.val ((weaklyIncUfrEquivCompositions n).left_inv ⟨x.1, x.2.1⟩)
      right_inv := fun L ↦ Subtype.ext <| by
        dsimp only; rw [Subtype.coe_eta]
        exact congrArg Subtype.val ((weaklyIncUfrEquivCompositions n).right_inv
          ⟨L.1, Combinatorics.mem_posCompositions_iff.mpr
            (Combinatorics.mem_posCompositionsOfLength_iff.mp L.2.1).2, L.2.2⟩) }
  let e2 :
      {L : List ℕ // L ∈ Combinatorics.posCompositionsOfLength k n ∧ ∀ c ∈ L, c ≤ 2} ≃
        {A : Finset (Fin k) // A ∈ (Finset.univ : Finset (Fin k)).powersetCard (n - k)} :=
    { toFun := fun L ↦
        let hL := Combinatorics.mem_posCompositionsOfLength_iff.mp L.2.1
        let f : Fin k → ℕ := fun ℓ ↦ L.1[ℓ.1]'(by rw [hL.1]; exact ℓ.2)
        ⟨Finset.univ.filter fun ℓ : Fin k ↦ f ℓ = 2,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have hof : L.1 = List.ofFn f :=
              List.ext_getElem (by simp [hL.1]) fun i hi _ ↦ by
                have hik : i < k := by simpa [hL.1] using hi
                simp [f]
            have hsum : ∑ ℓ : Fin k, f ℓ = n := by
              conv_rhs => rw [← hL.2.2, hof, List.sum_ofFn]
            have hsplit : ∑ ℓ : Fin k, f ℓ = ∑ ℓ : Fin k, (1 + if f ℓ = 2 then 1 else 0) :=
              Finset.sum_congr rfl fun ℓ _ ↦ by
                have h1 : 1 ≤ f ℓ := hL.2.1 _ (List.getElem_mem _)
                have h2 : f ℓ ≤ 2 := L.2.2 _ (List.getElem_mem _)
                split_ifs <;> omega
            rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id] at hsum
            change k + (Finset.univ.filter fun ℓ : Fin k ↦ f ℓ = 2).card = n at hsum
            omega⟩⟩
      invFun := fun A ↦
        ⟨List.ofFn fun ℓ : Fin k ↦ if ℓ ∈ A.1 then 2 else 1,
          Combinatorics.mem_posCompositionsOfLength_iff.mpr
            ⟨List.length_ofFn,
              fun c hc ↦ by obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp hc; split_ifs <;> decide,
              by
                rw [List.sum_ofFn]
                have hsplit : (∑ ℓ : Fin k, if ℓ ∈ A.1 then 2 else 1) =
                    ∑ ℓ : Fin k, (1 + if ℓ ∈ A.1 then 1 else 0) :=
                  Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> rfl
                rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id,
                  Finset.filter_mem_eq_inter, Finset.univ_inter,
                  (Finset.mem_powersetCard.mp A.2).2]
                omega⟩,
          fun c hc ↦ by obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp hc; split_ifs <;> decide⟩
      left_inv := fun L ↦ Subtype.ext <| by
        have hL := Combinatorics.mem_posCompositionsOfLength_iff.mp L.2.1
        refine List.ext_getElem (by simp [hL.1]) fun i hi _ ↦ ?_
        have hik : i < k := by simpa using hi
        simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : 1 ≤ L.1[i]'(by rw [hL.1]; exact hik) := hL.2.1 _ (List.getElem_mem _)
        have h2 : L.1[i]'(by rw [hL.1]; exact hik) ≤ 2 := L.2.2 _ (List.getElem_mem _)
        split_ifs <;> omega
      right_inv := fun A ↦ Subtype.ext <| by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn]
        split_ifs with h <;> simp [h] }
  rw [weakIncUfrLuckyCount_def, ← Fintype.card_coe]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter),
    Fintype.card_congr (e1.trans e2), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Total number of weakly increasing unit Fubini rankings with `n` competitors:
`|UFR_n^↑| = F_{n + 1}`. -/
theorem card_weaklyIncUnitFubiniRankings (n : ℕ) :
    (weaklyIncUnitFubiniRankings n).card = Nat.fib (n + 1) := by
  have hmaps : ∀ x ∈ weaklyIncUnitFubiniRankings n,
      luckyCount x ∈ Finset.range (n + 1) :=
    fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (luckyCount_le x))
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← sum_choose_sub_eq_fib n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← weakIncUfrLuckyCount_def,
    weakIncUfrLuckyCount_eq_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Recurrence relation for `f_UFR^↑(n, k)` for `n ≥ 2` and `k ≥ 1`. -/
theorem weakIncUfrLuckyCount_rec {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    weakIncUfrLuckyCount n k =
      weakIncUfrLuckyCount (n - 1) (k - 1) + weakIncUfrLuckyCount (n - 2) (k - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : m + 2 - 2 = m := by omega
  have hj1 : j + 1 - 1 = j := by omega
  rw [hm1, hm2, hj1]
  rcases lt_trichotomy j (m + 1) with hlt | heq | hgt
  · rw [weakIncUfrLuckyCount_eq_choose (by omega), weakIncUfrLuckyCount_eq_choose (by omega),
      weakIncUfrLuckyCount_eq_choose (by omega),
      show m + 2 - (j + 1) = (m - j) + 1 by omega,
      show m + 1 - j = (m - j) + 1 by omega,
      Nat.choose_succ_succ j (m - j), add_comm]
  · subst heq
    rw [weakIncUfrLuckyCount_eq_choose le_rfl, weakIncUfrLuckyCount_eq_choose le_rfl,
      weakIncUfrLuckyCount_eq_zero_of_lt (Nat.lt_succ_self m),
      Nat.sub_self, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right, add_zero]
  · rw [weakIncUfrLuckyCount_eq_zero_of_lt (by omega : m + 2 < j + 1),
      weakIncUfrLuckyCount_eq_zero_of_lt (by omega : m + 1 < j),
      weakIncUfrLuckyCount_eq_zero_of_lt (by omega : m < j)]

end CompositionBijectionAndCounts

/-! ### 2. Lucky polynomials for `UFR_n^↑` (`lucpolsec3`, Erratum #2) -/

section LuckyPoly

/-- Binomial expansion of the lucky polynomial `L_{UFR_n^↑}(q)` over any commutative semiring. -/
theorem luckyPoly_weaklyIncUnitFubiniRankings_eq {R : Type*} [CommSemiring R] (n : ℕ) :
    luckyPoly R (weaklyIncUnitFubiniRankings n) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.choose (n - k) : ℕ) : Polynomial R) * (Polynomial.X : Polynomial R) ^ k := by
  rw [luckyPoly_eq_sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← weakIncUfrLuckyCount_def,
    weakIncUfrLuckyCount_eq_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Empty-ranking lucky polynomial `L_{UFR_0^↑}(q) = 1` (Erratum #2, repaired from `= 0` at
`main.tex:997`). -/
theorem luckyPoly_weaklyIncUnitFubiniRankings_zero {R : Type*} [CommSemiring R] :
    luckyPoly R (weaklyIncUnitFubiniRankings 0) = 1 := by
  simp [luckyPoly_weaklyIncUnitFubiniRankings_eq]

/-- Two-step polynomial recurrence `L_{UFR_{n+2}^↑}(q) = q L_{UFR_{n+1}^↑}(q) + q L_{UFR_n^↑}(q)`
from the proof of `\label{lucpolsec3}`. -/
theorem luckyPoly_weaklyIncUnitFubiniRankings_add_two {R : Type*} [CommSemiring R] (n : ℕ) :
    luckyPoly R (weaklyIncUnitFubiniRankings (n + 2)) =
      (Polynomial.X : Polynomial R) * luckyPoly R (weaklyIncUnitFubiniRankings (n + 1)) +
        (Polynomial.X : Polynomial R) * luckyPoly R (weaklyIncUnitFubiniRankings n) := by
  simp only [luckyPoly_weaklyIncUnitFubiniRankings_eq]
  have hcomm : ∀ m,
      ∑ k ∈ Finset.range (m + 1),
          ((k.choose (m - k) : ℕ) : Polynomial R) * (Polynomial.X : Polynomial R) ^ k =
        ∑ k ∈ Finset.range (m + 1),
          (Polynomial.X : Polynomial R) ^ k * ((k.choose (m - k) : ℕ) : Polynomial R) :=
    fun m ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm (n + 2), hcomm (n + 1), hcomm n,
    sum_choose_mul_pow_rec (Polynomial.X : Polynomial R) n, mul_add]

/-- Closed-form evaluation of `L_{UFR_n^↑}(q)` for all `q : ℝ` with `0 < q * (q + 4)` and all
`n : ℕ`. -/
theorem eval_luckyPoly_weaklyIncUnitFubiniRankings {q : ℝ} (hq : 0 < q * (q + 4)) (n : ℕ) :
    (luckyPoly ℝ (weaklyIncUnitFubiniRankings n)).eval q =
      ((q + Real.sqrt (q * (q + 4))) * (2 * q / (Real.sqrt (q * (q + 4)) - q)) ^ n -
        (q - Real.sqrt (q * (q + 4))) * (-2 * q / (q + Real.sqrt (q * (q + 4)))) ^ n) /
          (2 * Real.sqrt (q * (q + 4))) := by
  rw [luckyPoly_weaklyIncUnitFubiniRankings_eq, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X]
  exact sum_choose_sub_mul_pow_eq_lucpol hq n

end LuckyPoly

/-! ### 3. Expected number of lucky cars and linear asymptotic (`corosec3b`) -/

section ExpectedLucky

private lemma sum_range_mul_eq_sum_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * f k = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * f k := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext k; simp
  simp [hIco]

/-- Exact binomial sum formula for `𝔼[lucky(α) : α ∈ UFR_n^↑]`. -/
theorem expectedLucky_weaklyIncUnitFubiniRankings_eq (n : ℕ) :
    expectedLucky (weaklyIncUnitFubiniRankings n) =
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (k.choose (n - k) : ℝ)) / (Nat.fib (n + 1) : ℝ) := by
  rw [expectedLucky_eq_sum_filter, card_weaklyIncUnitFubiniRankings n, ← sum_range_mul_eq_sum_Icc]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← weakIncUfrLuckyCount_def,
    weakIncUfrLuckyCount_eq_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Fibonacci closed form for `𝔼[lucky(α) : α ∈ UFR_n^↑]` (`main.tex:1053`). -/
theorem expectedLucky_weaklyIncUnitFubiniRankings_eq_fib (n : ℕ) :
    expectedLucky (weaklyIncUnitFubiniRankings n) =
      ((n + 1 : ℝ) * (Nat.fib (n + 3) : ℝ) + ((n : ℝ) - 2) * (Nat.fib (n + 1) : ℝ)) /
        (5 * (Nat.fib (n + 1) : ℝ)) := by
  rw [expectedLucky_weaklyIncUnitFubiniRankings_eq, ← sum_range_mul_eq_sum_Icc,
    sum_mul_choose_sub_eq_fib n, div_div, mul_comm (5 : ℝ)]

/-- Linear asymptotic equivalence for `𝔼[lucky(α) : α ∈ UFR_n^↑]`. -/
theorem isEquivalent_expectedLucky_weaklyIncUnitFubiniRankings :
    (fun n : ℕ ↦ expectedLucky (weaklyIncUnitFubiniRankings n)) ~[atTop]
      (fun n : ℕ ↦ ((5 + Real.sqrt 5) * (n : ℝ) + Real.sqrt 5 - 1) / 10) := by
  have heq : (fun n : ℕ ↦ expectedLucky (weaklyIncUnitFubiniRankings n)) =
      fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.choose (n - k) : ℝ)) / (Nat.fib (n + 1) : ℝ) :=
    funext fun n ↦ by
      rw [expectedLucky_weaklyIncUnitFubiniRankings_eq, sum_range_mul_eq_sum_Icc]
  rw [heq]
  exact isEquivalent_sum_mul_choose_sub_div_fib

end ExpectedLucky

/-! ### 4. Exponential generating functions (`EGFWUFR`, `EGFWUFRcoro`) and witnesses -/

section ExponentialGeneratingFunctions

private lemma hasSum_row_mul (r y : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (weakIncUfrLuckyCount n k : ℝ) * r ^ k * y ^ n / (n.factorial : ℝ))
      ((∑ k ∈ Finset.range (n + 1), (weakIncUfrLuckyCount n k : ℝ) * r ^ k) * y ^ n /
        (n.factorial : ℝ)) := by
  have hfin :
      HasSum (fun k : ℕ ↦ (weakIncUfrLuckyCount n k : ℝ) * r ^ k * y ^ n / (n.factorial : ℝ))
        (∑ k ∈ Finset.range (n + 1),
          (weakIncUfrLuckyCount n k : ℝ) * r ^ k * y ^ n / (n.factorial : ℝ)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [weakIncUfrLuckyCount_eq_zero_of_lt hlt]
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          (weakIncUfrLuckyCount n k : ℝ) * r ^ k * y ^ n / (n.factorial : ℝ) =
        (∑ k ∈ Finset.range (n + 1), (weakIncUfrLuckyCount n k : ℝ) * r ^ k) * y ^ n /
          (n.factorial : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rwa [hsum_eq] at hfin

/-- Univariate exponential generating function for `∑ k, f_UFR^↑(n, k) * q ^ k`. -/
theorem hasSum_weakIncUfrLuckyCount_div_factorial {q : ℝ} (hq : 0 < q ^ 2 + 4 * q) (x : ℝ) :
    let lam1 := (q + Real.sqrt (q ^ 2 + 4 * q)) / 2
    let lam2 := (q - Real.sqrt (q ^ 2 + 4 * q)) / 2
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (weakIncUfrLuckyCount n k : ℝ) * q ^ k) * x ^ n /
          (n.factorial : ℝ))
      ((lam1 * Real.exp (lam1 * x) - lam2 * Real.exp (lam2 * x)) / (lam1 - lam2)) := by
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (weakIncUfrLuckyCount n k : ℝ) * q ^ k) =
        ∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : ℝ) * q ^ k := fun n ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rw [weakIncUfrLuckyCount_eq_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simpa only [hsum] using hasSum_choose_sub_mul_pow_div_factorial hq x

/-- Bivariate (`ℕ × ℕ`) exponential generating function for `f_UFR^↑(n, k)`.
-/
theorem hasSum_weakIncUfrLuckyCount_prod_div_factorial {q : ℝ} (hq : 0 < q ^ 2 + 4 * q)
    (x : ℝ) :
    let lam1 := (q + Real.sqrt (q ^ 2 + 4 * q)) / 2
    let lam2 := (q - Real.sqrt (q ^ 2 + 4 * q)) / 2
    HasSum
      (fun p : ℕ × ℕ ↦
        (weakIncUfrLuckyCount p.1 p.2 : ℝ) * q ^ p.2 * x ^ p.1 / (p.1.factorial : ℝ))
      ((lam1 * Real.exp (lam1 * x) - lam2 * Real.exp (lam2 * x)) / (lam1 - lam2)) := by
  intro lam1 lam2
  let g : ℕ × ℕ → ℝ :=
    fun p ↦ (weakIncUfrLuckyCount p.1 p.2 : ℝ) * q ^ p.2 * x ^ p.1 / (p.1.factorial : ℝ)
  have hnorm_eq : ∀ n k : ℕ,
      ‖g (n, k)‖ = (weakIncUfrLuckyCount n k : ℝ) * |q| ^ k * |x| ^ n / (n.factorial : ℝ) :=
    fun n k ↦ by simp [g, Real.norm_eq_abs]
  have hnorm_row : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ ‖g (n, k)‖)
        ((∑ k ∈ Finset.range (n + 1), (weakIncUfrLuckyCount n k : ℝ) * |q| ^ k) * |x| ^ n /
          (n.factorial : ℝ)) := fun n ↦ by
    simpa only [hnorm_eq n] using hasSum_row_mul |q| |x| n
  have hq_ne : q ≠ 0 := fun h ↦ by rw [h] at hq; norm_num at hq
  have hq_abs : 0 < |q| ^ 2 + 4 * |q| := by positivity [abs_pos.mpr hq_ne]
  have hrow_sum : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖g (n, k)‖) := by
    have heq : (fun n : ℕ ↦ ∑' k : ℕ, ‖g (n, k)‖) =
        fun n : ℕ ↦
          (∑ k ∈ Finset.range (n + 1), (weakIncUfrLuckyCount n k : ℝ) * |q| ^ k) * |x| ^ n /
            (n.factorial : ℝ) := funext fun n ↦ (hnorm_row n).tsum_eq
    rw [heq]
    exact (hasSum_weakIncUfrLuckyCount_div_factorial hq_abs |x|).summable
  have hprod_sum : Summable g :=
    Summable.of_norm ((summable_prod_of_nonneg fun p ↦ norm_nonneg (g p)).mpr
      ⟨fun n ↦ (hnorm_row n).summable, hrow_sum⟩)
  have htsum : ∑' p : ℕ × ℕ, g p =
      (lam1 * Real.exp (lam1 * x) - lam2 * Real.exp (lam2 * x)) / (lam1 - lam2) := by
    rw [hprod_sum.tsum_prod]
    have hrow_eq : (fun n : ℕ ↦ ∑' k : ℕ, g (n, k)) =
        fun n : ℕ ↦
          (∑ k ∈ Finset.range (n + 1), (weakIncUfrLuckyCount n k : ℝ) * q ^ k) * x ^ n /
            (n.factorial : ℝ) := funext fun n ↦ (hasSum_row_mul q x n).tsum_eq
    rw [hrow_eq]
    exact (hasSum_weakIncUfrLuckyCount_div_factorial hq x).tsum_eq
  exact htsum ▸ hprod_sum.hasSum

/-- Exponential generating function for `|UFR_n^↑|`. -/
theorem hasSum_card_weaklyIncUnitFubiniRankings_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((weaklyIncUnitFubiniRankings n).card : ℝ) * x ^ n / (n.factorial : ℝ))
      ((Real.goldenRatio * Real.exp (Real.goldenRatio * x) -
        Real.goldenConj * Real.exp (Real.goldenConj * x)) /
          (Real.goldenRatio - Real.goldenConj)) := by
  simpa only [card_weaklyIncUnitFubiniRankings] using hasSum_fib_succ_div_factorial x

/-- Concrete witness values matching `main.tex:978`: `f_UFR^↑(4, 3) = 3` and `|UFR_4^↑| = 5`. -/
theorem weaklyIncUnitFubiniRankings_four_three_witness :
    weakIncUfrLuckyCount 4 3 = 3 ∧ (weaklyIncUnitFubiniRankings 4).card = 5 := by
  rw [weakIncUfrLuckyCount_eq_choose (by decide), card_weaklyIncUnitFubiniRankings]
  decide

end ExponentialGeneratingFunctions

end Papers.arxiv_2510_27574
