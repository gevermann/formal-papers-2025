module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou,
   "Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness",
   arXiv:2510.04425, https://arxiv.org/abs/2510.04425. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04425.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Round-Robin, Algorithm 2, and Claims 1–3 for `3 / 4`-OMMS Bin Covering

This module formalizes the Round-Robin analysis, Algorithm 2, and Claims 1–3 from Section 4
(`sec::goods`) of Bo Li, Ankang Sun, Zunyu Wang, and Yu Zhou, *Bin Packing and Covering: Pushing
the Frontier on the Maximin Share Fairness* (`arXiv:2510.04425`). The threshold weight function
and Theorem 2 (`exists_three_quarters_coveringOMMS`) are completed in `CoveringOrdinalWeight.lean`
and `CoveringOrdinal.lean`.

## Main definitions

* `largeSet`, `mediumSet`, `smallSet`: classification of items for agent `i` into large (`> 1/2`),
  medium (`(1/3, 1/2]`), and small (`≤ 1/3`) items (`main.tex:569-571`).
* `descSort`, `pairList`, `tailOpt`: descending-size sorting and consecutive pairing helpers.
* `synthesizedItems`: Algorithm 2 (`alg:goods:synthesized`, `main.tex:586-610`), constructing the
  descending list `P_i = [o_1, …, o_k]` of synthesized large/medium bundles.

## Main results

* `bundle_roundRobin_of_ido`, `coverVal_roundRobin_ge_last`: on an IDO instance,
  `I.toAdditiveValuation.roundRobin hn` allocates residue classes modulo `n` and every agent values
  her own bundle at least as much as the last bundle `A_{n - 1}`.
* `synthesizedItems_spec`: correctness and size/disjointness invariants of Algorithm 2.
* `claim1_case1_enough_small`: Claim 1 (`clm:goods:case1:enough_small`, `main.tex:648-661`).
* `claim2_case2_large_medium_le`: Claim 2 (`clm:goods:case2:large_medium_An`, `main.tex:692-698`).
* `claim3_case2_small_ge`: Claim 3 (`clm:goods:case2:small`, `main.tex:712-738`).
-/

public section

namespace Papers.arxiv_2510_04425

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Large, Medium, and Small Item Classification -/

section ItemClassification

variable {n m : ℕ} (I : FairAllocationInstance n m) (i : Fin n)

/-- Large items `L_i = {e ∈ M | s_i(e) > 1 / 2}` for agent `i` (`main.tex:569`). -/
noncomputable def largeSet : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => (1 / 2 : ℝ) < I.size i e

/-- Medium items `M_i = {e ∈ M | 1 / 3 < s_i(e) ≤ 1 / 2}` for agent `i` (`main.tex:570`). -/
noncomputable def mediumSet : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => (1 / 3 : ℝ) < I.size i e ∧ I.size i e ≤ (1 / 2 : ℝ)

/-- Small items `S_i = {e ∈ M | s_i(e) ≤ 1 / 3}` for agent `i` (`main.tex:571`). -/
noncomputable def smallSet : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => I.size i e ≤ (1 / 3 : ℝ)

theorem mem_largeSet (e : Fin m) : e ∈ largeSet I i ↔ (1 / 2 : ℝ) < I.size i e := by
  classical
  simp [largeSet]

theorem mem_mediumSet (e : Fin m) :
    e ∈ mediumSet I i ↔ (1 / 3 : ℝ) < I.size i e ∧ I.size i e ≤ (1 / 2 : ℝ) := by
  classical
  simp [mediumSet]

theorem mem_smallSet (e : Fin m) : e ∈ smallSet I i ↔ I.size i e ≤ (1 / 3 : ℝ) := by
  classical
  simp [smallSet]

theorem disjoint_large_medium : Disjoint (largeSet I i) (mediumSet I i) := by
  refine Finset.disjoint_left.2 fun e hL hM => ?_
  have h1 := (mem_largeSet I i e).1 hL
  have h2 := ((mem_mediumSet I i e).1 hM).2
  linarith

theorem disjoint_largeUnionMedium_small :
    Disjoint (largeSet I i ∪ mediumSet I i) (smallSet I i) := by
  refine Finset.disjoint_left.2 fun e hLM hS => ?_
  have h3 := (mem_smallSet I i e).1 hS
  rcases Finset.mem_union.1 hLM with hL | hM
  · linarith [(mem_largeSet I i e).1 hL]
  · linarith [((mem_mediumSet I i e).1 hM).1]

theorem largeUnionMedium_union_small :
    (largeSet I i ∪ mediumSet I i) ∪ smallSet I i = Finset.univ := by
  ext e
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_largeSet, mem_mediumSet, mem_smallSet]
  by_cases h1 : (1 / 2 : ℝ) < I.size i e
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : (1 / 3 : ℝ) < I.size i e
    · exact Or.inl (Or.inr ⟨h2, not_lt.1 h1⟩)
    · exact Or.inr (not_lt.1 h2)

theorem largeUnionMedium_eq_prefix_of_ido {I : FairAllocationInstance n m} (hido : I.IsIDO)
    (i : Fin n) :
    largeSet I i ∪ mediumSet I i =
      Finset.univ.filter fun e : Fin m => e.val < (largeSet I i ∪ mediumSet I i).card := by
  let LM := largeSet I i ∪ mediumSet I i
  have hmemLM : ∀ e : Fin m, e ∈ LM ↔ (1 / 3 : ℝ) < I.size i e := by
    intro e
    simp only [LM, Finset.mem_union, mem_largeSet, mem_mediumSet]
    constructor
    · rintro (h | ⟨h, _⟩) <;> linarith
    · intro h
      by_cases h2 : (1 / 2 : ℝ) < I.size i e
      · exact Or.inl h2
      · exact Or.inr ⟨h, not_lt.1 h2⟩
  have hdown : ∀ a b : Fin m, a ≤ b → b ∈ LM → a ∈ LM := fun a b hab hb =>
    (hmemLM a).2 (lt_of_lt_of_le ((hmemLM b).1 hb) (hido i hab))
  have hcard_le : LM.card ≤ m := by
    calc LM.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Finset.card_fin m
  have hsub : LM ⊆ Finset.univ.filter fun e : Fin m => e.val < LM.card := by
    intro e he
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hpref : (Finset.univ.filter fun t : Fin m => t.val ≤ e.val) ⊆ LM := fun t ht =>
      hdown t e (Finset.mem_filter.1 ht).2 he
    have hcard_pref : (Finset.univ.filter fun t : Fin m => t.val ≤ e.val).card = e.val + 1 := by
      have hbij : (Finset.univ.filter fun t : Fin m => t.val ≤ e.val).card =
          (Finset.range (e.val + 1)).card := by
        refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 ht).2)
        · intro a _ b _ h
          exact Fin.ext h
        · intro x hx
          have hxe : x ≤ e.val := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
          exact ⟨⟨x, lt_of_le_of_lt hxe e.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have := Finset.card_le_card hpref
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hcard_rhs : (Finset.univ.filter fun e : Fin m => e.val < LM.card).card = LM.card := by
    have hbij : (Finset.univ.filter fun e : Fin m => e.val < LM.card).card =
        (Finset.range LM.card).card := by
      refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_range.2 (Finset.mem_filter.1 he).2
      · intro a _ b _ h
        exact Fin.ext h
      · intro x hx
        have hxl : x < LM.card := Finset.mem_range.1 hx
        exact ⟨⟨x, lt_of_lt_of_le hxl hcard_le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxl⟩, rfl⟩
    rw [hbij, Finset.card_range]
  change (Finset.univ.filter fun e : Fin m => e.val < LM.card).card ≤ LM.card
  omega

theorem smallSet_eq_suffix_of_ido {I : FairAllocationInstance n m} (hido : I.IsIDO) (i : Fin n) :
    smallSet I i =
      Finset.univ.filter fun e : Fin m => (largeSet I i ∪ mediumSet I i).card ≤ e.val := by
  have hpre := largeUnionMedium_eq_prefix_of_ido hido i
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj := disjoint_largeUnionMedium_small I i
  have hunion := largeUnionMedium_union_small I i
  constructor
  · intro he
    by_contra hlt
    have heLM : e ∈ largeSet I i ∪ mediumSet I i := by
      rw [hpre]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩
    exact Finset.disjoint_left.1 hdisj heLM he
  · intro hge
    have hmemU : e ∈ (largeSet I i ∪ mediumSet I i) ∪ smallSet I i := by
      rw [hunion]; exact Finset.mem_univ e
    rcases Finset.mem_union.1 hmemU with hLM | hS
    · rw [hpre] at hLM
      have := (Finset.mem_filter.1 hLM).2
      omega
    · exact hS

end ItemClassification

/-! ### Round-Robin Analysis on IDO Instances -/

section RoundRobinIDO

variable {n m : ℕ}

theorem rrRemaining_eq_ge_of_ido {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (t : ℕ) :
    I.toAdditiveValuation.rrRemaining hn t = Finset.univ.filter fun e : Fin m => t ≤ e.val := by
  induction t with
  | zero =>
    ext e
    simp [AdditiveValuation.rrRemaining]
  | succ t ih =>
    rw [AdditiveValuation.rrRemaining, ih]
    by_cases htm : t < m
    · let rem : Finset (Fin m) := Finset.univ.filter fun e : Fin m => t ≤ e.val
      have hne : rem.Nonempty := ⟨⟨t, htm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
      rw [dite_eq_left hne]
      let ag : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
      have hbest : I.toAdditiveValuation.bestGood ag rem hne = ⟨t, htm⟩ := by
        unfold AdditiveValuation.bestGood
        let maxW := (rem.image (I.toAdditiveValuation.weight ag)).max' (hne.image _)
        have hmaxW : maxW = I.size ag ⟨t, htm⟩ := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun y hy => ?_
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
            exact hido ag (Finset.mem_filter.1 he).2
          · exact Finset.le_max' _ (I.size ag ⟨t, htm⟩)
              (Finset.mem_image.2 ⟨(⟨t, htm⟩ : Fin m),
                Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
        apply le_antisymm
        · refine Finset.min'_le _ (⟨t, htm⟩ : Fin m) ?_
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
          exact hmaxW.symm
        · refine Finset.le_min' _ _ _ fun e he => ?_
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
      rw [hbest]
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    · have hemp : (Finset.univ.filter fun e : Fin m => t ≤ e.val) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      have hnotne : ¬ (Finset.univ.filter fun e : Fin m => t ≤ e.val).Nonempty := by
        rw [hemp]; exact Finset.not_nonempty_empty
      rw [dite_eq_right hnotne]
      ext e
      simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and, false_iff]
      omega

theorem rrPick_eq_id_of_ido {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (t : Fin m) : I.toAdditiveValuation.rrPick hn t = t := by
  unfold AdditiveValuation.rrPick
  have hrem := rrRemaining_eq_ge_of_ido hn hido t.val
  let ag : Fin n := ⟨t.val % n, Nat.mod_lt t.val hn⟩
  have hne := I.toAdditiveValuation.rrRemaining_nonempty hn t
  unfold AdditiveValuation.bestGood
  have hmem_t : t ∈ I.toAdditiveValuation.rrRemaining hn t.val := by
    rw [hrem]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
  let maxW :=
    ((I.toAdditiveValuation.rrRemaining hn t.val).image
      (I.toAdditiveValuation.weight ag)).max' (hne.image _)
  have hmaxW : maxW = I.size ag t := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      rw [hrem] at he
      exact hido ag (Finset.mem_filter.1 he).2
    · exact Finset.le_max' _ _ (Finset.mem_image.2 ⟨t, hmem_t, rfl⟩)
  apply le_antisymm
  · refine Finset.min'_le _ t ?_
    exact Finset.mem_filter.2 ⟨hmem_t, hmaxW.symm⟩
  · refine Finset.le_min' _ _ _ fun e he => ?_
    have he' := (Finset.mem_filter.1 he).1
    rw [hrem] at he'
    exact (Finset.mem_filter.1 he').2

/-- On an IDO instance, `I.toAdditiveValuation.roundRobin hn` allocates residue class
`rrTurns n m r = {e | e.val % n = r.val}` to agent `r` (`main.tex:576`). -/
theorem bundle_roundRobin_of_ido {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (r : Fin n) :
    (I.toAdditiveValuation.roundRobin hn).bundle r = AdditiveValuation.rrTurns n m r := by
  change (AdditiveValuation.rrTurns n m r).image (I.toAdditiveValuation.rrPick hn) = _
  ext e
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [rrPick_eq_id_of_ido hn hido t]
  · intro he
    exact ⟨e, he, rrPick_eq_id_of_ido hn hido e⟩

/-- Every agent values her Round-Robin bundle at least as much as the last bundle `A_{n - 1}`
(`main.tex:578`). -/
theorem coverVal_roundRobin_ge_last {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (i r : Fin n) :
    I.coverVal i ((I.toAdditiveValuation.roundRobin hn).bundle ⟨n - 1, by omega⟩) ≤
      I.coverVal i ((I.toAdditiveValuation.roundRobin hn).bundle r) := by
  rw [bundle_roundRobin_of_ido hn hido ⟨n - 1, by omega⟩, bundle_roundRobin_of_ido hn hido r,
    I.le_coverVal_iff]
  have hcov := I.canCover_coverVal i (AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩)
  let φ : Fin m → Fin m := fun e =>
    if h : e.val - (n - 1) + r.val < m then ⟨e.val - (n - 1) + r.val, h⟩ else e
  have hlt : ∀ e ∈ AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩,
      e.val - (n - 1) + r.val < m := by
    intro e he
    have hmod : e.val % n = n - 1 := (Finset.mem_filter.1 he).2
    have hdiv := Nat.div_add_mod e.val n
    have hge : n - 1 ≤ e.val := by omega
    have hr := r.isLt
    have hem := e.isLt
    omega
  refine hcov.of_injOn φ ?_ ?_ ?_
  · intro e he
    have hmod : e.val % n = n - 1 := (Finset.mem_filter.1 he).2
    have hdiv := Nat.div_add_mod e.val n
    have heq : e.val - (n - 1) + r.val = n * (e.val / n) + r.val := by omega
    simp only [φ, dite_eq_left (hlt e he), AdditiveValuation.rrTurns, Finset.mem_filter,
      Finset.mem_univ, true_and, heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  · intro a ha b hb hEq
    have hma : a.val % n = n - 1 := (Finset.mem_filter.1 ha).2
    have hmb : b.val % n = n - 1 := (Finset.mem_filter.1 hb).2
    have hda := Nat.div_add_mod a.val n
    have hdb := Nat.div_add_mod b.val n
    simp only [φ, dite_eq_left (hlt a ha), dite_eq_left (hlt b hb), Fin.ext_iff] at hEq
    exact Fin.ext (by omega)
  · intro e he
    have hmod : e.val % n = n - 1 := (Finset.mem_filter.1 he).2
    have hdiv := Nat.div_add_mod e.val n
    have hr := r.isLt
    simp only [φ, dite_eq_left (hlt e he)]
    exact hido i (show (⟨e.val - (n - 1) + r.val, hlt e he⟩ : Fin m) ≤ e by
      change e.val - (n - 1) + r.val ≤ e.val; omega)

/-- Unified Round-Robin upper bound on any contiguous index interval `[k₁, k₂)` for any nonnegative
antitone weight `w` bounded above by `Bmax`:
`∑_{k₁ ≤ e < k₂} w(e) ≤ (n - 1) * Bmax + n * ∑_{e ∈ [k₁, k₂) ∩ A_{n - 1}} w(e)`. -/
theorem sum_interval_le_roundRobin_last (hn : 0 < n) {w : Fin m → ℝ}
    (hw_anti : Antitone w) (hw_nonneg : ∀ e, 0 ≤ w e) {Bmax : ℝ} (hBmax_nonneg : 0 ≤ Bmax)
    (k₁ k₂ : ℕ) (hw_le : ∀ e : Fin m, k₁ ≤ e.val → e.val < k₂ → w e ≤ Bmax) :
    ∑ e ∈ (Finset.univ.filter fun e : Fin m => k₁ ≤ e.val ∧ e.val < k₂), w e ≤
      ((n - 1 : ℕ) : ℝ) * Bmax +
        (n : ℝ) * ∑ e ∈
          ((Finset.univ.filter fun e : Fin m => k₁ ≤ e.val ∧ e.val < k₂) ∩
            AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩), w e := by
  let T : Finset (Fin m) := Finset.univ.filter fun e : Fin m => k₁ ≤ e.val ∧ e.val < k₂
  let Alast : Finset (Fin m) := AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩
  let Thead : Finset (Fin m) := T.filter fun e => e.val < k₁ + (n - 1)
  let Ttail : Finset (Fin m) := T.filter fun e => k₁ + (n - 1) ≤ e.val
  have hsplit : ∑ e ∈ T, w e = ∑ e ∈ Thead, w e + ∑ e ∈ Ttail, w e := by
    have hdisj : Disjoint Thead Ttail := by
      refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    have hunion : Thead ∪ Ttail = T := by
      ext e
      simp only [Thead, Ttail, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : e.val < k₁ + (n - 1)
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, not_lt.1 hlt⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hhead : ∑ e ∈ Thead, w e ≤ ((n - 1 : ℕ) : ℝ) * Bmax := by
    have hcard : Thead.card ≤ n - 1 := by
      have hsub : Thead.image (fun e => e.val - k₁) ⊆ Finset.range (n - 1) := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        have heT := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
        have hel := (Finset.mem_filter.1 he).2
        exact Finset.mem_range.2 (by omega)
      have hinj : Set.InjOn (fun e : Fin m => e.val - k₁) Thead := by
        intro a ha b hb hEq
        dsimp only at hEq
        have haT := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
        have hbT := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2
        exact Fin.ext (by omega)
      calc Thead.card = (Thead.image (fun e => e.val - k₁)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (n - 1)).card := Finset.card_le_card hsub
        _ = n - 1 := Finset.card_range _
    calc ∑ e ∈ Thead, w e
        ≤ ∑ _e ∈ Thead, Bmax := Finset.sum_le_sum fun e he => by
          have heT := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
          exact hw_le e heT.1 heT.2
      _ = (Thead.card : ℝ) * Bmax := by simp
      _ ≤ ((n - 1 : ℕ) : ℝ) * Bmax := by
          gcongr
  -- Map each `e ∈ Ttail` to the last `A_{n - 1}` element `≤ e`, namely `n * ((e + 1) / n) - 1`.
  let prev : Fin m → Fin m := fun e =>
    if h : n * ((e.val + 1) / n) - 1 < m then ⟨n * ((e.val + 1) / n) - 1, h⟩ else e
  have hprev_val : ∀ e ∈ Ttail,
      n * ((e.val + 1) / n) - 1 ≤ e.val ∧
      k₁ ≤ n * ((e.val + 1) / n) - 1 ∧
      (n * ((e.val + 1) / n) - 1) % n = n - 1 ∧
      e.val < (n * ((e.val + 1) / n) - 1) + n := by
    intro e he
    have hge : k₁ + (n - 1) ≤ e.val := (Finset.mem_filter.1 he).2
    have hdiv := Nat.div_add_mod (e.val + 1) n
    have hmod_lt : (e.val + 1) % n < n := Nat.mod_lt _ hn
    have hq_pos : 1 ≤ (e.val + 1) / n := Nat.div_pos (by omega) hn
    have hmul_pos : n ≤ n * ((e.val + 1) / n) := by
      simpa using Nat.mul_le_mul_left n hq_pos
    have hmod_prev : (n * ((e.val + 1) / n) - 1) % n = n - 1 := by
      have hrew : n * ((e.val + 1) / n) - 1 = n * (((e.val + 1) / n) - 1) + (n - 1) := by
        have h1 : n * (((e.val + 1) / n) - 1) + n = n * ((e.val + 1) / n) := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel hmul_pos]
        omega
      rw [hrew, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, hmod_prev, by omega⟩
  have hprev_lt : ∀ e ∈ Ttail, n * ((e.val + 1) / n) - 1 < m := fun e he =>
    lt_of_le_of_lt (hprev_val e he).1 e.isLt
  have hmaps : ∀ e ∈ Ttail, prev e ∈ T ∩ Alast := by
    intro e he
    have hT := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
    have hv := hprev_val e he
    simp only [prev, dite_eq_left (hprev_lt e he), T, Alast, AdditiveValuation.rrTurns,
      Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hv.2.1, lt_of_le_of_lt hv.1 hT.2⟩, hv.2.2.1⟩
  have htail : ∑ e ∈ Ttail, w e ≤ (n : ℝ) * ∑ a ∈ T ∩ Alast, w a := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hfib_le : ∑ e ∈ Ttail.filter (fun e => prev e = a), w e ≤
        ((Ttail.filter (fun e => prev e = a)).card : ℝ) * w a := by
      calc ∑ e ∈ Ttail.filter (fun e => prev e = a), w e
          ≤ ∑ _e ∈ Ttail.filter (fun e => prev e = a), w a := by
            refine Finset.sum_le_sum fun e he => ?_
            have heT := (Finset.mem_filter.1 he).1
            have hEq := (Finset.mem_filter.1 he).2
            have hle : a ≤ e := by
              rw [← hEq]
              simp only [prev, dite_eq_left (hprev_lt e heT)]
              exact (hprev_val e heT).1
            exact hw_anti hle
        _ = ((Ttail.filter (fun e => prev e = a)).card : ℝ) * w a := by simp
    have hfib_card : (Ttail.filter (fun e => prev e = a)).card ≤ n := by
      have hsub : (Ttail.filter (fun e => prev e = a)).image (fun e => e.val - a.val) ⊆
          Finset.range n := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        have heT := (Finset.mem_filter.1 he).1
        have hEq := (Finset.mem_filter.1 he).2
        have hv := hprev_val e heT
        have hav : a.val = n * ((e.val + 1) / n) - 1 := by
          have := congrArg Fin.val hEq
          simp only [prev, dite_eq_left (hprev_lt e heT)] at this
          exact this.symm
        exact Finset.mem_range.2 (by omega)
      have hinj : Set.InjOn (fun e : Fin m => e.val - a.val)
          (Ttail.filter (fun e => prev e = a)) := by
        intro x hx y hy hEq
        dsimp only at hEq
        have hxT := (Finset.mem_filter.1 hx).1
        have hyT := (Finset.mem_filter.1 hy).1
        have hax : a.val ≤ x.val := by
          have := congrArg Fin.val (Finset.mem_filter.1 hx).2
          simp only [prev, dite_eq_left (hprev_lt x hxT)] at this
          rw [← this]; exact (hprev_val x hxT).1
        have hay : a.val ≤ y.val := by
          have := congrArg Fin.val (Finset.mem_filter.1 hy).2
          simp only [prev, dite_eq_left (hprev_lt y hyT)] at this
          rw [← this]; exact (hprev_val y hyT).1
        exact Fin.ext (by omega)
      calc (Ttail.filter (fun e => prev e = a)).card
          = ((Ttail.filter (fun e => prev e = a)).image (fun e => e.val - a.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range n).card := Finset.card_le_card hsub
        _ = n := Finset.card_range n
    calc ∑ e ∈ Ttail.filter (fun e => prev e = a), w e
        ≤ ((Ttail.filter (fun e => prev e = a)).card : ℝ) * w a := hfib_le
      _ ≤ (n : ℝ) * w a := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hfib_card) (hw_nonneg a)
  linarith

end RoundRobinIDO

/-! ### Descending List Sorting & Pairing Helpers -/

section DescSort

/-- Sort a `Finset (Fin m)` into a duplicate-free list in non-increasing order of `s`. -/
noncomputable def descSort {m : ℕ} (s : Fin m → ℝ) (S : Finset (Fin m)) : List (Fin m) :=
  let e := S.equivFin
  let π := Tuple.sort (fun k : Fin S.card => OrderDual.toDual (s (e.symm k).1))
  List.ofFn fun k : Fin S.card => (e.symm (π k)).1

theorem descSort_length {m : ℕ} (s : Fin m → ℝ) (S : Finset (Fin m)) :
    (descSort s S).length = S.card := by
  simp [descSort]

theorem mem_descSort {m : ℕ} (s : Fin m → ℝ) (S : Finset (Fin m)) (x : Fin m) :
    x ∈ descSort s S ↔ x ∈ S := by
  simp only [descSort, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact (S.equivFin.symm _).2
  · intro hx
    let π := Tuple.sort (fun k : Fin S.card => OrderDual.toDual (s (S.equivFin.symm k).1))
    refine ⟨π.symm (S.equivFin ⟨x, hx⟩), ?_⟩
    simp [π]

theorem descSort_nodup {m : ℕ} (s : Fin m → ℝ) (S : Finset (Fin m)) :
    (descSort s S).Nodup := by
  simp only [descSort, List.nodup_ofFn]
  intro a b hEq
  let π := Tuple.sort (fun k : Fin S.card => OrderDual.toDual (s (S.equivFin.symm k).1))
  exact π.injective (S.equivFin.symm.injective (Subtype.ext hEq))

theorem descSort_pairwise {m : ℕ} (s : Fin m → ℝ) (S : Finset (Fin m)) :
    (descSort s S).Pairwise fun a b => s b ≤ s a := by
  simp only [descSort, List.pairwise_ofFn]
  intro a b hab
  exact Tuple.monotone_sort (fun k : Fin S.card => OrderDual.toDual (s (S.equivFin.symm k).1))
    hab.le

theorem map_descSort_insert_min {m : ℕ} (s : Fin m → ℝ) (S : Finset (Fin m)) {x : Fin m}
    (hx : x ∉ S) (hmin : ∀ y ∈ S, s x ≤ s y) :
    (descSort s (insert x S)).map s = (descSort s S).map s ++ [s x] := by
  have hperm_el : (descSort s (insert x S)).Perm (descSort s S ++ [x]) := by
    refine (List.perm_ext_iff_of_nodup (descSort_nodup s (insert x S)) ?_).2 fun y => ?_
    · rw [List.nodup_append]
      refine ⟨descSort_nodup s S, List.nodup_singleton x, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      intro hEq
      exact hx (hEq ▸ (mem_descSort s S a).1 ha)
    · simp only [mem_descSort, Finset.mem_insert, List.mem_append, List.mem_singleton]
      tauto
  have hperm : ((descSort s (insert x S)).map s).Perm ((descSort s S).map s ++ [s x]) := by
    simpa [List.map_append] using hperm_el.map s
  have hp1 : ((descSort s (insert x S)).map s).Pairwise (fun a b => b ≤ a) :=
    List.pairwise_map.2 (descSort_pairwise s (insert x S))
  have hp2 : ((descSort s S).map s ++ [s x]).Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_map.2 (descSort_pairwise s S), List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb]
    exact hmin y ((mem_descSort s S y).1 hy)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hp1 hp2

/-- Consecutive pairs of a list `a :: b :: rest ↦ (a, b) :: pairList rest`. -/
def pairList {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairList rest
  | _ => []

/-- The trailing unpaired element of an odd-length list, or `none` if the length is even. -/
def tailOpt {α : Type*} : List α → Option α
  | [] => none
  | [a] => some a
  | _ :: _ :: rest => tailOpt rest

theorem pairList_map {α β : Type*} (f : α → β) :
    ∀ l : List α, pairList (l.map f) = (pairList l).map (fun p => (f p.1, f p.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by simp [pairList, pairList_map f rest]

theorem tailOpt_map {α β : Type*} (f : α → β) :
    ∀ l : List α, tailOpt (l.map f) = (tailOpt l).map f
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => tailOpt_map f rest

theorem tailOpt_eq_none_of_even {α : Type*} :
    ∀ l : List α, l.length % 2 = 0 → tailOpt l = none
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: rest, h => tailOpt_eq_none_of_even rest (by simp at h; omega)

theorem pairList_append_singleton_of_even {α : Type*} :
    ∀ (l : List α) (x : α), l.length % 2 = 0 → pairList (l ++ [x]) = pairList l
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, x, h => by
    have hr : rest.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, pairList, pairList_append_singleton_of_even rest x hr]

theorem pairList_append_singleton_of_odd {α : Type*} :
    ∀ (l : List α) (x : α), l.length % 2 = 1 →
      ∃ m₀, tailOpt l = some m₀ ∧ pairList (l ++ [x]) = pairList l ++ [(m₀, x)]
  | [], _, h => by simp at h
  | [a], x, _ => ⟨a, rfl, rfl⟩
  | a :: b :: rest, x, h => by
    obtain ⟨m₀, hm₀, hp⟩ := pairList_append_singleton_of_odd rest x (by simp at h; omega)
    exact ⟨m₀, hm₀, by simp [pairList, hp]⟩

theorem pairList_disjoint_and_partition {m : ℕ} :
    ∀ (l : List (Fin m)), l.Nodup →
      (∀ p ∈ pairList l, p.1 ≠ p.2) ∧
      (pairList l).Pairwise (fun p q => Disjoint ({p.1, p.2} : Finset (Fin m)) {q.1, q.2}) ∧
      (∀ u, tailOpt l = some u → ∀ p ∈ pairList l, u ∉ ({p.1, p.2} : Finset (Fin m))) ∧
      (∀ e : Fin m, e ∈ l ↔
        (∃ p ∈ pairList l, e ∈ ({p.1, p.2} : Finset (Fin m))) ∨ tailOpt l = some e)
  | [], _ => by simp [pairList, tailOpt]
  | [a], _ => by simp [pairList, tailOpt, eq_comm]
  | a :: b :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd'⟩ := hnd
    rw [List.nodup_cons] at hnd'
    obtain ⟨hb_not, hnd_rest⟩ := hnd'
    have hab : a ≠ b := fun h => ha_not (List.mem_cons.2 (Or.inl h))
    have ha_rest : a ∉ rest := fun h => ha_not (List.mem_cons.2 (Or.inr h))
    obtain ⟨hne_r, hdisj_r, htail_r, hpart_r⟩ := pairList_disjoint_and_partition rest hnd_rest
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hab
      · exact hne_r p hp'
    · rw [pairList, List.pairwise_cons]
      refine ⟨fun q hq => ?_, hdisj_r⟩
      refine Finset.disjoint_left.2 fun e he1 he2 => ?_
      have he_rest : e ∈ rest := (hpart_r e).2 (Or.inl ⟨q, hq, he2⟩)
      rcases Finset.mem_insert.1 he1 with rfl | he1'
      · exact ha_rest he_rest
      · have hEq : e = b := Finset.mem_singleton.1 he1'
        exact hb_not (hEq ▸ he_rest)
    · intro u hu p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · have hu_rest : u ∈ rest := (hpart_r u).2 (Or.inr hu)
        intro hmem
        rcases Finset.mem_insert.1 hmem with rfl | hmem'
        · exact ha_rest hu_rest
        · have hEq : u = b := Finset.mem_singleton.1 hmem'
          exact hb_not (hEq ▸ hu_rest)
      · exact htail_r u hu p hp'
    · intro e
      simp only [List.mem_cons, pairList, tailOpt, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp]
      rw [hpart_r e]
      constructor
      · rintro (rfl | rfl | ⟨p, hp, hpe⟩ | ht)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr ⟨p, hp, by simpa using hpe⟩)
        · exact Or.inr ht
      · rintro (((rfl | rfl) | ⟨p, hp, hpe⟩) | ht)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨p, hp, by simpa using hpe⟩))
        · exact Or.inr (Or.inr (Or.inr ht))

private theorem sum_toFinset_eq_pairList_add_tailOpt {m : ℕ} (g : Fin m → ℝ) :
    ∀ (l : List (Fin m)), l.Nodup →
      ∑ e ∈ l.toFinset, g e =
        ((pairList l).map fun p => g p.1 + g p.2).sum + (tailOpt l).elim 0 g
  | [], _ => by simp [pairList, tailOpt]
  | [a], _ => by simp [pairList, tailOpt]
  | a :: b :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd'⟩ := hnd
    rw [List.nodup_cons] at hnd'
    obtain ⟨hb_not, hnd_rest⟩ := hnd'
    have hab : a ≠ b := fun h => ha_not (List.mem_cons.2 (Or.inl h))
    have ha_rest : a ∉ rest := fun h => ha_not (List.mem_cons.2 (Or.inr h))
    have ih := sum_toFinset_eq_pairList_add_tailOpt g rest hnd_rest
    simp only [List.toFinset_cons, pairList, List.map_cons, List.sum_cons, tailOpt]
    rw [Finset.sum_insert (by simp [hab, ha_rest]), Finset.sum_insert (by simp [hb_not]), ih]
    ring

theorem tailOpt_mem_of_some {α : Type*} :
    ∀ {l : List α} {x : α}, tailOpt l = some x → x ∈ l
  | [], _, h => by simp [tailOpt] at h
  | [a], x, h => by simp [tailOpt] at h; simp [h]
  | _ :: _ :: rest, x, h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (tailOpt_mem_of_some h))

/-- Sort a list of bundles `L : List (Finset (Fin m))` in non-increasing order of `I.bundleSize i`.
-/
private noncomputable def descSortBundles {n m : ℕ} (I : FairAllocationInstance n m) (i : Fin n)
    (L : List (Finset (Fin m))) : List (Finset (Fin m)) :=
  let π := Tuple.sort (fun k : Fin L.length => OrderDual.toDual (I.bundleSize i L[k]))
  List.ofFn fun k : Fin L.length => L[π k]

private theorem descSortBundles_perm {n m : ℕ} (I : FairAllocationInstance n m) (i : Fin n)
    (L : List (Finset (Fin m))) : (descSortBundles I i L).Perm L := by
  let f : Fin L.length → ℝᵒᵈ := fun k => OrderDual.toDual (I.bundleSize i L[k])
  let π := Tuple.sort f
  have h1 : List.ofFn (fun k : Fin L.length => L[k]) = L := List.ofFn_getElem
  conv_rhs => rw [← h1]
  exact Equiv.Perm.ofFn_comp_perm π (fun k : Fin L.length => L[k])

private theorem descSortBundles_pairwise {n m : ℕ} (I : FairAllocationInstance n m) (i : Fin n)
    (L : List (Finset (Fin m))) :
    (descSortBundles I i L).Pairwise fun a b => I.bundleSize i b ≤ I.bundleSize i a := by
  let f : Fin L.length → ℝᵒᵈ := fun k => OrderDual.toDual (I.bundleSize i L[k])
  change (List.ofFn fun k : Fin L.length => L[Tuple.sort f k]).Pairwise _
  rw [List.pairwise_ofFn]
  intro a b hab
  exact Tuple.monotone_sort f hab.le

private theorem list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ j : Fin L.length, f L[j] := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

end DescSort

/-! ### Algorithm 2 (`alg:goods:synthesized`) and Claims 1–3 -/

section Algorithm2AndClaims

variable {n m : ℕ}

/-- **Algorithm 2** (`alg:goods:synthesized`, `main.tex:586-610`): constructs the list
`P_i = [o_1, …, o_k]` of synthesized large/medium bundles from `S` for agent `i`, sorted in
non-increasing order of total size. -/
noncomputable def synthesizedItems (I : FairAllocationInstance n m) (i : Fin n)
    (S : Finset (Fin m)) : List (Finset (Fin m)) := by
  classical
  let L_bins : List (Finset (Fin m)) := (descSort (I.size i) (S ∩ largeSet I i)).map ({·})
  let M_list : List (Fin m) := descSort (I.size i) (S ∩ mediumSet I i)
  let M_pairs : List (Finset (Fin m)) := (pairList M_list).map (fun p => {p.1, p.2})
  let base : List (Finset (Fin m)) := descSortBundles I i (L_bins ++ M_pairs)
  let raw : List (Finset (Fin m)) :=
    match tailOpt M_list with
    | none => base
    | some eStar =>
      match base.reverse with
      | [] => [{eStar}]
      | oStar :: restRev =>
        if 1 ≤ I.size i eStar + I.bundleSize i oStar then
          base ++ [{eStar}]
        else
          restRev.reverse ++ [insert eStar oStar]
  exact descSortBundles I i raw

/-- Every synthesized item in `synthesizedItems I i S` is a subset of `S ∩ (L_i ∪ M_i)`, the
synthesized items are pairwise disjoint, their union equals `S ∩ (L_i ∪ M_i)`, each has size
at most `1`, and the list is sorted in non-increasing order of size. -/
theorem synthesizedItems_spec (I : FairAllocationInstance n m) (i : Fin n)
    (S : Finset (Fin m)) :
    let P := synthesizedItems I i S
    P.Pairwise Disjoint ∧
    (∀ B ∈ P, B ⊆ S ∩ (largeSet I i ∪ mediumSet I i)) ∧
    (∀ e, e ∈ S ∩ (largeSet I i ∪ mediumSet I i) ↔ ∃ B ∈ P, e ∈ B) ∧
    (∀ B ∈ P, I.bundleSize i B ≤ 1) ∧
    P.Pairwise (fun a b => I.bundleSize i b ≤ I.bundleSize i a) ∧
    (P.map (I.bundleSize i)).sum = I.bundleSize i (S ∩ (largeSet I i ∪ mediumSet I i)) := by
  classical
  let L_list := descSort (I.size i) (S ∩ largeSet I i)
  let M_list := descSort (I.size i) (S ∩ mediumSet I i)
  let L_bins : List (Finset (Fin m)) := L_list.map ({·})
  let M_pairs : List (Finset (Fin m)) := (pairList M_list).map (fun p => {p.1, p.2})
  let base0 : List (Finset (Fin m)) := L_bins ++ M_pairs
  let base : List (Finset (Fin m)) := descSortBundles I i base0
  have hM_part := pairList_disjoint_and_partition M_list (descSort_nodup (I.size i) _)
  have hbase0_disj : base0.Pairwise Disjoint := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (descSort_nodup (I.size i) _).imp fun hab => Finset.disjoint_singleton.2 hab
    · rw [List.pairwise_map]
      exact hM_part.2.1
    · intro a ha b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      have heL : e ∈ largeSet I i := (Finset.mem_inter.1 ((mem_descSort _ _ e).1 he)).2
      refine Finset.disjoint_singleton_left.2 fun hmem => ?_
      have heM_list : e ∈ M_list := (hM_part.2.2.2 e).2 (Or.inl ⟨p, hp, hmem⟩)
      have heM : e ∈ mediumSet I i := (Finset.mem_inter.1 ((mem_descSort _ _ e).1 heM_list)).2
      exact Finset.disjoint_left.1 (disjoint_large_medium I i) heL heM
  have hbase0_sub : ∀ B ∈ base0, B ⊆ S ∩ (largeSet I i ∪ mediumSet I i) := by
    intro B hB
    rcases List.mem_append.1 hB with hL | hM
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hL
      have heSL := Finset.mem_inter.1 ((mem_descSort _ _ e).1 he)
      exact Finset.singleton_subset_iff.2
        (Finset.mem_inter.2 ⟨heSL.1, Finset.mem_union_left _ heSL.2⟩)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hM
      intro e he
      have heM_list : e ∈ M_list := (hM_part.2.2.2 e).2 (Or.inl ⟨p, hp, he⟩)
      have heSM := Finset.mem_inter.1 ((mem_descSort _ _ e).1 heM_list)
      exact Finset.mem_inter.2 ⟨heSM.1, Finset.mem_union_right _ heSM.2⟩
  have hbase0_le : ∀ B ∈ base0, I.bundleSize i B ≤ 1 := by
    intro B hB
    rcases List.mem_append.1 hB with hL | hM
    · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hL
      rw [I.bundleSize_singleton]; exact I.size_le_one i e
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hM
      rw [I.bundleSize_eq_sum, Finset.sum_pair (hM_part.1 p hp)]
      have hp1 : p.1 ∈ S ∩ mediumSet I i :=
        (mem_descSort _ _ _).1 ((hM_part.2.2.2 p.1).2 (Or.inl ⟨p, hp, by simp⟩))
      have hp2 : p.2 ∈ S ∩ mediumSet I i :=
        (mem_descSort _ _ _).1 ((hM_part.2.2.2 p.2).2 (Or.inl ⟨p, hp, by simp⟩))
      linarith [((mem_mediumSet I i p.1).1 (Finset.mem_inter.1 hp1).2).2,
        ((mem_mediumSet I i p.2).1 (Finset.mem_inter.1 hp2).2).2]
  have hbase_perm : base.Perm base0 := descSortBundles_perm I i base0
  have hbase_disj : base.Pairwise Disjoint :=
    (hbase_perm.pairwise_iff (fun {_ _} h => h.symm)).2 hbase0_disj
  have hbase_mem : ∀ e, (∃ B ∈ base, e ∈ B) ↔
      e ∈ S ∩ largeSet I i ∨ (∃ p ∈ pairList M_list, e ∈ ({p.1, p.2} : Finset (Fin m))) := by
    intro e
    constructor
    · rintro ⟨B, hB, heB⟩
      rcases List.mem_append.1 (hbase_perm.subset hB) with hL | hM
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hL
        rw [Finset.mem_singleton.1 heB]
        exact Or.inl ((mem_descSort _ _ _).1 hx)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hM
        exact Or.inr ⟨p, hp, heB⟩
    · rintro (hL | ⟨p, hp, he⟩)
      · exact ⟨{e}, hbase_perm.symm.subset (List.mem_append_left _
          (List.mem_map.2 ⟨e, (mem_descSort _ _ _).2 hL, rfl⟩)), by simp⟩
      · exact ⟨{p.1, p.2}, hbase_perm.symm.subset (List.mem_append_right _
          (List.mem_map.2 ⟨p, hp, rfl⟩)), he⟩
  -- Helper: check the 4 properties on `raw` before the final sort.
  let raw : List (Finset (Fin m)) :=
    match tailOpt M_list with
    | none => base
    | some eStar =>
      match base.reverse with
      | [] => [{eStar}]
      | oStar :: restRev =>
        if 1 ≤ I.size i eStar + I.bundleSize i oStar then
          base ++ [{eStar}]
        else
          restRev.reverse ++ [insert eStar oStar]
  have hraw : raw.Pairwise Disjoint ∧
      (∀ B ∈ raw, B ⊆ S ∩ (largeSet I i ∪ mediumSet I i)) ∧
      (∀ e, e ∈ S ∩ (largeSet I i ∪ mediumSet I i) ↔ ∃ B ∈ raw, e ∈ B) ∧
      (∀ B ∈ raw, I.bundleSize i B ≤ 1) := by
    have heStar_disj : ∀ eStar, tailOpt M_list = some eStar →
        eStar ∈ S ∩ mediumSet I i ∧ ∀ B ∈ base, eStar ∉ B := by
      intro eStar ht
      have hmemM : eStar ∈ S ∩ mediumSet I i :=
        (mem_descSort _ _ _).1 (tailOpt_mem_of_some ht)
      refine ⟨hmemM, fun B hB heB => ?_⟩
      rcases (hbase_mem eStar).1 ⟨B, hB, heB⟩ with hL | ⟨p, hp, hp_mem⟩
      · exact Finset.disjoint_left.1 (disjoint_large_medium I i)
          (Finset.mem_inter.1 hL).2 (Finset.mem_inter.1 hmemM).2
      · exact hM_part.2.2.1 eStar ht p hp hp_mem
    cases htail : tailOpt M_list with
    | none =>
      simp only [raw, htail]
      refine ⟨hbase_disj, fun B hB => hbase0_sub B (hbase_perm.subset hB), fun e => ?_,
        fun B hB => hbase0_le B (hbase_perm.subset hB)⟩
      rw [hbase_mem e]
      simp only [Finset.mem_inter, Finset.mem_union]
      have hMiff := hM_part.2.2.2 e
      rw [htail, mem_descSort, Finset.mem_inter] at hMiff
      simp only [reduceCtorEq, or_false] at hMiff
      rw [← hMiff]
      tauto
    | some eStar =>
      obtain ⟨heStarM, heStar_not_base⟩ := heStar_disj eStar htail
      have heStar_sub : ({eStar} : Finset (Fin m)) ⊆ S ∩ (largeSet I i ∪ mediumSet I i) :=
        Finset.singleton_subset_iff.2 (Finset.mem_inter.2
          ⟨(Finset.mem_inter.1 heStarM).1, Finset.mem_union_right _ (Finset.mem_inter.1 heStarM).2⟩)
      cases hrev : base.reverse with
      | nil =>
        have hbase_nil : base = [] := List.reverse_eq_nil_iff.1 hrev
        simp only [raw, htail, hrev]
        refine ⟨List.pairwise_singleton _ _, fun B hB => by
            rw [List.mem_singleton.1 hB]; exact heStar_sub,
          fun e => ?_, fun B hB => by
            rw [List.mem_singleton.1 hB, I.bundleSize_singleton]; exact I.size_le_one i eStar⟩
        have hMiff := hM_part.2.2.2 e
        rw [htail, mem_descSort, Finset.mem_inter] at hMiff
        have hbase_empty := hbase_mem e
        rw [hbase_nil] at hbase_empty
        simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_or,
          Finset.mem_inter] at hbase_empty
        simp only [Finset.mem_inter, Finset.mem_union, List.mem_singleton, exists_eq_left,
          Finset.mem_singleton, Option.some.injEq] at hMiff ⊢
        constructor
        · rintro ⟨heS, hL | hM⟩
          · exact (hbase_empty.1 ⟨heS, hL⟩).elim
          · rcases hMiff.1 ⟨heS, hM⟩ with hp | hEq
            · exact (hbase_empty.2 hp).elim
            · exact hEq.symm
        · rintro rfl
          have h := hMiff.2 (Or.inr rfl)
          exact ⟨h.1, Or.inr h.2⟩
      | cons oStar restRev =>
        have hbase_eq : base = restRev.reverse ++ [oStar] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hbase_split_disj : restRev.reverse.Pairwise Disjoint ∧
            ∀ B ∈ restRev.reverse, Disjoint B oStar := by
          rw [hbase_eq, List.pairwise_append] at hbase_disj
          exact ⟨hbase_disj.1, fun B hB => hbase_disj.2.2 B hB oStar (by simp)⟩
        have hoStar_mem : oStar ∈ base := by rw [hbase_eq]; simp
        have hrest_sub : ∀ B ∈ restRev.reverse, B ∈ base := fun B hB => by
          rw [hbase_eq]; exact List.mem_append_left _ hB
        simp only [raw, htail, hrev]
        split_ifs with hsum
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_append]
            exact ⟨hbase_disj, List.pairwise_singleton _ _, fun B hB _ hS => by
              rw [List.mem_singleton.1 hS]
              exact Finset.disjoint_singleton_right.2 (heStar_not_base B hB)⟩
          · intro B hB
            rcases List.mem_append.1 hB with h1 | h2
            · exact hbase0_sub B (hbase_perm.subset h1)
            · rw [List.mem_singleton.1 h2]; exact heStar_sub
          · intro e
            have hmem_raw : (∃ B ∈ base ++ [{eStar}], e ∈ B) ↔
                (∃ B ∈ base, e ∈ B) ∨ e = eStar := by
              constructor
              · rintro ⟨B, hB, heB⟩
                rcases List.mem_append.1 hB with h1 | h2
                · exact Or.inl ⟨B, h1, heB⟩
                · rw [List.mem_singleton.1 h2] at heB
                  exact Or.inr (Finset.mem_singleton.1 heB)
              · rintro (⟨B, hB, heB⟩ | rfl)
                · exact ⟨B, List.mem_append_left _ hB, heB⟩
                · exact ⟨{e}, List.mem_append_right _ (by simp), by simp⟩
            rw [hmem_raw, hbase_mem e]
            have hMiff := hM_part.2.2.2 e
            rw [htail, mem_descSort, Finset.mem_inter] at hMiff
            simp only [Finset.mem_inter, Finset.mem_union, Option.some.injEq] at hMiff ⊢
            constructor
            · rintro ⟨heS, hL | hM⟩
              · exact Or.inl (Or.inl ⟨heS, hL⟩)
              · rcases hMiff.1 ⟨heS, hM⟩ with hp | hEq
                · exact Or.inl (Or.inr hp)
                · exact Or.inr hEq.symm
            · rintro ((⟨heS, hL⟩ | hp) | rfl)
              · exact ⟨heS, Or.inl hL⟩
              · have h := hMiff.2 (Or.inl hp); exact ⟨h.1, Or.inr h.2⟩
              · have h := hMiff.2 (Or.inr rfl); exact ⟨h.1, Or.inr h.2⟩
          · intro B hB
            rcases List.mem_append.1 hB with h1 | h2
            · exact hbase0_le B (hbase_perm.subset h1)
            · rw [List.mem_singleton.1 h2, I.bundleSize_singleton]; exact I.size_le_one i eStar
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨hbase_split_disj.1, List.pairwise_singleton _ _, fun B hB _ hS => ?_⟩
            rw [List.mem_singleton.1 hS]
            exact Finset.disjoint_insert_right.2
              ⟨heStar_not_base B (hrest_sub B hB), hbase_split_disj.2 B hB⟩
          · intro B hB
            rcases List.mem_append.1 hB with h1 | h2
            · exact hbase0_sub B (hbase_perm.subset (hrest_sub B h1))
            · rw [List.mem_singleton.1 h2]
              exact Finset.insert_subset_iff.2 ⟨heStar_sub (by simp),
                hbase0_sub oStar (hbase_perm.subset hoStar_mem)⟩
          · intro e
            have hmem_raw : (∃ B ∈ restRev.reverse ++ [insert eStar oStar], e ∈ B) ↔
                (∃ B ∈ base, e ∈ B) ∨ e = eStar := by
              rw [hbase_eq]
              constructor
              · rintro ⟨B, hB, heB⟩
                rcases List.mem_append.1 hB with h1 | h2
                · exact Or.inl ⟨B, List.mem_append_left _ h1, heB⟩
                · rw [List.mem_singleton.1 h2] at heB
                  rcases Finset.mem_insert.1 heB with rfl | ho
                  · exact Or.inr rfl
                  · exact Or.inl ⟨oStar, List.mem_append_right _ (by simp), ho⟩
              · rintro (⟨B, hB, heB⟩ | rfl)
                · rcases List.mem_append.1 hB with h1 | h2
                  · exact ⟨B, List.mem_append_left _ h1, heB⟩
                  · rw [List.mem_singleton.1 h2] at heB
                    exact ⟨insert eStar oStar, List.mem_append_right _ (by simp),
                      Finset.mem_insert_of_mem heB⟩
                · exact ⟨insert e oStar, List.mem_append_right _ (by simp),
                    Finset.mem_insert_self _ _⟩
            rw [hmem_raw, hbase_mem e]
            have hMiff := hM_part.2.2.2 e
            rw [htail, mem_descSort, Finset.mem_inter] at hMiff
            simp only [Finset.mem_inter, Finset.mem_union, Option.some.injEq] at hMiff ⊢
            constructor
            · rintro ⟨heS, hL | hM⟩
              · exact Or.inl (Or.inl ⟨heS, hL⟩)
              · rcases hMiff.1 ⟨heS, hM⟩ with hp | hEq
                · exact Or.inl (Or.inr hp)
                · exact Or.inr hEq.symm
            · rintro ((⟨heS, hL⟩ | hp) | rfl)
              · exact ⟨heS, Or.inl hL⟩
              · have h := hMiff.2 (Or.inl hp); exact ⟨h.1, Or.inr h.2⟩
              · have h := hMiff.2 (Or.inr rfl); exact ⟨h.1, Or.inr h.2⟩
          · intro B hB
            rcases List.mem_append.1 hB with h1 | h2
            · exact hbase0_le B (hbase_perm.subset (hrest_sub B h1))
            · rw [List.mem_singleton.1 h2, I.bundleSize_eq_sum,
                Finset.sum_insert (heStar_not_base oStar hoStar_mem)]
              change I.size i eStar + I.bundleSize i oStar ≤ 1
              linarith
  have hP_perm : (synthesizedItems I i S).Perm raw := descSortBundles_perm I i raw
  have hP_disj : (synthesizedItems I i S).Pairwise Disjoint :=
    (hP_perm.pairwise_iff (fun {_ _} h => h.symm)).2 hraw.1
  have hP_sub : ∀ B ∈ synthesizedItems I i S, B ⊆ S ∩ (largeSet I i ∪ mediumSet I i) :=
    fun B hB => hraw.2.1 B (hP_perm.subset hB)
  have hP_cov : ∀ e, e ∈ S ∩ (largeSet I i ∪ mediumSet I i) ↔
      ∃ B ∈ synthesizedItems I i S, e ∈ B := fun e => by
    rw [hraw.2.2.1 e]
    exact ⟨fun ⟨B, hB, he⟩ => ⟨B, hP_perm.symm.subset hB, he⟩,
      fun ⟨B, hB, he⟩ => ⟨B, hP_perm.subset hB, he⟩⟩
  have hP_le : ∀ B ∈ synthesizedItems I i S, I.bundleSize i B ≤ 1 :=
    fun B hB => hraw.2.2.2 B (hP_perm.subset hB)
  have hP_sort : (synthesizedItems I i S).Pairwise
      (fun a b => I.bundleSize i b ≤ I.bundleSize i a) := descSortBundles_pairwise I i raw
  have hP_sum : ((synthesizedItems I i S).map (I.bundleSize i)).sum =
      I.bundleSize i (S ∩ (largeSet I i ∪ mediumSet I i)) := by
    have hfold : ∀ (L : List (Finset (Fin m))), L.Pairwise Disjoint →
        (L.map (I.bundleSize i)).sum = I.bundleSize i (L.foldr (· ∪ ·) ∅) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons B rest ih =>
        intro hpw
        rw [List.pairwise_cons] at hpw
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        have hdisj_fold : Disjoint B (rest.foldr (· ∪ ·) ∅) := by
          refine Finset.disjoint_right.2 fun e he => ?_
          have hex : ∃ C ∈ rest, e ∈ C := by
            clear ih hpw
            induction rest with
            | nil => simp at he
            | cons C tl iht =>
              rcases Finset.mem_union.1 he with hC | htl
              · exact ⟨C, by simp, hC⟩
              · obtain ⟨D, hD, heD⟩ := iht htl
                exact ⟨D, by simp [hD], heD⟩
          obtain ⟨C, hC, heC⟩ := hex
          exact Finset.disjoint_right.1 (hpw.1 C hC) heC
        rw [I.bundleSize_union_of_disjoint i hdisj_fold, ih hpw.2]
    rw [hfold _ hP_disj]
    congr 1
    ext e
    rw [hP_cov e]
    clear hP_disj hP_sub hP_cov hP_le hP_sort hP_perm hraw
    induction synthesizedItems I i S with
    | nil => simp
    | cons B rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      rw [ih]
  exact ⟨hP_disj, hP_sub, hP_cov, hP_le, hP_sort, hP_sum⟩

/-- Greedy small-item filling for Claim 1: given `k` initial pairwise disjoint bins
`B_0, …, B_{k-1}` each of size `≤ 1` and a disjoint pool `Sml` of small items (`≤ 1 / 3`), if total
size satisfies `(4 / 3) * (k - 1) + 1 ≤ ∑ B_j + ∑ Sml`, then there exist pairwise disjoint subsets
`T_j ⊆ Sml` such that `1 ≤ s(B_j ∪ T_j)` for every `j`. -/
private theorem greedy_cover_bins_with_small {m k : ℕ} {s : Fin m → ℝ}
    (hs_nonneg : ∀ e, 0 ≤ s e)
    (B : Fin k → Finset (Fin m)) (hB_le : ∀ j, ∑ e ∈ B j, s e ≤ 1)
    (Sml : Finset (Fin m)) (hdisjS : ∀ j, Disjoint (B j) Sml)
    (hS_small : ∀ e ∈ Sml, s e ≤ 1 / 3)
    (htotal : (4 / 3 : ℝ) * ((k : ℝ) - 1) + 1 ≤ (∑ j : Fin k, ∑ e ∈ B j, s e) + ∑ e ∈ Sml, s e) :
    ∃ T : Fin k → Finset (Fin m),
      (∀ j, T j ⊆ Sml) ∧ Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      ∀ j, 1 ≤ (∑ e ∈ B j, s e) + ∑ e ∈ T j, s e := by
  classical
  -- Induct on `Sml.card`, maintaining `(∀ j, ∑ e ∈ B j ∪ T j, s e ≤ 4 / 3)`.
  have hrec : ∀ (N : ℕ) (S : Finset (Fin m)), S.card = N →
      ∀ (T : Fin k → Finset (Fin m)),
        (∀ j, Disjoint (B j) (T j)) →
        (∀ j, Disjoint (T j) S) →
        (∀ j, Disjoint (B j) S) →
        Pairwise (fun a b => Disjoint (T a) (T b)) →
        (∀ j, (∑ e ∈ B j, s e) + ∑ e ∈ T j, s e ≤ 4 / 3) →
        (∀ e ∈ S, s e ≤ 1 / 3) →
        (4 / 3 : ℝ) * ((k : ℝ) - 1) + 1 ≤
          (∑ j : Fin k, ((∑ e ∈ B j, s e) + ∑ e ∈ T j, s e)) + ∑ e ∈ S, s e →
        ∃ T' : Fin k → Finset (Fin m),
          (∀ j, T' j ⊆ T j ∪ S) ∧ Pairwise (fun a b => Disjoint (T' a) (T' b)) ∧
          ∀ j, 1 ≤ (∑ e ∈ B j, s e) + ∑ e ∈ T' j, s e := by
    intro N
    induction N with
    | zero =>
      intro S hScard T _ _ _ hdisjT hT_le _ htot
      have hSempty : S = ∅ := Finset.card_eq_zero.1 hScard
      rw [hSempty, Finset.sum_empty, add_zero] at htot
      refine ⟨T, fun _ => Finset.subset_union_left, hdisjT, fun j => ?_⟩
      by_contra hlt
      push Not at hlt
      have hsum_lt : ∑ r : Fin k, ((∑ e ∈ B r, s e) + ∑ e ∈ T r, s e) <
          (4 / 3 : ℝ) * ((k : ℝ) - 1) + 1 := by
        have hsplit : ∑ r : Fin k, ((∑ e ∈ B r, s e) + ∑ e ∈ T r, s e) =
            ((∑ e ∈ B j, s e) + ∑ e ∈ T j, s e) +
            ∑ r ∈ Finset.univ.erase j, ((∑ e ∈ B r, s e) + ∑ e ∈ T r, s e) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have hrest : ∑ r ∈ Finset.univ.erase j, ((∑ e ∈ B r, s e) + ∑ e ∈ T r, s e) ≤
            (4 / 3 : ℝ) * ((k : ℝ) - 1) := by
          calc ∑ r ∈ Finset.univ.erase j, ((∑ e ∈ B r, s e) + ∑ e ∈ T r, s e)
              ≤ ∑ _r ∈ Finset.univ.erase j, (4 / 3 : ℝ) :=
                Finset.sum_le_sum fun r _ => hT_le r
            _ = ((Finset.univ.erase j).card : ℝ) * (4 / 3 : ℝ) := by simp
            _ = ((k - 1 : ℕ) : ℝ) * (4 / 3 : ℝ) := by simp
            _ = (4 / 3 : ℝ) * ((k : ℝ) - 1) := by
                have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ j)
                rw [Nat.cast_sub hk, Nat.cast_one]; ring
        linarith
      linarith
    | succ N ih =>
      intro S hScard T hBT hTS hBS hdisjT hT_le hS_sm htot
      by_cases hall : ∀ j : Fin k, 1 ≤ (∑ e ∈ B j, s e) + ∑ e ∈ T j, s e
      · exact ⟨T, fun _ => Finset.subset_union_left, hdisjT, hall⟩
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
        let S' := S.erase e₀
        let T₁ : Fin k → Finset (Fin m) := fun j => if j = j₀ then insert e₀ (T j) else T j
        have he₀_notT : ∀ j, e₀ ∉ T j := fun j hj => Finset.disjoint_left.1 (hTS j) hj he₀
        have he₀_notB : ∀ j, e₀ ∉ B j := fun j hj => Finset.disjoint_left.1 (hBS j) hj he₀
        have hT₁_le : ∀ j, (∑ e ∈ B j, s e) + ∑ e ∈ T₁ j, s e ≤ 4 / 3 := by
          intro j
          simp only [T₁]
          split_ifs with hj
          · subst hj
            rw [Finset.sum_insert (he₀_notT j)]
            linarith [hS_sm e₀ he₀]
          · exact hT_le j
        have htot₁ : (4 / 3 : ℝ) * ((k : ℝ) - 1) + 1 ≤
            (∑ j : Fin k, ((∑ e ∈ B j, s e) + ∑ e ∈ T₁ j, s e)) + ∑ e ∈ S', s e := by
          have hTsum : ∑ j : Fin k, ((∑ e ∈ B j, s e) + ∑ e ∈ T₁ j, s e) =
              (∑ j : Fin k, ((∑ e ∈ B j, s e) + ∑ e ∈ T j, s e)) + s e₀ := by
            have hdiff : ∀ j : Fin k, (∑ e ∈ B j, s e) + ∑ e ∈ T₁ j, s e =
                ((∑ e ∈ B j, s e) + ∑ e ∈ T j, s e) + if j₀ = j then s e₀ else 0 := by
              intro j
              simp only [T₁]
              by_cases hj : j = j₀
              · rw [ite_eq_left hj, ite_eq_left hj.symm, Finset.sum_insert (he₀_notT j)]; ring
              · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), add_zero]
            simp_rw [hdiff]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j₀)]
          have hSsum : ∑ e ∈ S', s e + s e₀ = ∑ e ∈ S, s e := by
            rw [add_comm]; exact Finset.add_sum_erase S s he₀
          linarith
        obtain ⟨T', hsub', hdisj', hge'⟩ :=
          ih S' (by rw [Finset.card_erase_of_mem he₀, hScard]; omega) T₁
          (fun j => by
            simp only [T₁]; split_ifs
            · exact Finset.disjoint_insert_right.2 ⟨he₀_notB j, hBT j⟩
            · exact hBT j)
          (fun j => by
            simp only [T₁, S']; split_ifs
            · exact Finset.disjoint_insert_left.2
                ⟨Finset.notMem_erase _ _, (hTS j).mono_right (Finset.erase_subset _ _)⟩
            · exact (hTS j).mono_right (Finset.erase_subset _ _))
          (fun j => (hBS j).mono_right (Finset.erase_subset _ _))
          (fun a b hab => by
            simp only [T₁]; split_ifs with ha hb
            · exact absurd (ha.trans hb.symm) hab
            · exact Finset.disjoint_insert_left.2 ⟨he₀_notT b, hdisjT hab⟩
            · exact Finset.disjoint_insert_right.2 ⟨he₀_notT a, hdisjT hab⟩
            · exact hdisjT hab)
          hT₁_le (fun e he => hS_sm e (Finset.mem_of_mem_erase he)) htot₁
        refine ⟨T', fun j x hx => ?_, hdisj', hge'⟩
        rcases Finset.mem_union.1 (hsub' j hx) with h1 | h2
        · simp only [T₁] at h1
          split_ifs at h1
          · rcases Finset.mem_insert.1 h1 with rfl | h1'
            · exact Finset.mem_union_right _ he₀
            · exact Finset.mem_union_left _ h1'
          · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h2)
  have _ := hs_nonneg
  obtain ⟨T', hsub', hdisj', hge'⟩ := hrec Sml.card Sml rfl (fun _ => ∅)
    (fun _ => Finset.disjoint_empty_right _) (fun _ => Finset.disjoint_empty_left _) hdisjS
    (fun _ _ _ => Finset.disjoint_empty_left _)
    (fun j => by rw [Finset.sum_empty, add_zero]; linarith [hB_le j])
    hS_small (by simpa using htotal)
  exact ⟨T', fun j => by simpa using hsub' j, hdisj', hge'⟩

/-- **Claim 1** (`clm:goods:case1:enough_small`, `main.tex:648-661`): on an IDO instance in Case 1
(`k ≤ (3 / 4) κ_i - 1 / 2`, where `k = (synthesizedItems I i A_last).length`), there are enough
small items in `A_last` to cover all `k` synthesized bins in the first step. -/
theorem claim1_case1_enough_small {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (i : Fin n)
    (hcase1 : ((synthesizedItems I i (AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩)).length : ℝ)
      ≤ (3 / 4 : ℝ) * (I.coverMMS hn i : ℝ) - 1 / 2) :
    let Alast := AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩
    let P := synthesizedItems I i Alast
    ∃ T : Fin P.length → Finset (Fin m),
      (∀ j, T j ⊆ Alast ∩ smallSet I i) ∧
      Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      ∀ j, (1 : ℝ) ≤ I.bundleSize i (P[j] ∪ T j) := by
  let Alast := AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩
  let P := synthesizedItems I i Alast
  obtain ⟨_, hPsub, _, hPle, _, hPsum⟩ := synthesizedItems_spec I i Alast
  -- Round-Robin total size lower bound on `Alast`: `s_i(Alast) ≥ κ_i - 1 + 1 / n`.
  have hAlast_ge : (I.coverMMS hn i : ℝ) - 1 + 1 / (n : ℝ) ≤ I.bundleSize i Alast := by
    have hrr := sum_interval_le_roundRobin_last hn (hido i) (I.size_nonneg i) zero_le_one 0 m
      (fun e _ _ => I.size_le_one i e)
    have hTuniv : (Finset.univ.filter fun e : Fin m => 0 ≤ e.val ∧ e.val < m) = Finset.univ := by
      ext e; simp
    rw [hTuniv, Finset.univ_inter] at hrr
    have hmms := I.coverMMS_mul_le_totalSize hn i
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast] at hrr
    have hbound : (n : ℝ) * ((I.coverMMS hn i : ℝ) - 1 + 1 / (n : ℝ)) ≤
        (n : ℝ) * I.bundleSize i Alast := by
      have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
      change (n : ℝ) * ((I.coverMMS hn i : ℝ) - 1 + 1 / (n : ℝ)) ≤
        (n : ℝ) * ∑ e ∈ Alast, I.size i e
      change (n : ℝ) * (I.coverMMS hn i : ℝ) ≤ ∑ e ∈ Finset.univ, I.size i e at hmms
      nlinarith
    exact le_of_mul_le_mul_left hbound hn_pos
  have hsplit_Alast :
      I.bundleSize i (Alast ∩ (largeSet I i ∪ mediumSet I i)) +
      I.bundleSize i (Alast ∩ smallSet I i) = I.bundleSize i Alast := by
    rw [← I.bundleSize_union_of_disjoint i
      ((disjoint_largeUnionMedium_small I i).mono Finset.inter_subset_right
        Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, largeUnionMedium_union_small, Finset.inter_univ]
  have hsum_P : (∑ j : Fin P.length, ∑ e ∈ P[j], I.size i e) =
      I.bundleSize i (Alast ∩ (largeSet I i ∪ mediumSet I i)) := by
    rw [← hPsum, list_map_sum_eq_fin_sum]
    rfl
  have htotal : (4 / 3 : ℝ) * ((P.length : ℝ) - 1) + 1 ≤
      (∑ j : Fin P.length, ∑ e ∈ P[j], I.size i e) +
      ∑ e ∈ Alast ∩ smallSet I i, I.size i e := by
    have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    rw [hsum_P]
    change _ ≤ I.bundleSize i (Alast ∩ (largeSet I i ∪ mediumSet I i)) +
      I.bundleSize i (Alast ∩ smallSet I i)
    rw [hsplit_Alast]
    linarith
  have hdisjS : ∀ j : Fin P.length, Disjoint P[j] (Alast ∩ smallSet I i) := fun j =>
    (disjoint_largeUnionMedium_small I i).mono
      ((hPsub P[j] (List.getElem_mem _)).trans Finset.inter_subset_right) Finset.inter_subset_right
  obtain ⟨T, hTsub, hTdisj, hTge⟩ := greedy_cover_bins_with_small (I.size_nonneg i)
    (fun j : Fin P.length => P[j]) (fun j => hPle P[j] (List.getElem_mem _))
    (Alast ∩ smallSet I i) hdisjS
    (fun e he => (mem_smallSet I i e).1 (Finset.mem_inter.1 he).2) htotal
  refine ⟨T, hTsub, hTdisj, fun j => ?_⟩
  rw [I.bundleSize_union_of_disjoint i ((hdisjS j).mono_right (hTsub j))]
  simpa only [FairAllocationInstance.bundleSize_eq_sum] using hTge j

/-- **Claim 2** (`clm:goods:case2:large_medium_An`, `main.tex:692-698`): for any `1 ≤ l ≤ k`
(where `k = (synthesizedItems I i S).length`) and deficits `Δ j = 1 - s_i(o_j)`,
`s_i(S ∩ (L_i ∪ M_i)) ≤ ∑_{j < l - 1} (1 - Δ j) + (k - l + 1) * (1 - Δ (l - 1))`. -/
theorem claim2_case2_large_medium_le (I : FairAllocationInstance n m) (i : Fin n)
    (S : Finset (Fin m)) {l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ (synthesizedItems I i S).length) :
    let P := synthesizedItems I i S
    let Δ : Fin P.length → ℝ := fun j => 1 - I.bundleSize i P[j]
    I.bundleSize i (S ∩ (largeSet I i ∪ mediumSet I i)) ≤
      (∑ j : Fin (l - 1), (1 - Δ ⟨j.val, by dsimp [P]; omega⟩)) +
      ((P.length - l + 1 : ℕ) : ℝ) * (1 - Δ ⟨l - 1, by dsimp [P]; omega⟩) := by
  intro P Δ
  have hPlen : l ≤ P.length := hlk
  obtain ⟨_, _, _, _, hPsort, hPsum⟩ := synthesizedItems_spec I i S
  rw [← hPsum, list_map_sum_eq_fin_sum]
  let idxL : Fin P.length := ⟨l - 1, by omega⟩
  have hterm : ∀ j : Fin P.length,
      (if j.val < l - 1 then I.bundleSize i P[j] else I.bundleSize i P[idxL]) ≥
        I.bundleSize i P[j] := by
    intro j
    split_ifs with hj
    · exact le_rfl
    · by_cases heq : j.val = l - 1
      · have : j = idxL := Fin.ext heq
        rw [this]
      · exact (List.pairwise_iff_getElem.1 hPsort) (l - 1) j.val
          (by omega) j.isLt (by omega)
  calc ∑ j : Fin P.length, I.bundleSize i P[j]
      ≤ ∑ j : Fin P.length,
          (if j.val < l - 1 then I.bundleSize i P[j] else I.bundleSize i P[idxL]) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ j ∈ (Finset.univ.filter fun j : Fin P.length => j.val < l - 1), I.bundleSize i P[j] +
        ∑ j ∈ (Finset.univ.filter fun j : Fin P.length => ¬ j.val < l - 1),
          I.bundleSize i P[idxL] := by
        rw [Finset.sum_ite]
    _ = (∑ j : Fin (l - 1), (1 - Δ ⟨j.val, by omega⟩)) +
        ((P.length - l + 1 : ℕ) : ℝ) * (1 - Δ idxL) := by
        congr 1
        · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.1 hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := l - 1)) h)
          · intro x _
            exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩
          · intro j _; dsimp [Δ]; ring
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter fun j : Fin P.length => ¬ j.val < l - 1).card =
              P.length - l + 1 := by
            have hbij : (Finset.univ.filter fun j : Fin P.length => ¬ j.val < l - 1).card =
                (Finset.range (P.length - l + 1)).card := by
              refine Finset.card_bij (fun j _ => j.val - (l - 1)) ?_ ?_ ?_
              · intro j hj
                have := (Finset.mem_filter.1 hj).2
                exact Finset.mem_range.2 (by omega)
              · intro a ha b hb h
                have := (Finset.mem_filter.1 ha).2
                have := (Finset.mem_filter.1 hb).2
                exact Fin.ext (by omega)
              · intro x hx
                have := Finset.mem_range.1 hx
                exact ⟨⟨x + (l - 1), by omega⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
            rw [hbij, Finset.card_range]
          rw [hcard]
          dsimp [Δ]; ring

/-- **Claim 3** (`clm:goods:case2:small`, `main.tex:712-738`): on an IDO instance, for
`A_last = rrTurns n m ⟨n - 1, _⟩` and any `1 ≤ l ≤ k = (synthesizedItems I i A_last).length`,
`s_i(A_last ∩ S_i) ≥ ∑_{j < l - 1} Δ_j + (k - l + 1) * Δ_{l - 1} + κ_i - k - 4 / 3 + 4 / (3 * n)`.
-/
theorem claim3_case2_small_ge {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (i : Fin n) {l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ (synthesizedItems I i (AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩)).length) :
    let Alast := AdditiveValuation.rrTurns n m ⟨n - 1, by omega⟩
    let P := synthesizedItems I i Alast
    let Δ : Fin P.length → ℝ := fun j => 1 - I.bundleSize i P[j]
    (∑ j : Fin (l - 1), Δ ⟨j.val, by dsimp [P, Alast]; omega⟩) +
      ((P.length - l + 1 : ℕ) : ℝ) * Δ ⟨l - 1, by dsimp [P, Alast]; omega⟩ +
      (I.coverMMS hn i : ℝ) - (P.length : ℝ) - 4 / 3 + 4 / (3 * (n : ℝ)) ≤
      I.bundleSize i (Alast ∩ smallSet I i) := by
  intro Alast P Δ
  have hPlen : l ≤ P.length := hlk
  let q := (largeSet I i ∪ mediumSet I i).card
  have hLM_pref := largeUnionMedium_eq_prefix_of_ido hido i
  have hS_suff := smallSet_eq_suffix_of_ido hido i
  have hLM_rr : I.bundleSize i (largeSet I i ∪ mediumSet I i) ≤
      ((n - 1 : ℕ) : ℝ) + (n : ℝ) * I.bundleSize i (Alast ∩ (largeSet I i ∪ mediumSet I i)) := by
    have hrr := sum_interval_le_roundRobin_last hn (hido i) (I.size_nonneg i) zero_le_one 0 q
      (fun e _ _ => I.size_le_one i e)
    have hEq : (Finset.univ.filter fun e : Fin m => 0 ≤ e.val ∧ e.val < q) =
        largeSet I i ∪ mediumSet I i := by
      rw [hLM_pref]; ext e; simp [q]
    rw [hEq, mul_one, Finset.inter_comm] at hrr
    exact hrr
  have hS_rr : I.bundleSize i (smallSet I i) ≤
      ((n - 1 : ℕ) : ℝ) * (1 / 3) + (n : ℝ) * I.bundleSize i (Alast ∩ smallSet I i) := by
    have hrr := sum_interval_le_roundRobin_last hn (hido i) (I.size_nonneg i) (by norm_num) q m
      (fun e hge _ => (mem_smallSet I i e).1
        (by rw [hS_suff]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩))
    have hEq : (Finset.univ.filter fun e : Fin m => q ≤ e.val ∧ e.val < m) = smallSet I i := by
      rw [hS_suff]; ext e; simp [q]
    rw [hEq, Finset.inter_comm] at hrr
    exact hrr
  have hclm2 := claim2_case2_large_medium_le I i Alast hl1 hlk
  have htotal_split : I.bundleSize i (largeSet I i ∪ mediumSet I i) +
      I.bundleSize i (smallSet I i) = I.bundleSize i Finset.univ := by
    rw [← I.bundleSize_union_of_disjoint i (disjoint_largeUnionMedium_small I i),
      largeUnionMedium_union_small]
  have hmms := I.coverMMS_mul_le_totalSize hn i
  have hsum_one : (∑ j : Fin (l - 1), (1 - Δ ⟨j.val, by omega⟩)) =
      ((l - 1 : ℕ) : ℝ) - ∑ j : Fin (l - 1), Δ ⟨j.val, by omega⟩ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hcast_kl : ((l - 1 : ℕ) : ℝ) + ((P.length - l + 1 : ℕ) : ℝ) = (P.length : ℝ) := by
    exact_mod_cast (show (l - 1) + (P.length - l + 1) = P.length by omega)
  have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hmul : (n : ℝ) * ((∑ j : Fin (l - 1), Δ ⟨j.val, by omega⟩) +
      ((P.length - l + 1 : ℕ) : ℝ) * Δ ⟨l - 1, by omega⟩ +
      (I.coverMMS hn i : ℝ) - (P.length : ℝ) - 4 / 3 + 4 / (3 * (n : ℝ))) ≤
      (n : ℝ) * I.bundleSize i (Alast ∩ smallSet I i) := by
    have h43 : (n : ℝ) * (4 / (3 * (n : ℝ))) = 4 / 3 := by field_simp
    rw [hcast_n] at hLM_rr hS_rr
    dsimp only at hclm2
    rw [hsum_one] at hclm2
    nlinarith
  exact le_of_mul_le_mul_left hmul hn_pos

end Algorithm2AndClaims

/-! ### Piecewise-Linear Weight Function `W_t` and Superadditivity on Covered Bins -/


end Papers.arxiv_2510_04425
