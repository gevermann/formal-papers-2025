module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_10698.RelaxedFFD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Obstruction Lemmas for Relaxed FFD (`|B_{n-1}| ∈ {3, 4}`)

This module proves the four structural impossibility and cancellation lemmas shared by the
3-agent (`15/13`) and 4-agent (`20/17`) relaxed FFD analyses.

## Main results

* `Papers.arxiv_2510_10698.RelaxedFFD.slast3_all_card_two_false`: unified impossibility when
  `|B_{n-1}| = 3` and every earlier bin has cardinality `2`.
* `Papers.arxiv_2510_10698.RelaxedFFD.slast4_all_lt_x1`: when `|B_{n-1}| = 4`, every chore in
  every earlier bin precedes `min' B_{n-1}`.
* `Papers.arxiv_2510_10698.RelaxedFFD.slast3_bin_card_le_two`: when `|B_{n-1}| = 3`, every
  earlier bin has cardinality at most `2`.
* `Papers.arxiv_2510_10698.RelaxedFFD.pair_in_three_item_opt_false`: rules out placing a large
  non-last pair inside optimal bins of size `≥ 3`.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-- **Unified `|B_{n-1}| = 3`, all `|B_k| = 2` impossibility theorem** (works for BOTH `n = 3` at
`α ≥ 15 / 13` AND `n = 4` at `α ≥ 20 / 17`!). -/
theorem RelaxedFFD.slast3_all_card_two_false {n m : ℕ} {α : ℝ} (hn : 1 < n) (hα : 1 < α)
    (F : RelaxedFFD n m α) {gmin : Fin m}
    (hmin : ∀ g : Fin m, F.v gmin ≤ F.v g)
    (hgmin : gmin ∈ F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    (hcard3 : (F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).card = 3)
    (hover : α < F.cost (F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩))
    (hcard2 : ∀ k : Fin n, k < ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ →
      (F.bin.bundle k).card = 2)
    (hmargin1 : (1 : ℝ) / 2 < (α - 1) + 2 * F.v gmin)
    (hmargin2 : (1 : ℝ) < (α - 1) + 4 * F.v gmin) :
    False := by
  classical
  let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  change (F.bin.bundle last).card = 3 at hcard3
  -- Enumerate the 3 items of `B_{n-1}` in increasing index order `x₁ < x₂ < x₃`.
  have hne3 : (F.bin.bundle last).Nonempty := Finset.card_pos.1 (by omega)
  let x₁ : Fin m := (F.bin.bundle last).min' hne3
  have hx₁_mem : x₁ ∈ F.bin.bundle last := Finset.min'_mem _ hne3
  have hcard2_rem : ((F.bin.bundle last).erase x₁).card = 2 := by
    rw [Finset.card_erase_of_mem hx₁_mem, hcard3]
  have hne2 : ((F.bin.bundle last).erase x₁).Nonempty := Finset.card_pos.1 (by omega)
  let x₂ : Fin m := ((F.bin.bundle last).erase x₁).min' hne2
  have hx₂_erase : x₂ ∈ (F.bin.bundle last).erase x₁ := Finset.min'_mem _ hne2
  have hx₂_mem : x₂ ∈ F.bin.bundle last := Finset.mem_of_mem_erase hx₂_erase
  have hx12 : x₁ < x₂ := lt_of_le_of_ne (Finset.min'_le _ x₂ hx₂_mem)
    (Ne.symm (Finset.ne_of_mem_erase hx₂_erase))
  have hcard1_rem : (((F.bin.bundle last).erase x₁).erase x₂).card = 1 := by
    rw [Finset.card_erase_of_mem hx₂_erase, hcard2_rem]
  obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.1 hcard1_rem
  have hx₃_erase2 : x₃ ∈ ((F.bin.bundle last).erase x₁).erase x₂ := by rw [hx₃_eq]; simp
  have hx₃_erase1 : x₃ ∈ (F.bin.bundle last).erase x₁ := Finset.mem_of_mem_erase hx₃_erase2
  have hx₃_mem : x₃ ∈ F.bin.bundle last := Finset.mem_of_mem_erase hx₃_erase1
  have hx23 : x₂ < x₃ := lt_of_le_of_ne (Finset.min'_le _ x₃ hx₃_erase1)
    (Ne.symm (Finset.ne_of_mem_erase hx₃_erase2))
  have hB3_eq : F.bin.bundle last = {x₁, x₂, x₃} := by
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hg
      by_cases h1 : g = x₁
      · exact Or.inl h1
      · by_cases h2 : g = x₂
        · exact Or.inr (Or.inl h2)
        · have hg3 : g ∈ ((F.bin.bundle last).erase x₁).erase x₂ :=
            Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hg⟩⟩
          rw [hx₃_eq, Finset.mem_singleton] at hg3
          exact Or.inr (Or.inr hg3)
    · rintro (rfl | rfl | rfl) <;> assumption
  have hsum3 : α < F.v x₁ + F.v x₂ + F.v x₃ := by
    rw [hB3_eq] at hover
    have h12 : x₁ ≠ x₂ := hx12.ne
    have h13 : x₁ ≠ x₃ := (hx12.trans hx23).ne
    have h23 : x₂ ≠ x₃ := hx23.ne
    have hs : F.cost {x₁, x₂, x₃} = F.v x₁ + F.v x₂ + F.v x₃ :=
      F.cost_triple h12 h13 h23
    linarith
  have hv_x3_ge : F.v gmin ≤ F.v x₃ := hmin x₃
  have hv_x2_le_x1 : F.v x₂ ≤ F.v x₁ := F.antitone hx12.le
  -- For every bin `k < last`, extract its two items `a k < d k`.
  have hbin_two : ∀ k : Fin n, k < last →
      ∃ a d : Fin m, a < d ∧ F.bin.bundle k = {a, d} ∧ a < x₁ := by
    intro k hk
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.1 (hcard2 k hk)
    have hlt_ex : ∃ a d : Fin m, a < d ∧ F.bin.bundle k = {a, d} := by
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨u, v, h, heq⟩
      · exact ⟨v, u, h, by rw [heq, Finset.pair_comm]⟩
    obtain ⟨a, d, had, hkd⟩ := hlt_ex
    have ha_lt : a < x₁ := by
      by_contra hnot
      have hle : x₁ ≤ a := le_of_not_gt hnot
      have hemp : (F.bin.bundle k).filter (· < x₁) = ∅ := by
        ext c
        simp only [hkd, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hclt⟩
        · exact not_lt_of_ge hle hclt
        · exact not_lt_of_ge (hle.trans had.le) hclt
      have hsk := F.skip hk x₁ hx₁_mem
      rw [hemp, Finset.sum_empty, zero_add] at hsk
      linarith [F.v_le_one x₁]
    exact ⟨a, d, had, hkd, ha_lt⟩
  let aOf : Fin n → Fin m := fun k ↦ if hk : k < last then Classical.choose (hbin_two k hk) else x₁
  let dOf : Fin n → Fin m := fun k ↦
    if hk : k < last then Classical.choose (Classical.choose_spec (hbin_two k hk)) else x₂
  have had_spec : ∀ {k : Fin n} (hk : k < last),
      aOf k < dOf k ∧ F.bin.bundle k = {aOf k, dOf k} ∧ aOf k < x₁ := by
    intro k hk
    simp only [aOf, dOf, dite_eq_left hk]
    exact Classical.choose_spec (Classical.choose_spec (hbin_two k hk))
  -- Split `Finset.univ.erase last` into `K` (bins with `x₁ < dOf k`, so `t_k = 1`) and `L` (`dOf k
  -- < x₁`).
  let Kset : Finset (Fin n) := (Finset.univ.erase last).filter fun k ↦ x₁ < dOf k
  let Lset : Finset (Fin n) := (Finset.univ.erase last) \ Kset
  have hk_lt_of_erase : ∀ {k : Fin n}, k ∈ Finset.univ.erase last → k < last := fun {k} hk ↦ by
    have hkne : k ≠ last := Finset.ne_of_mem_erase hk
    exact Fin.lt_def.2 (by
      have := k.isLt; have : k.val ≠ n - 1 := fun h ↦ hkne (Fin.ext h); dsimp [last]; omega)
  -- For `k ∈ Kset`: `F.v (aOf k) + F.v x₁ > α`!
  have hK_skip_x1 : ∀ k ∈ Kset, α < F.v (aOf k) + F.v x₁ := by
    intro k hk
    have hklt := hk_lt_of_erase (Finset.mem_filter.1 hk).1
    have hdx : x₁ < dOf k := (Finset.mem_filter.1 hk).2
    obtain ⟨_, hkd, hax⟩ := had_spec hklt
    have hfilt : (F.bin.bundle k).filter (· < x₁) = {aOf k} := by
      ext c
      simp only [hkd, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hclt⟩
        · rfl
        · exact (not_lt_of_gt hdx hclt).elim
      · rintro rfl; exact ⟨Or.inl rfl, hax⟩
    have hsk := F.skip hklt x₁ hx₁_mem
    rw [hfilt, Finset.sum_singleton] at hsk
    exact hsk
  -- For `k ∈ Lset`: `dOf k < x₁` (since `dOf k ≠ x₁`, different bins!).
  have hL_lt_x1 : ∀ k ∈ Lset, dOf k < x₁ := by
    intro k hk
    have hke := (Finset.mem_sdiff.1 hk).1
    have hklt := hk_lt_of_erase hke
    have hnotK : ¬ x₁ < dOf k := fun h ↦ (Finset.mem_sdiff.1 hk).2 (Finset.mem_filter.2 ⟨hke, h⟩)
    have hne : dOf k ≠ x₁ := by
      intro heq
      have h1 : x₁ ∈ F.bin.bundle k := by rw [(had_spec hklt).2.1, heq]; simp
      exact hklt.ne (F.bin.eq_of_mem_bundle h1 hx₁_mem)
    exact lt_of_le_of_ne (le_of_not_gt hnotK) hne
  -- Define sets of items `Aset = {aOf k | k ∈ Kset}`, `Cset = (⋃_{k ∈ Lset} B_k) ∪ {x₁}`,
  -- `Dset = {dOf k | k ∈ Kset} ∪ {x₂, x₃}`.
  let Aset : Finset (Fin m) := Kset.image aOf
  let Cset : Finset (Fin m) := insert x₁ (Lset.biUnion F.bin.bundle)
  let Dset : Finset (Fin m) := insert x₂ (insert x₃ (Kset.image dOf))
  have haOf_inj : Set.InjOn aOf Kset := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 : aOf k₁ ∈ F.bin.bundle k₁ := by
      rw [(had_spec (hk_lt_of_erase (Finset.mem_filter.1 hk₁).1)).2.1]; simp
    have h2 : aOf k₁ ∈ F.bin.bundle k₂ := by
      rw [(had_spec (hk_lt_of_erase (Finset.mem_filter.1 hk₂).1)).2.1, heq]; simp
    exact F.bin.eq_of_mem_bundle h1 h2
  have hdOf_inj : Set.InjOn dOf Kset := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 : dOf k₁ ∈ F.bin.bundle k₁ := by
      rw [(had_spec (hk_lt_of_erase (Finset.mem_filter.1 hk₁).1)).2.1]; simp
    have h2 : dOf k₁ ∈ F.bin.bundle k₂ := by
      rw [(had_spec (hk_lt_of_erase (Finset.mem_filter.1 hk₂).1)).2.1, heq]; simp
    exact F.bin.eq_of_mem_bundle h1 h2
  have hC_ge_x1 : ∀ y ∈ Cset, F.v x₁ ≤ F.v y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hyL
    · exact le_rfl
    · obtain ⟨k, hkL, hyk⟩ := Finset.mem_biUnion.1 hyL
      have hklt := hk_lt_of_erase (Finset.mem_sdiff.1 hkL).1
      rw [(had_spec hklt).2.1] at hyk
      rcases Finset.mem_insert.1 hyk with rfl | hy2
      · exact F.antitone (had_spec hklt).2.2.le
      · rw [Finset.mem_singleton.1 hy2]
        exact F.antitone (hL_lt_x1 k hkL).le
  have hA_ge_x1 : ∀ y ∈ Aset, F.v x₁ ≤ F.v y := by
    intro y hy
    obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.1 hy
    exact F.antitone (had_spec (hk_lt_of_erase (Finset.mem_filter.1 hkK).1)).2.2.le
  -- Every `aOf k` (`k ∈ Kset`) cannot share an optimal bin with any OTHER item of `Aset ∪ Cset`.
  have hA_sep_AC : ∀ k ∈ Kset, ∀ y ∈ Aset ∪ Cset, y ≠ aOf k → α < F.v (aOf k) + F.v y := by
    intro k hkK y hyAC hyne
    have h1 := hK_skip_x1 k hkK
    rcases Finset.mem_union.1 hyAC with hyA | hyC
    · linarith [hA_ge_x1 y hyA]
    · linarith [hC_ge_x1 y hyC]
  -- Partition `Fin m` into `Aset`, `Cset`, `Dset`!
  have hAC_disj : Disjoint Aset Cset := Finset.disjoint_left.2 fun y hyA hyC ↦ by
    obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.1 hyA
    have hklt := hk_lt_of_erase (Finset.mem_filter.1 hkK).1
    have ha_in : aOf k ∈ F.bin.bundle k := by rw [(had_spec hklt).2.1]; simp
    rcases Finset.mem_insert.1 hyC with heq | hyL
    · exact hklt.ne (F.bin.eq_of_mem_bundle ha_in (heq ▸ hx₁_mem))
    · obtain ⟨k', hk'L, hyk'⟩ := Finset.mem_biUnion.1 hyL
      have heq := F.bin.eq_of_mem_bundle ha_in hyk'
      exact (Finset.mem_sdiff.1 hk'L).2 (heq ▸ hkK)
  have hAD_disj : Disjoint Aset Dset := Finset.disjoint_left.2 fun y hyA hyD ↦ by
    obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.1 hyA
    have hklt := hk_lt_of_erase (Finset.mem_filter.1 hkK).1
    have ha_in : aOf k ∈ F.bin.bundle k := by rw [(had_spec hklt).2.1]; simp
    rcases Finset.mem_insert.1 hyD with heq | hyD'
    · exact hklt.ne (F.bin.eq_of_mem_bundle ha_in (heq ▸ hx₂_mem))
    · rcases Finset.mem_insert.1 hyD' with heq | hyD''
      · exact hklt.ne (F.bin.eq_of_mem_bundle ha_in (heq ▸ hx₃_mem))
      · obtain ⟨k', hk'K, hdk'⟩ := Finset.mem_image.1 hyD''
        have hk'lt := hk_lt_of_erase (Finset.mem_filter.1 hk'K).1
        have hd_in : dOf k' ∈ F.bin.bundle k' := by rw [(had_spec hk'lt).2.1]; simp
        have hkk' : k = k' := F.bin.eq_of_mem_bundle ha_in (hdk' ▸ hd_in)
        subst hkk'
        exact (had_spec hklt).1.ne' hdk'
  have hCD_disj : Disjoint Cset Dset := Finset.disjoint_left.2 fun y hyC hyD ↦ by
    rcases Finset.mem_insert.1 hyC with rfl | hyL
    · rcases Finset.mem_insert.1 hyD with h12 | hyD'
      · exact hx12.ne h12
      · rcases Finset.mem_insert.1 hyD' with h13 | hyD''
        · exact (hx12.trans hx23).ne h13
        · obtain ⟨k', hk'K, hdk'⟩ := Finset.mem_image.1 hyD''
          have hk'lt := hk_lt_of_erase (Finset.mem_filter.1 hk'K).1
          have hd_in : dOf k' ∈ F.bin.bundle k' := by rw [(had_spec hk'lt).2.1]; simp
          exact hk'lt.ne (F.bin.eq_of_mem_bundle (hdk' ▸ hd_in) hx₁_mem)
    · obtain ⟨k, hkL, hyk⟩ := Finset.mem_biUnion.1 hyL
      have hklt := hk_lt_of_erase (Finset.mem_sdiff.1 hkL).1
      rcases Finset.mem_insert.1 hyD with rfl | hyD'
      · exact hklt.ne (F.bin.eq_of_mem_bundle hyk hx₂_mem)
      · rcases Finset.mem_insert.1 hyD' with rfl | hyD''
        · exact hklt.ne (F.bin.eq_of_mem_bundle hyk hx₃_mem)
        · obtain ⟨k', hk'K, rfl⟩ := Finset.mem_image.1 hyD''
          have hk'lt := hk_lt_of_erase (Finset.mem_filter.1 hk'K).1
          have hd_in : dOf k' ∈ F.bin.bundle k' := by rw [(had_spec hk'lt).2.1]; simp
          have hkk' := F.bin.eq_of_mem_bundle hyk hd_in
          exact (Finset.mem_sdiff.1 hkL).2 (hkk' ▸ hk'K)
  have hACD_univ : Aset ∪ Cset ∪ Dset = Finset.univ := by
    ext g
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨k, hgk⟩ := F.bin_complete g
    by_cases hkl : k = last
    · subst hkl
      rw [hB3_eq] at hgk
      rcases Finset.mem_insert.1 hgk with rfl | hgk'
      · exact Or.inl (Or.inr (Finset.mem_insert_self _ _))
      · rcases Finset.mem_insert.1 hgk' with rfl | hgk''
        · exact Or.inr (Finset.mem_insert_self _ _)
        · rw [Finset.mem_singleton.1 hgk'']
          exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · have hke : k ∈ Finset.univ.erase last := Finset.mem_erase.2 ⟨hkl, Finset.mem_univ k⟩
      by_cases hkK : k ∈ Kset
      · have hklt := hk_lt_of_erase hke
        rw [(had_spec hklt).2.1] at hgk
        rcases Finset.mem_insert.1 hgk with rfl | hgk'
        · exact Or.inl (Or.inl (Finset.mem_image_of_mem _ hkK))
        · rw [Finset.mem_singleton.1 hgk']
          exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hkK)))
      · have hkL : k ∈ Lset := Finset.mem_sdiff.2 ⟨hke, hkK⟩
        exact Or.inl (Or.inr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, hkL, hgk⟩)))
  -- Compute cardinalities: `|Aset| = |Kset|`, `|Cset| = 2*|Lset| + 1`, `|Dset| = |Kset| + 2`.
  have hcard_A : Aset.card = Kset.card := Finset.card_image_of_injOn haOf_inj
  have hcard_C : Cset.card = 2 * Lset.card + 1 := by
    have hx1_not : x₁ ∉ Lset.biUnion F.bin.bundle := by
      intro hmem
      obtain ⟨k, hkL, hxk⟩ := Finset.mem_biUnion.1 hmem
      exact (hk_lt_of_erase (Finset.mem_sdiff.1 hkL).1).ne (F.bin.eq_of_mem_bundle hxk hx₁_mem)
    rw [Finset.card_insert_of_notMem hx1_not,
      Finset.card_biUnion (fun a _ b _ hab ↦ F.bin.pairwiseDisjoint hab)]
    have hsum : ∑ k ∈ Lset, (F.bin.bundle k).card = 2 * Lset.card := by
      rw [Finset.sum_congr rfl fun k hk ↦ hcard2 k (hk_lt_of_erase (Finset.mem_sdiff.1 hk).1),
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hKL_sum : Kset.card + Lset.card = n - 1 := by
    have hsub : Kset ⊆ Finset.univ.erase last := Finset.filter_subset _ _
    have h1 : Lset.card + Kset.card = (Finset.univ.erase last).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- Map each `k ∈ Kset` to the unique optimal bin `optOf k` containing `aOf k`.
  let optOf : Fin n → Fin n := fun k ↦ Classical.choose (F.opt_complete (aOf k))
  have hoptOf_mem : ∀ k : Fin n, aOf k ∈ F.opt.bundle (optOf k) :=
    fun k ↦ Classical.choose_spec (F.opt_complete (aOf k))
  have hoptOf_inj : Set.InjOn optOf Kset := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hne_a : aOf k₁ ≠ aOf k₂ := fun h ↦ hne (haOf_inj hk₁ hk₂ h)
    have hsub : ({aOf k₁, aOf k₂} : Finset (Fin m)) ⊆ F.opt.bundle (optOf k₁) := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact hoptOf_mem k₁
      · rw [Finset.mem_singleton.1 hy', heq]
        exact hoptOf_mem k₂
    have hle : F.v (aOf k₁) + F.v (aOf k₂) ≤ 1 := by
      calc
        F.v (aOf k₁) + F.v (aOf k₂) = F.cost {aOf k₁, aOf k₂} :=
          (F.cost_pair hne_a).symm
        _ ≤ F.cost (F.opt.bundle (optOf k₁)) := F.cost_mono hsub
        _ ≤ 1 := F.opt_le_one (optOf k₁)
    have hgt := hA_sep_AC k₁ hk₁ (aOf k₂)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk₂)) hne_a.symm
    linarith
  let optK : Finset (Fin n) := Kset.image optOf
  let optRest : Finset (Fin n) := Finset.univ \ optK
  have hoptK_card : optK.card = Kset.card := Finset.card_image_of_injOn hoptOf_inj
  have hoptRest_card : optRest.card = Lset.card + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hoptK_card]
    omega
  -- No bin in `optK` contains any item of `Cset`!
  have hoptK_noC : ∀ j ∈ optK, Disjoint (F.opt.bundle j) Cset := by
    intro j hj
    obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.1 hj
    refine Finset.disjoint_left.2 fun y hyj hyC ↦ ?_
    have hyne : y ≠ aOf k := fun heq ↦
      Finset.disjoint_left.1 hAC_disj (Finset.mem_image_of_mem _ hkK) (heq ▸ hyC)
    have hsub : ({aOf k, y} : Finset (Fin m)) ⊆ F.opt.bundle (optOf k) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact hoptOf_mem k
      · exact (Finset.mem_singleton.1 hz') ▸ hyj
    have hle : F.v (aOf k) + F.v y ≤ 1 := by
      calc
        F.v (aOf k) + F.v y = F.cost {aOf k, y} :=
          (F.cost_pair hyne.symm).symm
        _ ≤ F.cost (F.opt.bundle (optOf k)) := F.cost_mono hsub
        _ ≤ 1 := F.opt_le_one (optOf k)
    have hgt := hA_sep_AC k hkK y (Finset.mem_union_right _ hyC) hyne
    linarith
  -- Step 3: No bin in `optK` can hold `≥ 2` items of `Dset`!
  have hoptK_D_le1 : ∀ j ∈ optK, (F.opt.bundle j ∩ Dset).card ≤ 1 := by
    intro j hj
    by_contra h2
    obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Finset.one_lt_card.1 (by omega : 1 < (F.opt.bundle (optOf k) ∩ Dset).card)
    have hne_au : aOf k ≠ u := fun heq ↦
      Finset.disjoint_left.1 hAD_disj (Finset.mem_image_of_mem _ hkK)
        (heq ▸ (Finset.mem_inter.1 hu).2)
    have hne_av : aOf k ≠ v := fun heq ↦
      Finset.disjoint_left.1 hAD_disj (Finset.mem_image_of_mem _ hkK)
        (heq ▸ (Finset.mem_inter.1 hv).2)
    have hsub : ({aOf k, u, v} : Finset (Fin m)) ⊆ F.opt.bundle (optOf k) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact hoptOf_mem k
      · rcases Finset.mem_insert.1 hz' with rfl | hz''
        · exact (Finset.mem_inter.1 hu).1
        · exact (Finset.mem_singleton.1 hz'') ▸ (Finset.mem_inter.1 hv).1
    have hsum_le1 : F.v (aOf k) + F.v u + F.v v ≤ 1 := by
      calc
        F.v (aOf k) + F.v u + F.v v = F.cost {aOf k, u, v} :=
          (F.cost_triple hne_au hne_av huv).symm
        _ ≤ F.cost (F.opt.bundle (optOf k)) := F.cost_mono hsub
        _ ≤ 1 := F.opt_le_one (optOf k)
    have hx1_gt : (α - 1) + 2 * F.v gmin < F.v x₁ := by
      linarith [hK_skip_x1 k hkK, hmin u, hmin v]
    -- Every item in `Aset ∪ Cset` has `v ≥ v x₁ > 1 / 2`, so at most 1 item of `Aset ∪ Cset` per
    -- bin!
    have hAC_half : ∀ y ∈ Aset ∪ Cset, (1 : ℝ) / 2 < F.v y := fun y hy ↦ by
      rcases Finset.mem_union.1 hy with hyA | hyC
      · linarith [hA_ge_x1 y hyA]
      · linarith [hC_ge_x1 y hyC]
    have hAC_per_bin : ∀ r : Fin n, (F.opt.bundle r ∩ (Aset ∪ Cset)).card ≤ 1 := by
      intro r
      by_contra h2r
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1
        (by omega : 1 < (F.opt.bundle r ∩ (Aset ∪ Cset)).card)
      have hsubr : ({p, q} : Finset (Fin m)) ⊆ F.opt.bundle r := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact (Finset.mem_inter.1 hp).1
        · exact (Finset.mem_singleton.1 hz') ▸ (Finset.mem_inter.1 hq).1
      have hle : F.v p + F.v q ≤ 1 := by
        calc
          F.v p + F.v q = F.cost {p, q} := (F.cost_pair hpq).symm
          _ ≤ F.cost (F.opt.bundle r) := F.cost_mono hsubr
          _ ≤ 1 := F.opt_le_one r
      linarith [hAC_half p (Finset.mem_inter.1 hp).2, hAC_half q (Finset.mem_inter.1 hq).2]
    have hcard_AC_sum : ∑ r : Fin n, (F.opt.bundle r ∩ (Aset ∪ Cset)).card =
      (Aset ∪ Cset).card := by
      rw [← Finset.card_biUnion (fun p _ q _ hpq ↦
        (F.opt.pairwiseDisjoint hpq).mono Finset.inter_subset_left Finset.inter_subset_left)]
      congr 1
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hy⟩; exact hy
      · intro hy; obtain ⟨r, hr⟩ := F.opt_complete y; exact ⟨r, hr, hy⟩
    have hcard_AC : (Aset ∪ Cset).card = Kset.card + (2 * Lset.card + 1) := by
      rw [Finset.card_union_of_disjoint hAC_disj, hcard_A, hcard_C]
    have hAC_le_n : (Aset ∪ Cset).card ≤ n := by
      rw [← hcard_AC_sum]
      calc
        ∑ r : Fin n, (F.opt.bundle r ∩ (Aset ∪ Cset)).card
            ≤ ∑ _r : Fin n, 1 := Finset.sum_le_sum fun r _ ↦ hAC_per_bin r
        _ = n := by simp
    -- Since `|Kset| + |Lset| = n - 1`, `|Aset ∪ Cset| = n + |Lset| ≤ n` forces `|Lset| = 0`!
    -- Then EVERY optimal bin contains an item of `Aset ∪ Cset` (`> (α - 1) + 2*xmin`), so NO bin
    -- can hold 2 items of `Dset`, contradicting `2*n + 1` total items!
    have hL0 : Lset.card = 0 := by omega
    have hall_one : ∀ r : Fin n, (F.opt.bundle r ∩ (Aset ∪ Cset)).card = 1 := by
      intro r
      by_contra hne1
      have h0 : (F.opt.bundle r ∩ (Aset ∪ Cset)).card = 0 := by
        have := hAC_per_bin r; omega
      have hsum_lt : ∑ s : Fin n, (F.opt.bundle s ∩ (Aset ∪ Cset)).card ≤ n - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), h0, zero_add]
        calc
          ∑ s ∈ Finset.univ.erase r, (F.opt.bundle s ∩ (Aset ∪ Cset)).card
              ≤ ∑ _s ∈ Finset.univ.erase r, 1 := Finset.sum_le_sum fun s _ ↦ hAC_per_bin s
          _ = n - 1 := by simp [Finset.card_erase_of_mem]
      omega
    have hopt_le2 : ∀ r : Fin n, (F.opt.bundle r).card ≤ 2 := by
      intro r
      by_contra h3
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (hall_one r)
      have hy_mem : y ∈ F.opt.bundle r ∩ (Aset ∪ Cset) := by rw [hy]; simp
      have hyr : y ∈ F.opt.bundle r := (Finset.mem_inter.1 hy_mem).1
      have hyAC : y ∈ Aset ∪ Cset := (Finset.mem_inter.1 hy_mem).2
      have h2rem : 2 ≤ ((F.opt.bundle r).erase y).card := by
        rw [Finset.card_erase_of_mem hyr]; omega
      obtain ⟨p, hp, q, hq, hpq⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < ((F.opt.bundle r).erase y).card)
      have hsub3 : ({y, p, q} : Finset (Fin m)) ⊆ F.opt.bundle r := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact hyr
        · rcases Finset.mem_insert.1 hz' with rfl | hz''
          · exact Finset.mem_of_mem_erase hp
          · exact (Finset.mem_singleton.1 hz'') ▸ Finset.mem_of_mem_erase hq
      have hle1 : F.v y + F.v p + F.v q ≤ 1 := by
        calc
          F.v y + F.v p + F.v q = F.cost {y, p, q} :=
            (F.cost_triple (Finset.ne_of_mem_erase hp).symm
              (Finset.ne_of_mem_erase hq).symm hpq).symm
          _ ≤ F.cost (F.opt.bundle r) := F.cost_mono hsub3
          _ ≤ 1 := F.opt_le_one r
      have hy_ge : F.v x₁ ≤ F.v y := by
        rcases Finset.mem_union.1 hyAC with hA | hC
        · exact hA_ge_x1 y hA
        · exact hC_ge_x1 y hC
      linarith [hmin p, hmin q]
    have htot_le : ∑ r : Fin n, (F.opt.bundle r).card ≤ 2 * n := by
      calc
        ∑ r : Fin n, (F.opt.bundle r).card ≤ ∑ _r : Fin n, 2 :=
          Finset.sum_le_sum fun r _ ↦ hopt_le2 r
        _ = 2 * n := by simp [mul_comm]
    have htot_eq : ∑ k : Fin n, (F.bin.bundle k).card = 2 * n + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), hcard3]
      have hsum : ∑ k ∈ Finset.univ.erase last, (F.bin.bundle k).card = 2 * (n - 1) := by
        rw [Finset.sum_congr rfl fun k hk ↦ hcard2 k (hk_lt_of_erase hk), Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]
      omega
    rw [F.sum_card_bins_eq_sum_card_opt] at htot_eq
    omega
  -- Step 4: Analyze `optRest` (`|Lset| + 1` bins containing all `2*|Lset| + 1` items of `Cset`).
  -- No bin can hold `≥ 3` items of `Cset` (since `3 * v x₁ ≥ v x₁ + v x₂ + v x₃ > α > 1`),
  -- and no bin can hold `≥ 2` items of `Cset` AND `≥ 1` item of `Dset` (since `2 * v x₁ + v x₃ > α
  -- > 1`)!
  have hC_le2 : ∀ j ∈ optRest, (F.opt.bundle j ∩ Cset).card ≤ 2 := by
    intro j _
    by_contra h3
    have hge3 : 3 ≤ (F.opt.bundle j ∩ Cset).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
    have hle1 : 3 * F.v x₁ ≤ 1 := by
      calc
        3 * F.v x₁ = ∑ _y ∈ S, F.v x₁ := by simp [hScard]
        _ ≤ ∑ y ∈ S, F.v y :=
          Finset.sum_le_sum fun y hy ↦ hC_ge_x1 y (Finset.mem_inter.1 (hSsub hy)).2
        _ = F.cost S := rfl
        _ ≤ F.cost (F.opt.bundle j) := F.cost_mono (hSsub.trans Finset.inter_subset_left)
        _ ≤ 1 := F.opt_le_one j
    have h3x1 : α < 3 * F.v x₁ := by
      have : F.v x₃ ≤ F.v x₁ := F.antitone (hx12.trans hx23).le
      linarith
    linarith
  have hC2_noD : ∀ j ∈ optRest, 2 ≤ (F.opt.bundle j ∩ Cset).card →
      Disjoint (F.opt.bundle j) Dset := by
    intro j _ h2
    refine Finset.disjoint_left.2 fun d hdj hdD ↦ ?_
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < (F.opt.bundle j ∩ Cset).card)
    have hdp : d ≠ p := fun heq ↦
      Finset.disjoint_left.1 hCD_disj (Finset.mem_inter.1 hp).2 (heq ▸ hdD)
    have hdq : d ≠ q := fun heq ↦
      Finset.disjoint_left.1 hCD_disj (Finset.mem_inter.1 hq).2 (heq ▸ hdD)
    have hsub : ({d, p, q} : Finset (Fin m)) ⊆ F.opt.bundle j := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact hdj
      · rcases Finset.mem_insert.1 hz' with rfl | hz''
        · exact (Finset.mem_inter.1 hp).1
        · exact (Finset.mem_singleton.1 hz'') ▸ (Finset.mem_inter.1 hq).1
    have hle1 : F.v d + F.v p + F.v q ≤ 1 := by
      calc
        F.v d + F.v p + F.v q = F.cost {d, p, q} :=
          (F.cost_triple hdp hdq hpq).symm
        _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
        _ ≤ 1 := F.opt_le_one j
    -- Note every item in `Dset` is `≥ F.v gmin` and `F.v x₃ ≥ F.v gmin`, wait: `F.v d` could be
    -- `< F.v x₃` if `x₃ < gmin`, wait: `x₃` IS the max index of `B_{n-1}` so `gmin ≤ x₃`, hence
    -- `F.v x₃ ≤ F.v gmin ≤ F.v d`!!
    have hx3_le_gmin : F.v x₃ ≤ F.v gmin := by
      have hg3 : gmin ≤ x₃ := by
        have hg_in : gmin ∈ ({x₁, x₂, x₃} : Finset (Fin m)) := hB3_eq ▸ hgmin
        rcases Finset.mem_insert.1 hg_in with rfl | hg'
        · exact (hx12.trans hx23).le
        · rcases Finset.mem_insert.1 hg' with rfl | hg''
          · exact hx23.le
          · exact (Finset.mem_singleton.1 hg'').le
      exact F.antitone hg3
    have hd_ge : F.v x₃ ≤ F.v d := hx3_le_gmin.trans (hmin d)
    linarith [hC_ge_x1 p (Finset.mem_inter.1 hp).2, hC_ge_x1 q (Finset.mem_inter.1 hq).2]
  -- Every item of `Cset` lies in `optRest`, and `|Cset| = 2*|optRest| - 1`, so EVERY bin in
  -- `optRest` holds `≥ 1` item of `Cset`!
  have hC_sum_rest : ∑ j ∈ optRest, (F.opt.bundle j ∩ Cset).card = Cset.card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦
      (F.opt.pairwiseDisjoint hab).mono Finset.inter_subset_left Finset.inter_subset_left)]
    congr 1
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, _, hyC⟩; exact hyC
    · intro hyC
      obtain ⟨j, hj⟩ := F.opt_complete y
      have hj_rest : j ∈ optRest := by
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ j, fun hjK ↦ ?_⟩
        exact Finset.disjoint_left.1 (hoptK_noC j hjK) hj hyC
      exact ⟨j, hj_rest, hj, hyC⟩
  have hC_ge1_rest : ∀ j ∈ optRest, 1 ≤ (F.opt.bundle j ∩ Cset).card := by
    intro j hj
    by_contra h0
    have h0' : (F.opt.bundle j ∩ Cset).card = 0 := by omega
    have hsum_le : ∑ r ∈ optRest, (F.opt.bundle r ∩ Cset).card ≤ 2 * (optRest.card - 1) := by
      rw [← Finset.add_sum_erase _ _ hj, h0', zero_add]
      calc
        ∑ r ∈ optRest.erase j, (F.opt.bundle r ∩ Cset).card
            ≤ ∑ _r ∈ optRest.erase j, 2 :=
              Finset.sum_le_sum fun r hr ↦ hC_le2 r (Finset.mem_of_mem_erase hr)
        _ = 2 * (optRest.card - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hj, smul_eq_mul, mul_comm]
    omega
  -- Furthermore, at most ONE bin in `optRest` has `|O_j ∩ Cset| = 1`; all other bins in `optRest`
  -- have `|O_j ∩ Cset| = 2` (and hence hold NO items of `Dset`).
  -- And since `|Dset| = |Kset| + 2` and `optK` holds at most `|Kset|` items of `Dset`, that single
  -- bin `j* ∈ optRest` must hold `≥ 2` items of `Dset` (in addition to `1` item of `Cset`)!
  -- Therefore, NO "good" element `y ∈ Dset` (`F.v x₂ ≤ F.v y`) can lie in ANY bin of `optRest`!
  have hgood_not_rest : ∀ j ∈ optRest, ∀ y ∈ F.opt.bundle j, y ∈ Dset → ¬ (F.v x₂ ≤ F.v y) := by
    intro j hj y hyj hyD hygood
    have hcard_lt2 : (F.opt.bundle j ∩ Cset).card < 2 := by
      by_contra hge2
      exact Finset.disjoint_left.1 (hC2_noD j hj (not_lt.1 hge2)) hyj hyD
    have hcard1 : (F.opt.bundle j ∩ Cset).card = 1 := by
      have := hC_ge1_rest j hj; omega
    -- Every OTHER bin `r ∈ optRest.erase j` must have `|O_r ∩ Cset| = 2`, hence holds NO `Dset`!
    have hother_2 : ∀ r ∈ optRest.erase j, (F.opt.bundle r ∩ Cset).card = 2 := by
      intro r hr
      by_contra hne2
      have hle1 : (F.opt.bundle r ∩ Cset).card ≤ 1 := by
        have := hC_le2 r (Finset.mem_of_mem_erase hr); omega
      have hsum_le : ∑ s ∈ optRest, (F.opt.bundle s ∩ Cset).card ≤ 2 * optRest.card - 2 := by
        rw [← Finset.add_sum_erase _ _ hj, hcard1,
          ← Finset.add_sum_erase _ _ hr]
        have hrest : ∑ s ∈ (optRest.erase j).erase r, (F.opt.bundle s ∩ Cset).card ≤
            2 * (optRest.card - 2) := by
          calc
            ∑ s ∈ (optRest.erase j).erase r, (F.opt.bundle s ∩ Cset).card
                ≤ ∑ _s ∈ (optRest.erase j).erase r, 2 :=
                  Finset.sum_le_sum fun s hs ↦
                    hC_le2 s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
            _ = 2 * (optRest.card - 2) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hj,
                smul_eq_mul, mul_comm]
              omega
        have h2le : 2 ≤ optRest.card := by
          have := Finset.card_pos.2 ⟨r, hr⟩
          rw [Finset.card_erase_of_mem hj] at this
          omega
        omega
      omega
    -- Count `Dset` items across all bins: `optK` holds `≤ |Kset|`, `optRest.erase j` holds `0`,
    -- while `|Dset| = |Kset| + 2`, so `|O_j ∩ Dset| ≥ 2`!
    have hD_card : Dset.card = Kset.card + 2 := by
      have hx3_not : x₃ ∉ Kset.image dOf := by
        intro hmem; obtain ⟨k, hkK, hdk⟩ := Finset.mem_image.1 hmem
        have hklt := hk_lt_of_erase (Finset.mem_filter.1 hkK).1
        have hd_in : dOf k ∈ F.bin.bundle k := by rw [(had_spec hklt).2.1]; simp
        exact hklt.ne (F.bin.eq_of_mem_bundle (hdk ▸ hd_in) hx₃_mem)
      have hx2_not : x₂ ∉ insert x₃ (Kset.image dOf) := by
        intro hmem
        rcases Finset.mem_insert.1 hmem with h23 | hmem'
        · exact hx23.ne h23
        · obtain ⟨k, hkK, hdk⟩ := Finset.mem_image.1 hmem'
          have hklt := hk_lt_of_erase (Finset.mem_filter.1 hkK).1
          have hd_in : dOf k ∈ F.bin.bundle k := by rw [(had_spec hklt).2.1]; simp
          exact hklt.ne (F.bin.eq_of_mem_bundle (hdk ▸ hd_in) hx₂_mem)
      rw [Finset.card_insert_of_notMem hx2_not, Finset.card_insert_of_notMem hx3_not,
        Finset.card_image_of_injOn hdOf_inj]
    have hD_sum : ∑ r : Fin n, (F.opt.bundle r ∩ Dset).card = Dset.card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦
        (F.opt.pairwiseDisjoint hab).mono Finset.inter_subset_left Finset.inter_subset_left)]
      congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hz⟩; exact hz
      · intro hz; obtain ⟨r, hr⟩ := F.opt_complete z; exact ⟨r, hr, hz⟩
    have hD_split : ∑ r : Fin n, (F.opt.bundle r ∩ Dset).card =
        (∑ r ∈ optK, (F.opt.bundle r ∩ Dset).card) +
        (F.opt.bundle j ∩ Dset).card +
        (∑ r ∈ optRest.erase j, (F.opt.bundle r ∩ Dset).card) := by
      have h1 : ∑ r : Fin n, (F.opt.bundle r ∩ Dset).card =
          (∑ r ∈ optK, (F.opt.bundle r ∩ Dset).card) +
          (∑ r ∈ optRest, (F.opt.bundle r ∩ Dset).card) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [h1, ← Finset.add_sum_erase _ _ hj, add_assoc]
    have hD_optK_le : ∑ r ∈ optK, (F.opt.bundle r ∩ Dset).card ≤ Kset.card := by
      calc
        ∑ r ∈ optK, (F.opt.bundle r ∩ Dset).card ≤ ∑ _r ∈ optK, 1 := Finset.sum_le_sum hoptK_D_le1
        _ = Kset.card := by rw [Finset.sum_const, smul_eq_mul, mul_one, hoptK_card]
    have hD_other_0 : ∑ r ∈ optRest.erase j, (F.opt.bundle r ∩ Dset).card = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ Finset.card_eq_zero.2 ?_
      exact Finset.disjoint_iff_inter_eq_empty.1
        (hC2_noD r (Finset.mem_of_mem_erase hr) (hother_2 r hr).ge)
    have hjD_ge2 : 2 ≤ (F.opt.bundle j ∩ Dset).card := by omega
    -- `O_j` holds `1` item `c ∈ Cset` (`≥ v x₁`), `y ∈ Dset` (`≥ v x₂`), and another `z ∈ Dset` (`≥
    -- v x₃`)!
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard1
    have hc_mem : c ∈ F.opt.bundle j ∩ Cset := by rw [hc]; simp
    have hjD_erase : ((F.opt.bundle j ∩ Dset).erase y).Nonempty :=
      Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hyj, hyD⟩)]; omega)
    obtain ⟨z, hz⟩ := hjD_erase
    have hzy : z ≠ y := Finset.ne_of_mem_erase hz
    have hzj : z ∈ F.opt.bundle j := (Finset.mem_inter.1 (Finset.mem_of_mem_erase hz)).1
    have hzD : z ∈ Dset := (Finset.mem_inter.1 (Finset.mem_of_mem_erase hz)).2
    have hcy : c ≠ y := fun heq ↦
      Finset.disjoint_left.1 hCD_disj (Finset.mem_inter.1 hc_mem).2 (heq ▸ hyD)
    have hcz : c ≠ z := fun heq ↦
      Finset.disjoint_left.1 hCD_disj (Finset.mem_inter.1 hc_mem).2 (heq ▸ hzD)
    have hsub3 : ({c, y, z} : Finset (Fin m)) ⊆ F.opt.bundle j := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact (Finset.mem_inter.1 hc_mem).1
      · rcases Finset.mem_insert.1 hw' with rfl | hw''
        · exact hyj
        · exact (Finset.mem_singleton.1 hw'') ▸ hzj
    have hle1 : F.v c + F.v y + F.v z ≤ 1 := by
      calc
        F.v c + F.v y + F.v z = F.cost {c, y, z} :=
          (F.cost_triple hcy hcz hzy.symm).symm
        _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub3
        _ ≤ 1 := F.opt_le_one j
    have hx3_le_gmin : F.v x₃ ≤ F.v gmin := by
      have hg3 : gmin ≤ x₃ := by
        have hg_in : gmin ∈ ({x₁, x₂, x₃} : Finset (Fin m)) := hB3_eq ▸ hgmin
        rcases Finset.mem_insert.1 hg_in with rfl | hg'
        · exact (hx12.trans hx23).le
        · rcases Finset.mem_insert.1 hg' with rfl | hg''
          · exact hx23.le
          · exact (Finset.mem_singleton.1 hg'').le
      exact F.antitone hg3
    have hz_ge : F.v x₃ ≤ F.v z := hx3_le_gmin.trans (hmin z)
    linarith [hC_ge_x1 c (Finset.mem_inter.1 hc_mem).2]
  -- Step 5: Final pigeonhole contradiction on `Good = {y ∈ Dset | F.v x₂ ≤ F.v y}`!
  let Good : Finset (Fin m) := Dset.filter fun y ↦ F.v x₂ ≤ F.v y
  let Gbins : Finset (Fin n) := Kset.filter fun k ↦
    ∃ y ∈ Good, y ∈ F.opt.bundle (optOf k)
  -- Every `k ∈ Gbins` has `aOf k + x₂ ≤ 1 < α`, forcing `dOf k < x₂`, hence `dOf k ∈ Good`!
  have hGbins_d_good : ∀ k ∈ Gbins, dOf k ∈ Good := by
    intro k hkG
    have hkK : k ∈ Kset := (Finset.mem_filter.1 hkG).1
    obtain ⟨y, hyGood, hyopt⟩ := (Finset.mem_filter.1 hkG).2
    have hyD : y ∈ Dset := (Finset.mem_filter.1 hyGood).1
    have hy_ge : F.v x₂ ≤ F.v y := (Finset.mem_filter.1 hyGood).2
    have hay : aOf k ≠ y := fun heq ↦
      Finset.disjoint_left.1 hAD_disj (Finset.mem_image_of_mem _ hkK) (heq ▸ hyD)
    have hsub2 : ({aOf k, y} : Finset (Fin m)) ⊆ F.opt.bundle (optOf k) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact hoptOf_mem k
      · exact (Finset.mem_singleton.1 hz') ▸ hyopt
    have hax2_le1 : F.v (aOf k) + F.v x₂ ≤ 1 := by
      have hle : F.v (aOf k) + F.v y ≤ 1 := by
        calc
          F.v (aOf k) + F.v y = F.cost {aOf k, y} :=
            (F.cost_pair hay).symm
          _ ≤ F.cost (F.opt.bundle (optOf k)) := F.cost_mono hsub2
          _ ≤ 1 := F.opt_le_one (optOf k)
      linarith
    have hklt := hk_lt_of_erase (Finset.mem_filter.1 hkK).1
    have hdk_lt_x2 : dOf k < x₂ := by
      by_contra hnot
      have hx2_le : x₂ ≤ dOf k := le_of_not_gt hnot
      have hfilt : (F.bin.bundle k).filter (· < x₂) = {aOf k} := by
        ext c
        simp only [(had_spec hklt).2.1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hclt⟩
          · rfl
          · exact (not_lt_of_ge hx2_le hclt).elim
        · rintro rfl
          exact ⟨Or.inl rfl, (had_spec hklt).2.2.trans hx12⟩
      have hsk := F.skip hklt x₂ hx₂_mem
      rw [hfilt, Finset.sum_singleton] at hsk
      linarith
    exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hkK)), F.antitone hdk_lt_x2.le⟩
  -- Therefore `Good` contains `insert x₂ (Gbins.image dOf)` of size `Gbins.card + 1`!
  have hGood_lb : Gbins.card + 1 ≤ Good.card := by
    have hsub : insert x₂ (Gbins.image dOf) ⊆ Good := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, le_rfl⟩
      · obtain ⟨k, hkG, rfl⟩ := Finset.mem_image.1 hy'
        exact hGbins_d_good k hkG
    have hx2_not : x₂ ∉ Gbins.image dOf := by
      intro hmem
      obtain ⟨k, hkG, hdk⟩ := Finset.mem_image.1 hmem
      have hklt := hk_lt_of_erase (Finset.mem_filter.1 (Finset.mem_filter.1 hkG).1).1
      have hd_in : dOf k ∈ F.bin.bundle k := by rw [(had_spec hklt).2.1]; simp
      exact hklt.ne (F.bin.eq_of_mem_bundle (hdk ▸ hd_in) hx₂_mem)
    have hcard_img : (insert x₂ (Gbins.image dOf)).card = Gbins.card + 1 := by
      rw [Finset.card_insert_of_notMem hx2_not,
        Finset.card_image_of_injOn (hdOf_inj.mono (Finset.filter_subset _ _))]
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  -- Yet EVERY `y ∈ Good` lies in `F.opt.bundle (optOf k) ∩ Dset` for some `k ∈ Gbins`, and each
  -- such bin holds at most 1 element of `Dset`, so `Good.card ≤ Gbins.card`!
  have hGood_ub : Good.card ≤ Gbins.card := by
    have hsub : Good ⊆ Gbins.biUnion fun k ↦ F.opt.bundle (optOf k) ∩ Dset := by
      intro y hyGood
      have hyD : y ∈ Dset := (Finset.mem_filter.1 hyGood).1
      have hy_ge : F.v x₂ ≤ F.v y := (Finset.mem_filter.1 hyGood).2
      obtain ⟨j, hj⟩ := F.opt_complete y
      have hjK : j ∈ optK := by
        by_contra hjnot
        have hjRest : j ∈ optRest := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩
        exact hgood_not_rest j hjRest y hj hyD hy_ge
      obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.1 hjK
      have hkG : k ∈ Gbins := Finset.mem_filter.2 ⟨hkK, ⟨y, hyGood, hj⟩⟩
      exact Finset.mem_biUnion.2 ⟨k, hkG, Finset.mem_inter.2 ⟨hj, hyD⟩⟩
    calc
      Good.card ≤ (Gbins.biUnion fun k ↦ F.opt.bundle (optOf k) ∩ Dset).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Gbins, (F.opt.bundle (optOf k) ∩ Dset).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Gbins, 1 := Finset.sum_le_sum fun k hk ↦
          hoptK_D_le1 (optOf k) (Finset.mem_image_of_mem _ (Finset.mem_filter.1 hk).1)
      _ = Gbins.card := by simp
  omega

/-- Key `x₁`-cancellation lemma when `|B_{n-1}| = 4`: if every non-last bin has cost `> α - xmin`
and `((n - 1) * α + (6 - n) * xmin) ≥ n`, then NO non-last bin `B_k` can contain any item AFTER
`x₁ = min' (B_{n-1})`! -/
theorem RelaxedFFD.slast4_all_lt_x1 {n m : ℕ} {α : ℝ} (hn : 2 < n) (hn4 : n ≤ 4)
    (F : RelaxedFFD n m α) {gmin : Fin m}
    (hmin : ∀ g : Fin m, F.v gmin ≤ F.v g)
    (hgmin : gmin ∈ F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    (hcard4 : (F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).card = 4)
    (hbound : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * α + ((6 - n : ℕ) : ℝ) * F.v gmin) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    let x₁ : Fin m := (F.bin.bundle last).min' (Finset.card_pos.1 (by rw [hcard4]; decide))
    ∀ k : Fin n, k < last → ∀ c ∈ F.bin.bundle k, c < x₁ := by
  intro last x₁ k hk c hc
  by_contra hnot
  have hx1_le : x₁ ≤ c := le_of_not_gt hnot
  have hc_not_filt : c ∉ (F.bin.bundle k).filter (· < x₁) := by
    simp [not_lt.2 hx1_le]
  have hBk_gt : α - F.v x₁ + F.v gmin < F.cost (F.bin.bundle k) := by
    have h1 : α < F.cost ((F.bin.bundle k).filter (· < x₁)) + F.v x₁ :=
      F.skip hk x₁ (Finset.min'_mem _ _)
    have hsub : insert c ((F.bin.bundle k).filter (· < x₁)) ⊆ F.bin.bundle k :=
      Finset.insert_subset_iff.2 ⟨hc, Finset.filter_subset _ _⟩
    have h2 : F.cost ((F.bin.bundle k).filter (· < x₁)) + F.v c ≤ F.cost (F.bin.bundle k) := by
      have hm := F.cost_mono hsub
      rw [F.cost_insert hc_not_filt] at hm
      linarith
    linarith [hmin c]
  have hBlast_ge : F.v x₁ + 3 * F.v gmin ≤ F.cost (F.bin.bundle last) := by
    have hx1_mem : x₁ ∈ F.bin.bundle last := Finset.min'_mem _ _
    have hcard_er : ((F.bin.bundle last).erase x₁).card = 3 := by
      rw [Finset.card_erase_of_mem hx1_mem, hcard4]
    have h1 : F.cost (F.bin.bundle last) =
        F.v x₁ + F.cost ((F.bin.bundle last).erase x₁) :=
      F.cost_add_erase hx1_mem
    have h2 : 3 * F.v gmin ≤ F.cost ((F.bin.bundle last).erase x₁) := by
      calc
        3 * F.v gmin = ∑ _g ∈ (F.bin.bundle last).erase x₁, F.v gmin := by simp [hcard_er]
        _ ≤ ∑ g ∈ (F.bin.bundle last).erase x₁, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
        _ = F.cost ((F.bin.bundle last).erase x₁) := rfl
    linarith
  let others : Finset (Fin n) := (Finset.univ.erase last).erase k
  have hk_er : k ∈ Finset.univ.erase last := Finset.mem_erase.2 ⟨hk.ne, Finset.mem_univ k⟩
  have hcard_others : others.card = n - 2 := by
    rw [Finset.card_erase_of_mem hk_er, Finset.card_erase_of_mem (Finset.mem_univ last),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hothers_ge : ((n - 2 : ℕ) : ℝ) * (α - F.v gmin) ≤
      ∑ j ∈ others, F.cost (F.bin.bundle j) := by
    calc
      ((n - 2 : ℕ) : ℝ) * (α - F.v gmin) = ∑ _j ∈ others, (α - F.v gmin) := by
        rw [Finset.sum_const, hcard_others, nsmul_eq_mul]
      _ ≤ ∑ j ∈ others, F.cost (F.bin.bundle j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjne : j ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hjlt : j < last := Fin.lt_def.2 (by
          have := j.isLt; have : j.val ≠ n - 1 := fun h ↦ hjne (Fin.ext h); dsimp [last]; omega)
        linarith [F.skip_full hjlt hgmin]
  have hsum_split : ∑ j : Fin n, F.cost (F.bin.bundle j) =
      F.cost (F.bin.bundle last) + F.cost (F.bin.bundle k) +
      ∑ j ∈ others, F.cost (F.bin.bundle j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
      ← Finset.add_sum_erase _ _ hk_er, add_assoc]
  have hcast1 : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (n - 2) + 1 = n - 1)
  have hcast2 : (4 : ℝ) - ((n - 2 : ℕ) : ℝ) = ((6 - n : ℕ) : ℝ) := by
    have : (n - 2) + (6 - n) = 4 := by omega
    have h' : ((n - 2 : ℕ) : ℝ) + ((6 - n : ℕ) : ℝ) = 4 := by exact_mod_cast this
    linarith
  have hmul1 : ((n - 2 : ℕ) : ℝ) * α + α = ((n - 1 : ℕ) : ℝ) * α := by
    rw [← hcast1]; ring
  have hmul2 : 4 * F.v gmin - ((n - 2 : ℕ) : ℝ) * F.v gmin = ((6 - n : ℕ) : ℝ) * F.v gmin := by
    rw [← hcast2]; ring
  have hsum_le := F.sum_bins_le
  linarith

/-- When `|B_{n-1}| = 3` and every non-last bin has `F.cost (B_k) ≤ α` and `F.cost (B_{n-1}) > α`,
and `n ≤ 4` with `(n - 1) * α + (6 - n) * xmin ≥ n`, every non-last bin has cardinality `≤ 2`! -/
theorem RelaxedFFD.slast3_bin_card_le_two {n m : ℕ} {α : ℝ} (hn : 2 < n) (hn4 : n ≤ 4)
    (F : RelaxedFFD n m α) {gmin : Fin m}
    (hmin : ∀ g : Fin m, F.v gmin ≤ F.v g)
    (hgmin : gmin ∈ F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    (hcard3 : (F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).card = 3)
    (hover : α < F.cost (F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩))
    (hbin_le : ∀ k : Fin n, k < ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ →
      F.cost (F.bin.bundle k) ≤ α)
    (hbound : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * α + ((6 - n : ℕ) : ℝ) * F.v gmin) :
    ∀ k : Fin n, k < ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ → (F.bin.bundle k).card ≤ 2 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  change (F.bin.bundle last).card = 3 at hcard3
  let x₁ : Fin m := (F.bin.bundle last).min' (Finset.card_pos.1 (by omega))
  have hx1_mem : x₁ ∈ F.bin.bundle last := Finset.min'_mem _ _
  have hBlast_ge : F.v x₁ + 2 * F.v gmin ≤ F.cost (F.bin.bundle last) := by
    have hcard_er : ((F.bin.bundle last).erase x₁).card = 2 := by
      rw [Finset.card_erase_of_mem hx1_mem, hcard3]
    have h1 : F.cost (F.bin.bundle last) = F.v x₁ + F.cost ((F.bin.bundle last).erase x₁) :=
      F.cost_add_erase hx1_mem
    have h2 : 2 * F.v gmin ≤ F.cost ((F.bin.bundle last).erase x₁) := by
      calc
        2 * F.v gmin = ∑ _g ∈ (F.bin.bundle last).erase x₁, F.v gmin := by simp [hcard_er]
        _ ≤ ∑ g ∈ (F.bin.bundle last).erase x₁, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
        _ = F.cost ((F.bin.bundle last).erase x₁) := rfl
    linarith
  have hBlast_le : F.cost (F.bin.bundle last) ≤ 2 * F.v x₁ + F.v gmin := by
    let x₃ : Fin m := (F.bin.bundle last).max' (Finset.card_pos.1 (by omega))
    have hx3_mem : x₃ ∈ F.bin.bundle last := Finset.max'_mem _ _
    have hx3_le : F.v x₃ ≤ F.v gmin := F.antitone (Finset.le_max' _ gmin hgmin)
    have hcard_er : ((F.bin.bundle last).erase x₃).card = 2 := by
      rw [Finset.card_erase_of_mem hx3_mem, hcard3]
    have h1 : F.cost (F.bin.bundle last) = F.v x₃ + F.cost ((F.bin.bundle last).erase x₃) :=
      F.cost_add_erase hx3_mem
    have h2 : F.cost ((F.bin.bundle last).erase x₃) ≤ 2 * F.v x₁ := by
      calc
        F.cost ((F.bin.bundle last).erase x₃)
            ≤ ∑ _g ∈ (F.bin.bundle last).erase x₃, F.v x₁ :=
              Finset.sum_le_sum fun g hg ↦
                F.antitone (Finset.min'_le _ g (Finset.mem_of_mem_erase hg))
        _ = 2 * F.v x₁ := by simp [hcard_er]
    linarith
  intro k hk
  by_contra h3
  have hge3 : 3 ≤ (F.bin.bundle k).card := by omega
  let T := (F.bin.bundle k).filter (· < x₁)
  let R := (F.bin.bundle k).filter (fun c ↦ ¬ c < x₁)
  have hTR_disj : Disjoint T R := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
  have hTR_union : T ∪ R = F.bin.bundle k := by
    ext c
    simp only [T, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hc; by_cases hlt : c < x₁ <;> [exact Or.inl ⟨hc, hlt⟩; exact Or.inr ⟨hc, hlt⟩]
  have hTR_card : T.card + R.card = (F.bin.bundle k).card := by
    rw [← Finset.card_union_of_disjoint hTR_disj, hTR_union]
  have hTR_cost : F.cost (F.bin.bundle k) = F.cost T + F.cost R := by
    rw [← hTR_union, F.cost_union hTR_disj]
  -- Case 1: `T.card ≥ 2` → `F.cost (B_k) ≥ 2 * F.v x₁ + F.v gmin ≥ F.cost (B_{n-1}) > α`,
  -- contradicting `F.cost (B_k) ≤ α`!
  by_cases hT2 : 2 ≤ T.card
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hT2
    have hrem_ne : ((F.bin.bundle k) \ S).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset (hSsub.trans (Finset.filter_subset _ _)), hScard]; omega)
    obtain ⟨c, hc⟩ := hrem_ne
    have hSc : c ∉ S := (Finset.mem_sdiff.1 hc).2
    have hsub3 : insert c S ⊆ F.bin.bundle k :=
      Finset.insert_subset_iff.2 ⟨(Finset.mem_sdiff.1 hc).1, hSsub.trans (Finset.filter_subset _ _)⟩
    have hcost_S : 2 * F.v x₁ ≤ F.cost S := by
      calc
        2 * F.v x₁ = ∑ _g ∈ S, F.v x₁ := by simp [hScard]
        _ ≤ ∑ g ∈ S, F.v g := Finset.sum_le_sum fun g hg ↦
            F.antitone (Finset.mem_filter.1 (hSsub hg)).2.le
        _ = F.cost S := rfl
    have hcost_k : 2 * F.v x₁ + F.v gmin ≤ F.cost (F.bin.bundle k) := by
      have hm := F.cost_mono hsub3
      rw [F.cost_insert hSc] at hm
      linarith [hmin c]
    linarith [hbin_le k hk]
  -- Case 2: `T.card ≤ 1` → `R.card ≥ 2`, so `F.cost (B_k) > α - F.v x₁ + 2 * F.v gmin`;
  -- adding `F.cost (B_{n-1}) ≥ F.v x₁ + 2 * F.v gmin` cancels `F.v x₁`!
  · have hR2 : 2 ≤ R.card := by omega
    have hT_gt : α - F.v x₁ < F.cost T := by
      have hsk : α < F.cost T + F.v x₁ := F.skip hk x₁ hx1_mem
      linarith
    have hR_ge : 2 * F.v gmin ≤ F.cost R := by
      have h1 : (R.card : ℝ) * F.v gmin ≤ F.cost R := by
        calc
          (R.card : ℝ) * F.v gmin = ∑ _g ∈ R, F.v gmin := by simp
          _ ≤ ∑ g ∈ R, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost R := rfl
      have h2 : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR2
      nlinarith [F.nonneg gmin]
    let others : Finset (Fin n) := (Finset.univ.erase last).erase k
    have hk_er : k ∈ Finset.univ.erase last := Finset.mem_erase.2 ⟨hk.ne, Finset.mem_univ k⟩
    have hcard_others : others.card = n - 2 := by
      rw [Finset.card_erase_of_mem hk_er, Finset.card_erase_of_mem (Finset.mem_univ last),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hothers_ge : ((n - 2 : ℕ) : ℝ) * (α - F.v gmin) ≤
        ∑ j ∈ others, F.cost (F.bin.bundle j) := by
      calc
        ((n - 2 : ℕ) : ℝ) * (α - F.v gmin) = ∑ _j ∈ others, (α - F.v gmin) := by
          rw [Finset.sum_const, hcard_others, nsmul_eq_mul]
        _ ≤ ∑ j ∈ others, F.cost (F.bin.bundle j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjne : j ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hjlt : j < last := Fin.lt_def.2 (by
            have := j.isLt; have : j.val ≠ n - 1 := fun h ↦ hjne (Fin.ext h); dsimp [last]; omega)
          linarith [F.skip_full hjlt hgmin]
    have hsum_split : ∑ j : Fin n, F.cost (F.bin.bundle j) =
        F.cost (F.bin.bundle last) + F.cost (F.bin.bundle k) +
        ∑ j ∈ others, F.cost (F.bin.bundle j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
        ← Finset.add_sum_erase _ _ hk_er, add_assoc]
    have hcast1 : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (n - 2) + 1 = n - 1)
    have hcast2 : (4 : ℝ) - ((n - 2 : ℕ) : ℝ) = ((6 - n : ℕ) : ℝ) := by
      have : (n - 2) + (6 - n) = 4 := by omega
      have h' : ((n - 2 : ℕ) : ℝ) + ((6 - n : ℕ) : ℝ) = 4 := by exact_mod_cast this
      linarith
    have hmul1 : ((n - 2 : ℕ) : ℝ) * α + α = ((n - 1 : ℕ) : ℝ) * α := by
      rw [← hcast1]; ring
    have hmul2 : 4 * F.v gmin - ((n - 2 : ℕ) : ℝ) * F.v gmin = ((6 - n : ℕ) : ℝ) * F.v gmin := by
      rw [← hcast2]; ring
    linarith [F.sum_bins_le]

/-! ### Helper for `slast = 4`: two-item bin inside 3-item optimal bins -/

/-- If `|B_{n-1}| = 4`, every item in `B_0, …, B_{n-2}` is `≥ x₁`, and two distinct items `u, v`
with `u + v > α - xmin` and `u, v ∉ B_{n-1}` lie in 3-item optimal bins `O_1, O_2` (each `≤ 1`),
then `u` and `v` cannot be in the same bin, and placing them in distinct 3-item bins forces
`2 * α - xmin < 2` (i.e. `2 * α - 2 < xmin`), contradicting `α < 2 - 3 * xmin` whenever `α ≥ 8/7`!
-/
theorem RelaxedFFD.pair_in_three_item_opt_false {n m : ℕ} {α : ℝ} (hn : 0 < n) (hα : 8 / 7 ≤ α)
    (F : RelaxedFFD n m α) {gmin : Fin m}
    (hmin : ∀ g : Fin m, F.v gmin ≤ F.v g)
    (hcard4 : (F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).card = 4)
    (hover : α < F.cost (F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (hall_ge_x1 : ∀ c : Fin m, c ∉ F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ →
      F.v ((F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).min' (Finset.card_pos.1 (by omega))) ≤
        F.v c)
    {u v : Fin m} (huv : u ≠ v)
    (hu_not : u ∉ F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hv_not : v ∉ F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (huv_gt : α < F.v u + F.v v + F.v gmin)
    {j₁ j₂ : Fin n} (hu_opt : u ∈ F.opt.bundle j₁) (hv_opt : v ∈ F.opt.bundle j₂)
    (hj₁3 : 3 ≤ (F.opt.bundle j₁).card) (hj₂3 : 3 ≤ (F.opt.bundle j₂).card) :
    False := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  change (F.bin.bundle last).card = 4 at hcard4
  let x₁ : Fin m := (F.bin.bundle last).min' (Finset.card_pos.1 (by omega))
  -- First, any item in a `≥ 3`-item optimal bin has `v ≤ 1 - 2 * xmin`.
  have hle_3bin : ∀ {j : Fin n} {z : Fin m}, z ∈ F.opt.bundle j → 3 ≤ (F.opt.bundle j).card →
      F.v z ≤ 1 - 2 * F.v gmin := by
    intro j z hz hj3
    have her : 2 ≤ ((F.opt.bundle j).erase z).card := by
      rw [Finset.card_erase_of_mem hz]; omega
    have h1 : F.cost (F.opt.bundle j) = F.v z + F.cost ((F.opt.bundle j).erase z) :=
      F.cost_add_erase hz
    have h2 : 2 * F.v gmin ≤ F.cost ((F.opt.bundle j).erase z) := by
      have hle : (((F.opt.bundle j).erase z).card : ℝ) * F.v gmin ≤
          F.cost ((F.opt.bundle j).erase z) := by
        calc
          (((F.opt.bundle j).erase z).card : ℝ) * F.v gmin =
              ∑ _g ∈ (F.opt.bundle j).erase z, F.v gmin := by simp
          _ ≤ ∑ g ∈ (F.opt.bundle j).erase z, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
          _ = F.cost ((F.opt.bundle j).erase z) := rfl
      have hcast : (2 : ℝ) ≤ (((F.opt.bundle j).erase z).card : ℝ) := by exact_mod_cast her
      nlinarith [F.nonneg gmin]
    have hopt : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
    linarith
  have hu_le : F.v u ≤ 1 - 2 * F.v gmin := hle_3bin hu_opt hj₁3
  have hv_le : F.v v ≤ 1 - 2 * F.v gmin := hle_3bin hv_opt hj₂3
  -- `u` and `v` cannot be in the same optimal bin (else `v u + v v + xmin ≤ 1 < α`).
  have hjne : j₁ ≠ j₂ := by
    intro heq; subst heq
    have hrem : ((F.opt.bundle j₁).erase u |>.erase v).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, hv_opt⟩),
        Finset.card_erase_of_mem hu_opt]; omega)
    obtain ⟨w, hw⟩ := hrem
    have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hwv : w ≠ v := Finset.ne_of_mem_erase hw
    have hsub : ({u, v, w} : Finset (Fin m)) ⊆ F.opt.bundle j₁ := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact hu_opt
      · rcases Finset.mem_insert.1 hz' with rfl | hz''
        · exact hv_opt
        · exact (Finset.mem_singleton.1 hz'') ▸
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hle1 : F.v u + F.v v + F.v w ≤ 1 := by
      calc
        F.v u + F.v v + F.v w = F.cost {u, v, w} :=
          (F.cost_triple huv hwu.symm hwv.symm).symm
        _ ≤ F.cost (F.opt.bundle j₁) := F.cost_mono hsub
        _ ≤ 1 := F.opt_le_one j₁
    linarith [hmin w]
  -- `O_{j₁} ∪ O_{j₂}` has `≥ 6` items: `u`, `v`, plus `≥ 4` other items!
  -- Every item outside `B_{n-1}` is `≥ F.v x₁`, which is `≥` EVERY item of `B_{n-1}`!
  -- Hence ANY 4 items of `(O_{j₁} ∪ O_{j₂}) \ {u, v}` sum to `≥ F.cost (B_{n-1}) > α`!
  let U := (F.opt.bundle j₁ ∪ F.opt.bundle j₂) \ {u, v}
  have huv_sub : ({u, v} : Finset (Fin m)) ⊆ F.opt.bundle j₁ ∪ F.opt.bundle j₂ := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact Finset.mem_union_left _ hu_opt
    · rw [Finset.mem_singleton.1 hz']; exact Finset.mem_union_right _ hv_opt
  have hU_card : 4 ≤ U.card := by
    rw [Finset.card_sdiff_of_subset huv_sub,
      Finset.card_union_of_disjoint (F.opt.pairwiseDisjoint hjne), Finset.card_pair huv]
    omega
  -- Split `U` into `U ∩ B_{n-1}` and `U \ B_{n-1}`: replace `B_{n-1} \ U` with elements of `U \
  -- B_{n-1}`
  -- (each `≥ v x₁ ≥` every element of `B_{n-1} \ U`)!
  have hU_ge_last : F.cost (F.bin.bundle last) ≤ F.cost U := by
    let I := U ∩ F.bin.bundle last
    let Uout := U \ F.bin.bundle last
    let Bout := F.bin.bundle last \ U
    have hcard_le : Bout.card ≤ Uout.card := by
      have h1 : Uout.card + I.card = U.card := by
        have := Finset.card_sdiff_add_card_inter U (F.bin.bundle last); omega
      have h2 : Bout.card + I.card = (F.bin.bundle last).card := by
        have := Finset.card_sdiff_add_card_inter (F.bin.bundle last) U
        rw [Finset.inter_comm] at this
        omega
      omega
    have hBout_le : F.cost Bout ≤ (Bout.card : ℝ) * F.v x₁ := by
      calc
        F.cost Bout ≤ ∑ _g ∈ Bout, F.v x₁ :=
          Finset.sum_le_sum fun g hg ↦ F.antitone (Finset.min'_le _ g (Finset.mem_sdiff.1 hg).1)
        _ = (Bout.card : ℝ) * F.v x₁ := by simp
    have hUout_ge : (Uout.card : ℝ) * F.v x₁ ≤ F.cost Uout := by
      calc
        (Uout.card : ℝ) * F.v x₁ = ∑ _g ∈ Uout, F.v x₁ := by simp
        _ ≤ ∑ g ∈ Uout, F.v g := Finset.sum_le_sum fun g hg ↦ hall_ge_x1 g (Finset.mem_sdiff.1 hg).2
        _ = F.cost Uout := rfl
    have hU_split : F.cost U = F.cost Uout + F.cost I := by
      dsimp only [Uout, I]
      rw [← F.cost_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hB_split : F.cost (F.bin.bundle last) = F.cost Bout + F.cost I := by
      dsimp only [Bout, I]
      rw [← F.cost_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_left),
        Finset.inter_comm (s₁ := U), Finset.sdiff_union_inter]
    have hcard_cast : (Bout.card : ℝ) ≤ (Uout.card : ℝ) := by exact_mod_cast hcard_le
    have hx1_nn : 0 ≤ F.v x₁ := F.nonneg x₁
    nlinarith
  have hsum_O12 : F.v u + F.v v + F.cost U ≤ 2 := by
    have h1 : F.cost (F.opt.bundle j₁ ∪ F.opt.bundle j₂) = F.cost U + F.cost {u, v} := by
      rw [← F.cost_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset huv_sub]
    rw [F.cost_union (F.opt.pairwiseDisjoint hjne)] at h1
    have h2 : F.cost {u, v} = F.v u + F.v v := F.cost_pair huv
    have hopt1 : F.cost (F.opt.bundle j₁) ≤ 1 := F.opt_le_one j₁
    have hopt2 : F.cost (F.opt.bundle j₂) ≤ 1 := F.opt_le_one j₂
    linarith
  linarith


end Papers.arxiv_2510_10698
