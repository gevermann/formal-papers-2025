module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.WidthReductionCore
public import Papers.arxiv_2506_01832.WidthReductionSbpnfp
public import Papers.arxiv_2506_01832.WidthReductionIter
import Cslib.Probability.StatisticalDistance
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clean block grouping, base junta PRG, and geometric width growth (Section 6.2 helpers)

This module provides the three building blocks for the iterated width-reduction theorem
(`thm_reduction` in `WidthReduction.lean`):
1. `BlockProduct.exists_groupBlocksClean`: greedy grouping of blocks into batches of size at most
   `b ≥ 1` that stops whenever a block has a non-constant interleaved `spillAfter` factor,
   preserving `B.eval` and `B.spillDepCount` on arbitrary (possibly non-commutative) groups `G`,
   and bounding the grouped length by `ℓ / b + 1 + B.spillDepCount`.
2. `fools_junta_rep`: base-case almost `k`-wise independent PRG for small total variable count
   in representation operator norm.
3. `iter_grow_width_rep`: geometric width growth chaining `thm_one_iter_rep` along
   `wStep w₀ (t + 1) = (3 * wStep w₀ t) / 2` with `Nat.find` minimality (linear target width and
   bounded spill-dependency overhead `4 * (L / (2 * w₀))`).
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Section 1: Clean greedy block grouping respecting `spillDepCount` -/

/-- Every spill-free `(ℓ, w, 0)`-block product has `spillDepCount = 0`. -/
theorem BlockProduct.spillDepCount_eq_zero_of_zero {n ℓ w : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w 0 G) : B.spillDepCount = 0 := by
  classical
  simp only [BlockProduct.spillDepCount_eq_card]
  refine Finset.card_eq_zero.mpr
    ((@Finset.filter_eq_empty_iff _ _ (Classical.decPred _) _).mpr fun i _ => ?_)
  push Not
  intro a b
  have hsub : Subsingleton (B.spill → Bool) := by
    have hempty : B.spill = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp B.card_spill)
    refine ⟨fun u v => funext fun ⟨j, hj⟩ => ?_⟩
    rw [hempty] at hj
    exact absurd hj (Finset.notMem_empty j)
  rw [Subsingleton.elim a b]

/-- Greedy batch length starting at index `s` with cap `c`: stops immediately after any index
where `isSp` holds so that all internal indices of the batch have `isSp = false`. -/
private def stepLen (isSp : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | c + 2 => if isSp s then 1 else 1 + stepLen isSp (s + 1) (c + 1)

private lemma stepLen_pos (isSp : ℕ → Bool) (s c : ℕ) (hc : 1 ≤ c) :
    1 ≤ stepLen isSp s c := by
  cases c with
  | zero => omega
  | succ c' =>
    cases c' with
    | zero => simp [stepLen]
    | succ c'' => simp only [stepLen]; split_ifs <;> omega

private lemma stepLen_le (isSp : ℕ → Bool) (s c : ℕ) :
    stepLen isSp s c ≤ c := by
  induction c generalizing s with
  | zero => simp [stepLen]
  | succ c' ih =>
    cases c' with
    | zero => simp [stepLen]
    | succ c'' =>
      simp only [stepLen]
      split_ifs
      · omega
      · have := ih (s + 1); omega

private lemma stepLen_internal_false (isSp : ℕ → Bool) (s c t : ℕ)
    (ht : t + 1 < stepLen isSp s c) : isSp (s + t) = false := by
  induction c generalizing s t with
  | zero => simp [stepLen] at ht
  | succ c' ih =>
    cases c' with
    | zero => simp [stepLen] at ht
    | succ c'' =>
      simp only [stepLen] at ht
      split_ifs at ht with hs
      · omega
      · cases t with
        | zero => simpa using Bool.eq_false_iff.mpr hs
        | succ t' =>
          have h1 := ih (s + 1) t' (by omega)
          rwa [Nat.add_assoc, Nat.add_comm 1 t'] at h1

private lemma stepLen_early_true (isSp : ℕ → Bool) (s c : ℕ)
    (hlt : stepLen isSp s c < c) : isSp (s + stepLen isSp s c - 1) = true := by
  induction c generalizing s with
  | zero => simp [stepLen] at hlt
  | succ c' ih =>
    cases c' with
    | zero => simp [stepLen] at hlt
    | succ c'' =>
      simp only [stepLen] at hlt ⊢
      split_ifs at hlt ⊢ with hs
      · simpa using hs
      · have hpos := stepLen_pos isSp (s + 1) (c'' + 1) (by omega)
        have ih' := ih (s + 1) (by omega)
        have heq : s + (1 + stepLen isSp (s + 1) (c'' + 1)) - 1 =
            s + 1 + stepLen isSp (s + 1) (c'' + 1) - 1 := by omega
        rwa [heq]

/-- Partition `[s, ℓ)` into greedy clean batches `(s', k')` of length `1 ≤ k' ≤ b` such that
every internal index `s' + t` (`t + 1 < k'`) satisfies `isSp (s' + t) = false`. -/
private def cleanGroups (isSp : ℕ → Bool) (ℓ b : ℕ) (hb : 1 ≤ b) (s : ℕ) : List (ℕ × ℕ) :=
  if _ : s < ℓ then
    let k := stepLen isSp s (min b (ℓ - s))
    (s, k) :: cleanGroups isSp ℓ b hb (s + k)
  else
    []
termination_by ℓ - s
decreasing_by
  have hk : 1 ≤ stepLen isSp s (min b (ℓ - s)) :=
    stepLen_pos isSp s (min b (ℓ - s)) (le_min hb (by omega))
  omega

private lemma cleanGroups_bounds (isSp : ℕ → Bool) (ℓ b : ℕ) (hb : 1 ≤ b) (s : ℕ) :
    ∀ p ∈ cleanGroups isSp ℓ b hb s,
      s ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ b ∧ p.1 + p.2 ≤ ℓ ∧
      ∀ t, t + 1 < p.2 → isSp (p.1 + t) = false := by
  induction hd : ℓ - s using Nat.strong_induction_on generalizing s with
  | _ d ih =>
    rw [cleanGroups]
    split_ifs with hlt
    · set k := stepLen isSp s (min b (ℓ - s))
      have hk_pos : 1 ≤ k := stepLen_pos isSp s _ (le_min hb (by omega))
      have hk_le : k ≤ min b (ℓ - s) := stepLen_le isSp s _
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_tail
      · refine ⟨le_rfl, hk_pos, hk_le.trans (min_le_left _ _), ?_, fun t ht =>
          stepLen_internal_false isSp s _ t ht⟩
        have := hk_le.trans (min_le_right _ _); omega
      · have hsub := ih (ℓ - (s + k)) (by omega) (s + k) rfl p hp_tail
        exact ⟨by omega, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩
    · intro p hp; simp at hp

private lemma cleanGroups_pairwise (isSp : ℕ → Bool) (ℓ b : ℕ) (hb : 1 ≤ b) (s : ℕ) :
    (cleanGroups isSp ℓ b hb s).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  induction hd : ℓ - s using Nat.strong_induction_on generalizing s with
  | _ d ih =>
    rw [cleanGroups]
    split_ifs with hlt
    · set k := stepLen isSp s (min b (ℓ - s))
      have hk_pos : 1 ≤ k := stepLen_pos isSp s _ (le_min hb (by omega))
      refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih (ℓ - (s + k)) (by omega) (s + k) rfl⟩
      exact (cleanGroups_bounds isSp ℓ b hb (s + k) q hq).1
    · exact List.Pairwise.nil

private lemma cleanGroups_flatMap (isSp : ℕ → Bool) (ℓ b : ℕ) (hb : 1 ≤ b) (s : ℕ) :
    (cleanGroups isSp ℓ b hb s).flatMap (fun p => (List.range p.2).map (p.1 + ·)) =
      (List.range (ℓ - s)).map (s + ·) := by
  induction hd : ℓ - s using Nat.strong_induction_on generalizing s with
  | _ d ih =>
    rw [cleanGroups]
    split_ifs with hlt
    · set k := stepLen isSp s (min b (ℓ - s))
      have hk_pos : 1 ≤ k := stepLen_pos isSp s _ (le_min hb (by omega))
      have hk_le : k ≤ ℓ - s := (stepLen_le isSp s _).trans (min_le_right _ _)
      rw [List.flatMap_cons, ih (ℓ - (s + k)) (by omega) (s + k) rfl]
      have hsplit : d = k + (ℓ - (s + k)) := by omega
      rw [hsplit, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp [Function.comp_apply, Nat.add_assoc]
    · have h0 : d = 0 := by omega
      simp [h0]

private lemma cleanGroups_length_le (isSp : ℕ → Bool) (ℓ b : ℕ) (hb : 1 ≤ b) (s : ℕ) :
    (cleanGroups isSp ℓ b hb s).length ≤
      (ℓ - s) / b + 1 + ((Finset.Ico s ℓ).filter (fun i => isSp i = true)).card := by
  induction hd : ℓ - s using Nat.strong_induction_on generalizing s with
  | _ d ih =>
    rw [cleanGroups]
    split_ifs with hlt
    · set c := min b (ℓ - s)
      set k := stepLen isSp s c
      have hk_pos : 1 ≤ k := stepLen_pos isSp s c (le_min hb (by omega))
      have hk_le_c : k ≤ c := stepLen_le isSp s c
      have hk_le_rem : k ≤ ℓ - s := hk_le_c.trans (min_le_right _ _)
      have hk_le_b : k ≤ b := hk_le_c.trans (min_le_left _ _)
      rw [List.length_cons]
      by_cases hend : s + k = ℓ
      · have hnil : cleanGroups isSp ℓ b hb (s + k) = [] := by
          rw [cleanGroups]; split_ifs
          · omega
          · rfl
        rw [hnil, List.length_nil]
        exact le_trans (Nat.le_add_left 1 (d / b)) (Nat.le_add_right _ _)
      · have hih := ih (ℓ - (s + k)) (by omega) (s + k) rfl
        by_cases hfull : k = b
        · have hdiv : (ℓ - (s + b)) / b + 1 = d / b := by
            have hrem : d = (ℓ - (s + b)) + b := by omega
            rw [hrem, Nat.add_div_right _ (by omega)]
          have hsub : (Finset.Ico (s + k) ℓ).filter (fun i => isSp i = true) ⊆
              (Finset.Ico s ℓ).filter (fun i => isSp i = true) := by
            intro i hi
            rw [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
            exact ⟨⟨by omega, hi.1.2⟩, hi.2⟩
          have hcard := Finset.card_le_card hsub
          rw [hfull] at hih hcard ⊢
          omega
        · have hk_lt_c : k < c := by
            dsimp only [c]; exact lt_min (by omega) (by omega)
          have htrue : isSp (s + k - 1) = true := stepLen_early_true isSp s c hk_lt_c
          have hmem : s + k - 1 ∈ (Finset.Ico s ℓ).filter (fun i => isSp i = true) := by
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by omega, by omega⟩, htrue⟩
          have hnotmem : s + k - 1 ∉ (Finset.Ico (s + k) ℓ).filter (fun i => isSp i = true) := by
            rw [Finset.mem_filter, Finset.mem_Ico]
            omega
          have hsub : insert (s + k - 1) ((Finset.Ico (s + k) ℓ).filter (fun i => isSp i = true)) ⊆
              (Finset.Ico s ℓ).filter (fun i => isSp i = true) := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hmem
            · rw [Finset.mem_filter, Finset.mem_Ico] at hi' ⊢
              exact ⟨⟨by omega, hi'.1.2⟩, hi'.2⟩
          have hcard : ((Finset.Ico (s + k) ℓ).filter (fun i => isSp i = true)).card + 1 ≤
              ((Finset.Ico s ℓ).filter (fun i => isSp i = true)).card := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hnotmem] at this
          have hdiv : (ℓ - (s + k)) / b ≤ d / b := Nat.div_le_div_right (by omega)
          omega
    · simp

/-- Greedy grouping of an `(ℓ, w, q)`-block product `B` into batches of size at most `b ≥ 1`
respecting non-constant interleaved `spillAfter` factors. Preserves `B.eval` and
`B.spillDepCount` on arbitrary (possibly non-commutative) groups `G`, and reduces the number of
blocks to `ℓ' ≤ ℓ / b + 1 + B.spillDepCount`. -/
theorem BlockProduct.exists_groupBlocksClean {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (b : ℕ) (hb : 1 ≤ b) :
    ∃ (ℓ' : ℕ) (B' : BlockProduct n ℓ' (b * w) q G),
      ℓ' ≤ ℓ / b + 1 + B.spillDepCount ∧
      B'.spillDepCount ≤ B.spillDepCount ∧
      ∀ x : BitString n, B'.eval x = B.eval x := by
  classical
  let isSp : ℕ → Bool := fun i =>
    if h : i < ℓ then
      decide (∃ a a' : B.spill → Bool, B.spillAfter ⟨i, h⟩ a ≠ B.spillAfter ⟨i, h⟩ a')
    else false
  obtain ⟨groups, hgroups_eq⟩ : ∃ g, g = cleanGroups isSp ℓ b hb 0 := ⟨_, rfl⟩
  have hgb := hgroups_eq ▸ cleanGroups_bounds isSp ℓ b hb 0
  have hgpw := hgroups_eq ▸ cleanGroups_pairwise isSp ℓ b hb 0
  have hgflat := hgroups_eq ▸ cleanGroups_flatMap isSp ℓ b hb 0
  have hglen := hgroups_eq ▸ cleanGroups_length_le isSp ℓ b hb 0
  have hsp_eq : ((Finset.Ico 0 ℓ).filter (fun i => isSp i = true)).card = B.spillDepCount := by
    simp only [BlockProduct.spillDepCount_eq_card]
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2⟩)
      (fun i hi => ?_) (fun i₁ _ i₂ _ h => by simpa using congrArg Fin.val h) (fun j hj => ?_)
    · rw [Finset.mem_filter] at hi
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : i < ℓ := (Finset.mem_Ico.mp hi.1).2
      have hdec := hi.2
      simp only [isSp, hlt, ↓reduceDIte, decide_eq_true_eq] at hdec
      exact hdec
    · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hj
      refine ⟨j.1, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.zero_le _, j.2⟩, ?_⟩
      simp only [isSp, j.2, ↓reduceDIte, decide_eq_true_eq]
      exact hj.2
  let grpBlocks (r : Fin groups.length) : Finset (Fin n) :=
    let p := groups[r.1]
    (Finset.range p.2).biUnion fun t =>
      if h : p.1 + t < ℓ then B.blocks ⟨p.1 + t, h⟩ else ∅
  have hgrp_card : ∀ r : Fin groups.length, (grpBlocks r).card ≤ b * w := by
    intro r
    have hp := hgb groups[r.1] (List.getElem_mem r.2)
    calc (grpBlocks r).card
        ≤ ∑ t ∈ Finset.range groups[r.1].2,
            (if h : groups[r.1].1 + t < ℓ then B.blocks ⟨groups[r.1].1 + t, h⟩ else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.range groups[r.1].2, w := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · exact B.card_blocks _
          · simp
      _ = groups[r.1].2 * w := by simp
      _ ≤ b * w := Nat.mul_le_mul_right w hp.2.2.1
  have hgrp_disj_spill : ∀ r : Fin groups.length, Disjoint B.spill (grpBlocks r) := by
    intro r
    refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
    rcases Finset.mem_biUnion.mp hj2 with ⟨t, _, hjt⟩
    split_ifs at hjt with hlt
    · exact Finset.disjoint_left.mp (B.disjoint_spill ⟨groups[r.1].1 + t, hlt⟩) hj1 hjt
    · exact Finset.notMem_empty j hjt
  have hgrp_pw : Pairwise fun r₁ r₂ : Fin groups.length =>
      Disjoint (grpBlocks r₁) (grpBlocks r₂) := by
    intro r₁ r₂ hne
    have hlt_ord : ∀ a b : Fin groups.length, a < b → Disjoint (grpBlocks a) (grpBlocks b) := by
      intro a b hab
      have hle : groups[a.1].1 + groups[a.1].2 ≤ groups[b.1].1 :=
        List.pairwise_iff_getElem.mp hgpw a.1 b.1 a.2 b.2 hab
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      rcases Finset.mem_biUnion.mp hj1 with ⟨t₁, ht₁, hjt₁⟩
      rcases Finset.mem_biUnion.mp hj2 with ⟨t₂, ht₂, hjt₂⟩
      rw [Finset.mem_range] at ht₁ ht₂
      split_ifs at hjt₁ with h1
      · split_ifs at hjt₂ with h2
        · exact Finset.disjoint_left.mp (B.pairwise_disjoint (by
            intro heq
            have hv : groups[a.1].1 + t₁ = groups[b.1].1 + t₂ := congrArg Fin.val heq
            omega)) hjt₁ hjt₂
        · exact Finset.notMem_empty j hjt₂
      · exact Finset.notMem_empty j hjt₁
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_ord r₁ r₂ hlt
    · exact (hlt_ord r₂ r₁ hgt).symm
  let grpBlockFn (r : Fin groups.length) (u : grpBlocks r → Bool) : G :=
    let p := groups[r.1]
    ((List.range p.2).map fun t =>
      if ht : t < p.2 then
        if h : p.1 + t < ℓ then
          let blk := B.blockFn ⟨p.1 + t, h⟩ (fun j =>
            u ⟨j.1, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, by
              split_ifs
              · exact j.2
              · exact absurd h ‹_›⟩⟩)
          if t + 1 < p.2 then blk * B.spillAfter ⟨p.1 + t, h⟩ (fun _ => false) else blk
        else 1
      else 1).prod
  let grpSpillAfter (r : Fin groups.length) (a : B.spill → Bool) : G :=
    let p := groups[r.1]
    if h : p.1 + p.2 - 1 < ℓ then B.spillAfter ⟨p.1 + p.2 - 1, h⟩ a else 1
  let B' : BlockProduct n groups.length (b * w) q G :=
    { spill := B.spill
      blocks := grpBlocks
      card_spill := B.card_spill
      card_blocks := hgrp_card
      disjoint_spill := hgrp_disj_spill
      pairwise_disjoint := hgrp_pw
      spillPrefix := B.spillPrefix
      blockFn := grpBlockFn
      spillAfter := grpSpillAfter }
  refine ⟨groups.length, B', ?_, ?_, ?_⟩
  · rw [Nat.sub_zero, hsp_eq] at hglen
    exact hglen
  · -- `B'.spillDepCount ≤ B.spillDepCount` via strictly increasing group endpoints.
    simp only [BlockProduct.spillDepCount_eq_card]
    let ep (r : Fin groups.length) : Fin ℓ :=
      let p := groups[r.1]
      have hp := hgb p (List.getElem_mem r.2)
      ⟨p.1 + p.2 - 1, by omega⟩
    have hep_strict : StrictMono ep := by
      intro r₁ r₂ hlt
      have hle : groups[r₁.1].1 + groups[r₁.1].2 ≤ groups[r₂.1].1 :=
        List.pairwise_iff_getElem.mp hgpw r₁.1 r₂.1 r₁.2 r₂.2 hlt
      have hp1 := hgb groups[r₁.1] (List.getElem_mem r₁.2)
      have hp2 := hgb groups[r₂.1] (List.getElem_mem r₂.2)
      change groups[r₁.1].1 + groups[r₁.1].2 - 1 < groups[r₂.1].1 + groups[r₂.1].2 - 1
      omega
    refine Finset.card_le_card_of_injOn ep (fun r hr => ?_)
      (fun r₁ _ r₂ _ h => hep_strict.injective h)
    rw [Finset.mem_coe, @Finset.mem_filter _ _ (Classical.decPred _)] at hr
    rw [Finset.mem_coe, @Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hr.2 with ⟨a, a', hne⟩
    have hp := hgb groups[r.1] (List.getElem_mem r.2)
    have hlt : groups[r.1].1 + groups[r.1].2 - 1 < ℓ := by omega
    refine ⟨a, a', ?_⟩
    simpa only [B', grpSpillAfter, hlt, ↓reduceDIte] using hne
  · -- `B'.eval x = B.eval x` for every `x : BitString n`.
    intro x
    let term (i : ℕ) : G :=
      if h : i < ℓ then
        B.blockFn ⟨i, h⟩ ((B.blocks ⟨i, h⟩).restrict x) * B.spillAfter ⟨i, h⟩ (B.spill.restrict x)
      else 1
    have hfactor : ∀ r : Fin groups.length,
        B'.blockFn r ((B'.blocks r).restrict x) * B'.spillAfter r (B'.spill.restrict x) =
        (((List.range groups[r.1].2).map (groups[r.1].1 + ·)).map term).prod := by
      intro r
      have hp := hgb groups[r.1] (List.getElem_mem r.2)
      have hk1 : 1 ≤ groups[r.1].2 := hp.2.1
      have hsplit_r : List.range groups[r.1].2 =
          List.range (groups[r.1].2 - 1) ++ [groups[r.1].2 - 1] := by
        conv_lhs => rw [show groups[r.1].2 = (groups[r.1].2 - 1) + 1 by omega, List.range_succ]
      change grpBlockFn r ((grpBlocks r).restrict x) * grpSpillAfter r (B.spill.restrict x) = _
      dsimp only [grpBlockFn, grpSpillAfter]
      rw [hsplit_r, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        List.map_append, List.map_singleton, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, mul_assoc]
      congr 1
      · congr 1
        rw [List.map_map]
        refine List.map_congr_left fun t ht => ?_
        rw [List.mem_range] at ht
        have ht_lt : t < groups[r.1].2 := by omega
        have ht_in : t + 1 < groups[r.1].2 := by omega
        have hlt_i : groups[r.1].1 + t < ℓ := by omega
        have hfalse : isSp (groups[r.1].1 + t) = false := hp.2.2.2.2 t ht_in
        have hconst : B.spillAfter ⟨groups[r.1].1 + t, hlt_i⟩ (fun _ => false) =
            B.spillAfter ⟨groups[r.1].1 + t, hlt_i⟩ (B.spill.restrict x) := by
          by_contra hne
          have htrue : isSp (groups[r.1].1 + t) = true := by
            simp only [isSp, hlt_i, ↓reduceDIte, decide_eq_true_eq]
            exact ⟨fun _ => false, B.spill.restrict x, hne⟩
          rw [hfalse] at htrue; exact Bool.false_ne_true htrue
        dsimp only [Function.comp_apply, term]
        split_ifs
        · rw [hconst]; rfl
        all_goals omega
      · have hlt_i : groups[r.1].1 + (groups[r.1].2 - 1) < ℓ := by omega
        have heq_idx : groups[r.1].1 + groups[r.1].2 - 1 = groups[r.1].1 + (groups[r.1].2 - 1) := by
          omega
        dsimp only [term]
        split_ifs
        · omega
        · have hlt_ep : groups[r.1].1 + groups[r.1].2 - 1 < ℓ := by omega
          simp only [hlt_ep, ↓reduceDIte]
          exact congrArg₂ (· * ·) rfl
            (congrFun (congrArg B.spillAfter (Fin.ext heq_idx)) (B.spill.restrict x))
        all_goals omega
    simp only [BlockProduct.eval_eq_prod]
    dsimp only [B']
    congr 1
    have h1 : ((List.finRange groups.length).map fun r =>
        B'.blockFn r ((B'.blocks r).restrict x) * B'.spillAfter r (B'.spill.restrict x)).prod =
        ((List.finRange groups.length).map fun r =>
          (((List.range groups[r.1].2).map (groups[r.1].1 + ·)).map term).prod).prod := by
      congr 1; exact List.map_congr_left fun r _ => hfactor r
    rw [h1]
    have h2 : ((List.finRange groups.length).map fun r =>
        (((List.range groups[r.1].2).map (groups[r.1].1 + ·)).map term).prod) =
        (groups.map fun p => (((List.range p.2).map (p.1 + ·)).map term).prod) := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_finRange]) fun i _ _ => ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    rw [h2]
    have hprod_flat : ∀ (L : List (ℕ × ℕ)),
        (L.map fun p => (((List.range p.2).map (p.1 + ·)).map term).prod).prod =
        ((L.flatMap fun p => (List.range p.2).map (p.1 + ·)).map term).prod := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih =>
        rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append, ih]
    rw [hprod_flat groups, hgflat]
    simp only [Nat.sub_zero, Nat.zero_add, List.map_id']
    congr 1
    have hfr : List.range ℓ = (List.finRange ℓ).map Fin.val := by
      refine List.ext_getElem
        (by simp only [List.length_range, List.length_map, List.length_finRange])
        fun i _ _ => by simp only [List.getElem_range, List.getElem_map, List.getElem_finRange,
          Fin.val_cast]
    rw [hfr, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, term, i.2, ↓reduceDIte]

/-! ### Section 2: Base-case junta generator in representation norm -/

/-- Restriction of `uniformBits n` to any subset `S : Finset (Fin n)` is uniform on `S → Bool`. -/
private lemma uniformBits_map_restrict (n : ℕ) (S : Finset (Fin n)) :
    (uniformBits n).map S.restrict = PMF.uniformOfFintype (S → Bool) := by
  classical
  ext u
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_bool,
    Fintype.card_fin, Fintype.card_coe, eq_comm (a := u)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : BitString n => S.restrict x = u).card =
      2 ^ (n - S.card) := by
    let e : {x : BitString n // S.restrict x = u} ≃
        (({i : Fin n | i ∉ S} : Finset _) → Bool) :=
      { toFun := fun x i => x.1 i.1
        invFun := fun v =>
          ⟨fun i => if h : i ∈ S then u ⟨i, h⟩
              else v ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
            by funext i; simp [i.2]⟩
        left_inv := fun ⟨x, hx⟩ => by
          ext i
          by_cases h : i ∈ S
          · simp [h, ← hx]
          · simp [h]
        right_inv := fun v => by
          funext ⟨i, hi⟩
          have hnot : i ∉ S := (Finset.mem_filter.mp hi).2
          simp [hnot] }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    have hcompl : (Finset.univ.filter fun i : Fin n => i ∉ S).card = n - S.card := by
      have hdisj : Disjoint S (Finset.univ.filter fun i : Fin n => i ∉ S) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_filter.mp hi2).2 hi1
      have hunion : S ∪ Finset.univ.filter (fun i : Fin n => i ∉ S) = Finset.univ := by
        ext i; simp [em]
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      omega
    rwa [hcompl] at h1
  rw [hcard]
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpow : (2 : ENNReal) ^ n = (2 : ENNReal) ^ (n - S.card) * (2 : ENNReal) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  push_cast
  rw [hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- Base-case junta generator: an explicit `(ε / 2)`-almost `(ℓ * w + q)`-wise independent PRG
`ε`-fools every `(ℓ', w, q)`-block product with `ℓ' ≤ ℓ` (for any `s_max`) in representation
operator norm, with seed length `O(ℓ * w + q + log(1 / ε) + log log n)`. -/
theorem fools_junta_rep {G : Type*} [Group G] [Finite G]
    (n ℓ w q s_max : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (s : ℕ) (P : BitString s → BitString n),
      s ≤ 3 * (ℓ * w + q) + 2 * Nat.clog 2 (Nat.ceil (2 / ε) + 1) +
        2 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 14 ∧
      FoolsBlockProductsRepBounded ℓ w q s_max G (genDist P) ε := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let K : ℕ := ℓ * w + q
  let d : ℕ := max 1 (Nat.clog 2 (n + 1))
  let r : ℕ := max 1 ((K + 1) / 2 + Nat.clog 2 (K * d + 1) +
    Nat.clog 2 (Nat.ceil (1 / (ε / 2)) + 1) + 1)
  obtain ⟨g, hg⟩ := exists_almostKWiseIndep_generator n K (δ := ε / 2) (half_pos hε0)
  refine ⟨2 * r, g, ?_, ?_⟩
  · have h1 : 1 / (ε / 2) = 2 / ε := by field_simp
    have hkd : Nat.clog 2 (K * d + 1) ≤ K + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 2 := by
      have hd_le : d ≤ Nat.clog 2 (n + 2) + 2 := by
        have := Nat.clog_mono_right 2 (show n + 1 ≤ n + 2 by omega)
        dsimp only [d]; omega
      have hK_pow : K + 1 ≤ 2 ^ K := by
        induction K with
        | zero => simp
        | succ k ih =>
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          rw [pow_succ]; omega
      have hd_pow : d ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (n + 2) + 2) :=
        hd_le.trans (Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.clog 2 (n + 2) + 2))
      have hmul : K * d + 1 ≤ 2 ^ (K + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 2) := by
        calc K * d + 1 ≤ (K + 1) * d + d := by nlinarith [show 1 ≤ d from le_max_left _ _]
          _ = (K + 2) * d := by ring
          _ ≤ (2 * (K + 1)) * d := Nat.mul_le_mul_right d (by omega)
          _ ≤ (2 * 2 ^ K) * 2 ^ Nat.clog 2 (Nat.clog 2 (n + 2) + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK_pow) hd_pow
          _ = 2 ^ (K + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) := by
              rw [pow_add, pow_add, pow_one]; ring
          _ ≤ 2 ^ (K + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hmul
    dsimp only [r]
    rw [h1]
    omega
  · let _ : TopologicalSpace G := ⊥
    intro c ℓ' B hℓ' _
    let S : Finset (Fin n) := B.spill ∪ Finset.univ.biUnion B.blocks
    have hS_card : S.card ≤ K := by
      calc S.card ≤ B.spill.card + (Finset.univ.biUnion B.blocks).card := Finset.card_union_le _ _
        _ ≤ q + ∑ i : Fin ℓ', (B.blocks i).card :=
            Nat.add_le_add B.card_spill Finset.card_biUnion_le
        _ ≤ q + ∑ _i : Fin ℓ', w :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ => B.card_blocks i) _
        _ = q + ℓ' * w := by simp
        _ ≤ q + ℓ * w := Nat.add_le_add_left (Nat.mul_le_mul_right w hℓ') _
        _ = K := by dsimp only [K]; omega
    let evalS (u : S → Bool) : G :=
      let x : BitString n := fun j => if h : j ∈ S then u ⟨j, h⟩ else false
      B.eval x
    have heval_eq : B.eval = evalS ∘ S.restrict := by
      funext x
      simp only [Function.comp_apply, evalS, BlockProduct.eval_eq_prod]
      have hsp : B.spill.restrict x =
          B.spill.restrict (fun j => if h : j ∈ S then S.restrict x ⟨j, h⟩ else false) := by
        funext ⟨j, hj⟩
        have hjS : j ∈ S := Finset.mem_union_left _ hj
        simp [Finset.restrict, hjS]
      have hbl : ∀ i : Fin ℓ', (B.blocks i).restrict x =
          (B.blocks i).restrict (fun j => if h : j ∈ S then S.restrict x ⟨j, h⟩ else false) := by
        intro i; funext ⟨j, hj⟩
        have hjS : j ∈ S :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
        simp [Finset.restrict, hjS]
      rw [hsp]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      rw [hbl i]
    have hdist : dist ((genDist g).map B.eval) ((uniformBits n).map B.eval) ≤ ε / 2 := by
      rw [heval_eq, ← PMF.map_comp, ← PMF.map_comp]
      calc dist (((genDist g).map S.restrict).map evalS)
              (((uniformBits n).map S.restrict).map evalS)
          ≤ dist ((genDist g).map S.restrict) ((uniformBits n).map S.restrict) :=
            Cslib.Probability.PMF.dist_map_le _ _ evalS
        _ = dist ((genDist g).map S.restrict) (PMF.uniformOfFintype (S → Bool)) := by
            rw [uniformBits_map_restrict]
        _ ≤ ε / 2 := hg S hS_card
    exact (norm_matrixExpect_sub_le_two_mul_dist' c (genDist g) (uniformBits n) B.eval).trans
      (by linarith)

/-! ### Section 3: Geometric width growth via `thm_one_iter_rep` -/

/-- Geometric width sequence `wStep w₀ 0 = w₀`, `wStep w₀ (t + 1) = (3 * wStep w₀ t) / 2`. -/
private def wStep (w₀ : ℕ) : ℕ → ℕ
  | 0 => w₀
  | t + 1 => (3 * wStep w₀ t) / 2

private lemma wStep_ge_base {w₀ : ℕ} (hw : 12 ≤ w₀) (t : ℕ) : w₀ ≤ wStep w₀ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => simp only [wStep]; omega

private lemma wStep_mono {w₀ : ℕ} (hw : 12 ≤ w₀) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    wStep w₀ t₁ ≤ wStep w₀ t₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hb := wStep_ge_base hw m
    simp only [wStep]; omega

private lemma wStep_succ_mul_two (w₀ t : ℕ) : 2 * wStep w₀ (t + 1) ≤ 3 * wStep w₀ t := by
  simp only [wStep]; omega

private lemma wStep_add_two_ge_two_mul {w₀ : ℕ} (hw : 12 ≤ w₀) (t : ℕ) :
    2 * wStep w₀ t ≤ wStep w₀ (t + 2) := by
  have hb := wStep_ge_base hw t
  simp only [wStep]; omega

private lemma two_pow_mul_le_wStep {w₀ : ℕ} (hw : 12 ≤ w₀) (d : ℕ) :
    2 ^ d * w₀ ≤ wStep w₀ (2 * d) := by
  induction d with
  | zero => simp [wStep]
  | succ d ih =>
    have hstep := wStep_add_two_ge_two_mul hw (2 * d)
    have hmul : 2 ^ (d + 1) * w₀ = 2 * (2 ^ d * w₀) := by rw [pow_succ]; ring
    rw [hmul, show 2 * (d + 1) = 2 * d + 2 by omega]
    exact (Nat.mul_le_mul_left 2 ih).trans hstep

private lemma sum_div_two_pow_le (A K : ℕ) :
    ∑ k ∈ Finset.range K, A / 2 ^ k ≤ 2 * A := by
  induction K generalizing A with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hshift : ∑ k ∈ Finset.range K, A / 2 ^ (k + 1) =
        ∑ k ∈ Finset.range K, (A / 2) / 2 ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift]
    have h := ih (A / 2)
    omega

private lemma sum_div_wStep_le {w₀ : ℕ} (hw : 12 ≤ w₀) (L t : ℕ) :
    ∑ j ∈ Finset.range t, L / (2 * wStep w₀ j) ≤ 4 * (L / (2 * w₀)) := by
  have hpair : ∑ j ∈ Finset.range (2 * t), L / (2 * wStep w₀ j) =
      ∑ k ∈ Finset.range t, (L / (2 * wStep w₀ (2 * k)) + L / (2 * wStep w₀ (2 * k + 1))) := by
    induction t with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, add_assoc]
  have hle_dbl : ∑ j ∈ Finset.range t, L / (2 * wStep w₀ j) ≤
      ∑ j ∈ Finset.range (2 * t), L / (2 * wStep w₀ j) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hterm : ∀ k : ℕ, L / (2 * wStep w₀ (2 * k)) + L / (2 * wStep w₀ (2 * k + 1)) ≤
      2 * ((L / (2 * w₀)) / 2 ^ k) := by
    intro k
    have hpow : 2 * w₀ * 2 ^ k ≤ 2 * wStep w₀ (2 * k) := by
      have := two_pow_mul_le_wStep hw k
      nlinarith
    have hpos : 0 < 2 * w₀ * 2 ^ k := Nat.mul_pos (by omega) (pow_pos (by norm_num) k)
    have h1 : L / (2 * wStep w₀ (2 * k)) ≤ (L / (2 * w₀)) / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left hpow hpos
    have h2 : L / (2 * wStep w₀ (2 * k + 1)) ≤ L / (2 * wStep w₀ (2 * k)) := by
      refine Nat.div_le_div_left (Nat.mul_le_mul_left 2 (wStep_mono hw (Nat.le_succ _))) ?_
      have := wStep_ge_base hw (2 * k); omega
    omega
  calc ∑ j ∈ Finset.range t, L / (2 * wStep w₀ j)
      ≤ ∑ k ∈ Finset.range t, (L / (2 * wStep w₀ (2 * k)) + L / (2 * wStep w₀ (2 * k + 1))) := by
        rw [← hpair]; exact hle_dbl
    _ ≤ ∑ k ∈ Finset.range t, 2 * ((L / (2 * w₀)) / 2 ^ k) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * ∑ k ∈ Finset.range t, (L / (2 * w₀)) / 2 ^ k := by rw [← Finset.mul_sum]
    _ ≤ 2 * (2 * (L / (2 * w₀))) := Nat.mul_le_mul_left 2 (sum_div_two_pow_le _ _)
    _ = 4 * (L / (2 * w₀)) := by ring

/-- Re-index a PRG from `BitString ((a + b) + c)` to `BitString (a + (b + c))` preserving
`genDist`. -/
private lemma reindex_genDist_add {a b c n : ℕ} (P : BitString ((a + b) + c) → BitString n) :
    ∃ P' : BitString (a + (b + c)) → BitString n, genDist P' = genDist P := by
  let e : BitString (a + (b + c)) ≃ BitString ((a + b) + c) :=
    Equiv.arrowCongr (finCongr (Nat.add_assoc a b c).symm) (Equiv.refl Bool)
  refine ⟨P ∘ e, ?_⟩
  simp only [genDist_eq_map, uniformBits_eq_uniformOfFintype, ← PMF.map_comp]
  congr 1
  ext x
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro y _ hy
    have hne : x ≠ e y := fun h => hy (by rw [h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inductive `t`-step chaining of `thm_one_iter_rep` along `wStep w₀`. -/
private lemma iter_grow_width_rep_aux {G : Type*} [Group G] [Fintype G]
    (hm2 : 2 ≤ Fintype.card G) (hG : IsThetaMixing (1 / (Fintype.card G : ℝ)) G)
    {n w₀ ℓ_cap s s₁ : ℕ} {ε ε_P : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hεP : 0 ≤ ε_P)
    (L : ℕ) (hL_def : L = max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1))
    (hw12 : 12 ≤ w₀)
    (hwm : Nat.clog 2 (Fintype.card G + 1) ≤ w₀)
    (hLw : Nat.clog 2 (L + 1) + 12 ≤ w₀)
    (P₁ : BitString s₁ → BitString n)
    (hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval)
    (t : ℕ) :
    ∀ (s_max : ℕ) (P : BitString s → BitString n),
      FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * w₀)))
        (2 * w₀) (2 * L) (s_max + ∑ j ∈ Finset.range t, L / (2 * wStep w₀ j)) G (genDist P) ε_P →
      ∃ (s_add : ℕ) (P' : BitString (s + s_add) → BitString n),
        s_add ≤ t * (s₁ + (2 ^ 38 * (Nat.clog 2 (Fintype.card G + 2) + 11) ^ 2) *
          ((L + wStep w₀ t) * Nat.clog 2 (wStep w₀ t + 2) +
            Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1)) ∧
        FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * wStep w₀ t)))
          (2 * wStep w₀ t) (2 * L) s_max G (genDist P') (ε_P + 5 * (t : ℝ) * ε) := by
  induction t with
  | zero =>
    intro s_max P hP
    refine ⟨0, P, by simp, ?_⟩
    simpa [wStep] using hP
  | succ t ih =>
    intro s_max P hP
    have hsum_eq : s_max + ∑ j ∈ Finset.range (t + 1), L / (2 * wStep w₀ j) =
        (s_max + L / (2 * wStep w₀ t)) + ∑ j ∈ Finset.range t, L / (2 * wStep w₀ j) := by
      rw [Finset.sum_range_succ]; omega
    rw [hsum_eq] at hP
    obtain ⟨s_t, Pt, hs_t_le, hPt⟩ := ih (s_max + L / (2 * wStep w₀ t)) P hP
    have hwt_ge : w₀ ≤ wStep w₀ t := wStep_ge_base hw12 t
    have hεt : 0 ≤ ε_P + 5 * (t : ℝ) * ε := by positivity
    obtain ⟨s_step, Pnext, hs_step_le, hPnext⟩ :=
      thm_one_iter_rep (s_max := s_max) hm2 hG hε0 hεhalf hεt L hL_def
        (hw12.trans hwt_ge) (hwm.trans hwt_ge) (hLw.trans hwt_ge) Pt hPt P₁ hP₁
    obtain ⟨P', hgenP'⟩ := reindex_genDist_add Pnext
    refine ⟨s_t + s_step, P', ?_, ?_⟩
    · set C : ℕ := 2 ^ 38 * (Nat.clog 2 (Fintype.card G + 2) + 11) ^ 2
      set LLn : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
      have hw_mono : wStep w₀ t ≤ wStep w₀ (t + 1) := wStep_mono hw12 (Nat.le_succ t)
      have hclog_mono : Nat.clog 2 (wStep w₀ t + 2) ≤ Nat.clog 2 (wStep w₀ (t + 1) + 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hB_mono : (L + wStep w₀ t) * Nat.clog 2 (wStep w₀ t + 2) + LLn + 1 ≤
          (L + wStep w₀ (t + 1)) * Nat.clog 2 (wStep w₀ (t + 1) + 2) + LLn + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul (Nat.add_le_add_left hw_mono L) hclog_mono) LLn) 1
      have hstep_mono : s₁ + C * ((L + wStep w₀ t) * Nat.clog 2 (wStep w₀ t + 2) + LLn + 1) ≤
          s₁ + C * ((L + wStep w₀ (t + 1)) * Nat.clog 2 (wStep w₀ (t + 1) + 2) + LLn + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left C hB_mono) s₁
      calc s_t + s_step
          ≤ t * (s₁ + C * ((L + wStep w₀ t) * Nat.clog 2 (wStep w₀ t + 2) + LLn + 1)) +
              (s₁ + C * ((L + wStep w₀ t) * Nat.clog 2 (wStep w₀ t + 2) + LLn + 1)) :=
            Nat.add_le_add hs_t_le hs_step_le
        _ = (t + 1) * (s₁ + C * ((L + wStep w₀ t) * Nat.clog 2 (wStep w₀ t + 2) + LLn + 1)) := by
            rw [Nat.succ_mul]
        _ ≤ (t + 1) * (s₁ + C * ((L + wStep w₀ (t + 1)) *
              Nat.clog 2 (wStep w₀ (t + 1) + 2) + LLn + 1)) :=
            Nat.mul_le_mul_left (t + 1) hstep_mono
    · rw [hgenP']
      have hw23 : 2 * wStep w₀ (t + 1) ≤ 3 * wStep w₀ t := wStep_succ_mul_two w₀ t
      have h3045 : 30 * wStep w₀ (t + 1) ≤ 45 * wStep w₀ t := by omega
      have hcap_le : min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * wStep w₀ (t + 1))) ≤
          min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (45 * wStep w₀ t)) :=
        min_le_min_left ℓ_cap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h3045))
      have herr : (ε_P + 5 * (t : ℝ) * ε) + 5 * ε = ε_P + 5 * ((t + 1 : ℕ) : ℝ) * ε := by
        push_cast; ring
      exact hPnext.mono hcap_le hw23 le_rfl le_rfl (le_of_eq herr)

/-- **Geometric width-growth driver**: given a PRG `P` fooling width `2 * w₀` and length up to
`min ℓ_cap (m^5 * 2^(30 * w₀))` with `spillDepCount ≤ s_max + 4 * (L / (2 * w₀))`, constructs a PRG
fooling width `2 * target` and length up to `min ℓ_cap (m^5 * 2^(30 * target))` with
`spillDepCount ≤ s_max`, using at most `2 * Nat.clog 2 (target / w₀ + 2)` iterations and linear
intermediate width `≤ max w₀ (2 * target)`. -/
theorem iter_grow_width_rep {G : Type*} [Group G] [Fintype G]
    (hm2 : 2 ≤ Fintype.card G) (hG : IsThetaMixing (1 / (Fintype.card G : ℝ)) G)
    {n w₀ target ℓ_cap s_max s s₁ : ℕ} {ε ε_P : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hεP : 0 ≤ ε_P)
    (L : ℕ) (hL_def : L = max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1))
    (hw12 : 12 ≤ w₀)
    (hwm : Nat.clog 2 (Fintype.card G + 1) ≤ w₀)
    (hLw : Nat.clog 2 (L + 1) + 12 ≤ w₀)
    (P : BitString s → BitString n)
    (hP : FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * w₀)))
      (2 * w₀) (2 * L) (s_max + 4 * (L / (2 * w₀))) G (genDist P) ε_P)
    (P₁ : BitString s₁ → BitString n)
    (hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval) :
    ∃ (s_add : ℕ) (P' : BitString (s + s_add) → BitString n),
      let t_ub : ℕ := 2 * Nat.clog 2 (target / w₀ + 2)
      let w_ub : ℕ := max w₀ (2 * target)
      s_add ≤ t_ub * (s₁ + (2 ^ 38 * (Nat.clog 2 (Fintype.card G + 2) + 11) ^ 2) *
        ((L + w_ub) * Nat.clog 2 (w_ub + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1)) ∧
      FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * target)))
        (2 * target) (2 * L) s_max G (genDist P') (ε_P + 5 * (t_ub : ℝ) * ε) := by
  classical
  let d0 : ℕ := Nat.clog 2 (target / w₀ + 2)
  have h2d0 : target ≤ wStep w₀ (2 * d0) := by
    have h1 : target ≤ (target / w₀ + 1) * w₀ := by
      have := Nat.lt_mul_div_succ target (by omega : 0 < w₀)
      rw [Nat.mul_comm] at this; omega
    have h2 : target / w₀ + 1 ≤ 2 ^ d0 := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (target / w₀ + 2)
      dsimp only [d0]; omega
    exact h1.trans ((Nat.mul_le_mul_right w₀ h2).trans (two_pow_mul_le_wStep hw12 d0))
  have hex : ∃ t, target ≤ wStep w₀ t := ⟨2 * d0, h2d0⟩
  let t : ℕ := Nat.find hex
  have ht_ge : target ≤ wStep w₀ t := Nat.find_spec hex
  have ht_le : t ≤ 2 * d0 := Nat.find_min' hex h2d0
  have hw_ub : wStep w₀ t ≤ max w₀ (2 * target) := by
    cases ht_eq : t with
    | zero => simp [wStep]
    | succ t' =>
      have hlt : ¬ target ≤ wStep w₀ t' := Nat.find_min hex (by omega)
      simp only [wStep]
      have : (3 * wStep w₀ t') / 2 ≤ 2 * target := by omega
      exact this.trans (le_max_right _ _)
  have hP_sum : FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * w₀)))
      (2 * w₀) (2 * L) (s_max + ∑ j ∈ Finset.range t, L / (2 * wStep w₀ j)) G (genDist P) ε_P :=
    hP.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left (sum_div_wStep_le hw12 L t) s_max) le_rfl
  obtain ⟨s_add, P', hs_add, hP'⟩ :=
    iter_grow_width_rep_aux hm2 hG hε0 hεhalf hεP L hL_def hw12 hwm hLw P₁ hP₁ t s_max P hP_sum
  refine ⟨s_add, P', ?_, ?_⟩
  · set C : ℕ := 2 ^ 38 * (Nat.clog 2 (Fintype.card G + 2) + 11) ^ 2
    set LLn : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
    have hB_le : (L + wStep w₀ t) * Nat.clog 2 (wStep w₀ t + 2) + LLn + 1 ≤
        (L + max w₀ (2 * target)) * Nat.clog 2 (max w₀ (2 * target) + 2) + LLn + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.add_le_add_left hw_ub L) (Nat.clog_mono_right 2 (by omega))) LLn) 1
    exact hs_add.trans (Nat.mul_le_mul ht_le (Nat.add_le_add_left (Nat.mul_le_mul_left C hB_le) s₁))
  · have hcap_le : min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * target)) ≤
        min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * wStep w₀ t)) :=
      min_le_min_left ℓ_cap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have herr : ε_P + 5 * (t : ℝ) * ε ≤ ε_P + 5 * ((2 * d0 : ℕ) : ℝ) * ε := by
      have ht_r : (t : ℝ) ≤ ((2 * d0 : ℕ) : ℝ) := by exact_mod_cast ht_le
      nlinarith
    exact hP'.mono hcap_le (by omega) le_rfl le_rfl herr

end Papers.arxiv_2506_01832
