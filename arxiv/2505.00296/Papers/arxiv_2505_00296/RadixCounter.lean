module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ExactUtils
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Base-`B` Digit Counter and Direct Allocation Evaluators

This module provides two shared building blocks used by Algorithms 3 and 4
(`VertexCoverXP`, `SeparatorRec`):
- Fixed-length little-endian base-`B` digit counter (`digitsOfNat`, `nextDigits`,
  `computableInPolyTime_nextDigits`) for exact `B^L` enumeration.
- Direct polynomial-time evaluators `rawActualEnvy` and `rawActualHappy` computing the exact
  envy and happiness of any `List ℕ` allocation on a `GHAInstance.RawGHA`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

/-! ## Fixed-Length Base-`B` Little-Endian Digit Counter -/

/-- `L`-digit little-endian base-`B` representation of `k : ℕ`. -/
@[expose] def digitsOfNat (B L k : ℕ) : List ℕ :=
  (List.range L).map fun i => (k / B ^ i) % B

/-- Successor of a fixed-length base-`B` digit vector, returning `none` when all digits equal
`B - 1` (or `B = 0`). -/
@[expose] def nextDigits (B : ℕ) (ds : List ℕ) : Option (List ℕ) :=
  let incPos := (List.range ds.length).filter fun i => decide (ds.getD i 0 + 1 < B)
  if incPos.isEmpty then none
  else
    let p := incPos.getD 0 0
    some ((List.range ds.length).map fun i =>
      if decide (i < p) then 0
      else if decide (i = p) then ds.getD i 0 + 1
      else ds.getD i 0)

theorem length_digitsOfNat (B L k : ℕ) : (digitsOfNat B L k).length = L := by
  simp [digitsOfNat]

theorem getD_digitsOfNat {B L k i : ℕ} (hi : i < L) :
    (digitsOfNat B L k).getD i 0 = (k / B ^ i) % B := by
  have hlt : i < (digitsOfNat B L k).length := by rw [length_digitsOfNat]; exact hi
  rw [List.getD_eq_getElem _ _ hlt]
  simp [digitsOfNat]

theorem digitsOfNat_zero (B L : ℕ) : digitsOfNat B L 0 = List.replicate L 0 := by
  refine List.ext_getElem (by simp [digitsOfNat]) fun i hi _ => ?_
  simp [digitsOfNat]

theorem lt_of_mem_digitsOfNat {B L k d : ℕ} (hB : 0 < B) (hd : d ∈ digitsOfNat B L k) :
    d < B := by
  simp only [digitsOfNat, List.mem_map, List.mem_range] at hd
  obtain ⟨_, _, rfl⟩ := hd
  exact Nat.mod_lt _ hB

private theorem digit_pow_sub_one {B : ℕ} (hB : 0 < B) (L i : ℕ) :
    ((B ^ L - 1) / B ^ i) % B = if i < L then B - 1 else 0 := by
  induction L generalizing i with
  | zero => simp
  | succ L ih =>
    have hpow : 1 ≤ B ^ L := Nat.one_le_pow L B hB
    have heq : B ^ (L + 1) - 1 = (B ^ L - 1) * B + (B - 1) := by
      have hmul : B ^ (L + 1) = B ^ L * B := Nat.pow_succ B L
      have h1 : (B ^ L - 1) * B + B = B ^ L * B := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left B hpow)]
      omega
    rw [heq]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : ((B ^ L - 1) * B + (B - 1)) / B = B ^ L - 1 := by
        rw [Nat.mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hdiv, ih j]
      simp

private theorem pow_sub_one_le_of_forall_digit {B L k : ℕ} (hB : 0 < B)
    (hall : ∀ i < L, (k / B ^ i) % B = B - 1) : B ^ L - 1 ≤ k := by
  induction L generalizing k with
  | zero => simp
  | succ L ih =>
    have h0 : k % B = B - 1 := by
      simpa using hall 0 (Nat.zero_lt_succ L)
    have hdiv : B ^ L - 1 ≤ k / B := by
      refine ih fun i hi => ?_
      have := hall (i + 1) (Nat.succ_lt_succ hi)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
    have hpow : 1 ≤ B ^ L := Nat.one_le_pow L B hB
    have hmul : B ^ (L + 1) = B ^ L * B := Nat.pow_succ B L
    have h1 : (B ^ L - 1) * B + B = B ^ L * B := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left B hpow)]
    have hk : k = k / B * B + k % B := (Nat.div_add_mod' k B).symm
    have hle : (B ^ L - 1) * B ≤ k / B * B := Nat.mul_le_mul_right B hdiv
    omega

private theorem digit_succ_of_low_max {B : ℕ} (hB : 0 < B) (k p : ℕ)
    (hlow : ∀ i < p, (k / B ^ i) % B = B - 1)
    (hp : (k / B ^ p) % B + 1 < B) (i : ℕ) :
    ((k + 1) / B ^ i) % B =
      if decide (i < p) then 0
      else if decide (i = p) then (k / B ^ i) % B + 1
      else (k / B ^ i) % B := by
  induction p generalizing k i with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hp
    have hrem : (k + 1) % B = k % B + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < B), Nat.mod_eq_of_lt hp]
    have hdiv : (k + 1) / B = k / B := by
      have hk := Nat.div_add_mod' k B
      have h1 : k + 1 = B * (k / B) + (k % B + 1) := by rw [Nat.mul_comm]; omega
      rw [h1, Nat.mul_add_div hB, Nat.div_eq_of_lt hp, Nat.add_zero]
    cases i with
    | zero =>
      simp only [Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        pow_zero, Nat.div_one]
      exact hrem
    | succ j =>
      simp only [Nat.not_lt_zero, decide_false, Nat.succ_ne_zero, Bool.false_eq_true, ↓reduceIte]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
  | succ p ih =>
    have h0 : k % B = B - 1 := by simpa using hlow 0 (Nat.zero_lt_succ p)
    have hrem : (k + 1) % B = 0 := by
      have hk := Nat.div_add_mod' k B
      have h1 : k + 1 = (k / B + 1) * B := by
        rw [Nat.add_mul, one_mul]; omega
      rw [h1, Nat.mul_mod_left]
    have hdiv : (k + 1) / B = k / B + 1 := by
      have hk := Nat.div_add_mod' k B
      have h1 : k + 1 = (k / B + 1) * B := by
        rw [Nat.add_mul, one_mul]; omega
      rw [h1, Nat.mul_div_cancel _ hB]
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte, pow_zero, Nat.div_one]
      exact hrem
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
      have hlow' : ∀ t < p, ((k / B) / B ^ t) % B = B - 1 := fun t ht => by
        have := hlow (t + 1) (Nat.succ_lt_succ ht)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
      have hp' : ((k / B) / B ^ p) % B + 1 < B := by
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hp
      rw [ih (k / B) hlow' hp' j]
      simp

theorem nextDigits_digitsOfNat_of_lt {B L k : ℕ} (hB : 0 < B) (hk : k + 1 < B ^ L) :
    nextDigits B (digitsOfNat B L k) = some (digitsOfNat B L (k + 1)) := by
  unfold nextDigits
  dsimp only
  rw [length_digitsOfNat]
  set incPos := (List.range L).filter fun i => decide ((digitsOfNat B L k).getD i 0 + 1 < B)
  have hne : incPos ≠ [] := by
    intro hempty
    have hall : ∀ i < L, (k / B ^ i) % B = B - 1 := by
      intro i hi
      have hlt : (k / B ^ i) % B < B := Nat.mod_lt _ hB
      by_contra hne_max
      have hinc : (k / B ^ i) % B + 1 < B := by omega
      have hmem : i ∈ incPos := by
        rw [List.mem_filter, List.mem_range]
        exact ⟨hi, by rw [getD_digitsOfNat hi, decide_eq_true_eq]; exact hinc⟩
      rw [hempty] at hmem
      exact List.not_mem_nil hmem
    have hge := pow_sub_one_le_of_forall_digit hB hall
    omega
  have hisEmpty : incPos.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  rw [hisEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  have hpos : 0 < incPos.length := List.length_pos_of_ne_nil hne
  set p := incPos.getD 0 0
  have hp_eq : p = incPos[0]'hpos := List.getD_eq_getElem incPos 0 hpos
  have hp_mem : p ∈ incPos := hp_eq ▸ List.getElem_mem hpos
  have hp_lt : p < L := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hp_inc : (k / B ^ p) % B + 1 < B := by
    have h1 := (List.mem_filter.mp hp_mem).2
    rw [getD_digitsOfNat hp_lt, decide_eq_true_eq] at h1
    exact h1
  have hlow : ∀ i < p, (k / B ^ i) % B = B - 1 := by
    intro i hip
    have hlt_i : (k / B ^ i) % B < B := Nat.mod_lt _ hB
    by_contra hne_max
    have hinc : (k / B ^ i) % B + 1 < B := by omega
    have hi_lt : i < L := lt_trans hip hp_lt
    have hi_mem : i ∈ incPos := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hi_lt, by rw [getD_digitsOfNat hi_lt, decide_eq_true_eq]; exact hinc⟩
    have hpair : incPos.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi_mem
    cases idx with
    | zero =>
      rw [← hp_eq] at hget
      omega
    | succ j =>
      have hlt := List.pairwise_iff_getElem.mp hpair 0 (j + 1) hpos hidx (Nat.zero_lt_succ j)
      rw [← hp_eq, hget] at hlt
      omega
  refine List.ext_getElem (by simp [digitsOfNat]) fun i hi _ => ?_
  have hiL : i < L := by simpa using hi
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_digitsOfNat hiL]
  simp only [digitsOfNat, List.getElem_map, List.getElem_range]
  rw [digit_succ_of_low_max hB k p hlow hp_inc i]

theorem nextDigits_digitsOfNat_last {B L : ℕ} (hB : 0 < B) :
    nextDigits B (digitsOfNat B L (B ^ L - 1)) = none := by
  unfold nextDigits
  dsimp only
  rw [length_digitsOfNat]
  have hempty : ((List.range L).filter fun i =>
      decide ((digitsOfNat B L (B ^ L - 1)).getD i 0 + 1 < B)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have hiL : i < L := List.mem_range.mp hi
    rw [getD_digitsOfNat hiL, digit_pow_sub_one hB L i]
    simp only [hiL, ↓reduceIte, decide_eq_true_eq]
    omega
  rw [hempty]
  rfl

theorem exists_nat_digitsOfNat_eq {B : ℕ} (hB : 0 < B) (L : ℕ) (f : Fin L → Fin B) :
    ∃ k < B ^ L, ∀ i : Fin L, (digitsOfNat B L k).getD i.val 0 = (f i).val := by
  induction L with
  | zero => exact ⟨0, by simp, fun i => Fin.elim0 i⟩
  | succ L ih =>
    obtain ⟨q, hq, hq_eq⟩ := ih (fun i : Fin L => f i.succ)
    have hlt_pow : q * B + (f 0).val < B ^ (L + 1) := by
      have hmul : B ^ (L + 1) = B ^ L * B := Nat.pow_succ B L
      have h1 : (q + 1) * B ≤ B ^ L * B := Nat.mul_le_mul_right B hq
      have hf0 := (f 0).isLt
      nlinarith
    refine ⟨q * B + (f 0).val, hlt_pow, fun i => ?_⟩
    rw [getD_digitsOfNat i.isLt]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (f 0).isLt]
    · intro j
      simp only [Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_comm q B,
        Nat.mul_add_div hB, Nat.div_eq_of_lt (f 0).isLt, Nat.add_zero,
        ← getD_digitsOfNat j.isLt, hq_eq j]

theorem computableInPolyTime_nextDigits :
    ComputableInPolyTime (fun p : ℕ × List ℕ => nextDigits p.1 p.2)
      (encPair encUnary (encList encUnary)) (encOption (encList encUnary)) := by
  let encP := encPair encUnary (encList encUnary)
  have hB : ComputableInPolyTime (fun p : ℕ × List ℕ => p.1) encP encUnary :=
    ComputableInPolyTime.fst encUnary (encList encUnary)
  have hds : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2) encP (encList encUnary) :=
    ComputableInPolyTime.snd encUnary (encList encUnary)
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length) encP encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hds
  have hrng := ComputableInPolyTime.range.comp hlen
  have hinc : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.range p.2.length).filter fun i => decide (p.2.getD i 0 + 1 < p.1))
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrng ?_
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_i := ComputableInPolyTime.snd encP encUnary
    have hget := ComputableInPolyTime.listGetDWithInput (hds.comp hq_p) hq_i 0
    have hplus := ComputableInPolyTime.unary_add.comp (hget.prod (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.unary_lt.comp (hplus.prod (hB.comp hq_p))
  have hisEmpty : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        ((List.range p.2.length).filter fun i => decide (p.2.getD i 0 + 1 < p.1)).isEmpty)
      encP encBool := (ComputableInPolyTime.listIsEmpty' encUnary).comp hinc
  have hp : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        ((List.range p.2.length).filter fun i => decide (p.2.getD i 0 + 1 < p.1)).getD 0 0)
      encP encUnary :=
    ComputableInPolyTime.listGetDWithInput hinc (ComputableInPolyTime.const 0) 0
  have hnext : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        let pos := ((List.range p.2.length).filter fun i =>
          decide (p.2.getD i 0 + 1 < p.1)).getD 0 0
        (List.range p.2.length).map fun i =>
          if decide (i < pos) then 0
          else if decide (i = pos) then p.2.getD i 0 + 1
          else p.2.getD i 0)
      encP (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_i := ComputableInPolyTime.snd encP encUnary
    have hq_pos := hp.comp hq_p
    have hc1 := ComputableInPolyTime.unary_lt.comp (hq_i.prod hq_pos)
    have hc2 := ComputableInPolyTime.unary_beq hq_i hq_pos
    have hget := ComputableInPolyTime.listGetDWithInput (hds.comp hq_p) hq_i 0
    have hget1 := ComputableInPolyTime.unary_add.comp (hget.prod (ComputableInPolyTime.const 1))
    exact hc1.ite (ComputableInPolyTime.const 0) (hc2.ite hget1 hget)
  unfold nextDigits
  exact hisEmpty.ite (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.optionSome (encList encUnary)).comp hnext)

/-! ## Direct Polynomial-Time Envy and Happiness Evaluators -/

/-- Exact envy count of an allocation list `alloc` on `raw` (clamping house indices by `min m`). -/
@[expose] def rawActualEnvy (raw : GHAInstance.RawGHA) (alloc : List ℕ) : ℕ :=
  let n := raw.1.1
  let m := raw.1.2
  let adjB := raw.2.1
  let prefB := raw.2.2
  ((List.range n).filter fun a =>
    !prefB.getD (a * m + min m (alloc.getD a 0)) false &&
    (List.range n).any fun a' =>
      adjB.getD (a * n + a') false &&
      prefB.getD (a * m + min m (alloc.getD a' 0)) false).length

/-- Exact happiness count of an allocation list `alloc` on `raw` (clamping house indices). -/
@[expose] def rawActualHappy (raw : GHAInstance.RawGHA) (alloc : List ℕ) : ℕ :=
  let n := raw.1.1
  let m := raw.1.2
  let prefB := raw.2.2
  ((List.range n).filter fun a =>
    prefB.getD (a * m + min m (alloc.getD a 0)) false).length

theorem rawActualEnvy_eq {x : GHAInstance} {l : List ℕ} (hl : ValidAllocList x l) :
    rawActualEnvy x.toRaw l = envy x.graph x.prefs (allocOfList hl) := by
  unfold rawActualEnvy; rw [envy_eq_card]
  simp only [GHAInstance.toRaw_eq]
  have hmin : ∀ a : Fin x.numAgents,
      min x.numHouses (l.getD a.val 0) = (allocOfList hl a).val := by
    intro a
    have hlt : a.val < l.length := hl.1.symm ▸ a.isLt
    rw [List.getD_eq_getElem l 0 hlt]
    exact Nat.min_eq_right (Nat.le_of_lt (hl.2.1 a.val hlt))
  have hnod : ((List.range x.numAgents).filter fun a =>
      !x.prefBits.getD (a * x.numHouses + min x.numHouses (l.getD a 0)) false &&
      (List.range x.numAgents).any fun a' =>
        x.adjBits.getD (a * x.numAgents + a') false &&
        x.prefBits.getD (a * x.numHouses + min x.numHouses (l.getD a' 0)) false).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij (fun a ha => (⟨a, List.mem_range.mp
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩ : Fin x.numAgents)) ?_
    (fun _ _ _ _ h => Fin.mk.inj h) ?_
  · intro a ha
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
    obtain ⟨ha_lt, hcond⟩ := ha
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨hnp, hany⟩ := hcond
    obtain ⟨a', ha'_mem, ha'_cond⟩ := List.any_eq_true.mp hany
    have ha'_lt : a' < x.numAgents := List.mem_range.mp ha'_mem
    rw [Bool.and_eq_true] at ha'_cond
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff,
      GHAInstance.mem_prefs_iff]
    refine ⟨?_, ⟨a', ha'_lt⟩, ?_, ?_⟩
    · rw [← x.getD_prefBits ⟨a, ha_lt⟩ (allocOfList hl ⟨a, ha_lt⟩), ← hmin ⟨a, ha_lt⟩]
      exact fun h => Bool.false_ne_true (hnp.symm.trans h)
    · change x.adj ⟨a, ha_lt⟩ ⟨a', ha'_lt⟩ = true
      rw [← x.getD_adjBits ⟨a, ha_lt⟩ ⟨a', ha'_lt⟩]
      exact ha'_cond.1
    · rw [← x.getD_prefBits ⟨a, ha_lt⟩ (allocOfList hl ⟨a', ha'_lt⟩), ← hmin ⟨a', ha'_lt⟩]
      exact ha'_cond.2
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff,
      GHAInstance.mem_prefs_iff] at ha
    obtain ⟨hnp, a', hadj, hap⟩ := ha
    refine ⟨a.val, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    refine ⟨a.isLt, ?_⟩
    rw [Bool.and_eq_true, Bool.not_eq_true', hmin a, x.getD_prefBits a (allocOfList hl a)]
    refine ⟨Bool.eq_false_iff.mpr hnp,
      List.any_eq_true.mpr ⟨a'.val, List.mem_range.mpr a'.isLt, ?_⟩⟩
    rw [Bool.and_eq_true, hmin a', x.getD_adjBits a a', x.getD_prefBits a (allocOfList hl a')]
    exact ⟨hadj, hap⟩

theorem rawActualHappy_eq {x : GHAInstance} {l : List ℕ} (hl : ValidAllocList x l) :
    rawActualHappy x.toRaw l = happiness x.prefs (allocOfList hl) := by
  unfold rawActualHappy; rw [happiness_eq_card]
  simp only [GHAInstance.toRaw_eq]
  have hmin : ∀ a : Fin x.numAgents,
      min x.numHouses (l.getD a.val 0) = (allocOfList hl a).val := by
    intro a
    have hlt : a.val < l.length := hl.1.symm ▸ a.isLt
    rw [List.getD_eq_getElem l 0 hlt]
    exact Nat.min_eq_right (Nat.le_of_lt (hl.2.1 a.val hlt))
  have hnod : ((List.range x.numAgents).filter fun a =>
      x.prefBits.getD (a * x.numHouses + min x.numHouses (l.getD a 0)) false).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij (fun a ha => (⟨a, List.mem_range.mp
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩ : Fin x.numAgents)) ?_
    (fun _ _ _ _ h => Fin.mk.inj h) ?_
  · intro a ha
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHappy_iff, GHAInstance.mem_prefs_iff]
    rw [← x.getD_prefBits ⟨a, ha.1⟩ (allocOfList hl ⟨a, ha.1⟩), ← hmin ⟨a, ha.1⟩]
    exact ha.2
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHappy_iff,
      GHAInstance.mem_prefs_iff] at ha
    refine ⟨a.val, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    refine ⟨a.isLt, ?_⟩
    rw [hmin a, x.getD_prefBits a (allocOfList hl a)]
    exact ha

theorem computableInPolyTime_rawActualEnvy :
    ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => rawActualEnvy p.1 p.2)
      (encPair GHAInstance.encRawGHA (encList encNat)) encUnary := by
  let encP := encPair GHAInstance.encRawGHA (encList encNat)
  have hp_r := ComputableInPolyTime.fst GHAInstance.encRawGHA (encList encNat)
  have hp_l := ComputableInPolyTime.snd GHAInstance.encRawGHA (encList encNat)
  have hp_n : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.1.1)
      encP encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_m : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.1.2)
      encP encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_adj : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.2.1)
      encP encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_pref : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.2.2)
      encP encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_nrng := ComputableInPolyTime.range.comp hp_n
  unfold rawActualEnvy
  refine (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hp_nrng ?_)
  let encPA := encPair encP encUnary
  have hq_p := ComputableInPolyTime.fst encP encUnary
  have hq_a := ComputableInPolyTime.snd encP encUnary
  have hq_m := hp_m.comp hq_p
  have hq_ha_bin := ComputableInPolyTime.listGetDWithInput (hp_l.comp hq_p) hq_a 0
  have hq_ha := ComputableInPolyTime.binary_min_unary.comp (hq_m.prod hq_ha_bin)
  have hq_idx := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hq_a.prod hq_m)).prod hq_ha)
  have hnp := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput (hp_pref.comp hq_p) hq_idx false)
  have hany : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × List ℕ) × ℕ =>
        (List.range q.1.1.1.1).any fun a' =>
          q.1.1.2.1.getD (q.2 * q.1.1.1.1 + a') false &&
          q.1.1.2.2.getD (q.2 * q.1.1.1.2 + min q.1.1.1.2 (q.1.2.getD a' 0)) false)
      encPA encBool := by
    refine ComputableInPolyTime.anyWithInput (hp_nrng.comp hq_p) ?_
    have hw_q := ComputableInPolyTime.fst encPA encUnary
    have hw_a' := ComputableInPolyTime.snd encPA encUnary
    have hw_p := hq_p.comp hw_q
    have hw_a := hq_a.comp hw_q
    have hw_n := hp_n.comp hw_p
    have hw_m := hp_m.comp hw_p
    have hadj_idx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hw_a.prod hw_n)).prod hw_a')
    have hadj := ComputableInPolyTime.bitsGetDWithInput (hp_adj.comp hw_p) hadj_idx false
    have hha'_bin := ComputableInPolyTime.listGetDWithInput (hp_l.comp hw_p) hw_a' 0
    have hha' := ComputableInPolyTime.binary_min_unary.comp (hw_m.prod hha'_bin)
    have hpref_idx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hw_a.prod hw_m)).prod hha')
    have hpref := ComputableInPolyTime.bitsGetDWithInput (hp_pref.comp hw_p) hpref_idx false
    exact ComputableInPolyTime.bool_and' hadj hpref
  exact ComputableInPolyTime.bool_and' hnp hany

theorem computableInPolyTime_rawActualHappy :
    ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => rawActualHappy p.1 p.2)
      (encPair GHAInstance.encRawGHA (encList encNat)) encUnary := by
  let encP := encPair GHAInstance.encRawGHA (encList encNat)
  have hp_r := ComputableInPolyTime.fst GHAInstance.encRawGHA (encList encNat)
  have hp_l := ComputableInPolyTime.snd GHAInstance.encRawGHA (encList encNat)
  have hp_n : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.1.1)
      encP encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_m : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.1.2)
      encP encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_pref : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.2.2)
      encP encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_nrng := ComputableInPolyTime.range.comp hp_n
  unfold rawActualHappy
  refine (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hp_nrng ?_)
  have hq_p := ComputableInPolyTime.fst encP encUnary
  have hq_a := ComputableInPolyTime.snd encP encUnary
  have hq_m := hp_m.comp hq_p
  have hq_ha_bin := ComputableInPolyTime.listGetDWithInput (hp_l.comp hq_p) hq_a 0
  have hq_ha := ComputableInPolyTime.binary_min_unary.comp (hq_m.prod hq_ha_bin)
  have hq_idx := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hq_a.prod hq_m)).prod hq_ha)
  exact ComputableInPolyTime.bitsGetDWithInput (hp_pref.comp hq_p) hq_idx false

/-! ## Mixed-Radix Pair Counter (`[0, m)^k × Bool^k`) -/

/-- The `t`-th pair `(hs, cs)` of length `k` over `[0, m)^k × Bool^k`. -/
@[expose] def vcPairOfNat (m k t : ℕ) : List ℕ × List Bool :=
  (digitsOfNat m k (t / 2 ^ k), bitsOfNat k (t % 2 ^ k))

/-- Successor of a `(hs, cs)` pair counter with base `m` for `hs`. -/
@[expose] def nextVcPair (m : ℕ) (p : List ℕ × List Bool) : Option (List ℕ × List Bool) :=
  (nextBits p.2).elim
    ((nextDigits m p.1).elim none fun hs' => some (hs', List.replicate p.2.length false))
    (fun cs' => some (p.1, cs'))

theorem vcPairOfNat_eq (m k t : ℕ) :
    vcPairOfNat m k t = (digitsOfNat m k (t / 2 ^ k), bitsOfNat k (t % 2 ^ k)) :=
  rfl

theorem nextVcPair_eq (m : ℕ) (p : List ℕ × List Bool) :
    nextVcPair m p =
      (nextBits p.2).elim
        ((nextDigits m p.1).elim none fun hs' => some (hs', List.replicate p.2.length false))
        (fun cs' => some (p.1, cs')) :=
  rfl

theorem vcPairOfNat_zero (m k : ℕ) :
    vcPairOfNat m k 0 = (List.replicate k 0, List.replicate k false) := by
  simp [vcPairOfNat, digitsOfNat_zero, bitsOfNat_zero]

theorem nextVcPair_of_lt {m k t : ℕ} (hm : 0 < m) (ht : t + 1 < (2 * m) ^ k) :
    nextVcPair m (vcPairOfNat m k t) = some (vcPairOfNat m k (t + 1)) := by
  have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : (2 * m) ^ k = m ^ k * 2 ^ k := by rw [mul_comm 2 m, Nat.mul_pow]
  set q := t / 2 ^ k
  set r := t % 2 ^ k
  have hrlt : r < 2 ^ k := Nat.mod_lt t h2pos
  have ht_eq : t = 2 ^ k * q + r := (Nat.div_add_mod t (2 ^ k)).symm
  unfold nextVcPair vcPairOfNat
  by_cases hr_last : r + 1 < 2 ^ k
  · have hnb := nextBits_bitsOfNat_of_lt hr_last
    have ht1 : t + 1 = r + 1 + 2 ^ k * q := by linarith
    have hdiv : (t + 1) / 2 ^ k = q := by
      rw [ht1, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt hr_last, zero_add]
    have hmod : (t + 1) % 2 ^ k = r + 1 := by
      rw [ht1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_last]
    dsimp only
    rw [hnb, Option.elim_some, hdiv, hmod]
  · have hr_eq : r = 2 ^ k - 1 := by omega
    have hnb : nextBits (bitsOfNat k r) = none := by
      rw [hr_eq]; exact nextBits_bitsOfNat_last k
    have ht1 : t + 1 = 2 ^ k * (q + 1) := by
      have : r + 1 = 2 ^ k := by omega
      nlinarith
    have hq_lt : q + 1 < m ^ k := by
      rw [hpow] at ht
      nlinarith
    have hnd := nextDigits_digitsOfNat_of_lt hm hq_lt
    have hdiv : (t + 1) / 2 ^ k = q + 1 := by
      rw [ht1, Nat.mul_div_cancel_left _ h2pos]
    have hmod : (t + 1) % 2 ^ k = 0 := by
      rw [ht1, Nat.mul_mod_right]
    dsimp only
    rw [hnb, Option.elim_none, hnd, Option.elim_some, length_bitsOfNat, ← bitsOfNat_zero,
      hdiv, hmod]

theorem nextVcPair_last {m k : ℕ} (hm : 0 < m) :
    nextVcPair m (vcPairOfNat m k ((2 * m) ^ k - 1)) = none := by
  have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmpos : 0 < m ^ k := Nat.pow_pos hm
  have hpow : (2 * m) ^ k = m ^ k * 2 ^ k := by rw [mul_comm 2 m, Nat.mul_pow]
  have hsplit : (2 * m) ^ k - 1 = (2 ^ k - 1) + 2 ^ k * (m ^ k - 1) := by
    have h1 : (m ^ k - 1) * 2 ^ k + 2 ^ k = m ^ k * 2 ^ k := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hmpos)]
    have h2 : 1 ≤ m ^ k * 2 ^ k := Nat.mul_pos hmpos h2pos
    rw [hpow]
    have h3 : 2 ^ k * (m ^ k - 1) = (m ^ k - 1) * 2 ^ k := Nat.mul_comm _ _
    omega
  have hdiv : ((2 * m) ^ k - 1) / 2 ^ k = m ^ k - 1 := by
    rw [hsplit, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : ((2 * m) ^ k - 1) % 2 ^ k = 2 ^ k - 1 := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  unfold nextVcPair vcPairOfNat
  dsimp only
  rw [hdiv, hmod, nextBits_bitsOfNat_last, Option.elim_none, nextDigits_digitsOfNat_last hm,
    Option.elim_none]

theorem exists_nat_vcPairOfNat_eq {m : ℕ} (hm : 0 < m) (k : ℕ)
    (f : Fin k → Fin m) (g : Fin k → Bool) :
    ∃ t < (2 * m) ^ k,
      (∀ i : Fin k, (vcPairOfNat m k t).1.getD i.val 0 = (f i).val) ∧
      (∀ i : Fin k, (vcPairOfNat m k t).2.getD i.val false = g i) := by
  obtain ⟨q, hq, hq_eq⟩ := exists_nat_digitsOfNat_eq hm k f
  obtain ⟨r, hr, hr_eq⟩ := exists_nat_bitsOfNat_eq k g
  have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : (2 * m) ^ k = m ^ k * 2 ^ k := by rw [mul_comm 2 m, Nat.mul_pow]
  refine ⟨q * 2 ^ k + r, ?_, ?_, ?_⟩
  · rw [hpow]
    have h1 : (q + 1) * 2 ^ k ≤ m ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
    nlinarith
  · intro i
    have hdiv : (q * 2 ^ k + r) / 2 ^ k = q := by
      rw [Nat.mul_comm q (2 ^ k), Nat.mul_add_div h2pos, Nat.div_eq_of_lt hr, Nat.add_zero]
    simp only [vcPairOfNat, hdiv]
    exact hq_eq i
  · intro i
    have hmod : (q * 2 ^ k + r) % 2 ^ k = r := by
      rw [Nat.mul_comm q (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    simp only [vcPairOfNat, hmod]
    exact hr_eq i

theorem computableInPolyTime_nextVcPair :
    ComputableInPolyTime (fun p : ℕ × (List ℕ × List Bool) => nextVcPair p.1 p.2)
      (encPair encUnary (encPair (encList encUnary) encBits))
      (encOption (encPair (encList encUnary) encBits)) := by
  let encPairC := encPair (encList encUnary) encBits
  let encP := encPair encUnary encPairC
  have hm := ComputableInPolyTime.fst encUnary encPairC
  have hp := ComputableInPolyTime.snd encUnary encPairC
  have hhs := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hp
  have hcs := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hp
  have hnb := computableInPolyTime_nextBits.comp hcs
  unfold nextVcPair
  refine ComputableInPolyTime.optionElimWithInput hnb ?_ ?_
  · have hnd := computableInPolyTime_nextDigits.comp (hm.prod hhs)
    refine ComputableInPolyTime.optionElimWithInput hnd (ComputableInPolyTime.const none) ?_
    have hq_p := ComputableInPolyTime.fst encP (encList encUnary)
    have hq_hs' := ComputableInPolyTime.snd encP (encList encUnary)
    have hlen := ComputableInPolyTime.length_bits.comp (hcs.comp hq_p)
    have hzeros : ComputableInPolyTime
        (fun q : (ℕ × (List ℕ × List Bool)) × List ℕ => List.replicate q.1.2.2.length false)
        (encPair encP (encList encUnary)) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const false))
    exact (ComputableInPolyTime.optionSome encPairC).comp (hq_hs'.prod hzeros)
  · have hq_p := ComputableInPolyTime.fst encP encBits
    have hq_cs' := ComputableInPolyTime.snd encP encBits
    exact (ComputableInPolyTime.optionSome encPairC).comp ((hhs.comp hq_p).prod hq_cs')

end Papers.arxiv_2505_00296
