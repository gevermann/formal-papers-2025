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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Shared Building Blocks for Exact Exponential & Parameterized Algorithms

This module collects reusable components shared across Algorithms 1, 3, and 4
(`ExactEdge`, `VertexCoverXP`, `SeparatorRec`):
- Fixed-length little-endian binary bit-vector counter (`bitsOfNat`, `nextBits`,
  `computableInPolyTime_nextBits`) for exact exponential enumeration via
  `Turing.MultiTapeTM.exists_computableInTimeAndSpace_iterateWhile`.
- Lexicographic **OHHAAN** candidate selector (`betterOHHAAN`, `computableInPolyTime_betterOHHAAN`).
- Decoded allocation list predicate (`ValidAllocList`, `allocOfList`, `allocOfList_injective`).
- Reusable encoding-length bounds (`length_encList_le_of_forall`, `length_encNat_le_add_two`).
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

/-! ## Fixed-Length Binary Bit-Vector Counter -/

/-- `L`-bit little-endian binary representation of `k : ℕ`. -/
@[expose] def bitsOfNat (L k : ℕ) : List Bool :=
  (List.range L).map fun i => k.testBit i

/-- Successor of a fixed-length little-endian bit vector, returning `none` on all-`true`. -/
@[expose] def nextBits (bs : List Bool) : Option (List Bool) :=
  let zeros := (List.range bs.length).filter fun i => !bs.getD i false
  if zeros.isEmpty then none
  else
    let p := zeros.getD 0 0
    some ((List.range bs.length).map fun i =>
      if decide (i < p) then false
      else if decide (i = p) then true
      else bs.getD i false)

theorem length_bitsOfNat (L k : ℕ) : (bitsOfNat L k).length = L := by
  simp [bitsOfNat]

theorem getD_bitsOfNat {L k i : ℕ} (hi : i < L) :
    (bitsOfNat L k).getD i false = k.testBit i := by
  have hlt : i < (bitsOfNat L k).length := by rw [length_bitsOfNat]; exact hi
  rw [List.getD_eq_getElem _ _ hlt]
  simp [bitsOfNat]

theorem bitsOfNat_zero (L : ℕ) : bitsOfNat L 0 = List.replicate L false := by
  refine List.ext_getElem (by simp [bitsOfNat]) fun i hi _ => ?_
  simp [bitsOfNat]

private theorem testBit_two_pow_sub_one (L i : ℕ) :
    (2 ^ L - 1).testBit i = decide (i < L) := by
  induction L generalizing i with
  | zero => simp
  | succ L ih =>
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have heq : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      omega
    rw [heq]
    cases i with
    | zero => simp
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ L - 1) + 1) / 2 = 2 ^ L - 1 := by omega
      rw [hdiv, ih j]
      simp

private theorem two_pow_sub_one_le_of_forall_testBit {L k : ℕ}
    (hall : ∀ i < L, k.testBit i = true) : 2 ^ L - 1 ≤ k := by
  induction L generalizing k with
  | zero => simp
  | succ L ih =>
    have h0 : k.testBit 0 = true := hall 0 (Nat.zero_lt_succ L)
    have hodd : k % 2 = 1 := by
      rw [Nat.testBit_zero, decide_eq_true_eq] at h0
      exact h0
    have hdiv : 2 ^ L - 1 ≤ k / 2 := by
      refine ih fun i hi => ?_
      have := hall (i + 1) (Nat.succ_lt_succ hi)
      rwa [Nat.testBit_succ] at this
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega

private theorem testBit_succ_of_low_ones (k p : ℕ)
    (hlow : ∀ i < p, k.testBit i = true) (hp : k.testBit p = false) (i : ℕ) :
    (k + 1).testBit i =
      if decide (i < p) then false else if decide (i = p) then true else k.testBit i := by
  induction p generalizing k i with
  | zero =>
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at hp
    have heven : k % 2 = 0 := by omega
    cases i with
    | zero =>
      simp only [Nat.not_lt_zero, decide_false, ↓reduceIte, decide_true, Nat.testBit_zero]
      have : (k + 1) % 2 = 1 := by omega
      simp [this]
    | succ j =>
      simp only [Nat.not_lt_zero, decide_false, Nat.succ_ne_zero, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [hdiv]
  | succ p ih =>
    have h0 : k.testBit 0 = true := hlow 0 (Nat.zero_lt_succ p)
    have hodd : k % 2 = 1 := by
      rw [Nat.testBit_zero, decide_eq_true_eq] at h0
      exact h0
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte, Nat.testBit_zero]
      have : (k + 1) % 2 = 0 := by omega
      simp [this]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [hdiv]
      have hlow' : ∀ t < p, (k / 2).testBit t = true := fun t ht => by
        have := hlow (t + 1) (Nat.succ_lt_succ ht)
        rwa [Nat.testBit_succ] at this
      have hp' : (k / 2).testBit p = false := by
        rwa [Nat.testBit_succ] at hp
      rw [ih (k / 2) hlow' hp' j]
      simp

theorem nextBits_bitsOfNat_of_lt {L k : ℕ} (hk : k + 1 < 2 ^ L) :
    nextBits (bitsOfNat L k) = some (bitsOfNat L (k + 1)) := by
  unfold nextBits
  dsimp only
  rw [length_bitsOfNat]
  set zeros := (List.range L).filter fun i => !(bitsOfNat L k).getD i false
  have hne : zeros ≠ [] := by
    intro hempty
    have hall : ∀ i < L, k.testBit i = true := by
      intro i hi
      by_contra hnt
      have hf : k.testBit i = false := Bool.eq_false_iff.mpr hnt
      have hmem : i ∈ zeros := by
        rw [List.mem_filter, List.mem_range]
        exact ⟨hi, by rw [getD_bitsOfNat hi, hf]; rfl⟩
      rw [hempty] at hmem
      exact List.not_mem_nil hmem
    have hge := two_pow_sub_one_le_of_forall_testBit hall
    omega
  have hisEmpty : zeros.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  rw [hisEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  have hpos : 0 < zeros.length := List.length_pos_of_ne_nil hne
  set p := zeros.getD 0 0
  have hp_eq : p = zeros[0]'hpos := List.getD_eq_getElem zeros 0 hpos
  have hp_mem : p ∈ zeros := hp_eq ▸ List.getElem_mem hpos
  have hp_lt : p < L := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hp_false : k.testBit p = false := by
    have h1 := (List.mem_filter.mp hp_mem).2
    rw [getD_bitsOfNat hp_lt, Bool.not_eq_true'] at h1
    exact h1
  have hlow : ∀ i < p, k.testBit i = true := by
    intro i hip
    by_contra hnt
    have hf : k.testBit i = false := Bool.eq_false_iff.mpr hnt
    have hi_lt : i < L := lt_trans hip hp_lt
    have hi_mem : i ∈ zeros := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hi_lt, by rw [getD_bitsOfNat hi_lt, hf]; rfl⟩
    have hpair : zeros.Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi_mem
    cases idx with
    | zero =>
      rw [← hp_eq] at hget
      omega
    | succ j =>
      have hlt := List.pairwise_iff_getElem.mp hpair 0 (j + 1) hpos hidx (Nat.zero_lt_succ j)
      rw [← hp_eq, hget] at hlt
      omega
  refine List.ext_getElem (by simp [bitsOfNat]) fun i hi _ => ?_
  have hiL : i < L := by simpa using hi
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_bitsOfNat hiL]
  simp only [bitsOfNat, List.getElem_map, List.getElem_range]
  rw [testBit_succ_of_low_ones k p hlow hp_false i]

theorem nextBits_bitsOfNat_last (L : ℕ) :
    nextBits (bitsOfNat L (2 ^ L - 1)) = none := by
  unfold nextBits
  dsimp only
  rw [length_bitsOfNat]
  have hempty : ((List.range L).filter fun i => !(bitsOfNat L (2 ^ L - 1)).getD i false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have hiL : i < L := List.mem_range.mp hi
    rw [getD_bitsOfNat hiL, testBit_two_pow_sub_one]
    simp [hiL]
  rw [hempty]
  rfl

theorem exists_nat_bitsOfNat_eq (L : ℕ) (f : Fin L → Bool) :
    ∃ k < 2 ^ L, ∀ i : Fin L, (bitsOfNat L k).getD i.val false = f i := by
  induction L with
  | zero => exact ⟨0, by norm_num, fun i => Fin.elim0 i⟩
  | succ L ih =>
    obtain ⟨q, hq, hq_eq⟩ := ih (fun i : Fin L => f i.succ)
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    refine ⟨2 * q + if f 0 then 1 else 0, by split_ifs <;> omega, ?_⟩
    intro i
    rw [getD_bitsOfNat i.isLt]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases h0 : f 0 <;> simp
    · intro j
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : (2 * q + if f 0 then 1 else 0) / 2 = q := by split_ifs <;> omega
      rw [hdiv, ← getD_bitsOfNat j.isLt, hq_eq j]

theorem computableInPolyTime_nextBits :
    ComputableInPolyTime nextBits encBits (encOption encBits) := by
  have hlen : ComputableInPolyTime (fun bs : List Bool => bs.length) encBits encUnary := by
    fun_prop
  have hrng : ComputableInPolyTime (fun bs : List Bool => List.range bs.length)
      encBits (encList encUnary) := ComputableInPolyTime.range.comp hlen
  have hzeros : ComputableInPolyTime
      (fun bs : List Bool => (List.range bs.length).filter fun i => !bs.getD i false)
      encBits (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrng ?_
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.fst encBits encUnary)
        (ComputableInPolyTime.snd encBits encUnary) false)
  have hisEmpty : ComputableInPolyTime
      (fun bs : List Bool =>
        ((List.range bs.length).filter fun i => !bs.getD i false).isEmpty)
      encBits encBool := (ComputableInPolyTime.listIsEmpty' encUnary).comp hzeros
  have hp : ComputableInPolyTime
      (fun bs : List Bool =>
        ((List.range bs.length).filter fun i => !bs.getD i false).getD 0 0)
      encBits encUnary :=
    ComputableInPolyTime.listGetDWithInput hzeros (ComputableInPolyTime.const 0) 0
  have hnext : ComputableInPolyTime
      (fun bs : List Bool =>
        let p := ((List.range bs.length).filter fun i => !bs.getD i false).getD 0 0
        (List.range bs.length).map fun i =>
          if decide (i < p) then false
          else if decide (i = p) then true
          else bs.getD i false)
      encBits encBits := by
    refine (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput hrng ?_)
    have hq_bs : ComputableInPolyTime (fun q : List Bool × ℕ => q.1)
        (encPair encBits encUnary) encBits := ComputableInPolyTime.fst encBits encUnary
    have hq_i : ComputableInPolyTime (fun q : List Bool × ℕ => q.2)
        (encPair encBits encUnary) encUnary := ComputableInPolyTime.snd encBits encUnary
    have hq_p := hp.comp hq_bs
    have hc1 := ComputableInPolyTime.unary_lt.comp (hq_i.prod hq_p)
    have hc2 := ComputableInPolyTime.unary_beq hq_i hq_p
    have hget := ComputableInPolyTime.bitsGetDWithInput hq_bs hq_i false
    exact hc1.ite (ComputableInPolyTime.const false)
      (hc2.ite (ComputableInPolyTime.const true) hget)
  unfold nextBits
  exact hisEmpty.ite (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.optionSome encBits).comp hnext)

/-! ## Lexicographic OHHAAN Selector & Decoded Allocations -/

/-- Lexicographic comparison for **OHHAAN** (minimize envy first, then maximize happiness). -/
@[expose] def betterOHHAAN (cur cand : Option ((ℕ × ℕ) × List ℕ)) : Option ((ℕ × ℕ) × List ℕ) :=
  cand.elim cur fun c =>
    cur.elim (some c) fun b =>
      if decide (c.1.1 < b.1.1) || (decide (c.1.1 = b.1.1) && decide (b.1.2 < c.1.2)) then
        some c
      else some b

theorem betterOHHAAN_sound {P : (ℕ × ℕ) × List ℕ → Prop}
    {a b : Option ((ℕ × ℕ) × List ℕ)}
    (ha : ∀ v, a = some v → P v) (hb : ∀ v, b = some v → P v) :
    ∀ v, betterOHHAAN a b = some v → P v := by
  intro v hv
  cases b with
  | none => exact ha v (by simpa [betterOHHAAN] using hv)
  | some c =>
    cases a with
    | none => exact hb v (by simpa [betterOHHAAN] using hv)
    | some d =>
      simp only [betterOHHAAN, Option.elim_some] at hv
      split_ifs at hv
      · exact hb v (by simpa using hv)
      · exact ha v (by simpa using hv)

theorem betterOHHAAN_le {a b : Option ((ℕ × ℕ) × List ℕ)} {c : (ℕ × ℕ) × List ℕ}
    (hb : b = some c) :
    ∃ r, betterOHHAAN a b = some r ∧
      (r.1.1 < c.1.1 ∨ (r.1.1 = c.1.1 ∧ c.1.2 ≤ r.1.2)) := by
  subst hb
  cases a with
  | none => exact ⟨c, rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  | some d =>
    simp only [betterOHHAAN, Option.elim_some]
    split_ifs with h
    · exact ⟨c, rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨d, rfl, ?_⟩
      by_cases hlt : d.1.1 < c.1.1
      · exact Or.inl hlt
      · right
        have hnotlt : ¬ c.1.1 < d.1.1 := fun h1 => h (Or.inl h1)
        have heq : c.1.1 = d.1.1 := by omega
        have hnotlt2 : ¬ d.1.2 < c.1.2 := fun h2 => h (Or.inr ⟨heq, h2⟩)
        exact ⟨heq.symm, by omega⟩

theorem betterOHHAAN_mono {a b : Option ((ℕ × ℕ) × List ℕ)} {d : (ℕ × ℕ) × List ℕ}
    (ha : a = some d) :
    ∃ r, betterOHHAAN a b = some r ∧
      (r.1.1 < d.1.1 ∨ (r.1.1 = d.1.1 ∧ d.1.2 ≤ r.1.2)) := by
  subst ha
  cases b with
  | none => exact ⟨d, rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  | some c =>
    simp only [betterOHHAAN, Option.elim_some]
    split_ifs with h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨c, rfl, ?_⟩
      rcases h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Nat.le_of_lt h2⟩
    · exact ⟨d, rfl, Or.inr ⟨rfl, le_rfl⟩⟩

theorem computableInPolyTime_betterOHHAAN :
    ComputableInPolyTime
      (fun p : Option ((ℕ × ℕ) × List ℕ) × Option ((ℕ × ℕ) × List ℕ) =>
        betterOHHAAN p.1 p.2)
      (encPair
        (encOption (encPair (encPair encUnary encUnary) (encList encNat)))
        (encOption (encPair (encPair encUnary encUnary) (encList encNat))))
      (encOption (encPair (encPair encUnary encUnary) (encList encNat))) := by
  let encCand := encPair (encPair encUnary encUnary) (encList encNat)
  let encOpt := encOption encCand
  let encP := encPair encOpt encOpt
  unfold betterOHHAAN
  refine ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.snd encOpt encOpt)
    (ComputableInPolyTime.fst encOpt encOpt) ?_
  let encPC := encPair encP encCand
  refine ComputableInPolyTime.optionElimWithInput
    ((ComputableInPolyTime.fst encOpt encOpt).comp (ComputableInPolyTime.fst encP encCand))
    ((ComputableInPolyTime.optionSome encCand).comp (ComputableInPolyTime.snd encP encCand)) ?_
  let encPCB := encPair encPC encCand
  have hc : ComputableInPolyTime (fun q : ((Option ((ℕ × ℕ) × List ℕ) ×
      Option ((ℕ × ℕ) × List ℕ)) × ((ℕ × ℕ) × List ℕ)) × ((ℕ × ℕ) × List ℕ) => q.1.2)
      encPCB encCand :=
    (ComputableInPolyTime.snd encP encCand).comp (ComputableInPolyTime.fst encPC encCand)
  have hb : ComputableInPolyTime (fun q : ((Option ((ℕ × ℕ) × List ℕ) ×
      Option ((ℕ × ℕ) × List ℕ)) × ((ℕ × ℕ) × List ℕ)) × ((ℕ × ℕ) × List ℕ) => q.2)
      encPCB encCand := ComputableInPolyTime.snd encPC encCand
  have hc1 := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encNat)).comp hc)
  have hc2 := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encNat)).comp hc)
  have hb1 := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encNat)).comp hb)
  have hb2 := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encNat)).comp hb)
  have hcond := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_lt.comp (hc1.prod hb1))
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hc1 hb1)
      (ComputableInPolyTime.unary_lt.comp (hb2.prod hc2)))
  exact hcond.ite ((ComputableInPolyTime.optionSome encCand).comp hc)
    ((ComputableInPolyTime.optionSome encCand).comp hb)

/-- Validity predicate for a `List ℕ` representing an injective allocation on `x`. -/
@[expose] def ValidAllocList (x : GHAInstance) (l : List ℕ) : Prop :=
  l.length = x.numAgents ∧ (∀ i (hi : i < l.length), l[i] < x.numHouses) ∧ l.Nodup

/-- Decode a `ValidAllocList` into a function `Fin x.numAgents → Fin x.numHouses`. -/
@[expose] def allocOfList {x : GHAInstance} {l : List ℕ} (hl : ValidAllocList x l) :
    Fin x.numAgents → Fin x.numHouses :=
  fun a => ⟨l[a.val]'(hl.1.symm ▸ a.isLt), hl.2.1 a.val (hl.1.symm ▸ a.isLt)⟩

theorem betterOHHAAN_eq (cur cand : Option ((ℕ × ℕ) × List ℕ)) :
    betterOHHAAN cur cand =
      cand.elim cur fun c =>
        cur.elim (some c) fun b =>
          if decide (c.1.1 < b.1.1) || (decide (c.1.1 = b.1.1) && decide (b.1.2 < c.1.2)) then
            some c
          else some b :=
  rfl

theorem betterOHHAAN_none_left (cand : Option ((ℕ × ℕ) × List ℕ)) :
    betterOHHAAN none cand = cand := by
  cases cand <;> rfl

theorem betterOHHAAN_none_right (cur : Option ((ℕ × ℕ) × List ℕ)) :
    betterOHHAAN cur none = cur :=
  rfl

theorem betterOHHAAN_some_some (b c : (ℕ × ℕ) × List ℕ) :
    betterOHHAAN (some b) (some c) =
      if decide (c.1.1 < b.1.1) || (decide (c.1.1 = b.1.1) && decide (b.1.2 < c.1.2)) then
        some c
      else some b :=
  rfl

theorem allocOfList_apply {x : GHAInstance} {l : List ℕ} (hl : ValidAllocList x l)
    (a : Fin x.numAgents) :
    allocOfList hl a = ⟨l[a.val]'(hl.1.symm ▸ a.isLt), hl.2.1 a.val (hl.1.symm ▸ a.isLt)⟩ :=
  rfl

theorem allocOfList_injective {x : GHAInstance} {l : List ℕ} (hl : ValidAllocList x l) :
    IsAllocation (allocOfList hl) := by
  intro a b hab
  have hval : l[a.val]'(hl.1.symm ▸ a.isLt) = l[b.val]'(hl.1.symm ▸ b.isLt) := Fin.mk.inj hab
  have hnod := List.nodup_iff_injective_getElem.mp hl.2.2
  have hinj := @hnod ⟨a.val, hl.1.symm ▸ a.isLt⟩ ⟨b.val, hl.1.symm ▸ b.isLt⟩ hval
  exact Fin.ext (Fin.mk.inj hinj)

/-! ## Encoding-Length Helpers -/

theorem length_encList_le_of_forall {α : Type} {enc : α ↪ List Bool}
    (l : List α) {B : ℕ} (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : (enc a).length ≤ B := hB a (List.mem_cons_self ..)
    have ht := ih fun x hx => hB x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    nlinarith

theorem length_encNat_le_add_one (a : ℕ) : (encNat a).length ≤ a + 1 := by
  have h1 := length_encNat_le_log2 (j := a) (N := a) le_rfl
  have h2 : Nat.log2 a ≤ a := Nat.log2_le_self a
  omega

end Papers.arxiv_2505_00296
