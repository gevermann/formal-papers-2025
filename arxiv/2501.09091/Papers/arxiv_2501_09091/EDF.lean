module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09091.Partition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable EDF Subroutine and Critical-Chain Volume Analysis (`arXiv:2501.09091`)

This module formalizes the sweep-line Earliest-Deadline-First (EDF) routine from Section 2 of
Syamantak Das and Andreas Wiese, *"A simpler QPTAS for scheduling jobs with precedence
constraints"* (`arXiv:2501.09091`, `main.tex:335-350`), together with its feasibility proof,
a Graham-style critical-chain lemma for precedence-constrained EDF, and the latest-deadline-first
backward-scan volume bound replacing the flawed analysis of `lemma:waste` and `lem:non-deg`.

## Main definitions

* `edfCmp`: total tie-broken deadline ordering on jobs.
* `edfStep`, `edfLoop`, `edfRun`: computable sweep-line EDF scheduler.
* `EdfInv`: loop invariant recording slot ranges, precedence readiness, machine capacity, and
  the EDF priority guarantee.

## Main results

* `edfRun_inv`, `isFeasibleOn_combine_edfRun`: invariant and feasibility of `edfRun` combined
  with recursive subinterval schedules.
* `exists_ancestor_at_badSlot`, `exists_chain_covering_badSlots`: Graham-style critical-chain
  lemma covering all `b`-bad slots in any subinterval `[c₁, c₂)`.
* `card_discarded_block_le`, `card_discarded_nonDeg_le`: backward-scan volume bound on discarded
  non-degenerate top jobs.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset

/-! ### Computable EDF subroutine (Section 2, `main.tex:335-350`) -/

section EDF

/-- Total order on jobs sorting non-decreasingly by deadline `d`, breaking ties by `≤` on `J`. -/
@[expose] def edfCmp {J : Type*} [LinearOrder J] (d : J → ℕ) (a b : J) : Prop :=
  d a < d b ∨ (d a = d b ∧ a ≤ b)

instance {J : Type*} [LinearOrder J] (d : J → ℕ) : DecidableRel (edfCmp d) := fun a b =>
  inferInstanceAs (Decidable (d a < d b ∨ (d a = d b ∧ a ≤ b)))

/-- `edfCmp d` is a total relation. -/
theorem edfCmp_total {J : Type*} [LinearOrder J] (d : J → ℕ) : Std.Total (edfCmp d) :=
  ⟨fun a b => by
    rcases lt_trichotomy (d a) (d b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)⟩

/-- `edfCmp d` is transitive. -/
theorem edfCmp_trans {J : Type*} [LinearOrder J] (d : J → ℕ) : IsTrans J (edfCmp d) :=
  ⟨fun a b c h1 h2 => by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩⟩

/-- `edfCmp d` is antisymmetric. -/
theorem edfCmp_antisymm {J : Type*} [LinearOrder J] (d : J → ℕ) : Std.Antisymm (edfCmp d) :=
  ⟨fun a b h1 h2 => by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · omega
    · omega
    · omega
    · exact le_antisymm l1 l2⟩

/-- One time-slot step of EDF at slot `t`: pick up to `m - busy t` ready unscheduled top jobs
with smallest deadlines and assign them to slot `t`. -/
def edfStep {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop) [DecidableRel prec]
    (busy : ℕ → ℕ) (topSet : Finset J) (r d : J → ℕ)
    (t : ℕ) (sched : Finset J) (slot : J → ℕ) : Finset J × (J → ℕ) :=
  have : Std.Total (edfCmp d) := edfCmp_total d
  have : IsTrans J (edfCmp d) := edfCmp_trans d
  have : Std.Antisymm (edfCmp d) := edfCmp_antisymm d
  let elig := topSet.filter fun j =>
    j ∉ sched ∧ r j ≤ t ∧ t < d j ∧ ∀ u ∈ topSet, prec u j → u ∈ sched ∨ d u ≤ t
  let chosen := ((elig.sort (edfCmp d)).take (m - busy t)).toFinset
  (sched ∪ chosen, fun j => if j ∈ chosen then t else slot j)

/-- Sweep-line EDF loop running from slot `t` for `len` consecutive unit time slots. -/
def edfLoop {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop) [DecidableRel prec]
    (busy : ℕ → ℕ) (topSet : Finset J) (r d : J → ℕ) :
    ℕ → ℕ → Finset J → (J → ℕ) → Finset J × (J → ℕ)
  | _, 0, sched, slot => (sched, slot)
  | t, len + 1, sched, slot =>
    let res := edfStep m prec busy topSet r d t sched slot
    edfLoop m prec busy topSet r d (t + 1) len res.1 res.2

/-- Run EDF on `topSet` over the discrete interval `I = [I.lo, I.hi)`. Returns `(sched, slot)`
where `sched ⊆ topSet` are the scheduled top jobs and `slot` assigns their start times. -/
def edfRun {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop) [DecidableRel prec]
    (busy : ℕ → ℕ) (topSet : Finset J) (r d : J → ℕ) (I : TimeInterval) :
    Finset J × (J → ℕ) :=
  edfLoop m prec busy topSet r d I.lo I.len ∅ (fun _ => 0)

/-- Invariant maintained by `edfLoop` after processing slots `[lo, t)`. -/
structure EdfInv {J : Type*} (m : ℕ) (prec : J → J → Prop) (busy : ℕ → ℕ)
    (topSet : Finset J) (r d : J → ℕ) (lo t : ℕ)
    (sched : Finset J) (slot : J → ℕ) : Prop where
  /-- Scheduled jobs belong to `topSet`. -/
  sub_top : sched ⊆ topSet
  /-- Scheduled jobs lie in `[lo, t)` and within their `[r j, d j)` window. -/
  slot_range : ∀ j ∈ sched, lo ≤ slot j ∧ slot j < t ∧ r j ≤ slot j ∧ slot j < d j
  /-- Every predecessor `u ∈ topSet` of a scheduled job `v ∈ sched` was either scheduled before
  `slot v` or already past its deadline by `slot v`. -/
  pred_done : ∀ u ∈ topSet, ∀ v ∈ sched, prec u v →
    (u ∈ sched ∧ slot u < slot v) ∨ d u ≤ slot v
  /-- Machine capacity holds at every slot. -/
  cap_le : ∀ τ, busy τ + #(sched.filter fun j => slot j = τ) ≤ m
  /-- EDF priority guarantee at every processed slot `τ ∈ [lo, t)`. -/
  priority : ∀ τ, lo ≤ τ → τ < t → ∀ j ∈ topSet,
    (j ∉ sched ∨ τ < slot j) → r j ≤ τ → τ < d j →
    (∀ u ∈ topSet, prec u j → (u ∈ sched ∧ slot u < τ) ∨ d u ≤ τ) →
    busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ d j) = m

/-- Precedence feasibility on `sched` follows immediately from `EdfInv`. -/
theorem EdfInv.prec_le {J : Type*} {m : ℕ} {prec : J → J → Prop} {busy : ℕ → ℕ}
    {topSet : Finset J} {r d : J → ℕ} {lo t : ℕ} {sched : Finset J} {slot : J → ℕ}
    (hinv : EdfInv m prec busy topSet r d lo t sched slot)
    {u v : J} (hu : u ∈ sched) (hv : v ∈ sched) (huv : prec u v) :
    slot u + 1 ≤ slot v := by
  rcases hinv.pred_done u (hinv.sub_top hu) v hv huv with ⟨_, hlt⟩ | hdu
  · omega
  · have := (hinv.slot_range u hu).2.2.2
    omega

/-- Initial EDF invariant before any slots are processed. -/
theorem edfInv_init {J : Type*} (m : ℕ) (prec : J → J → Prop) {busy : ℕ → ℕ}
    (hbusy : ∀ τ, busy τ ≤ m) (topSet : Finset J) (r d : J → ℕ) (lo : ℕ) :
    EdfInv m prec busy topSet r d lo lo ∅ (fun _ => 0) where
  sub_top := Finset.empty_subset _
  slot_range j hj := by simp at hj
  pred_done _ _ v hv := by simp at hv
  cap_le τ := by simpa using hbusy τ
  priority τ h1 h2 := by omega

/-- Single-step preservation of `EdfInv` under `edfStep`. -/
theorem EdfInv.step {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {busy : ℕ → ℕ} (hbusy : ∀ τ, busy τ ≤ m)
    {topSet : Finset J} {r d : J → ℕ} {lo t : ℕ} (hlo : lo ≤ t)
    {sched : Finset J} {slot : J → ℕ}
    (hinv : EdfInv m prec busy topSet r d lo t sched slot) :
    let res := edfStep m prec busy topSet r d t sched slot
    EdfInv m prec busy topSet r d lo (t + 1) res.1 res.2 := by
  intro res
  have : Std.Total (edfCmp d) := edfCmp_total d
  have : IsTrans J (edfCmp d) := edfCmp_trans d
  have : Std.Antisymm (edfCmp d) := edfCmp_antisymm d
  set elig := topSet.filter fun j =>
    j ∉ sched ∧ r j ≤ t ∧ t < d j ∧ ∀ u ∈ topSet, prec u j → u ∈ sched ∨ d u ≤ t
  set L := elig.sort (edfCmp d)
  set chosen := (L.take (m - busy t)).toFinset
  have hres1 : res.1 = sched ∪ chosen := rfl
  have hres2 : res.2 = fun j => if j ∈ chosen then t else slot j := rfl
  have hchosen_sub_elig : chosen ⊆ elig := by
    intro j hj
    exact (Finset.mem_sort (edfCmp d)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hj))
  have hchosen_sub_top : chosen ⊆ topSet := fun j hj =>
    (Finset.mem_filter.mp (hchosen_sub_elig hj)).1
  have hdisj : Disjoint sched chosen := by
    rw [Finset.disjoint_left]
    intro j hjS hjC
    exact (Finset.mem_filter.mp (hchosen_sub_elig hjC)).2.1 hjS
  have hslot_old : ∀ j ∈ sched, res.2 j = slot j := fun j hj => by
    have hnot : j ∉ chosen := Finset.disjoint_left.mp hdisj hj
    simp [hres2, hnot]
  have hslot_new : ∀ j ∈ chosen, res.2 j = t := fun j hj => by
    simp [hres2, hj]
  have hL_nodup : L.Nodup := Finset.sort_nodup elig (edfCmp d)
  have hchosen_card : #chosen = min L.length (m - busy t) := by
    rw [List.toFinset_card_of_nodup hL_nodup.take, List.length_take, min_comm]
  have hfilter_lt : ∀ τ < t,
      (res.1.filter fun j => res.2 j = τ) = (sched.filter fun j => slot j = τ) := by
    intro τ hτ
    ext j
    simp only [hres1, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hjS | hjC, heq⟩
      · rw [hslot_old j hjS] at heq; exact ⟨hjS, heq⟩
      · rw [hslot_new j hjC] at heq; omega
    · rintro ⟨hjS, heq⟩
      exact ⟨Or.inl hjS, by rw [hslot_old j hjS]; exact heq⟩
  have hfilter_t : (res.1.filter fun j => res.2 j = t) = chosen := by
    ext j
    simp only [hres1, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hjS | hjC, heq⟩
      · rw [hslot_old j hjS] at heq
        have := (hinv.slot_range j hjS).2.1
        omega
      · exact hjC
    · intro hjC
      exact ⟨Or.inr hjC, hslot_new j hjC⟩
  have hfilter_gt : ∀ τ, t < τ → (res.1.filter fun j => res.2 j = τ) = ∅ := by
    intro τ hτ
    ext j
    simp only [hres1, Finset.mem_filter, Finset.mem_union, Finset.notMem_empty, iff_false]
    rintro ⟨hjS | hjC, heq⟩
    · rw [hslot_old j hjS] at heq
      have := (hinv.slot_range j hjS).2.1
      omega
    · rw [hslot_new j hjC] at heq
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hres1]
    exact Finset.union_subset hinv.sub_top hchosen_sub_top
  · intro j hj
    rw [hres1, Finset.mem_union] at hj
    rcases hj with hjS | hjC
    · rw [hslot_old j hjS]
      have hr := hinv.slot_range j hjS
      exact ⟨hr.1, Nat.lt_succ_of_lt hr.2.1, hr.2.2⟩
    · rw [hslot_new j hjC]
      have he := (Finset.mem_filter.mp (hchosen_sub_elig hjC)).2
      exact ⟨hlo, Nat.lt_succ_self t, he.2.1, he.2.2.1⟩
  · intro u huTop v hv huv
    rw [hres1, Finset.mem_union] at hv
    rcases hv with hvS | hvC
    · rw [hslot_old v hvS]
      rcases hinv.pred_done u huTop v hvS huv with ⟨huS, hlt⟩ | hdu
      · exact Or.inl ⟨hres1 ▸ Finset.mem_union_left chosen huS, by rwa [hslot_old u huS]⟩
      · exact Or.inr hdu
    · rw [hslot_new v hvC]
      rcases (Finset.mem_filter.mp (hchosen_sub_elig hvC)).2.2.2.2 u huTop huv with huS | hdu
      · exact Or.inl ⟨hres1 ▸ Finset.mem_union_left chosen huS,
          by rw [hslot_old u huS]; exact (hinv.slot_range u huS).2.1⟩
      · exact Or.inr hdu
  · intro τ
    rcases lt_trichotomy τ t with hlt | rfl | hgt
    · rw [hfilter_lt τ hlt]
      exact hinv.cap_le τ
    · rw [hfilter_t, hchosen_card]
      have := hbusy τ
      omega
    · rw [hfilter_gt τ hgt, Finset.card_empty, Nat.add_zero]
      exact hbusy τ
  · intro τ hloτ hτ j hjTop hjNot hrj hdj hpred
    rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hlt | hEq
    · have hfilt : (res.1.filter fun x => res.2 x = τ ∧ d x ≤ d j) =
          (sched.filter fun x => slot x = τ ∧ d x ≤ d j) := by
        ext x
        simp only [hres1, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hxS | hxC, heq, hd⟩
          · rw [hslot_old x hxS] at heq; exact ⟨hxS, heq, hd⟩
          · rw [hslot_new x hxC] at heq; omega
        · rintro ⟨hxS, heq, hd⟩
          exact ⟨Or.inl hxS, by rw [hslot_old x hxS]; exact heq, hd⟩
      rw [hfilt]
      refine hinv.priority τ hloτ hlt j hjTop ?_ hrj hdj ?_
      · rcases hjNot with hjNot | hjGt
        · exact Or.inl (fun hjS => hjNot (hres1 ▸ Finset.mem_union_left chosen hjS))
        · by_cases hjS : j ∈ sched
          · exact Or.inr (by rwa [hslot_old j hjS] at hjGt)
          · exact Or.inl hjS
      · intro u huTop huj
        rcases hpred u huTop huj with ⟨huRes, huslot⟩ | hdu
        · rw [hres1, Finset.mem_union] at huRes
          rcases huRes with huS | huC
          · rw [hslot_old u huS] at huslot
            exact Or.inl ⟨huS, huslot⟩
          · rw [hslot_new u huC] at huslot
            omega
        · exact Or.inr hdu
    · subst hEq
      have hjNotS : j ∉ sched := by
        intro hjS
        rcases hjNot with hjNot | hjGt
        · exact hjNot (hres1 ▸ Finset.mem_union_left chosen hjS)
        · rw [hslot_old j hjS] at hjGt
          have := (hinv.slot_range j hjS).2.1
          omega
      have hjNotC : j ∉ chosen := by
        intro hjC
        rcases hjNot with hjNot | hjGt
        · exact hjNot (hres1 ▸ Finset.mem_union_right sched hjC)
        · rw [hslot_new j hjC] at hjGt
          omega
      have hjElig : j ∈ elig := by
        rw [Finset.mem_filter]
        refine ⟨hjTop, hjNotS, hrj, hdj, fun u huTop huj => ?_⟩
        rcases hpred u huTop huj with ⟨huRes, huslot⟩ | hdu
        · rw [hres1, Finset.mem_union] at huRes
          rcases huRes with huS | huC
          · exact Or.inl huS
          · rw [hslot_new u huC] at huslot; omega
        · exact Or.inr hdu
      have hjL : j ∈ L := (Finset.mem_sort (edfCmp d)).mpr hjElig
      have hcap_le_L : m - busy τ < L.length := by
        by_contra hge
        push Not at hge
        have htake : L.take (m - busy τ) = L := List.take_of_length_le hge
        exact hjNotC (List.mem_toFinset.mpr (by rw [htake]; exact hjL))
      have hchosen_d : ∀ x ∈ chosen, d x ≤ d j := by
        intro x hx
        have hxTake : x ∈ L.take (m - busy τ) := List.mem_toFinset.mp hx
        obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem hxTake
        rw [List.length_take] at hix_lt
        have hix_L : ix < L.length := lt_of_lt_of_le hix_lt (min_le_right _ _)
        have hix_cap : ix < m - busy τ := lt_of_lt_of_le hix_lt (min_le_left _ _)
        rw [List.getElem_take] at hix_eq
        obtain ⟨ij, hij_lt, hij_eq⟩ := List.getElem_of_mem hjL
        have hij_ge : m - busy τ ≤ ij := by
          by_contra hltj
          push Not at hltj
          have : j ∈ L.take (m - busy τ) := by
            rw [List.mem_iff_getElem]
            refine ⟨ij, by rw [List.length_take]; omega, ?_⟩
            rw [List.getElem_take]; exact hij_eq
          exact hjNotC (List.mem_toFinset.mpr this)
        have hsorted := Finset.pairwise_sort elig (edfCmp d)
        have hcmp : edfCmp d L[ix] L[ij] :=
          List.pairwise_iff_getElem.mp hsorted ix ij hix_L hij_lt (by omega)
        rw [hix_eq, hij_eq] at hcmp
        rcases hcmp with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have hfilt_eq : (res.1.filter fun x => res.2 x = τ ∧ d x ≤ d j) = chosen := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hx1, hx2, _⟩
          have : x ∈ res.1.filter (fun y => res.2 y = τ) := Finset.mem_filter.mpr ⟨hx1, hx2⟩
          rwa [hfilter_t] at this
        · intro hxC
          exact ⟨hres1 ▸ Finset.mem_union_right sched hxC, hslot_new x hxC, hchosen_d x hxC⟩
      rw [hfilt_eq, hchosen_card, min_eq_right hcap_le_L.le]
      have := hbusy τ
      omega

/-- Preservation of `EdfInv` across `edfLoop`. -/
theorem edfLoop_inv {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {busy : ℕ → ℕ} (hbusy : ∀ τ, busy τ ≤ m)
    {topSet : Finset J} {r d : J → ℕ} {lo : ℕ} :
    ∀ (len t : ℕ), lo ≤ t → ∀ {sched : Finset J} {slot : J → ℕ},
      EdfInv m prec busy topSet r d lo t sched slot →
      let res := edfLoop m prec busy topSet r d t len sched slot
      EdfInv m prec busy topSet r d lo (t + len) res.1 res.2
  | 0, t, _, _, _, hinv => by simpa [edfLoop] using hinv
  | len + 1, t, hlo, sched, slot, hinv => by
    have hstep := hinv.step hbusy hlo
    have hih := edfLoop_inv hbusy len (t + 1) (by omega) hstep
    simpa [edfLoop, Nat.add_assoc, Nat.add_comm 1] using hih

/-- Full invariant of `edfRun` on `I` (when `I.lo ≤ I.hi`). -/
theorem edfRun_inv {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {busy : ℕ → ℕ} (hbusy : ∀ τ, busy τ ≤ m)
    {topSet : Finset J} {r d : J → ℕ} {I : TimeInterval} (hI : I.lo ≤ I.hi) :
    let res := edfRun m prec busy topSet r d I
    EdfInv m prec busy topSet r d I.lo I.hi res.1 res.2 := by
  have h := edfLoop_inv (prec := prec) hbusy I.len I.lo le_rfl
    (edfInv_init m prec hbusy topSet r d I.lo)
  have heq : I.lo + I.len = I.hi := TimeInterval.lo_add_len hI
  simpa [edfRun, heq] using h

/-- Combining a feasible base schedule `(baseS, baseSlot)` on `G ∪ bottomJobs` with `edfRun`
on `topJobs` yields a feasible partial schedule on `baseS ∪ edfSched` inside `I`. -/
theorem isFeasibleOn_combine_edfRun {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} (hI : I.lo ≤ I.hi)
    {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    {baseS : Finset J} {baseSlot : J → ℕ}
    (hbase_sub : baseS ⊆ G ∪ bottomJobs prec P G σ Jbar)
    (hbase_feas : IsFeasibleOn m prec I baseS baseSlot)
    (hbase_seg : ∀ u ∈ baseS, (P.seg (fixedSegIdx prec P G σ u)).contains (baseSlot u)) :
    let topSet := topJobs prec P G σ Jbar
    let busy := fun τ => #(baseS.filter fun u => baseSlot u = τ)
    let r := releaseDate prec P G σ Jbar
    let d := deadline prec P G σ Jbar
    let res := edfRun m prec busy topSet r d I
    let combSlot := fun j => if j ∈ baseS then baseSlot j else res.2 j
    Disjoint baseS res.1 ∧ IsFeasibleOn m prec I (baseS ∪ res.1) combSlot := by
  intro topSet busy r d res combSlot
  have hinv := edfRun_inv (m := m) (prec := prec) (busy := busy)
    (fun τ => hbase_feas.card_le τ) (topSet := topSet) (r := r) (d := d) hI
  have hdisj_top : Disjoint baseS topSet := by
    rw [Finset.disjoint_left]
    intro u huB huT
    have huF := hbase_sub huB
    rw [mem_topJobs] at huT
    rcases Finset.mem_union.mp huF with huG | huBot
    · exact (Finset.mem_sdiff.mp huT.1).2 huG
    · exact huT.2 huBot
  have hdisj : Disjoint baseS res.1 := hdisj_top.mono_right hinv.sub_top
  refine ⟨hdisj, ⟨?_, ?_, ?_⟩⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hjB | hjE
    · simp only [combSlot, hjB, ↓reduceIte]
      exact hbase_feas.slot_mem j hjB
    · have hjnotB : j ∉ baseS := Finset.disjoint_right.mp hdisj hjE
      simp only [combSlot, hjnotB, ↓reduceIte]
      have hr := hinv.slot_range j hjE
      exact ⟨hr.1, hr.2.1⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huB | huE <;>
      rcases Finset.mem_union.mp hv with hvB | hvE
    · simp only [combSlot, huB, hvB, ↓reduceIte]
      exact hbase_feas.prec_le u huB v hvB huv
    · have hvnotB : v ∉ baseS := Finset.disjoint_right.mp hdisj hvE
      simp only [combSlot, huB, hvnotB, ↓reduceIte]
      have hu_seg := hbase_seg u huB
      rw [TimeInterval.contains_iff] at hu_seg
      have hru : (P.seg (fixedSegIdx prec P G σ u)).hi ≤ r v :=
        (releaseDate_le_iff.mp le_rfl).2 u (hbase_sub huB) huv
      have hrv : r v ≤ res.2 v := (hinv.slot_range v hvE).2.2.1
      omega
    · have hunotB : u ∉ baseS := Finset.disjoint_right.mp hdisj huE
      simp only [combSlot, hunotB, hvB, ↓reduceIte]
      have hv_seg := hbase_seg v hvB
      rw [TimeInterval.contains_iff] at hv_seg
      have hdu : d u ≤ (P.seg (fixedSegIdx prec P G σ v)).lo :=
        (le_deadline_iff.mp le_rfl).2 v (hbase_sub hvB) huv
      have hud : res.2 u < d u := (hinv.slot_range u huE).2.2.2
      omega
    · have hunotB : u ∉ baseS := Finset.disjoint_right.mp hdisj huE
      have hvnotB : v ∉ baseS := Finset.disjoint_right.mp hdisj hvE
      simp only [combSlot, hunotB, hvnotB, ↓reduceIte]
      exact hinv.prec_le huE hvE huv
  · intro τ
    have hsplit : ((baseS ∪ res.1).filter fun j => combSlot j = τ) =
        (baseS.filter fun j => baseSlot j = τ) ∪ (res.1.filter fun j => res.2 j = τ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_union, combSlot]
      constructor
      · rintro ⟨hjB | hjE, heq⟩
        · simp only [hjB, ↓reduceIte] at heq; exact Or.inl ⟨hjB, heq⟩
        · have hjnotB : j ∉ baseS := Finset.disjoint_right.mp hdisj hjE
          simp only [hjnotB, ↓reduceIte] at heq; exact Or.inr ⟨hjE, heq⟩
      · rintro (⟨hjB, heq⟩ | ⟨hjE, heq⟩)
        · exact ⟨Or.inl hjB, by simp [hjB, heq]⟩
        · have hjnotB : j ∉ baseS := Finset.disjoint_right.mp hdisj hjE
          exact ⟨Or.inr hjE, by simp [hjnotB, heq]⟩
    have hdisj_f : Disjoint (baseS.filter fun j => baseSlot j = τ)
        (res.1.filter fun j => res.2 j = τ) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hsplit, Finset.card_union_of_disjoint hdisj_f]
    exact hinv.cap_le τ

/-! ### Critical Chain Lemma for EDF with precedence constraints -/

/-- At a `b`-bad slot `τ ∈ [lo, hi)` (fewer than `m` machines occupied by `busy τ` plus
scheduled jobs of deadline `≤ b`), any job `x ∈ topSet` with `r x ≤ τ`, `d x ≤ b`, not yet
scheduled at or before `τ` and with `τ < d x`, has an ancestor `y ∈ sched` with `prec y x`
scheduled at slot `τ` itself. -/
theorem exists_ancestor_at_badSlot {J : Type*} {m : ℕ} {prec : J → J → Prop}
    (hord : IsStrictOrder J prec) {busy : ℕ → ℕ}
    {topSet : Finset J} {r d : J → ℕ}
    (hr_mono : ∀ u v, prec u v → r u ≤ r v)
    (hd_mono : ∀ u v, prec u v → d u ≤ d v)
    {lo hi : ℕ} {sched : Finset J} {slot : J → ℕ}
    (hinv : EdfInv m prec busy topSet r d lo hi sched slot)
    {b τ : ℕ} (hloτ : lo ≤ τ) (hτhi : τ < hi)
    (hbad : busy τ + #(sched.filter fun y => slot y = τ ∧ d y ≤ b) < m)
    {x : J} (hxTop : x ∈ topSet) (hxNot : x ∉ sched ∨ τ < slot x)
    (hrx : r x ≤ τ) (hdx : τ < d x) (hdb : d x ≤ b) :
    ∃ y ∈ sched, prec y x ∧ slot y = τ := by
  classical
  let A : Finset J := topSet.filter fun u =>
    prec u x ∧ (u ∉ sched ∨ τ ≤ slot u) ∧ τ < d u
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hready : ∀ u ∈ topSet, prec u x → (u ∈ sched ∧ slot u < τ) ∨ d u ≤ τ := by
      intro u huTop hux
      by_contra hnot
      push Not at hnot
      have huA : u ∈ A := by
        rw [Finset.mem_filter]
        refine ⟨huTop, hux, ?_, hnot.2⟩
        by_cases huS : u ∈ sched
        · exact Or.inr (hnot.1 huS)
        · exact Or.inl huS
      rw [hemp] at huA
      exact Finset.notMem_empty u huA
    have hfull := hinv.priority τ hloτ hτhi x hxTop hxNot hrx hdx hready
    have hsub : (sched.filter fun y => slot y = τ ∧ d y ≤ d x) ⊆
        (sched.filter fun y => slot y = τ ∧ d y ≤ b) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.1, hy.2.2.trans hdb⟩
    have hcard := Finset.card_le_card hsub
    omega
  have hexMin : ∀ (S : Finset J), S.Nonempty → ∃ y ∈ S, ∀ u ∈ S, ¬ prec u y := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro ⟨z, hz⟩
      by_cases hmin : ∀ u ∈ S, ¬ prec u z
      · exact ⟨z, hz, hmin⟩
      · push Not at hmin
        let S' := S.filter fun u => prec u z
        have hS'ne : S'.Nonempty := by
          obtain ⟨u, huS, huz⟩ := hmin
          exact ⟨u, Finset.mem_filter.mpr ⟨huS, huz⟩⟩
        have hS'sub : S' ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ S, fun heq => ?_⟩
          have : z ∈ S' := heq.symm ▸ hz
          exact hord.irrefl z (Finset.mem_filter.mp this).2
        obtain ⟨y, hyS', hymin⟩ := ih S' hS'sub hS'ne
        rw [Finset.mem_filter] at hyS'
        refine ⟨y, hyS'.1, fun u huS huy => ?_⟩
        exact hymin u (Finset.mem_filter.mpr ⟨huS, hord.trans u y z huy hyS'.2⟩) huy
  obtain ⟨y, hyA, hyMin⟩ := hexMin A hAne
  rw [Finset.mem_filter] at hyA
  obtain ⟨hyTop, hyx, hyNot, hdy⟩ := hyA
  have hry : r y ≤ τ := (hr_mono y x hyx).trans hrx
  have hdyb : d y ≤ b := (hd_mono y x hyx).trans hdb
  have hyReady : ∀ u ∈ topSet, prec u y → (u ∈ sched ∧ slot u < τ) ∨ d u ≤ τ := by
    intro u huTop huy
    by_contra hnot
    push Not at hnot
    have huA : u ∈ A := by
      rw [Finset.mem_filter]
      refine ⟨huTop, hord.trans u y x huy hyx, ?_, hnot.2⟩
      by_cases huS : u ∈ sched
      · exact Or.inr (hnot.1 huS)
      · exact Or.inl huS
    exact hyMin u huA huy
  by_contra hno
  push Not at hno
  have hyStrict : y ∉ sched ∨ τ < slot y := by
    rcases hyNot with hyNotS | hyGe
    · exact Or.inl hyNotS
    · by_cases hyS : y ∈ sched
      · have hne : slot y ≠ τ := hno y hyS hyx
        exact Or.inr (by omega)
      · exact Or.inl hyS
  have hfull := hinv.priority τ hloτ hτhi y hyTop hyStrict hry hdy hyReady
  have hsub : (sched.filter fun z => slot z = τ ∧ d z ≤ d y) ⊆
      (sched.filter fun z => slot z = τ ∧ d z ≤ b) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hdyb⟩
  have hcard := Finset.card_le_card hsub
  omega

/-- **Graham-style Critical Chain Lemma for EDF**: on any subinterval `[c₁, c₂) ⊆ [lo, hi)`,
if a job `x ∈ topSet` with `r x ≤ c₁`, `d x ≤ b` is still unscheduled after `c₂ - 1` (either
discarded with `c₂ ≤ d x`, or scheduled at `slot x ≥ c₂`), then there is a strict precedence
chain `c` of jobs in `sched` all running inside `[c₁, c₂)` whose length equals the number of
`b`-bad slots in `[c₁, c₂)`. -/
theorem exists_chain_covering_badSlots {J : Type*} {m : ℕ} {prec : J → J → Prop}
    (hord : IsStrictOrder J prec) {busy : ℕ → ℕ}
    {topSet : Finset J} {r d : J → ℕ}
    (hr_mono : ∀ u v, prec u v → r u ≤ r v)
    (hd_mono : ∀ u v, prec u v → d u ≤ d v)
    {lo hi : ℕ} {sched : Finset J} {slot : J → ℕ}
    (hinv : EdfInv m prec busy topSet r d lo hi sched slot)
    {b c₁ c₂ : ℕ} (hlo : lo ≤ c₁) (hhi : c₂ ≤ hi)
    {x : J} (hxTop : x ∈ topSet)
    (hxPend : (x ∉ sched ∧ c₂ ≤ d x) ∨ (x ∈ sched ∧ c₂ ≤ slot x))
    (hrx : r x ≤ c₁) (hdb : d x ≤ b) :
    ∃ c : List J, c.IsChain prec ∧
      (∀ z ∈ c, z ∈ sched ∧ c₁ ≤ slot z ∧ slot z < c₂) ∧
      c.length = #((Finset.Ico c₁ c₂).filter fun τ =>
        busy τ + #(sched.filter fun y => slot y = τ ∧ d y ≤ b) < m) := by
  classical
  suffices hgen : ∀ (k c₂ : ℕ), c₂ - c₁ = k → c₂ ≤ hi →
      ∀ (x : J), x ∈ topSet →
        ((x ∉ sched ∧ c₂ ≤ d x) ∨ (x ∈ sched ∧ c₂ ≤ slot x)) →
        r x ≤ c₁ → d x ≤ b →
      ∃ c : List J, c.IsChain prec ∧
        (∀ z ∈ c, z ∈ sched ∧ c₁ ≤ slot z ∧ slot z < c₂) ∧
        (∀ z ∈ c, prec z x) ∧
        c.length = #((Finset.Ico c₁ c₂).filter fun τ =>
          busy τ + #(sched.filter fun y => slot y = τ ∧ d y ≤ b) < m) by
    obtain ⟨c, hc, hmem, _, hlen⟩ := hgen (c₂ - c₁) c₂ rfl hhi x hxTop hxPend hrx hdb
    exact ⟨c, hc, hmem, hlen⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c₂ hk hc₂hi x hxTop hxPend hrx hdb
    set B := (Finset.Ico c₁ c₂).filter fun τ =>
      busy τ + #(sched.filter fun y => slot y = τ ∧ d y ≤ b) < m
    by_cases hBne : B.Nonempty
    · set τ := B.max' hBne
      have hτB : τ ∈ B := Finset.max'_mem B hBne
      have hτIco : τ ∈ Finset.Ico c₁ c₂ := (Finset.mem_filter.mp hτB).1
      have hτ1 : c₁ ≤ τ := (Finset.mem_Ico.mp hτIco).1
      have hτ2 : τ < c₂ := (Finset.mem_Ico.mp hτIco).2
      have hτbad : busy τ + #(sched.filter fun y => slot y = τ ∧ d y ≤ b) < m :=
        (Finset.mem_filter.mp hτB).2
      have hxNot : x ∉ sched ∨ τ < slot x := by
        rcases hxPend with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr (by omega)
      have hdx : τ < d x := by
        rcases hxPend with ⟨_, h2⟩ | ⟨h1, h2⟩
        · omega
        · have := (hinv.slot_range x h1).2.2.2; omega
      obtain ⟨y, hyS, hyx, hyslot⟩ := exists_ancestor_at_badSlot hord hr_mono hd_mono hinv
        (hlo.trans hτ1) (lt_of_lt_of_le hτ2 hc₂hi) hτbad hxTop hxNot (hrx.trans hτ1) hdx hdb
      have hlt_k : τ - c₁ < k := by omega
      obtain ⟨c', hc'chain, hc'mem, hc'prec, hc'len⟩ := ih (τ - c₁) hlt_k τ rfl
        (hτ2.le.trans hc₂hi) y (hinv.sub_top hyS) (Or.inr ⟨hyS, hyslot.ge⟩)
        ((hr_mono y x hyx).trans hrx) ((hd_mono y x hyx).trans hdb)
      refine ⟨c' ++ [y], ?_, ?_, ?_, ?_⟩
      · exact List.isChain_append.mpr ⟨hc'chain, List.isChain_singleton y,
          fun u hu v hv => by
            rw [List.head?_singleton, Option.mem_def] at hv
            have hv_eq : v = y := Option.some.inj hv.symm
            rw [hv_eq]
            exact hc'prec u (List.mem_of_getLast? (Option.mem_def.mp hu))⟩
      · intro z hz
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz' | rfl
        · have hm := hc'mem z hz'
          exact ⟨hm.1, hm.2.1, hm.2.2.trans hτ2⟩
        · exact ⟨hyS, by omega, by omega⟩
      · intro z hz
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz' | rfl
        · exact hord.trans z y x (hc'prec z hz') hyx
        · exact hyx
      · rw [List.length_append, List.length_singleton, hc'len]
        have hBeq : B = insert τ ((Finset.Ico c₁ τ).filter fun s =>
            busy s + #(sched.filter fun y => slot y = s ∧ d y ≤ b) < m) := by
          ext s
          simp only [B, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
          constructor
          · intro ⟨⟨hs1, hs2⟩, hsbad⟩
            have hsle : s ≤ τ := Finset.le_max' B s
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs1, hs2⟩, hsbad⟩)
            rcases eq_or_lt_of_le hsle with rfl | hslt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hs1, hslt⟩, hsbad⟩
          · rintro (rfl | ⟨⟨hs1, hs2⟩, hsbad⟩)
            · exact ⟨⟨hτ1, hτ2⟩, hτbad⟩
            · exact ⟨⟨hs1, hs2.trans hτ2⟩, hsbad⟩
        have hτnot : τ ∉ ((Finset.Ico c₁ τ).filter fun s =>
            busy s + #(sched.filter fun y => slot y = s ∧ d y ≤ b) < m) := by
          simp
        rw [hBeq, Finset.card_insert_of_notMem hτnot]
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      exact ⟨[], List.isChain_nil, by simp, by simp, by simp [hBne]⟩

/-! ### Latest-deadline-first backward-scan EDF volume bound -/

/-- Volume bound on a single backward-scan block `[a, b)` of a uniform partition of length `lam`:
if every subinterval `[a + s * lam, a + (s + 1) * lam) ⊆ [a, b)` has at most `L_chain` `b`-bad
slots, and every job in `topSet` active in `[a, b)` with deadline `≤ b` has release date `≥ a`
and runs in `[a - lam, b + lam)` under `sOpt`, then
`lam * #A_disc ≤ lam * (2 * m * lam) + m * L_chain * (b - a)`. -/
theorem card_discarded_block_le {J : Type*} [DecidableEq J] {m T lam a b L_chain : ℕ}
    {topSet baseJobs sched : Finset J} {r d slot sOpt : J → ℕ}
    {busy : ℕ → ℕ}
    (hdisj_bt : Disjoint baseJobs topSet)
    (hopt_feas : IsFeasibleOn m (fun _ _ => False) ⟨0, T⟩ (baseJobs ∪ topSet) sOpt)
    (hbusy_sum : ∑ τ ∈ Finset.Ico a b, busy τ ≤
      #(baseJobs.filter fun u => a ≤ sOpt u ∧ sOpt u < b))
    (hsub_top : sched ⊆ topSet)
    (hlike : ∀ j ∈ topSet, r j ≤ sOpt j + lam ∧ sOpt j < d j + lam)
    (hlam : 0 < lam)
    (hdiv : lam ∣ (b - a))
    (hrel : ∀ j ∈ topSet, d j ≤ b →
      ((j ∈ sched ∧ a ≤ slot j ∧ slot j < b) ∨ (j ∉ sched ∧ a < d j)) → a ≤ r j)
    (hbad_seg : ∀ s < (b - a) / lam,
      #((Finset.Ico (a + s * lam) (a + (s + 1) * lam)).filter fun τ =>
        busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) < m) ≤ L_chain) :
    let A_disc := topSet.filter fun j => j ∉ sched ∧ a < d j ∧ d j ≤ b
    lam * #A_disc ≤ lam * (2 * m * lam) + m * L_chain * (b - a) := by
  classical
  intro A_disc
  set A_sched := sched.filter fun j => a ≤ slot j ∧ slot j < b ∧ d j ≤ b
  set B_opt := baseJobs.filter fun u => a ≤ sOpt u ∧ sOpt u < b
  set badAll := (Finset.Ico a b).filter fun τ =>
    busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) < m
  set q := (b - a) / lam
  have hq_mul : q * lam = b - a := Nat.div_mul_cancel hdiv
  have hbad_le : #badAll ≤ q * L_chain := by
    have hcov : badAll ⊆ (Finset.range q).biUnion fun s =>
        (Finset.Ico (a + s * lam) (a + (s + 1) * lam)).filter fun τ =>
          busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) < m := by
      intro τ hτ
      rw [Finset.mem_filter, Finset.mem_Ico] at hτ
      rw [Finset.mem_biUnion]
      refine ⟨(τ - a) / lam, Finset.mem_range.mpr ?_, ?_⟩
      · have hlt : τ - a < q * lam := by omega
        exact (Nat.div_lt_iff_lt_mul hlam).mpr hlt
      · rw [Finset.mem_filter, Finset.mem_Ico]
        have h1 := Nat.div_mul_le_self (τ - a) lam
        have h2 : τ - a < ((τ - a) / lam + 1) * lam := by
          rw [Nat.add_mul, Nat.one_mul]
          have hmod := Nat.mod_lt (τ - a) hlam
          have hdm := Nat.div_add_mod (τ - a) lam
          rw [mul_comm] at hdm
          omega
        exact ⟨⟨by omega, by omega⟩, hτ.2⟩
    calc #badAll
        ≤ #((Finset.range q).biUnion fun s =>
            (Finset.Ico (a + s * lam) (a + (s + 1) * lam)).filter fun τ =>
              busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) < m) :=
          Finset.card_le_card hcov
      _ ≤ ∑ s ∈ Finset.range q,
            #((Finset.Ico (a + s * lam) (a + (s + 1) * lam)).filter fun τ =>
              busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) < m) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.range q, L_chain :=
          Finset.sum_le_sum fun s hs => hbad_seg s (Finset.mem_range.mp hs)
      _ = q * L_chain := by simp
  have hgood_sum : m * (b - a) ≤ #B_opt + #A_sched + m * #badAll := by
    have hA_sum : ∑ τ ∈ Finset.Ico a b, #(sched.filter fun x => slot x = τ ∧ d x ≤ b) =
        #A_sched := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [A_sched, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
        constructor
        · rintro ⟨τ, ⟨h1, h2⟩, hx, rfl, hd⟩; exact ⟨hx, h1, h2, hd⟩
        · rintro ⟨hx, h1, h2, hd⟩; exact ⟨slot x, ⟨h1, h2⟩, hx, rfl, hd⟩
      · intro t₁ _ t₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
        simp only [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.1.symm.trans hx₂.2.1)
    have hpt : ∀ τ ∈ Finset.Ico a b,
        m ≤ busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) +
            if τ ∈ badAll then m else 0 := by
      intro τ hτ
      by_cases hbad : τ ∈ badAll
      · simp only [hbad, ↓reduceIte]; omega
      · simp only [hbad, ↓reduceIte, Nat.add_zero]
        simp only [badAll, Finset.mem_filter, hτ, true_and, not_lt] at hbad
        omega
    calc m * (b - a) = ∑ _τ ∈ Finset.Ico a b, m := by simp [mul_comm]
      _ ≤ ∑ τ ∈ Finset.Ico a b,
            (busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) +
              if τ ∈ badAll then m else 0) := Finset.sum_le_sum hpt
      _ = (∑ τ ∈ Finset.Ico a b, busy τ) +
          (∑ τ ∈ Finset.Ico a b, #(sched.filter fun x => slot x = τ ∧ d x ≤ b)) +
          ∑ τ ∈ Finset.Ico a b, (if τ ∈ badAll then m else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ #B_opt + #A_sched + m * #badAll := by
          rw [hA_sum]
          have hbad_sub : badAll ⊆ Finset.Ico a b := Finset.filter_subset _ _
          have hsum_ite : ∑ τ ∈ Finset.Ico a b, (if τ ∈ badAll then m else 0) = m * #badAll := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hbad_sub, Finset.sum_const, smul_eq_mul, mul_comm]
          rw [hsum_ite]
          exact Nat.add_le_add_right (Nat.add_le_add_right hbusy_sum _) _
  have hopt_upper : #B_opt + #A_sched + #A_disc ≤ m * (b - a + 2 * lam) := by
    have hdisj_BA : Disjoint B_opt A_sched :=
      hdisj_bt.mono (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans hsub_top)
    have hdisj_BD : Disjoint B_opt A_disc :=
      hdisj_bt.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj_AD : Disjoint A_sched A_disc := by
      rw [Finset.disjoint_left]
      intro j hjA hjD
      exact (Finset.mem_filter.mp hjD).2.1 (Finset.mem_filter.mp hjA).1
    set U := (B_opt ∪ A_sched) ∪ A_disc
    have hcardU : #U = #B_opt + #A_sched + #A_disc := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_BD, hdisj_AD⟩),
        Finset.card_union_of_disjoint hdisj_BA]
    have hU_sub : U ⊆ baseJobs ∪ topSet := by
      intro j hj
      simp only [U, Finset.mem_union] at hj
      rcases hj with (hjB | hjA) | hjD
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hjB).1
      · exact Finset.mem_union_right _ (hsub_top (Finset.mem_filter.mp hjA).1)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hjD).1
    have hU_in : ∀ j ∈ U, (TimeInterval.mk (a - lam) (b + lam)).contains (sOpt j) := by
      intro j hj
      simp only [U, Finset.mem_union] at hj
      simp only [TimeInterval.contains_iff]
      rcases hj with (hjB | hjA) | hjD
      · have h := (Finset.mem_filter.mp hjB).2
        omega
      · rw [Finset.mem_filter] at hjA
        have hjTop := hsub_top hjA.1
        have hraj := hrel j hjTop hjA.2.2.2 (Or.inl ⟨hjA.1, hjA.2.1, hjA.2.2.1⟩)
        have hlk := hlike j hjTop
        omega
      · rw [Finset.mem_filter] at hjD
        have hraj := hrel j hjD.1 hjD.2.2.2 (Or.inr ⟨hjD.2.1, hjD.2.2.1⟩)
        have hlk := hlike j hjD.1
        omega
    have hfU : IsFeasibleOn m (fun _ _ => False) ⟨a - lam, b + lam⟩ U sOpt :=
      ⟨hU_in, fun _ _ _ _ h => h.elim, fun τ =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hU_sub)).trans (hopt_feas.card_le τ)⟩
    have hle := hfU.card_le_mul_len
    rw [hcardU] at hle
    have hlen : (TimeInterval.mk (a - lam) (b + lam)).len ≤ b - a + 2 * lam := by
      rw [TimeInterval.len_mk]
      omega
    exact hle.trans (Nat.mul_le_mul_left m hlen)
  have hdiff : #A_disc ≤ 2 * m * lam + m * (q * L_chain) := by
    have h1 : #B_opt + #A_sched + #A_disc ≤ m * (b - a) + 2 * m * lam := by
      calc #B_opt + #A_sched + #A_disc ≤ m * (b - a + 2 * lam) := hopt_upper
        _ = m * (b - a) + 2 * m * lam := by ring
    have h2 : m * #badAll ≤ m * (q * L_chain) := Nat.mul_le_mul_left m hbad_le
    omega
  calc lam * #A_disc
      ≤ lam * (2 * m * lam + m * (q * L_chain)) := Nat.mul_le_mul_left lam hdiff
    _ = lam * (2 * m * lam) + m * L_chain * (q * lam) := by ring
    _ = lam * (2 * m * lam) + m * L_chain * (b - a) := by rw [hq_mul]

/-- **Latest-Deadline-First Backward-Scan EDF Bound** (repaired replacement for `lem:non-deg`):
for a uniform partition `P = uniform lo B lam hB` (`0 < lam`), if every chain of `sched`
inside a single segment `P.seg i` has length `≤ L_chain`, every job in `topSet` satisfies
`like-OPT` (`r j - lam ≤ sOpt j < d j + lam`), and every non-degenerate job `j ∈ top1 ⊆ topSet`
contains a point of `coarsePts` in the closed interval `[r j, d j]`, then
`lam * #D ≤ lam * (4 * m * lam * #coarsePts) + m * L_chain * (B * lam)`. -/
theorem card_discarded_nonDeg_le {J : Type*} [DecidableEq J] {m T B lam L_chain : ℕ}
    {prec : J → J → Prop} (hord : IsStrictOrder J prec)
    (hB : 0 < B) (hlam : 0 < lam)
    {lo : ℕ} {topSet top1 baseJobs sched : Finset J}
    {r d slot sOpt : J → ℕ} {busy : ℕ → ℕ}
    (htop1 : top1 ⊆ topSet)
    (hdisj_bt : Disjoint baseJobs topSet)
    (hopt_feas : IsFeasibleOn m (fun _ _ => False) ⟨0, T⟩ (baseJobs ∪ topSet) sOpt)
    (hbusy_seg : ∀ i : Fin (IntervalPartition.uniform lo B lam hB).numSegs,
      ∑ τ ∈ ((IntervalPartition.uniform lo B lam hB).seg i).toFinset, busy τ ≤
        #(baseJobs.filter fun u =>
          ((IntervalPartition.uniform lo B lam hB).seg i).contains (sOpt u)))
    (hinv : EdfInv m prec busy topSet r d lo (lo + B * lam) sched slot)
    (hr_mono : ∀ u v, prec u v → r u ≤ r v)
    (hd_mono : ∀ u v, prec u v → d u ≤ d v)
    (hr_pts : ∀ j ∈ topSet, r j ∈ (IntervalPartition.uniform lo B lam hB).pts)
    (hd_pts : ∀ j ∈ topSet, d j ∈ (IntervalPartition.uniform lo B lam hB).pts)
    (hlike : ∀ j ∈ topSet, r j ≤ sOpt j + lam ∧ sOpt j < d j + lam)
    (hchain : ∀ (i : Fin (IntervalPartition.uniform lo B lam hB).numSegs) (c : List J),
      c.IsChain prec →
      (∀ z ∈ c, z ∈ sched ∧ ((IntervalPartition.uniform lo B lam hB).seg i).contains (slot z)) →
      c.length ≤ L_chain)
    {coarsePts : Finset ℕ}
    (hcoarse : ∀ j ∈ top1, r j < d j → ∃ p ∈ coarsePts, r j ≤ p ∧ p ≤ d j) :
    let D := top1.filter fun j => j ∉ sched ∧ r j < d j
    lam * #D ≤ lam * (4 * m * lam * #coarsePts) + m * L_chain * (B * lam) := by
  classical
  intro D
  set P := IntervalPartition.uniform lo B lam hB
  have hind : ∀ K ≤ B,
      let DK := D.filter fun j => d j ≤ lo + K * lam
      let CLt := coarsePts.filter fun p => p < lo + K * lam
      let CLe := coarsePts.filter fun p => p ≤ lo + K * lam
      lam * #DK ≤ lam * (2 * m * lam * (#CLt + #CLe)) + m * L_chain * (K * lam) := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro hKB DK CLt CLe
      by_cases hDK : DK.Nonempty
      · obtain ⟨j₀, hj₀DK, hj₀max⟩ := Finset.exists_max_image DK d hDK
        set b := d j₀
        have hj₀D : j₀ ∈ D := (Finset.mem_filter.mp hj₀DK).1
        have hj₀Top1 : j₀ ∈ top1 := (Finset.mem_filter.mp hj₀D).1
        have hj₀Not : j₀ ∉ sched := (Finset.mem_filter.mp hj₀D).2.1
        have hj₀NonDeg : r j₀ < b := (Finset.mem_filter.mp hj₀D).2.2
        have hb_mem : b ∈ P.pts := hd_pts j₀ (htop1 hj₀Top1)
        obtain ⟨kb, hkbB, hbeq⟩ := IntervalPartition.mem_pts_uniform_iff.mp hb_mem
        have hkbK : kb ≤ K := by
          have hble : b ≤ lo + K * lam := (Finset.mem_filter.mp hj₀DK).2
          have : kb * lam ≤ K * lam := by omega
          exact Nat.le_of_mul_le_mul_right this hlam
        have hkbPos : 0 < kb := by
          obtain ⟨kr, _, hreq⟩ := IntervalPartition.mem_pts_uniform_iff.mp
            (hr_pts j₀ (htop1 hj₀Top1))
          nlinarith
        let GoodA : Finset ℕ := (Finset.range kb).filter fun ka =>
          ∀ x ∈ topSet, d x ≤ b →
            ((x ∈ sched ∧ lo + ka * lam ≤ slot x ∧ slot x < b) ∨
              (x ∉ sched ∧ lo + ka * lam < d x)) →
            lo + ka * lam ≤ r x
        have h0Good : 0 ∈ GoodA := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨hkbPos, fun x hxTop _ _ => ?_⟩
          obtain ⟨kr, _, hreq⟩ := IntervalPartition.mem_pts_uniform_iff.mp (hr_pts x hxTop)
          omega
        set ka := GoodA.max' ⟨0, h0Good⟩
        set a := lo + ka * lam
        have hkaMem : ka ∈ GoodA := Finset.max'_mem GoodA ⟨0, h0Good⟩
        have hkaLt : ka < kb := Finset.mem_range.mp (Finset.mem_filter.mp hkaMem).1
        have hrel : ∀ x ∈ topSet, d x ≤ b →
            ((x ∈ sched ∧ a ≤ slot x ∧ slot x < b) ∨ (x ∉ sched ∧ a < d x)) → a ≤ r x :=
          (Finset.mem_filter.mp hkaMem).2
        have hab : a < b := by
          rw [hbeq]
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hkaLt hlam) lo
        have hba_eq : b - a = (kb - ka) * lam := by
          rw [hbeq, Nat.sub_mul]
          have : ka * lam ≤ kb * lam := Nat.mul_le_mul_right lam hkaLt.le
          omega
        have hbad_seg : ∀ s < (b - a) / lam,
            #((Finset.Ico (a + s * lam) (a + (s + 1) * lam)).filter fun τ =>
              busy τ + #(sched.filter fun x => slot x = τ ∧ d x ≤ b) < m) ≤ L_chain := by
          intro s hs
          have hs_lt : s < kb - ka := by
            rw [hba_eq, Nat.mul_div_cancel _ hlam] at hs
            exact hs
          set c₁ := a + s * lam
          set c₂ := a + (s + 1) * lam
          have hc₁_eq : c₁ = lo + (ka + s) * lam := by
            simp only [c₁, a, Nat.add_mul, Nat.add_assoc]
          have hc₂_eq : c₂ = lo + (ka + s + 1) * lam := by
            simp only [c₂, a, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          have hseg_idx : ka + s < P.numSegs := by
            rw [IntervalPartition.numSegs_uniform]; omega
          have hexX : ∃ x ∈ topSet, ((x ∉ sched ∧ c₂ ≤ d x) ∨ (x ∈ sched ∧ c₂ ≤ slot x)) ∧
              r x ≤ c₁ ∧ d x ≤ b := by
            by_cases hlast : s + 1 = kb - ka
            · have hc₂b : c₂ = b := by
                rw [hc₂_eq, hbeq]; congr 1; congr 1; omega
              have hrj₀_le : r j₀ ≤ c₁ := by
                obtain ⟨kr, _, hreq⟩ := IntervalPartition.mem_pts_uniform_iff.mp
                  (hr_pts j₀ (htop1 hj₀Top1))
                have hkr_lt : kr < kb := by
                  have : kr * lam < kb * lam := by omega
                  exact lt_of_mul_lt_mul_right this (Nat.zero_le lam)
                rw [hc₁_eq, hreq]
                have : kr ≤ ka + s := by omega
                exact Nat.add_le_add_left (Nat.mul_le_mul_right lam this) lo
              exact ⟨j₀, htop1 hj₀Top1, Or.inl ⟨hj₀Not, hc₂b.le⟩, hrj₀_le, le_rfl⟩
            · have hnotGood : ka + s + 1 ∉ GoodA := fun hmem => by
                have := Finset.le_max' GoodA (ka + s + 1) hmem
                omega
              simp only [GoodA, Finset.mem_filter, Finset.mem_range,
                show ka + s + 1 < kb by omega, true_and, not_forall] at hnotGood
              obtain ⟨x, hxTop, hdx_le, hxAct, hrx_lt⟩ := hnotGood
              push Not at hrx_lt
              have hrx_le : r x ≤ c₁ := by
                obtain ⟨kr, _, hreq⟩ := IntervalPartition.mem_pts_uniform_iff.mp (hr_pts x hxTop)
                rw [hreq] at hrx_lt ⊢
                have : kr < ka + s + 1 := by
                  have hltm : kr * lam < (ka + s + 1) * lam := by omega
                  exact lt_of_mul_lt_mul_right hltm (Nat.zero_le lam)
                rw [hc₁_eq]
                exact Nat.add_le_add_left (Nat.mul_le_mul_right lam (by omega)) lo
              refine ⟨x, hxTop, ?_, hrx_le, hdx_le⟩
              rcases hxAct with ⟨hxS, hslot_ge, _⟩ | ⟨hxNotS, hdx_gt⟩
              · exact Or.inr ⟨hxS, by rw [hc₂_eq]; exact hslot_ge⟩
              · exact Or.inl ⟨hxNotS, by rw [hc₂_eq]; exact hdx_gt.le⟩
          obtain ⟨x, hxTop, hxPend, hrx, hdxb⟩ := hexX
          obtain ⟨c, hcChain, hcMem, hcLen⟩ := exists_chain_covering_badSlots hord hr_mono hd_mono
            hinv (by rw [hc₁_eq]; omega)
            (by rw [hc₂_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right lam (by omega)) lo)
            hxTop hxPend hrx hdxb
          rw [← hcLen]
          refine hchain ⟨ka + s, hseg_idx⟩ c hcChain fun z hz => ?_
          have hm := hcMem z hz
          refine ⟨hm.1, ?_⟩
          rw [IntervalPartition.seg_uniform]
          simp only [TimeInterval.contains_iff]
          rw [hc₁_eq, hc₂_eq] at hm
          exact hm.2
        have hbusy_sum : ∑ τ ∈ Finset.Ico a b, busy τ ≤
            #(baseJobs.filter fun u => a ≤ sOpt u ∧ sOpt u < b) := by
          have hIco_eq : Finset.Ico a b = (Finset.range (kb - ka)).biUnion fun s =>
              Finset.Ico (lo + (ka + s) * lam) (lo + (ka + s + 1) * lam) := by
            ext τ
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
            constructor
            · intro ⟨h1, h2⟩
              have hlt : τ - a < (kb - ka) * lam := by omega
              refine ⟨(τ - a) / lam, (Nat.div_lt_iff_lt_mul hlam).mpr hlt, ?_, ?_⟩
              · have := Nat.div_mul_le_self (τ - a) lam
                rw [Nat.add_mul]; omega
              · have hdm := Nat.div_add_mod (τ - a) lam
                have hml := Nat.mod_lt (τ - a) hlam
                rw [Nat.mul_comm] at hdm
                rw [Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            · rintro ⟨s, hs, h1, h2⟩
              have hle1 : ka * lam ≤ (ka + s) * lam := Nat.mul_le_mul_right lam (by omega)
              have hle2 : (ka + s + 1) * lam ≤ kb * lam := Nat.mul_le_mul_right lam (by omega)
              omega
          have hIco_disj : Set.PairwiseDisjoint (Finset.range (kb - ka) : Set ℕ) fun s =>
              Finset.Ico (lo + (ka + s) * lam) (lo + (ka + s + 1) * lam) := by
            intro s₁ _ s₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro τ h₁ h₂
            rw [Finset.mem_Ico] at h₁ h₂
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (ka + s₁ + 1) * lam ≤ (ka + s₂) * lam := Nat.mul_le_mul_right lam (by omega)
              omega
            · have : (ka + s₂ + 1) * lam ≤ (ka + s₁) * lam := Nat.mul_le_mul_right lam (by omega)
              omega
          have hB_eq : (baseJobs.filter fun u => a ≤ sOpt u ∧ sOpt u < b) =
              (Finset.range (kb - ka)).biUnion fun s =>
                baseJobs.filter fun u =>
                  lo + (ka + s) * lam ≤ sOpt u ∧ sOpt u < lo + (ka + s + 1) * lam := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
            constructor
            · rintro ⟨hu, h1, h2⟩
              have hmem : sOpt u ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨h1, h2⟩
              rw [hIco_eq, Finset.mem_biUnion] at hmem
              obtain ⟨s, hs, hsu⟩ := hmem
              rw [Finset.mem_Ico] at hsu
              exact ⟨s, Finset.mem_range.mp hs, hu, hsu⟩
            · rintro ⟨s, hs, hu, hsu⟩
              have hmem : sOpt u ∈ Finset.Ico a b := by
                rw [hIco_eq]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs,
                  Finset.mem_Ico.mpr hsu⟩
              exact ⟨hu, Finset.mem_Ico.mp hmem⟩
          have hB_disj : Set.PairwiseDisjoint (Finset.range (kb - ka) : Set ℕ) fun s =>
              baseJobs.filter fun u =>
                lo + (ka + s) * lam ≤ sOpt u ∧ sOpt u < lo + (ka + s + 1) * lam := by
            intro s₁ hs₁ s₂ hs₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro u hu₁ hu₂
            rw [Finset.mem_filter] at hu₁ hu₂
            exact Finset.disjoint_left.mp (hIco_disj hs₁ hs₂ hne)
              (Finset.mem_Ico.mpr hu₁.2) (Finset.mem_Ico.mpr hu₂.2)
          rw [hIco_eq, Finset.sum_biUnion hIco_disj, hB_eq, Finset.card_biUnion hB_disj]
          refine Finset.sum_le_sum fun s hs => ?_
          have hs_lt : s < kb - ka := Finset.mem_range.mp hs
          have hidx : ka + s < P.numSegs := by
            rw [IntervalPartition.numSegs_uniform]; omega
          have hseg := hbusy_seg ⟨ka + s, hidx⟩
          rw [IntervalPartition.seg_uniform] at hseg
          have hIco_seg : (TimeInterval.mk (lo + (ka + s) * lam) (lo + (ka + s + 1) * lam)).toFinset
              = Finset.Ico (lo + (ka + s) * lam) (lo + (ka + s + 1) * lam) := by
            ext τ; rw [TimeInterval.mem_toFinset, TimeInterval.contains_iff, Finset.mem_Ico]
          rw [hIco_seg] at hseg
          simpa only [TimeInterval.contains_iff] using hseg
        have hblock := card_discarded_block_le
          hdisj_bt hopt_feas hbusy_sum hinv.sub_top hlike
          hlam (by rw [hba_eq]; exact dvd_mul_left lam _) hrel hbad_seg
        set Dka := D.filter fun j => d j ≤ a
        set A_disc := topSet.filter fun j => j ∉ sched ∧ a < d j ∧ d j ≤ b
        have hDK_sub : DK ⊆ Dka ∪ A_disc := by
          intro j hj
          have hjD : j ∈ D := (Finset.mem_filter.mp hj).1
          have hdj_le_b : d j ≤ b := hj₀max j hj
          by_cases hja : d j ≤ a
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjD, hja⟩)
          · push Not at hja
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ?_)
            exact ⟨htop1 (Finset.mem_filter.mp hjD).1,
              (Finset.mem_filter.mp hjD).2.1, hja, hdj_le_b⟩
        have hDK_card : #DK ≤ #Dka + #A_disc :=
          (Finset.card_le_card hDK_sub).trans (Finset.card_union_le Dka A_disc)
        set CLt_ka := coarsePts.filter fun p => p < a
        set CLe_ka := coarsePts.filter fun p => p ≤ a
        have hCLt_sub : CLt_ka ⊆ CLt := by
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          have hbleK : b ≤ lo + K * lam := (Finset.mem_filter.mp hj₀DK).2
          exact ⟨hp.1, by omega⟩
        have hCLe_sub : CLe_ka ⊆ CLe := by
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          have hbleK : b ≤ lo + K * lam := (Finset.mem_filter.mp hj₀DK).2
          exact ⟨hp.1, by omega⟩
        have hcoarse_drop : #CLt_ka + #CLe_ka + 1 ≤ #CLt + #CLe := by
          have hrj₀_ge_a : a ≤ r j₀ := hrel j₀ (htop1 hj₀Top1) le_rfl (Or.inr ⟨hj₀Not, hab⟩)
          obtain ⟨p, hpC, hpr, hpb⟩ := hcoarse j₀ hj₀Top1 hj₀NonDeg
          have hbleK : b ≤ lo + K * lam := (Finset.mem_filter.mp hj₀DK).2
          by_cases hpa : p = a
          · have hpCLt : p ∈ CLt := Finset.mem_filter.mpr ⟨hpC, by omega⟩
            have hpNot : p ∉ CLt_ka := by simp [CLt_ka, hpa]
            have hlt1 : #CLt_ka < #CLt := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hCLt_sub, fun heq => hpNot (heq ▸ hpCLt)⟩)
            have hle2 : #CLe_ka ≤ #CLe := Finset.card_le_card hCLe_sub
            omega
          · have hpgta : a < p := by omega
            have hpCLe : p ∈ CLe := Finset.mem_filter.mpr ⟨hpC, by omega⟩
            have hpNot : p ∉ CLe_ka := by simp [CLe_ka]; omega
            have hle1 : #CLt_ka ≤ #CLt := Finset.card_le_card hCLt_sub
            have hlt2 : #CLe_ka < #CLe := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hCLe_sub, fun heq => hpNot (heq ▸ hpCLe)⟩)
            omega
        have hih := ih ka (lt_of_lt_of_le hkaLt hkbK) (hkaLt.le.trans hkbB)
        have hlen_sum : ka * lam + (b - a) ≤ K * lam := by
          rw [hba_eq]
          have : ka + (kb - ka) ≤ K := by omega
          calc ka * lam + (kb - ka) * lam = (ka + (kb - ka)) * lam := by ring
            _ ≤ K * lam := Nat.mul_le_mul_right lam this
        calc lam * #DK
            ≤ lam * (#Dka + #A_disc) := Nat.mul_le_mul_left lam hDK_card
          _ = lam * #Dka + lam * #A_disc := by ring
          _ ≤ (lam * (2 * m * lam * (#CLt_ka + #CLe_ka)) + m * L_chain * (ka * lam)) +
              (lam * (2 * m * lam) + m * L_chain * (b - a)) := Nat.add_le_add hih hblock
          _ = lam * (2 * m * lam * (#CLt_ka + #CLe_ka + 1)) +
              m * L_chain * (ka * lam + (b - a)) := by ring
          _ ≤ lam * (2 * m * lam * (#CLt + #CLe)) + m * L_chain * (K * lam) := by
              gcongr
      · rw [Finset.not_nonempty_iff_eq_empty] at hDK
        simp [hDK]
  have hB_res := hind B le_rfl
  have hD_eq : (D.filter fun j => d j ≤ lo + B * lam) = D := by
    rw [Finset.filter_eq_self]
    intro j hj
    have hdmem := hd_pts j (htop1 (Finset.mem_filter.mp hj).1)
    obtain ⟨kd, hkdB, hdeq⟩ := IntervalPartition.mem_pts_uniform_iff.mp hdmem
    rw [hdeq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right lam hkdB) lo
  rw [hD_eq] at hB_res
  have h1 : #(coarsePts.filter fun p => p < lo + B * lam) ≤ #coarsePts :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : #(coarsePts.filter fun p => p ≤ lo + B * lam) ≤ #coarsePts :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc lam * #D
      ≤ lam * (2 * m * lam *
          (#(coarsePts.filter fun p => p < lo + B * lam) +
           #(coarsePts.filter fun p => p ≤ lo + B * lam))) +
        m * L_chain * (B * lam) := hB_res
    _ ≤ lam * (2 * m * lam * (#coarsePts + #coarsePts)) + m * L_chain * (B * lam) := by gcongr
    _ = lam * (4 * m * lam * #coarsePts) + m * L_chain * (B * lam) := by ring

end EDF

end Papers.arxiv_2501_09091
