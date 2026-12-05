module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Toyos-Marfurt, Petr Kuznetsov,
   "Space-Time Trade-off in Bounded Iterated Memory", arXiv:2509.13157,
   https://arxiv.org/abs/2509.13157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13157.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Operational Sequential Trace Equivalences for `IC`, `IAS`, and `IIS` (`arXiv:2509.13157`)

This module grounds the one-round schedule predicates `IsICScheduleOn` and `IsIASScheduleOn`
in explicit sequential read-write and atomic-snapshot operation traces (`main.tex:390-396`),
complementing `Cslib.Distributed.SetAgreement.ISSchedule.equivImmediateSnapshotOn` for `IIS`,
and proves the strict inclusion hierarchy `IIS ⊂ IAS ⊂ IC` on `3` processes (Figure 1,
`main.tex:447-453`).

## Main definitions

* `Papers.arxiv_2509_13157.CollectEvent`, `Papers.arxiv_2509_13157.CollectTrace`,
  `Papers.arxiv_2509_13157.CollectTrace.views`: sequential write-then-read traces for one round
  of Iterated Collect (`IC`).
* `Papers.arxiv_2509_13157.AtomicSnapshotEvent`,
  `Papers.arxiv_2509_13157.AtomicSnapshotTrace`,
  `Papers.arxiv_2509_13157.AtomicSnapshotTrace.views`: sequential write-then-scan linearizations
  for one round of Iterated Atomic Snapshot (`IAS`).

## Main results

* `Papers.arxiv_2509_13157.isICScheduleOn_iff_exists_collectTrace`: `IsICScheduleOn U S` holds
  iff `S` is the view map of a valid `CollectTrace U`.
* `Papers.arxiv_2509_13157.isIASScheduleOn_iff_exists_atomicSnapshotTrace`: `IsIASScheduleOn U S`
  holds iff `S` is the view map of a valid `AtomicSnapshotTrace U`.
* `Papers.arxiv_2509_13157.exists_ias_not_iis_fin3` and
  `Papers.arxiv_2509_13157.exists_ic_not_ias_fin3`: strict inclusions `IIS ⊂ IAS ⊂ IC` on `Δ²`
  (Figure 1, `main.tex:451`).
-/

public section

namespace Papers.arxiv_2509_13157

open Finset

/-- A single sequential operation in one round of Iterated Collect: either process `p` writes its
SWMR register or process `p` reads process `q`'s SWMR register (`main.tex:393`). -/
inductive CollectEvent (Proc : Type*) where
  /-- Process `p` writes its register. -/
  | write (p : Proc)
  /-- Process `p` reads process `q`'s register. -/
  | read (p q : Proc)
  deriving DecidableEq

/-- A valid sequential one-round Iterated Collect trace on participating process set `U`:
every `p ∈ U` writes once, reads every `q ∈ U` once, and completes its write strictly before
performing any read. -/
structure CollectTrace {Proc : Type*} [DecidableEq Proc] (U : Finset Proc) where
  /-- Sequence of write and read events in execution order. -/
  events : List (CollectEvent Proc)
  /-- No duplicate events occur in the single round. -/
  nodup : events.Nodup
  /-- Every participating process executes its write. -/
  write_mem : ∀ p, CollectEvent.write p ∈ events ↔ p ∈ U
  /-- Every participating process reads every participating process's register. -/
  read_mem : ∀ p q, CollectEvent.read p q ∈ events ↔ p ∈ U ∧ q ∈ U
  /-- Every process writes before performing any read. -/
  write_before_read : ∀ p q, p ∈ U → q ∈ U →
    events.idxOf (CollectEvent.write p) < events.idxOf (CollectEvent.read p q)

/-- The set of processes whose writes process `p` observes in a `CollectTrace`: process `q` is
observed iff `write q` precedes `read p q`. -/
def CollectTrace.views {Proc : Type*} [DecidableEq Proc] {U : Finset Proc}
    (t : CollectTrace U) (p : Proc) : Finset Proc :=
  if p ∈ U then
    U.filter fun q =>
      t.events.idxOf (CollectEvent.write q) < t.events.idxOf (CollectEvent.read p q)
  else ∅

/-- A single sequential operation in one round of Iterated Atomic Snapshot: either process `p`
writes its register or process `p` atomically scans all registers (`main.tex:394`). -/
inductive AtomicSnapshotEvent (Proc : Type*) where
  /-- Process `p` writes its register. -/
  | write (p : Proc)
  /-- Process `p` atomically scans the shared memory layer. -/
  | scan (p : Proc)
  deriving DecidableEq

/-- A valid sequential one-round Atomic Snapshot trace on participating process set `U`:
every `p ∈ U` writes once and scans once, with its write strictly before its scan. -/
structure AtomicSnapshotTrace {Proc : Type*} [DecidableEq Proc] (U : Finset Proc) where
  /-- Sequence of write and atomic scan events in linearization order. -/
  events : List (AtomicSnapshotEvent Proc)
  /-- No duplicate events occur in the single round. -/
  nodup : events.Nodup
  /-- Every participating process executes its write. -/
  write_mem : ∀ p, AtomicSnapshotEvent.write p ∈ events ↔ p ∈ U
  /-- Every participating process executes its atomic scan. -/
  scan_mem : ∀ p, AtomicSnapshotEvent.scan p ∈ events ↔ p ∈ U
  /-- Every participating process writes before scanning. -/
  write_before_scan : ∀ p, p ∈ U →
    events.idxOf (AtomicSnapshotEvent.write p) < events.idxOf (AtomicSnapshotEvent.scan p)

/-- The snapshot observed by process `p` in an `AtomicSnapshotTrace`: all processes whose writes
preceded `p`'s atomic scan. -/
def AtomicSnapshotTrace.views {Proc : Type*} [DecidableEq Proc] {U : Finset Proc}
    (t : AtomicSnapshotTrace U) (p : Proc) : Finset Proc :=
  if p ∈ U then
    U.filter fun q =>
      t.events.idxOf (AtomicSnapshotEvent.write q) < t.events.idxOf (AtomicSnapshotEvent.scan p)
  else ∅

private theorem idxOf_flatMap_lt_of_lt {α : Type*} [DecidableEq α] {phase : ℕ → List α}
    {ks : List ℕ} {a b : α} {ka kb : ℕ}
    (hnd : ks.Nodup) (hpw : ks.Pairwise (· < ·)) (hndf : (ks.flatMap phase).Nodup)
    (hka : ka ∈ ks) (hkb : kb ∈ ks) (hlt : ka < kb)
    (ha : a ∈ phase ka) (hb : b ∈ phase kb) :
    (ks.flatMap phase).idxOf a < (ks.flatMap phase).idxOf b := by
  induction ks with
  | nil => simp at hka
  | cons k kt ih =>
    rw [List.flatMap_cons] at hndf ⊢
    have hnd_app := List.nodup_append.mp hndf
    have hpw_c := List.pairwise_cons.mp hpw
    by_cases hkak : ka = k
    · subst hkak
      have hkb_ne : kb ≠ ka := Nat.ne_of_gt hlt
      have hkb_kt : kb ∈ kt := (List.mem_cons.mp hkb).resolve_left hkb_ne
      have hb_kt : b ∈ kt.flatMap phase := List.mem_flatMap.mpr ⟨kb, hkb_kt, hb⟩
      have hb_not : b ∉ phase ka := fun h => hnd_app.2.2 b h b hb_kt rfl
      rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb_not]
      exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ha) (Nat.le_add_right _ _)
    · have hka_kt : ka ∈ kt := (List.mem_cons.mp hka).resolve_left hkak
      have hkb_ne : kb ≠ k := by
        intro h; subst h
        have hlt' : kb < ka := hpw_c.1 ka hka_kt
        omega
      have hkb_kt : kb ∈ kt := (List.mem_cons.mp hkb).resolve_left hkb_ne
      have ha_kt : a ∈ kt.flatMap phase := List.mem_flatMap.mpr ⟨ka, hka_kt, ha⟩
      have hb_kt : b ∈ kt.flatMap phase := List.mem_flatMap.mpr ⟨kb, hkb_kt, hb⟩
      have ha_not : a ∉ phase k := fun h => hnd_app.2.2 a h a ha_kt rfl
      have hb_not : b ∉ phase k := fun h => hnd_app.2.2 b h b hb_kt rfl
      rw [List.idxOf_append_of_notMem ha_not, List.idxOf_append_of_notMem hb_not,
        Nat.add_lt_add_iff_left]
      exact ih (List.nodup_cons.mp hnd).2 hpw_c.2 hnd_app.2.1 hka_kt hkb_kt

private theorem idxOf_flatMap_eq_phase {α : Type*} [DecidableEq α] {phase : ℕ → List α}
    {ks : List ℕ} {a b : α} {k₀ : ℕ}
    (hnd : ks.Nodup) (hndf : (ks.flatMap phase).Nodup)
    (hk₀ : k₀ ∈ ks) (ha : a ∈ phase k₀) (hb : b ∈ phase k₀) :
    ((ks.flatMap phase).idxOf a < (ks.flatMap phase).idxOf b ↔
      (phase k₀).idxOf a < (phase k₀).idxOf b) := by
  induction ks with
  | nil => simp at hk₀
  | cons k kt ih =>
    rw [List.flatMap_cons] at hndf ⊢
    have hnd_app := List.nodup_append.mp hndf
    by_cases hkk : k₀ = k
    · subst hkk
      rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb]
    · have hk_kt : k₀ ∈ kt := (List.mem_cons.mp hk₀).resolve_left hkk
      have ha_kt : a ∈ kt.flatMap phase := List.mem_flatMap.mpr ⟨k₀, hk_kt, ha⟩
      have hb_kt : b ∈ kt.flatMap phase := List.mem_flatMap.mpr ⟨k₀, hk_kt, hb⟩
      have ha_not : a ∉ phase k := fun h => hnd_app.2.2 a h a ha_kt rfl
      have hb_not : b ∉ phase k := fun h => hnd_app.2.2 b h b hb_kt rfl
      rw [List.idxOf_append_of_notMem ha_not, List.idxOf_append_of_notMem hb_not,
        Nat.add_lt_add_iff_left]
      exact ih (List.nodup_cons.mp hnd).2 hnd_app.2.1 hk_kt

/-- A one-round view assignment is an `IC` schedule iff it is produced by a sequential
write-then-collect trace. -/
theorem isICScheduleOn_iff_exists_collectTrace {Proc : Type*} [DecidableEq Proc]
    {U : Finset Proc} {S : Proc → Finset Proc} :
    IsICScheduleOn U S ↔ ∃ t : CollectTrace U, t.views = S := by
  constructor
  · rintro ⟨hout, hsub, rank, hinj, hord⟩
    let L : List Proc := U.toList
    have hL_mem : ∀ p, p ∈ L ↔ p ∈ U := fun p => Finset.mem_toList
    have hL_nodup : L.Nodup := Finset.nodup_toList U
    let maxRk : ℕ := U.sup rank
    have hle_max : ∀ p ∈ U, rank p ≤ maxRk := fun p hp => Finset.le_sup (f := rank) hp
    let earlyReads (q : Proc) : List (CollectEvent Proc) :=
      (L.filter (fun p => rank p < rank q ∧ q ∉ S p)).map (fun p => CollectEvent.read p q)
    let phase (k : ℕ) : List (CollectEvent Proc) :=
      (L.filter (fun q => rank q = k)).flatMap (fun q => earlyReads q ++ [CollectEvent.write q])
    let lateReads : List (CollectEvent Proc) :=
      L.flatMap fun p => (L.filter (fun q => q ∈ S p)).map (fun q => CollectEvent.read p q)
    let ks : List ℕ := List.range (maxRk + 1)
    let evs : List (CollectEvent Proc) := ks.flatMap phase ++ lateReads
    have hnodup_early : ∀ q, (earlyReads q).Nodup := fun q =>
      (hL_nodup.filter _).map fun _ _ h => (CollectEvent.read.inj h).1
    have hnodup_phase : ∀ k, (phase k).Nodup := fun k => by
      refine List.nodup_flatMap.mpr ⟨fun q _ => ?_, ?_⟩
      · refine List.nodup_append.mpr
          ⟨hnodup_early q, List.nodup_singleton _, fun e₁ he₁ e₂ he₂ => ?_⟩
        rw [List.mem_singleton.mp he₂]
        simp only [earlyReads, List.mem_map] at he₁
        obtain ⟨_, _, rfl⟩ := he₁
        intro h; cases h
      · refine (hL_nodup.filter _).imp_of_mem fun {q₁ q₂} hq₁ hq₂ hne => ?_
        have h1 := List.mem_filter.mp hq₁
        have h2 := List.mem_filter.mp hq₂
        exact absurd (hinj ((hL_mem _).mp h1.1) ((hL_mem _).mp h2.1)
          ((decide_eq_true_eq.mp h1.2).trans (decide_eq_true_eq.mp h2.2).symm)) hne
    have hphase_mem : ∀ {k e}, e ∈ phase k ↔
        (∃ q ∈ U, rank q = k ∧ e = CollectEvent.write q) ∨
        (∃ p ∈ U, ∃ q ∈ U, rank q = k ∧ rank p < rank q ∧ q ∉ S p ∧
          e = CollectEvent.read p q) := by
      intro k e
      simp only [phase, List.mem_flatMap, List.mem_filter, hL_mem, decide_eq_true_eq,
        List.mem_append, earlyReads, List.mem_map, List.mem_singleton]
      constructor
      · rintro ⟨q, ⟨hq, hqk⟩, ⟨p, ⟨hp, hlt, hnot⟩, rfl⟩ | rfl⟩
        · exact Or.inr ⟨p, hp, q, hq, hqk, hlt, hnot, rfl⟩
        · exact Or.inl ⟨q, hq, hqk, rfl⟩
      · rintro (⟨q, hq, hqk, rfl⟩ | ⟨p, hp, q, hq, hqk, hlt, hnot, rfl⟩)
        · exact ⟨q, ⟨hq, hqk⟩, Or.inr rfl⟩
        · exact ⟨q, ⟨hq, hqk⟩, Or.inl ⟨p, ⟨hp, hlt, hnot⟩, rfl⟩⟩
    have hpre_mem : ∀ {e}, e ∈ ks.flatMap phase ↔
        (∃ q ∈ U, e = CollectEvent.write q) ∨
        (∃ p ∈ U, ∃ q ∈ U, rank p < rank q ∧ q ∉ S p ∧ e = CollectEvent.read p q) := by
      intro e
      simp only [List.mem_flatMap, ks, List.mem_range, hphase_mem]
      constructor
      · rintro ⟨_, _, ⟨q, hq, _, rfl⟩ | ⟨p, hp, q, hq, _, hlt, hnot, rfl⟩⟩
        · exact Or.inl ⟨q, hq, rfl⟩
        · exact Or.inr ⟨p, hp, q, hq, hlt, hnot, rfl⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨p, hp, q, hq, hlt, hnot, rfl⟩)
        · exact ⟨rank q, Nat.lt_succ_of_le (hle_max q hq), Or.inl ⟨q, hq, rfl, rfl⟩⟩
        · exact ⟨rank q, Nat.lt_succ_of_le (hle_max q hq),
            Or.inr ⟨p, hp, q, hq, rfl, hlt, hnot, rfl⟩⟩
    have hlate_mem : ∀ {e}, e ∈ lateReads ↔
        ∃ p ∈ U, ∃ q ∈ U, q ∈ S p ∧ e = CollectEvent.read p q := by
      intro e
      simp only [lateReads, List.mem_flatMap, List.mem_map, List.mem_filter, hL_mem,
        decide_eq_true_eq]
      constructor
      · rintro ⟨p, hp, q, ⟨hq, hqS⟩, rfl⟩
        exact ⟨p, hp, q, hq, hqS, rfl⟩
      · rintro ⟨p, hp, q, hq, hqS, rfl⟩
        exact ⟨p, hp, q, ⟨hq, hqS⟩, rfl⟩
    have hnodup_pre : (ks.flatMap phase).Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun k _ => hnodup_phase k, ?_⟩
      refine List.nodup_range.imp_of_mem fun {k₁ k₂} _ _ hne e he₁ he₂ => ?_
      rw [hphase_mem] at he₁ he₂
      rcases he₁ with ⟨q₁, _, hk₁, rfl⟩ | ⟨_, _, q₁, _, hk₁, _, _, rfl⟩ <;>
        rcases he₂ with ⟨q₂, _, hk₂, h⟩ | ⟨_, _, q₂, _, hk₂, _, _, h⟩
      · cases h; exact hne (hk₁.symm.trans hk₂)
      · cases h
      · cases h
      · cases h; exact hne (hk₁.symm.trans hk₂)
    have hnodup_late : lateReads.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun p _ =>
        (hL_nodup.filter _).map fun _ _ h => (CollectEvent.read.inj h).2, ?_⟩
      refine hL_nodup.imp_of_mem fun {p₁ p₂} _ _ hne e he₁ he₂ => ?_
      simp only [List.mem_map] at he₁ he₂
      obtain ⟨_, _, rfl⟩ := he₁
      obtain ⟨_, _, h⟩ := he₂
      cases h
      exact hne rfl
    have hnodup_evs : evs.Nodup := by
      refine List.nodup_append.mpr ⟨hnodup_pre, hnodup_late, fun e₁ he₁ e₂ he₂ heq => ?_⟩
      subst heq
      rw [hpre_mem] at he₁
      rw [hlate_mem] at he₂
      obtain ⟨_, _, _, _, hqS, rfl⟩ := he₂
      rcases he₁ with ⟨_, _, h⟩ | ⟨_, _, _, _, _, hnot, h⟩
      · cases h
      · cases h; exact hnot hqS
    have hwrite_mem : ∀ p, CollectEvent.write p ∈ evs ↔ p ∈ U := by
      intro p
      simp only [evs, List.mem_append, hpre_mem, hlate_mem]
      constructor
      · rintro ((⟨q, hq, h⟩ | ⟨_, _, _, _, _, _, h⟩) | ⟨_, _, _, _, _, h⟩)
        · cases h; exact hq
        · cases h
        · cases h
      · intro hp
        exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
    have hread_mem : ∀ p q, CollectEvent.read p q ∈ evs ↔ p ∈ U ∧ q ∈ U := by
      intro p q
      simp only [evs, List.mem_append, hpre_mem, hlate_mem]
      constructor
      · rintro ((⟨_, _, h⟩ | ⟨p', hp', q', hq', _, _, h⟩) | ⟨p', hp', q', hq', _, h⟩)
        · cases h
        · cases h; exact ⟨hp', hq'⟩
        · cases h; exact ⟨hp', hq'⟩
      · rintro ⟨hp, hq⟩
        by_cases hqS : q ∈ S p
        · exact Or.inr ⟨p, hp, q, hq, hqS, rfl⟩
        · have hlt : rank p < rank q := by
            by_contra hge
            exact hqS (hord q hq p hp (Nat.le_of_not_lt hge))
          exact Or.inl (Or.inr ⟨p, hp, q, hq, hlt, hqS, rfl⟩)
    have hphase_eq_single : ∀ q ∈ U, phase (rank q) = earlyReads q ++ [CollectEvent.write q] := by
      intro q hq
      have hfeq : L.filter (fun x => rank x = rank q) = [q] := by
        have hnd := hL_nodup.filter (fun x => decide (rank x = rank q))
        have hmem_f : ∀ x, x ∈ L.filter (fun y => rank y = rank q) ↔ x = q := by
          intro x
          simp only [List.mem_filter, hL_mem, decide_eq_true_eq]
          exact ⟨fun ⟨hx, hrk⟩ => hinj hx hq hrk, fun h => by subst h; exact ⟨hq, rfl⟩⟩
        cases hf : L.filter (fun x => rank x = rank q) with
        | nil =>
          have := (hmem_f q).mpr rfl
          rw [hf] at this; simp at this
        | cons a as =>
          have ha : a = q := (hmem_f a).mp (by rw [hf]; exact List.mem_cons_self)
          subst ha
          cases as with
          | nil => rfl
          | cons b bs =>
            have hb : b = a := (hmem_f b).mp (by
              rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            subst hb
            rw [hf, List.nodup_cons] at hnd
            exact absurd List.mem_cons_self hnd.1
      simp only [phase, hfeq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hidx_write_lt_read_iff : ∀ p ∈ U, ∀ q ∈ U,
        evs.idxOf (CollectEvent.write q) < evs.idxOf (CollectEvent.read p q) ↔ q ∈ S p := by
      intro p hp q hq
      have hwq_pre : CollectEvent.write q ∈ ks.flatMap phase := hpre_mem.mpr (Or.inl ⟨q, hq, rfl⟩)
      rw [show evs.idxOf (CollectEvent.write q) = (ks.flatMap phase).idxOf (CollectEvent.write q)
        from List.idxOf_append_of_mem hwq_pre]
      by_cases hqS : q ∈ S p
      · constructor
        · intro _; exact hqS
        · intro _
          have hr_late : CollectEvent.read p q ∈ lateReads :=
            hlate_mem.mpr ⟨p, hp, q, hq, hqS, rfl⟩
          have hr_not_pre : CollectEvent.read p q ∉ ks.flatMap phase :=
            fun h => (List.nodup_append.mp hnodup_evs).2.2 _ h _ hr_late rfl
          rw [List.idxOf_append_of_notMem hr_not_pre]
          exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hwq_pre) (Nat.le_add_right _ _)
      · have hlt_rk : rank p < rank q := by
          by_contra hge
          exact hqS (hord q hq p hp (Nat.le_of_not_lt hge))
        have hr_in_early : CollectEvent.read p q ∈ earlyReads q := by
          simp only [earlyReads, List.mem_map, List.mem_filter, hL_mem, decide_eq_true_eq]
          exact ⟨p, ⟨hp, hlt_rk, hqS⟩, rfl⟩
        have hr_ph : CollectEvent.read p q ∈ phase (rank q) := by
          rw [hphase_eq_single q hq]; exact List.mem_append_left _ hr_in_early
        have hw_ph : CollectEvent.write q ∈ phase (rank q) := by
          rw [hphase_eq_single q hq]; exact List.mem_append_right _ (List.mem_singleton_self _)
        have hr_pre : CollectEvent.read p q ∈ ks.flatMap phase :=
          List.mem_flatMap.mpr
            ⟨rank q, List.mem_range.mpr (Nat.lt_succ_of_le (hle_max q hq)), hr_ph⟩
        rw [List.idxOf_append_of_mem hr_pre]
        have hlt_within : (ks.flatMap phase).idxOf (CollectEvent.read p q) <
            (ks.flatMap phase).idxOf (CollectEvent.write q) := by
          rw [idxOf_flatMap_eq_phase List.nodup_range hnodup_pre
            (List.mem_range.mpr (Nat.lt_succ_of_le (hle_max q hq))) hr_ph hw_ph,
            hphase_eq_single q hq]
          have hw_not_early : CollectEvent.write q ∉ earlyReads q := by
            simp only [earlyReads, List.mem_map]
            rintro ⟨_, _, h⟩; cases h
          rw [List.idxOf_append_of_mem hr_in_early, List.idxOf_append_of_notMem hw_not_early]
          exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hr_in_early) (Nat.le_add_right _ _)
        exact ⟨fun h => absurd (Nat.lt_trans h hlt_within) (Nat.lt_irrefl _), fun h => absurd h hqS⟩
    have hwrite_before_read : ∀ p q, p ∈ U → q ∈ U →
        evs.idxOf (CollectEvent.write p) < evs.idxOf (CollectEvent.read p q) := by
      intro p q hp hq
      have hwp_pre : CollectEvent.write p ∈ ks.flatMap phase := hpre_mem.mpr (Or.inl ⟨p, hp, rfl⟩)
      rw [List.idxOf_append_of_mem hwp_pre]
      by_cases hqS : q ∈ S p
      · have hr_late : CollectEvent.read p q ∈ lateReads := hlate_mem.mpr ⟨p, hp, q, hq, hqS, rfl⟩
        have hr_not_pre : CollectEvent.read p q ∉ ks.flatMap phase :=
          fun h => (List.nodup_append.mp hnodup_evs).2.2 _ h _ hr_late rfl
        rw [List.idxOf_append_of_notMem hr_not_pre]
        exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hwp_pre) (Nat.le_add_right _ _)
      · have hlt_rk : rank p < rank q := by
          by_contra hge
          exact hqS (hord q hq p hp (Nat.le_of_not_lt hge))
        have hr_in_early : CollectEvent.read p q ∈ earlyReads q := by
          simp only [earlyReads, List.mem_map, List.mem_filter, hL_mem, decide_eq_true_eq]
          exact ⟨p, ⟨hp, hlt_rk, hqS⟩, rfl⟩
        have hr_ph : CollectEvent.read p q ∈ phase (rank q) := by
          rw [hphase_eq_single q hq]; exact List.mem_append_left _ hr_in_early
        have hw_ph : CollectEvent.write p ∈ phase (rank p) := by
          rw [hphase_eq_single p hp]; exact List.mem_append_right _ (List.mem_singleton_self _)
        have hr_pre : CollectEvent.read p q ∈ ks.flatMap phase :=
          List.mem_flatMap.mpr
            ⟨rank q, List.mem_range.mpr (Nat.lt_succ_of_le (hle_max q hq)), hr_ph⟩
        rw [List.idxOf_append_of_mem hr_pre]
        exact idxOf_flatMap_lt_of_lt List.nodup_range List.pairwise_lt_range hnodup_pre
          (List.mem_range.mpr (Nat.lt_succ_of_le (hle_max p hp)))
          (List.mem_range.mpr (Nat.lt_succ_of_le (hle_max q hq))) hlt_rk hw_ph hr_ph
    refine ⟨⟨evs, hnodup_evs, hwrite_mem, hread_mem, hwrite_before_read⟩, ?_⟩
    funext p
    by_cases hp : p ∈ U
    · ext q
      simp only [CollectTrace.views, hp, ↓reduceIte, Finset.mem_filter]
      exact ⟨fun ⟨hq, hlt⟩ => (hidx_write_lt_read_iff p hp q hq).mp hlt,
        fun hqS => ⟨hsub p hp hqS, (hidx_write_lt_read_iff p hp q (hsub p hp hqS)).mpr hqS⟩⟩
    · simp only [CollectTrace.views, hp, ↓reduceIte, hout p hp]
  · rintro ⟨t, rfl⟩
    refine ⟨fun p hp => by simp [CollectTrace.views, hp],
      fun p hp => by simp [CollectTrace.views, hp],
      fun p => t.events.idxOf (CollectEvent.write p), ?_, ?_⟩
    · intro p hp q hq heq
      have hp' := List.idxOf_lt_length_iff.mpr ((t.write_mem p).mpr hp)
      have hq' := List.idxOf_lt_length_iff.mpr ((t.write_mem q).mpr hq)
      have h1 := List.getElem_idxOf hp'
      have h2 := List.getElem_idxOf hq'
      have h3 : CollectEvent.write p = CollectEvent.write q := by
        rw [← h1, ← h2]
        congr 1
      exact CollectEvent.write.inj h3
    · intro p hp q hq hle
      simp only [CollectTrace.views, hq, ↓reduceIte, Finset.mem_filter]
      exact ⟨hp, Nat.lt_of_le_of_lt hle (t.write_before_read q p hq hp)⟩

/-- A one-round view assignment is an `IAS` schedule iff it is produced by a sequential
write-then-scan atomic snapshot trace. -/
theorem isIASScheduleOn_iff_exists_atomicSnapshotTrace {Proc : Type*} [DecidableEq Proc]
    {U : Finset Proc} {S : Proc → Finset Proc} :
    IsIASScheduleOn U S ↔ ∃ t : AtomicSnapshotTrace U, t.views = S := by
  constructor
  · rintro ⟨hout, hsub, hself, hcont⟩
    let L : List Proc := U.toList
    have hL_mem : ∀ p, p ∈ L ↔ p ∈ U := fun p => Finset.mem_toList
    have hL_nodup : L.Nodup := Finset.nodup_toList U
    let minSnapCard (p : Proc) : ℕ :=
      if hp : p ∈ U then
        (U.filter (fun q => p ∈ S q)).inf'
          ⟨p, Finset.mem_filter.mpr ⟨hp, hself p hp⟩⟩ (fun q => (S q).card)
      else 0
    have hmin_le : ∀ p ∈ U, ∀ q ∈ U, p ∈ S q → minSnapCard p ≤ (S q).card := by
      intro p hp q hq hpq
      simp only [minSnapCard, hp, ↓reduceDIte]
      exact Finset.inf'_le (fun r => (S r).card) (Finset.mem_filter.mpr ⟨hq, hpq⟩)
    have hmem_of_min_le : ∀ p ∈ U, ∀ q ∈ U, minSnapCard p ≤ (S q).card → p ∈ S q := by
      intro p hp q hq hle
      simp only [minSnapCard, hp, ↓reduceDIte] at hle
      have hne : (U.filter (fun r => p ∈ S r)).Nonempty :=
        ⟨p, Finset.mem_filter.mpr ⟨hp, hself p hp⟩⟩
      obtain ⟨r, hr, hr_eq⟩ := Finset.exists_mem_eq_inf' hne (fun r => (S r).card)
      rw [Finset.mem_filter] at hr
      have hle' : (S r).card ≤ (S q).card := hr_eq ▸ hle
      rcases hcont r hr.1 q hq with hsub' | hsub'
      · exact hsub' hr.2
      · have heq : S q = S r := Finset.eq_of_subset_of_card_le hsub' hle'
        rw [heq]
        exact hr.2
    have hmin_le_U : ∀ p ∈ U, minSnapCard p ≤ U.card := fun p hp =>
      (hmin_le p hp p hp (hself p hp)).trans (Finset.card_le_card (hsub p hp))
    let phase (k : ℕ) : List (AtomicSnapshotEvent Proc) :=
      (L.filter (fun p => minSnapCard p = k)).map AtomicSnapshotEvent.write ++
      (L.filter (fun p => (S p).card = k)).map AtomicSnapshotEvent.scan
    let ks : List ℕ := List.range (U.card + 1)
    let evs : List (AtomicSnapshotEvent Proc) := ks.flatMap phase
    have hnodup_phase : ∀ k, (phase k).Nodup := fun k => by
      refine List.nodup_append.mpr ⟨
        (hL_nodup.filter _).map fun _ _ h => AtomicSnapshotEvent.write.inj h,
        (hL_nodup.filter _).map fun _ _ h => AtomicSnapshotEvent.scan.inj h, ?_⟩
      intro e₁ he₁ e₂ he₂ heq
      subst heq
      simp only [List.mem_map] at he₁ he₂
      obtain ⟨_, _, rfl⟩ := he₁
      obtain ⟨_, _, h⟩ := he₂
      cases h
    have hnodup_evs : evs.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun k _ => hnodup_phase k, ?_⟩
      refine List.nodup_range.imp_of_mem fun {k₁ k₂} _ _ hne e he₁ he₂ => ?_
      simp only [phase, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at he₁ he₂
      rcases he₁ with ⟨p₁, ⟨_, hk₁⟩, rfl⟩ | ⟨p₁, ⟨_, hk₁⟩, rfl⟩ <;>
        rcases he₂ with ⟨p₂, ⟨_, hk₂⟩, h⟩ | ⟨p₂, ⟨_, hk₂⟩, h⟩
      · cases h; exact hne (hk₁.symm.trans hk₂)
      · cases h
      · cases h
      · cases h; exact hne (hk₁.symm.trans hk₂)
    have hwrite_mem : ∀ p, AtomicSnapshotEvent.write p ∈ evs ↔ p ∈ U := by
      intro p
      simp only [evs, ks, List.mem_flatMap, List.mem_range, phase, List.mem_append, List.mem_map,
        List.mem_filter, hL_mem, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, ⟨p', ⟨hp', _⟩, h⟩ | ⟨_, _, h⟩⟩
        · cases h; exact hp'
        · cases h
      · intro hp
        exact ⟨minSnapCard p, Nat.lt_succ_of_le (hmin_le_U p hp),
          Or.inl ⟨p, ⟨hp, rfl⟩, rfl⟩⟩
    have hscan_mem : ∀ p, AtomicSnapshotEvent.scan p ∈ evs ↔ p ∈ U := by
      intro p
      simp only [evs, ks, List.mem_flatMap, List.mem_range, phase, List.mem_append, List.mem_map,
        List.mem_filter, hL_mem, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, ⟨_, _, h⟩ | ⟨p', ⟨hp', _⟩, h⟩⟩
        · cases h
        · cases h; exact hp'
      · intro hp
        exact ⟨(S p).card, Nat.lt_succ_of_le (Finset.card_le_card (hsub p hp)),
          Or.inr ⟨p, ⟨hp, rfl⟩, rfl⟩⟩
    have hidx_write_lt_scan_iff : ∀ p ∈ U, ∀ q ∈ U,
        evs.idxOf (AtomicSnapshotEvent.write q) < evs.idxOf (AtomicSnapshotEvent.scan p) ↔
          minSnapCard q ≤ (S p).card := by
      intro p hp q hq
      have hqw : AtomicSnapshotEvent.write q ∈ phase (minSnapCard q) :=
        List.mem_append_left _ (List.mem_map.mpr
          ⟨q, List.mem_filter.mpr ⟨(hL_mem q).mpr hq, by simp⟩, rfl⟩)
      have hps : AtomicSnapshotEvent.scan p ∈ phase ((S p).card) :=
        List.mem_append_right _ (List.mem_map.mpr
          ⟨p, List.mem_filter.mpr ⟨(hL_mem p).mpr hp, by simp⟩, rfl⟩)
      have hkq : minSnapCard q ∈ ks := List.mem_range.mpr (Nat.lt_succ_of_le (hmin_le_U q hq))
      have hkp : (S p).card ∈ ks :=
        List.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (hsub p hp)))
      rcases lt_trichotomy (minSnapCard q) (S p).card with hlt | heq | hgt
      · refine ⟨fun _ => hlt.le, fun _ =>
          idxOf_flatMap_lt_of_lt List.nodup_range List.pairwise_lt_range hnodup_evs
            hkq hkp hlt hqw hps⟩
      · refine ⟨fun _ => heq.le, fun _ => ?_⟩
        have hps' : AtomicSnapshotEvent.scan p ∈ phase (minSnapCard q) := heq ▸ hps
        rw [idxOf_flatMap_eq_phase List.nodup_range hnodup_evs hkq hqw hps']
        have hqw_l : AtomicSnapshotEvent.write q ∈
            (L.filter (fun x => minSnapCard x = minSnapCard q)).map AtomicSnapshotEvent.write :=
          List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨(hL_mem q).mpr hq, by simp⟩, rfl⟩
        have hps_not_l : AtomicSnapshotEvent.scan p ∉
            (L.filter (fun x => minSnapCard x = minSnapCard q)).map AtomicSnapshotEvent.write := by
          simp only [List.mem_map]; rintro ⟨_, _, h⟩; cases h
        rw [show phase (minSnapCard q) =
            (L.filter (fun x => minSnapCard x = minSnapCard q)).map AtomicSnapshotEvent.write ++
            (L.filter (fun x => (S x).card = minSnapCard q)).map AtomicSnapshotEvent.scan from rfl,
          List.idxOf_append_of_mem hqw_l, List.idxOf_append_of_notMem hps_not_l]
        exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hqw_l) (Nat.le_add_right _ _)
      · have hrev := idxOf_flatMap_lt_of_lt List.nodup_range List.pairwise_lt_range hnodup_evs
          hkp hkq hgt hps hqw
        exact ⟨fun h => absurd (Nat.lt_trans h hrev) (Nat.lt_irrefl _), fun h => by omega⟩
    have hwrite_before_scan : ∀ p, p ∈ U →
        evs.idxOf (AtomicSnapshotEvent.write p) < evs.idxOf (AtomicSnapshotEvent.scan p) := by
      intro p hp
      exact (hidx_write_lt_scan_iff p hp p hp).mpr (hmin_le p hp p hp (hself p hp))
    refine ⟨⟨evs, hnodup_evs, hwrite_mem, hscan_mem, hwrite_before_scan⟩, ?_⟩
    funext p
    by_cases hp : p ∈ U
    · ext q
      simp only [AtomicSnapshotTrace.views, hp, ↓reduceIte, Finset.mem_filter]
      constructor
      · rintro ⟨hq, hlt⟩
        exact hmem_of_min_le q hq p hp ((hidx_write_lt_scan_iff p hp q hq).mp hlt)
      · intro hqS
        have hq := hsub p hp hqS
        exact ⟨hq, (hidx_write_lt_scan_iff p hp q hq).mpr (hmin_le q hq p hp hqS)⟩
    · simp only [AtomicSnapshotTrace.views, hp, ↓reduceIte, hout p hp]
  · rintro ⟨t, rfl⟩
    refine ⟨fun p hp => by simp [AtomicSnapshotTrace.views, hp],
      fun p hp => by simp [AtomicSnapshotTrace.views, hp],
      fun p hp => by
        simp only [AtomicSnapshotTrace.views, hp, ↓reduceIte, Finset.mem_filter, true_and]
        exact t.write_before_scan p hp,
      fun p hp q hq => ?_⟩
    rcases le_total (t.events.idxOf (AtomicSnapshotEvent.scan p))
      (t.events.idxOf (AtomicSnapshotEvent.scan q)) with hle | hle
    · left
      intro r hr
      simp only [AtomicSnapshotTrace.views, hp, hq, ↓reduceIte, Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, Nat.lt_of_lt_of_le hr.2 hle⟩
    · right
      intro r hr
      simp only [AtomicSnapshotTrace.views, hp, hq, ↓reduceIte, Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, Nat.lt_of_lt_of_le hr.2 hle⟩

/-- Strict inclusion `IIS ⊂ IAS` on `3` processes (Figure 1, `main.tex:451`): process `0` sees
`{0, 1}` while processes `1` and `2` both see `{0, 1, 2}`, violating immediacy (`1 ∈ S 0` yet
`S 1 ⊄ S 0`). -/
theorem exists_ias_not_iis_fin3 :
    ∃ S : Fin 3 → Finset (Fin 3),
      IsIASScheduleOn Finset.univ S ∧ ¬ IsIISScheduleOn Finset.univ S := by
  let S : Fin 3 → Finset (Fin 3) := fun p => if p = 0 then {0, 1} else Finset.univ
  refine ⟨S, IsIASScheduleOn.mk (fun _ hp => absurd (Finset.mem_univ _) hp)
    (fun _ _ => Finset.subset_univ _)
    (fun p _ => by fin_cases p <;> simp [S])
    (fun p _ q _ => by fin_cases p <;> fin_cases q <;> decide), ?_⟩
  intro hiis
  have himm := hiis.immediacy 1 (Finset.mem_univ 1) 0 (Finset.mem_univ 0)
    (by decide : (1 : Fin 3) ∈ S 0)
  have h2 : (2 : Fin 3) ∈ S 0 := himm (by simp [S])
  simp [S] at h2

/-- Strict inclusion `IAS ⊂ IC` on `3` processes (Figure 1, `main.tex:451`): with write order
`0 < 1 < 2`, process `0` sees `{0, 2}`, process `1` sees `{0, 1}`, and process `2` sees
`{0, 1, 2}`, violating containment. -/
theorem exists_ic_not_ias_fin3 :
    ∃ S : Fin 3 → Finset (Fin 3),
      IsICScheduleOn Finset.univ S ∧ ¬ IsIASScheduleOn Finset.univ S := by
  let S : Fin 3 → Finset (Fin 3) := fun p =>
    match p with
    | ⟨0, _⟩ => {0, 2}
    | ⟨1, _⟩ => {0, 1}
    | ⟨2, _⟩ => {0, 1, 2}
  refine ⟨S, IsICScheduleOn.mk (fun _ hp => absurd (Finset.mem_univ _) hp)
    (fun _ _ => Finset.subset_univ _)
    ⟨fun p => p.val, fun _ _ _ _ h => Fin.ext h,
      fun p _ q _ hle => by fin_cases p <;> fin_cases q <;> simp_all [S]⟩, ?_⟩
  intro hias
  rcases hias.containment 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1) with hsub | hsub
  · have h2 : (2 : Fin 3) ∈ S 1 := hsub (by decide : (2 : Fin 3) ∈ S 0)
    exact absurd h2 (by decide)
  · have h1 : (1 : Fin 3) ∈ S 0 := hsub (by decide : (1 : Fin 3) ∈ S 1)
    exact absurd h1 (by decide)

end Papers.arxiv_2509_13157
