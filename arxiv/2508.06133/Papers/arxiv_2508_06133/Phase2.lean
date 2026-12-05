module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06133.Phase1
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Phase 2 Continuous-Batching Execution and `Sorted-F` Schedule

Formalization of the Phase 2 continuous-batching prefix-admission scheduler shared across `MC-SF`,
`MC-SF_2`, `Sorted-F`, and `Sorted-LP` in Wang, Ye, and Zhou (`arXiv:2508.06133v5`), together with
its exact earliest-feasible-start characterization and the generic, dynamic, and static peak-sum
`Sorted-F` schedules.

## Main declarations

- `partialMemAt`, `partialMaxFinish`, `canAdmitAt`, `firstAdmitFrom`, `phase2AssignAux`,
  `lookupStart`, `Instance.phase2Schedule`: executable prefix-admission scheduler.
- `Instance.phase2Schedule_isFeasible`: feasibility for any duplicate-free request permutation.
- `Instance.phase2Schedule_spec`: monotonicity of start times and exact earliest-feasible-start
  characterization against the already-admitted prefix.
- `Instance.phase2BatchSchedule`, `Instance.phase2BatchSchedule_isFeasible`: Phase 2 schedule
  induced by any `IsPhase1Decomp` batch decomposition and its feasibility guarantee.
- `Instance.sortedFScheduleFor`, `Instance.sortedFScheduleFor_isFeasible`,
  `Instance.sortedFSchedule`, `Instance.sortedFSchedule_isFeasible`,
  `Instance.sortedFStaticSchedule`, `Instance.sortedFStaticSchedule_isFeasible`: generic,
  dynamic, and static peak-sum `Sorted-F` schedules and feasibility guarantees.
- `valid_instance_nonvacuity_witness`: concrete non-degenerate intended-domain witness.

## Source correspondence

- `algorithm.tex` (`\label{sec:algorithm}`) and
  `appendalg.tex` (`\label{algorithm_1}`): Phase 2 continuous
  batching execution and complete `Sorted-F` schedule.
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Phase 2 Continuous-Batching Prefix-Admission Execution -/

/-- Memory consumed at step `t` by a partial list of `(request, startTime)` pairs. -/
def partialMemAt (I : Instance) (assigned : List (Fin I.n × ℕ)) (t : ℕ) : ℕ :=
  (assigned.map fun rp ↦
    if rp.2 < t ∧ t ≤ rp.2 + (I.req rp.1).o then (I.req rp.1).s + (t - rp.2) else 0).sum

/-- Definitional unfolding of `partialMemAt`. -/
lemma partialMemAt_def (I : Instance) (assigned : List (Fin I.n × ℕ)) (t : ℕ) :
    partialMemAt I assigned t =
      (assigned.map fun rp ↦
        if rp.2 < t ∧ t ≤ rp.2 + (I.req rp.1).o then (I.req rp.1).s + (t - rp.2) else 0).sum := by
  rfl

/-- Maximum completion time among already-assigned `(request, startTime)` pairs. -/
def partialMaxFinish (I : Instance) (assigned : List (Fin I.n × ℕ)) : ℕ :=
  assigned.foldl (fun acc rp ↦ max acc (rp.2 + (I.req rp.1).o)) 0

/-- Definitional unfolding of `partialMaxFinish`. -/
lemma partialMaxFinish_def (I : Instance) (assigned : List (Fin I.n × ℕ)) :
    partialMaxFinish I assigned =
      assigned.foldl (fun acc rp ↦ max acc (rp.2 + (I.req rp.1).o)) 0 := by
  rfl

private lemma partialMemAt_nil (I : Instance) (t : ℕ) : partialMemAt I [] t = 0 := rfl

private lemma partialMemAt_cons (I : Instance) (rp : Fin I.n × ℕ)
    (rest : List (Fin I.n × ℕ)) (t : ℕ) :
    partialMemAt I (rp :: rest) t =
      (if rp.2 < t ∧ t ≤ rp.2 + (I.req rp.1).o then (I.req rp.1).s + (t - rp.2) else 0) +
        partialMemAt I rest t := rfl

private lemma foldl_max_ge (I : Instance) (assigned : List (Fin I.n × ℕ)) (init : ℕ) :
    init ≤ assigned.foldl (fun acc rp ↦ max acc (rp.2 + (I.req rp.1).o)) init := by
  induction assigned generalizing init with
  | nil => exact le_rfl
  | cons rp rest ih => exact (le_max_left _ _).trans (ih _)

private lemma le_partialMaxFinish {I : Instance} {assigned : List (Fin I.n × ℕ)}
    {rp : Fin I.n × ℕ} (hrp : rp ∈ assigned) :
    rp.2 + (I.req rp.1).o ≤ partialMaxFinish I assigned := by
  rw [partialMaxFinish_def]
  suffices ∀ init, rp ∈ assigned →
      rp.2 + (I.req rp.1).o ≤ assigned.foldl (fun acc x ↦ max acc (x.2 + (I.req x.1).o)) init from
    this 0 hrp
  clear hrp
  induction assigned with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons x rest ih =>
    intro init h
    rcases List.mem_cons.mp h with rfl | h'
    · exact (le_max_right _ _).trans (foldl_max_ge I rest _)
    · exact ih (max init (x.2 + (I.req x.1).o)) h'

private lemma partialMemAt_eq_zero_of_gt {I : Instance} {assigned : List (Fin I.n × ℕ)} {t : ℕ}
    (ht : partialMaxFinish I assigned < t) : partialMemAt I assigned t = 0 := by
  rw [partialMemAt_def]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hx
  have hle := le_partialMaxFinish hrp
  simp only [ite_eq_right_iff]
  intro h
  omega

/-- Decidable check that adding `(r, t)` to `assigned` keeps KV-cache memory `≤ I.M` at all future
steps `t' ∈ {t + 1, ..., t + o_r}`. -/
def canAdmitAt (I : Instance) (assigned : List (Fin I.n × ℕ)) (r : Fin I.n) (t : ℕ) : Bool :=
  (List.range (I.req r).o).all fun j ↦
    decide (partialMemAt I ((r, t) :: assigned) (t + j + 1) ≤ I.M)

/-- Definitional unfolding of `canAdmitAt`. -/
lemma canAdmitAt_def (I : Instance) (assigned : List (Fin I.n × ℕ)) (r : Fin I.n) (t : ℕ) :
    canAdmitAt I assigned r t =
      (List.range (I.req r).o).all (fun j ↦
        decide (partialMemAt I ((r, t) :: assigned) (t + j + 1) ≤ I.M)) := by
  rfl

/-- `canAdmitAt I assigned r t = true` iff adding `(r, t)` respects memory at all steps
`t' ∈ (t, t + o_r]`. -/
lemma canAdmitAt_eq_true_iff (I : Instance) (assigned : List (Fin I.n × ℕ))
    (r : Fin I.n) (t : ℕ) :
    canAdmitAt I assigned r t = true ↔
      ∀ t', t < t' → t' ≤ t + (I.req r).o → partialMemAt I ((r, t) :: assigned) t' ≤ I.M := by
  rw [canAdmitAt_def, List.all_eq_true]
  constructor
  · intro h t' hlt hle
    have hidx : t' - t - 1 ∈ List.range (I.req r).o := by
      rw [List.mem_range]; omega
    have hspec := of_decide_eq_true (h (t' - t - 1) hidx)
    have heq : t + (t' - t - 1) + 1 = t' := by omega
    rwa [heq] at hspec
  · intro h j hj
    rw [List.mem_range] at hj
    exact decide_eq_true (h (t + j + 1) (by omega) (by omega))

/-- If `assigned` is feasible at all steps, then `canAdmitAt I assigned r t = true` iff
`(r, t) :: assigned` is feasible at all steps `t' ∈ ℕ`. -/
lemma canAdmitAt_iff_forall (I : Instance) {assigned : List (Fin I.n × ℕ)}
    (hfeas : ∀ t', partialMemAt I assigned t' ≤ I.M) (r : Fin I.n) (t : ℕ) :
    canAdmitAt I assigned r t = true ↔ ∀ t', partialMemAt I ((r, t) :: assigned) t' ≤ I.M := by
  rw [canAdmitAt_eq_true_iff]
  constructor
  · intro h t'
    by_cases hact : t < t' ∧ t' ≤ t + (I.req r).o
    · exact h t' hact.1 hact.2
    · simp only [partialMemAt_cons, hact, ↓reduceIte, zero_add]
      exact hfeas t'
  · intro h t' _ _
    exact h t'

/-- At `t = max prev (partialMaxFinish I assigned)`, any request in a valid instance is
admissible. -/
lemma canAdmitAt_maxFinish {I : Instance} (hI : I.IsValid) (assigned : List (Fin I.n × ℕ))
    (r : Fin I.n) (prev : ℕ) :
    canAdmitAt I assigned r (max prev (partialMaxFinish I assigned)) = true := by
  rw [canAdmitAt_eq_true_iff]
  intro t' hlt hle
  rw [partialMemAt_cons]
  have hgt : partialMaxFinish I assigned < t' := lt_of_le_of_lt (le_max_right _ _) hlt
  rw [partialMemAt_eq_zero_of_gt hgt, add_zero]
  simp only [hlt, hle, and_self, ↓reduceIte]
  have hpk := hI.peak_le r
  omega

/-- Find the least `t ≥ cur` (bounded by `cur + fuel`) at which `canAdmitAt I assigned r t = true`.
-/
def firstAdmitFrom (I : Instance) (assigned : List (Fin I.n × ℕ)) (r : Fin I.n) :
    ℕ → ℕ → ℕ
  | cur, 0 => cur
  | cur, fuel + 1 =>
      if canAdmitAt I assigned r cur then cur else firstAdmitFrom I assigned r (cur + 1) fuel

private lemma firstAdmitFrom_ge (I : Instance) (assigned : List (Fin I.n × ℕ)) (r : Fin I.n) :
    ∀ cur fuel, cur ≤ firstAdmitFrom I assigned r cur fuel
  | cur, 0 => le_rfl
  | cur, fuel + 1 => by
    simp only [firstAdmitFrom]
    split_ifs
    · exact le_rfl
    · exact Nat.le_trans (Nat.le_succ cur) (firstAdmitFrom_ge I assigned r (cur + 1) fuel)

private lemma firstAdmitFrom_spec (I : Instance) (assigned : List (Fin I.n × ℕ)) (r : Fin I.n) :
    ∀ cur fuel, canAdmitAt I assigned r (cur + fuel) = true →
      canAdmitAt I assigned r (firstAdmitFrom I assigned r cur fuel) = true ∧
      ∀ t, cur ≤ t → t < firstAdmitFrom I assigned r cur fuel →
        canAdmitAt I assigned r t = false
  | cur, 0, h => by
    refine ⟨by simpa [firstAdmitFrom] using h, fun t h1 h2 ↦ by simp [firstAdmitFrom] at h2; omega⟩
  | cur, fuel + 1, h => by
    simp only [firstAdmitFrom]
    split_ifs with hcur
    · exact ⟨hcur, fun t h1 h2 ↦ by omega⟩
    · have hcur_false : canAdmitAt I assigned r cur = false := by
        cases hb : canAdmitAt I assigned r cur <;> simp_all
      have h' : canAdmitAt I assigned r (cur + 1 + fuel) = true := by
        convert h using 2; omega
      obtain ⟨h1, h2⟩ := firstAdmitFrom_spec I assigned r (cur + 1) fuel h'
      refine ⟨h1, fun t ht1 ht2 ↦ ?_⟩
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · exact hcur_false
      · exact h2 t hlt ht2

/-- Phase 2 greedy prefix-admission loop assigning start times to requests along priority list
`ord` (returning pairs `(request, startTime)` in reverse admission order). -/
def phase2AssignAux (I : Instance) (assigned : List (Fin I.n × ℕ)) (prev : ℕ) :
    List (Fin I.n) → List (Fin I.n × ℕ)
  | [] => assigned
  | r :: rest =>
      let cap := max prev (partialMaxFinish I assigned)
      let t := firstAdmitFrom I assigned r prev (cap - prev)
      phase2AssignAux I ((r, t) :: assigned) t rest

/-- Lookup helper for `phase2Schedule`. -/
def lookupStart {n : ℕ} (pairs : List (Fin n × ℕ)) (i : Fin n) : ℕ :=
  ((pairs.find? fun rp ↦ rp.1 == i).map Prod.snd).getD 0

/-- Phase 2 continuous-batching prefix-admission schedule for a priority order `ord` of requests. -/
def Instance.phase2Schedule (I : Instance) (ord : List (Fin I.n)) : Schedule I :=
  ⟨lookupStart (phase2AssignAux I [] 0 ord)⟩

/-- Definitional unfolding of `Instance.phase2Schedule`. -/
lemma Instance.phase2Schedule_def (I : Instance) (ord : List (Fin I.n)) :
    I.phase2Schedule ord = ⟨lookupStart (phase2AssignAux I [] 0 ord)⟩ := by
  rfl

private lemma lookupStart_of_mem {n : ℕ} {pairs : List (Fin n × ℕ)}
    (hnd : (pairs.map Prod.fst).Nodup) {rp : Fin n × ℕ} (hrp : rp ∈ pairs) :
    lookupStart pairs rp.1 = rp.2 := by
  induction pairs with
  | nil => exact absurd hrp List.not_mem_nil
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hrp with rfl | htl
    · simp [lookupStart]
    · have hne : hd.1 ≠ rp.1 := fun heq ↦
        hnd.1 (heq ▸ List.mem_map.mpr ⟨rp, htl, rfl⟩)
      simp only [lookupStart, List.find?_cons, beq_false_of_ne hne]
      exact ih hnd.2 htl

private lemma phase2AssignAux_append_rev (I : Instance) (assigned : List (Fin I.n × ℕ))
    (prev : ℕ) (ord : List (Fin I.n)) :
    ∃ added : List (Fin I.n × ℕ),
      phase2AssignAux I assigned prev ord = added ++ assigned ∧
      added.map Prod.fst = ord.reverse := by
  induction ord generalizing assigned prev with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons r rest ih =>
    simp only [phase2AssignAux]
    set cap := max prev (partialMaxFinish I assigned)
    set t := firstAdmitFrom I assigned r prev (cap - prev)
    obtain ⟨added, hEq, hmap⟩ := ih ((r, t) :: assigned) t
    refine ⟨added ++ [(r, t)], ?_, ?_⟩
    · simp [hEq]
    · simp [hmap]

private lemma phase2AssignAux_feasible {I : Instance} (hI : I.IsValid)
    (assigned : List (Fin I.n × ℕ)) (prev : ℕ) (ord : List (Fin I.n))
    (hfeas : ∀ t', partialMemAt I assigned t' ≤ I.M) :
    ∀ t', partialMemAt I (phase2AssignAux I assigned prev ord) t' ≤ I.M := by
  induction ord generalizing assigned prev with
  | nil => exact hfeas
  | cons r rest ih =>
    simp only [phase2AssignAux]
    set cap := max prev (partialMaxFinish I assigned)
    have hcap : prev + (cap - prev) = cap := Nat.add_sub_cancel' (le_max_left _ _)
    have hcan : canAdmitAt I assigned r (prev + (cap - prev)) = true := by
      rw [hcap]; exact canAdmitAt_maxFinish hI assigned r prev
    have h1 := (firstAdmitFrom_spec I assigned r prev (cap - prev) hcan).1
    exact ih _ _ ((canAdmitAt_iff_forall I hfeas r _).mp h1)

private lemma partialMemAt_eq_schedule_memAt {I : Instance}
    (pairs : List (Fin I.n × ℕ)) (hnd : (pairs.map Prod.fst).Nodup)
    (hcov : ∀ i : Fin I.n, i ∈ pairs.map Prod.fst) (t : ℕ) :
    partialMemAt I pairs t = (⟨lookupStart pairs⟩ : Schedule I).memAt t := by
  rw [partialMemAt_def, Schedule.memAt_def]
  set f : Fin I.n → ℕ := fun i ↦
    if lookupStart pairs i < t ∧ t ≤ lookupStart pairs i + (I.req i).o then
      (I.req i).s + (t - lookupStart pairs i) else 0
  have hmap : pairs.map (fun rp ↦
      if rp.2 < t ∧ t ≤ rp.2 + (I.req rp.1).o then (I.req rp.1).s + (t - rp.2) else 0) =
      (pairs.map Prod.fst).map f := by
    rw [List.map_map]
    refine List.map_congr_left fun rp hrp ↦ ?_
    simp [f, lookupStart_of_mem hnd hrp]
  rw [hmap]
  have hperm : (pairs.map Prod.fst).Perm (Finset.univ : Finset (Fin I.n)).toList := by
    refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun i ↦ ?_
    simp [hcov i]
  rw [(hperm.map f).sum_eq]
  change (Finset.univ.toList.map f).sum = ∑ i ∈ (Finset.univ : Finset (Fin I.n)), f i
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]

/-- Phase 2 produces a feasible schedule for any permutation `ord` of `Fin I.n`. -/
theorem Instance.phase2Schedule_isFeasible {I : Instance} (hI : I.IsValid)
    {ord : List (Fin I.n)} (hnd : ord.Nodup) (hcov : ∀ i : Fin I.n, i ∈ ord) :
    (I.phase2Schedule ord).IsFeasible := by
  rw [Schedule.isFeasible_iff]
  intro t
  rw [Instance.phase2Schedule_def]
  obtain ⟨added, hEq, hmap⟩ := phase2AssignAux_append_rev I [] 0 ord
  rw [List.append_nil] at hEq
  have hnd' : ((phase2AssignAux I [] 0 ord).map Prod.fst).Nodup := by
    rw [hEq, hmap]; exact List.nodup_reverse.mpr hnd
  have hcov' : ∀ i : Fin I.n, i ∈ (phase2AssignAux I [] 0 ord).map Prod.fst := by
    intro i; rw [hEq, hmap, List.mem_reverse]; exact hcov i
  rw [← partialMemAt_eq_schedule_memAt (phase2AssignAux I [] 0 ord) hnd' hcov' t]
  exact phase2AssignAux_feasible hI [] 0 ord (fun _ ↦ by simp [partialMemAt_nil]) t

private lemma phase2AssignAux_spec {I : Instance} (hI : I.IsValid) :
    ∀ (rem : List (Fin I.n)) (assigned : List (Fin I.n × ℕ)) (prev : ℕ),
      (∀ t', partialMemAt I assigned t' ≤ I.M) →
      (∀ rp ∈ assigned, rp.2 ≤ prev) →
      (assigned.map Prod.fst ++ rem).Nodup →
      let pairs := phase2AssignAux I assigned prev rem
      let p : Fin I.n → ℕ := lookupStart pairs
      (∀ rp ∈ assigned, p rp.1 = rp.2) ∧
      (∀ (k : ℕ) (hk : k < rem.length), prev ≤ p (rem[k]'hk)) ∧
      (∀ (j k : ℕ) (hj : j < rem.length) (hk : k < rem.length), j ≤ k →
        p (rem[j]'hj) ≤ p (rem[k]'hk)) ∧
      (∀ (k : ℕ) (hk : k < rem.length),
        let pref := (List.finRange k).map
          (fun j ↦ (rem[j.1]'(j.2.trans hk), p (rem[j.1]'(j.2.trans hk))))
        let lower := if h0 : 0 < k then p (rem[k - 1]'(by omega)) else prev
        lower ≤ p (rem[k]'hk) ∧
        (∀ t, lower ≤ t → t < p (rem[k]'hk) →
          canAdmitAt I (pref ++ assigned) (rem[k]'hk) t = false))
  | [], assigned, prev, _, _, hnd => by
    simp only [phase2AssignAux, List.append_nil] at hnd ⊢
    exact ⟨fun rp hrp ↦ lookupStart_of_mem hnd hrp, fun k hk ↦ by simp at hk,
      fun j k hj ↦ by simp at hj, fun k hk ↦ by simp at hk⟩
  | r :: rest, assigned, prev, hfeas, hprev, hnd => by
    simp only [phase2AssignAux]
    set cap := max prev (partialMaxFinish I assigned)
    set t₀ := firstAdmitFrom I assigned r prev (cap - prev)
    have hcap : prev + (cap - prev) = cap := Nat.add_sub_cancel' (le_max_left _ _)
    have hcan : canAdmitAt I assigned r (prev + (cap - prev)) = true := by
      rw [hcap]; exact canAdmitAt_maxFinish hI assigned r prev
    obtain ⟨ht₀_ok, ht₀_min⟩ := firstAdmitFrom_spec I assigned r prev (cap - prev) hcan
    have ht₀_ge : prev ≤ t₀ := firstAdmitFrom_ge I assigned r prev (cap - prev)
    have hfeas' : ∀ t', partialMemAt I ((r, t₀) :: assigned) t' ≤ I.M :=
      (canAdmitAt_iff_forall I hfeas r t₀).mp ht₀_ok
    have hprev' : ∀ rp ∈ (r, t₀) :: assigned, rp.2 ≤ t₀ := by
      intro rp hrp
      rcases List.mem_cons.mp hrp with rfl | h
      · exact le_rfl
      · exact (hprev rp h).trans ht₀_ge
    have hnd' : (((r, t₀) :: assigned).map Prod.fst ++ rest).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      obtain ⟨hndA, hndRR, hdisj⟩ := hnd
      rw [List.nodup_cons] at hndRR
      refine ⟨(by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨fun h ↦ hdisj r h r List.mem_cons_self rfl, hndA⟩),
        hndRR.2, fun a ha b hb ↦ ?_⟩
      rw [List.map_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact fun heq ↦ hndRR.1 (heq ▸ hb)
      · exact hdisj a ha' b (List.mem_cons_of_mem _ hb)
    obtain ⟨hpres, hge, hmono, hmin⟩ :=
      phase2AssignAux_spec hI rest ((r, t₀) :: assigned) t₀ hfeas' hprev' hnd'
    set pairs := phase2AssignAux I ((r, t₀) :: assigned) t₀ rest
    have hpr : lookupStart pairs r = t₀ := hpres (r, t₀) List.mem_cons_self
    refine ⟨fun rp hrp ↦ hpres rp (List.mem_cons_of_mem _ hrp), ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa [hpr] using ht₀_ge
      | succ k' => exact ht₀_ge.trans (hge k' (Nat.lt_of_succ_lt_succ hk))
    · intro j k hj hk hjk
      cases j with
      | zero =>
        cases k with
        | zero => exact le_rfl
        | succ k' => simpa [hpr] using hge k' (Nat.lt_of_succ_lt_succ hk)
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          exact hmono j' k' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
            (Nat.le_of_succ_le_succ hjk)
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, lt_self_iff_false, ↓reduceDIte, List.finRange_zero,
          List.map_nil, List.nil_append, hpr]
        exact ⟨ht₀_ge, fun t h1 h2 ↦ ht₀_min t h1 h2⟩
      | succ k' =>
        have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
        obtain ⟨hlow, hfalse⟩ := hmin k' hk'
        have hlow_eq :
            (if _ : 0 < k' + 1 then lookupStart pairs ((r :: rest)[k' + 1 - 1]'(by omega))
              else prev) =
            (if _ : 0 < k' then lookupStart pairs (rest[k' - 1]'(by omega)) else t₀) := by
          cases k' with
          | zero => simp [hpr]
          | succ k'' => simp
        rw [hlow_eq]
        refine ⟨hlow, fun t h1 h2 ↦ ?_⟩
        have hmem_eq : ∀ t',
            partialMemAt I
              ((rest[k']'hk', t) ::
                ((List.finRange (k' + 1)).map (fun j ↦
                  ((r :: rest)[j.1]'(j.2.trans hk),
                    lookupStart pairs ((r :: rest)[j.1]'(j.2.trans hk)))) ++
                assigned)) t' =
            partialMemAt I
              ((rest[k']'hk', t) ::
                ((List.finRange k').map (fun j ↦
                  (rest[j.1]'(j.2.trans hk'), lookupStart pairs (rest[j.1]'(j.2.trans hk')))) ++
                ((r, t₀) :: assigned))) t' := by
          intro t'
          simp only [partialMemAt_def, List.finRange_succ, List.map_cons, List.cons_append,
            List.map_append, List.sum_cons, List.sum_append, List.getElem_cons_zero,
            List.getElem_cons_succ, Fin.val_zero, hpr, List.map_map, Function.comp_def,
            Fin.val_succ]
          omega
        have hcan_eq :
            canAdmitAt I
              ((List.finRange (k' + 1)).map (fun j ↦
                  ((r :: rest)[j.1]'(j.2.trans hk),
                    lookupStart pairs ((r :: rest)[j.1]'(j.2.trans hk)))) ++ assigned)
              ((r :: rest)[k' + 1]'hk) t =
            canAdmitAt I
              ((List.finRange k').map (fun j ↦
                  (rest[j.1]'(j.2.trans hk'), lookupStart pairs (rest[j.1]'(j.2.trans hk')))) ++
                ((r, t₀) :: assigned))
              (rest[k']'hk') t := by
          simp only [canAdmitAt_def, List.getElem_cons_succ]
          congr 1
          ext j
          rw [hmem_eq (t + j + 1)]
        rw [hcan_eq]
        exact hfalse t h1 h2

/-- Prefix-admission specification of `phase2Schedule`: along a duplicate-free priority list `ord`,
start times are nondecreasing, and each request `ord[k]` starts at the least time `t` (at or after
the previous start time) compatible with the already-scheduled prefix `ord[0..k-1]`. -/
theorem Instance.phase2Schedule_spec {I : Instance} (hI : I.IsValid)
    {ord : List (Fin I.n)} (hnd : ord.Nodup) :
    (∀ (j k : ℕ) (hj : j < ord.length) (hk : k < ord.length), j ≤ k →
      (I.phase2Schedule ord).start (ord[j]'hj) ≤ (I.phase2Schedule ord).start (ord[k]'hk)) ∧
    (∀ (k : ℕ) (hk : k < ord.length) (t : ℕ),
      (∀ (j : ℕ) (hj : j < k),
        (I.phase2Schedule ord).start (ord[j]'(hj.trans hk)) ≤ t) →
      (∀ t' : ℕ,
        (∑ j : Fin k,
          let r := ord[j.1]'(j.2.trans hk)
          let p := (I.phase2Schedule ord).start r
          if p < t' ∧ t' ≤ p + (I.req r).o then (I.req r).s + (t' - p) else 0) +
        (if t < t' ∧ t' ≤ t + (I.req (ord[k]'hk)).o then
          (I.req (ord[k]'hk)).s + (t' - t) else 0) ≤ I.M) →
      (I.phase2Schedule ord).start (ord[k]'hk) ≤ t) ∧
    (∀ (k : ℕ) (hk : k < ord.length) (t : ℕ),
      (∀ (j : ℕ) (hj : j < k),
        (I.phase2Schedule ord).start (ord[j]'(hj.trans hk)) ≤ t) →
      t < (I.phase2Schedule ord).start (ord[k]'hk) →
      ∃ t' : ℕ, t < t' ∧ t' ≤ t + (I.req (ord[k]'hk)).o ∧
        I.M < (∑ j : Fin k,
          let r := ord[j.1]'(j.2.trans hk)
          let p := (I.phase2Schedule ord).start r
          if p < t' ∧ t' ≤ p + (I.req r).o then (I.req r).s + (t' - p) else 0) +
        ((I.req (ord[k]'hk)).s + (t' - t))) := by
  obtain ⟨_, _, hmono, hmin⟩ := phase2AssignAux_spec hI ord [] 0
    (fun _ ↦ by simp [partialMemAt_nil]) (fun _ h ↦ absurd h List.not_mem_nil) (by simpa using hnd)
  have hsum_eq : ∀ (k : ℕ) (hk : k < ord.length) (t' : ℕ),
      partialMemAt I
        ((List.finRange k).map fun j ↦
          (ord[j.1]'(j.2.trans hk), (I.phase2Schedule ord).start (ord[j.1]'(j.2.trans hk)))) t' =
      ∑ j : Fin k,
        let r := ord[j.1]'(j.2.trans hk)
        let p := (I.phase2Schedule ord).start r
        if p < t' ∧ t' ≤ p + (I.req r).o then (I.req r).s + (t' - p) else 0 := by
    intro k hk t'
    rw [partialMemAt_def, List.map_map, Fin.sum_univ_def]
    rfl
  refine ⟨fun j k hj hk hjk ↦ hmono j k hj hk hjk, ?_, ?_⟩
  · intro k hk t hprev hok
    by_contra hlt
    push Not at hlt
    have hlow : (if h0 : 0 < k then (I.phase2Schedule ord).start (ord[k - 1]'(by omega))
        else 0) ≤ t := by
      split_ifs with h0
      · exact hprev (k - 1) (by omega)
      · exact Nat.zero_le _
    have hfalse := (hmin k hk).2 t hlow hlt
    simp only [List.append_nil] at hfalse
    have htrue : canAdmitAt I
        ((List.finRange k).map fun j ↦
          (ord[j.1]'(j.2.trans hk), (I.phase2Schedule ord).start (ord[j.1]'(j.2.trans hk))))
        (ord[k]'hk) t = true := by
      rw [canAdmitAt_eq_true_iff]
      intro t' ht1 ht2
      simp only [partialMemAt_cons, hsum_eq k hk t', ht1, ht2, and_self, ↓reduceIte]
      rw [add_comm]
      have h1 := hok t'
      simpa [ht1, ht2] using h1
    rw [Instance.phase2Schedule_def] at htrue
    simp [htrue] at hfalse
  · intro k hk t hprev hlt
    have hlow : (if h0 : 0 < k then (I.phase2Schedule ord).start (ord[k - 1]'(by omega))
        else 0) ≤ t := by
      split_ifs with h0
      · exact hprev (k - 1) (by omega)
      · exact Nat.zero_le _
    have hfalse := (hmin k hk).2 t hlow hlt
    simp only [List.append_nil, canAdmitAt_def, List.all_eq_false] at hfalse
    obtain ⟨j, hj, hbad⟩ := hfalse
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq, not_le] at hbad
    refine ⟨t + j + 1, by omega, by omega, ?_⟩
    have hbad' : I.M < partialMemAt I
        ((ord[k]'hk, t) ::
          (List.finRange k).map fun j ↦
            (ord[j.1]'(j.2.trans hk), (I.phase2Schedule ord).start (ord[j.1]'(j.2.trans hk))))
        (t + j + 1) := hbad
    have ht1 : t < t + j + 1 := by omega
    have ht2 : t + j + 1 ≤ t + (I.req (ord[k]'hk)).o := by omega
    simp only [partialMemAt_cons, hsum_eq k hk (t + j + 1), ht1, ht2, and_self, ↓reduceIte] at hbad'
    simpa [add_comm] using hbad'

/-! ### Phase 1 Batch-Decomposition and `Sorted-F` Schedules -/

/-- Phase 2 continuous-batching schedule induced by a Phase 1 batch list `Bs`, sorting each batch
by nondecreasing decode length. -/
def Instance.phase2BatchSchedule (I : Instance) (Bs : List (Finset (Fin I.n))) : Schedule I :=
  I.phase2Schedule (Bs.flatMap I.sortBatchByOutput)

/-- Definitional unfolding of `Instance.phase2BatchSchedule`. -/
lemma Instance.phase2BatchSchedule_def (I : Instance) (Bs : List (Finset (Fin I.n))) :
    I.phase2BatchSchedule Bs = I.phase2Schedule (Bs.flatMap I.sortBatchByOutput) := by
  rfl

/-- Phase 2 produces a feasible schedule from any Phase 1 decomposition `Bs`. -/
theorem Instance.phase2BatchSchedule_isFeasible {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs) :
    (I.phase2BatchSchedule Bs).IsFeasible :=
  I.phase2Schedule_isFeasible hI hBs.flatMap_sort_nodup hBs.mem_flatMap_sort

/-- Generic `Sorted-F` schedule (Phase 1 for candidate family `P` followed by Phase 2). -/
noncomputable def Instance.sortedFScheduleFor (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] : Schedule I :=
  I.phase2Schedule (I.sortedFOrderFor P)

/-- Definitional unfolding of `Instance.sortedFScheduleFor`. -/
lemma Instance.sortedFScheduleFor_def (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] :
    I.sortedFScheduleFor P = I.phase2Schedule (I.sortedFOrderFor P) := by
  rfl

/-- `Instance.sortedFScheduleFor` coincides with `Instance.phase2BatchSchedule` applied to
`I.sortedFPhase1For P`. -/
lemma Instance.sortedFScheduleFor_eq_phase2BatchSchedule (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] :
    I.sortedFScheduleFor P = I.phase2BatchSchedule (I.sortedFPhase1For P) := by
  rw [Instance.sortedFScheduleFor_def, Instance.phase2BatchSchedule_def, I.sortedFOrderFor_def]

/-- `Instance.sortedFScheduleFor P` always produces a feasible schedule when every singleton
satisfies `P`. -/
theorem Instance.sortedFScheduleFor_isFeasible {I : Instance} (hI : I.IsValid)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (hsingle : ∀ i : Fin I.n, P {i}) :
    (I.sortedFScheduleFor P).IsFeasible := by
  rw [Instance.sortedFScheduleFor_eq_phase2BatchSchedule]
  exact I.phase2BatchSchedule_isFeasible hI (I.sortedFPhase1For_isPhase1Decomp P hsingle)

/-- The complete `Sorted-F` schedule (Phase 1 followed by Phase 2). -/
noncomputable def Instance.sortedFSchedule (I : Instance) : Schedule I :=
  I.phase2Schedule I.sortedFOrder

/-- Definitional unfolding of `Instance.sortedFSchedule`. -/
lemma Instance.sortedFSchedule_def (I : Instance) :
    I.sortedFSchedule = I.phase2Schedule I.sortedFOrder := by
  rfl

/-- `Sorted-F` always produces a feasible schedule on any valid instance. -/
theorem Instance.sortedFSchedule_isFeasible {I : Instance} (hI : I.IsValid) :
    I.sortedFSchedule.IsFeasible :=
  I.phase2Schedule_isFeasible hI (I.sortedFOrder_nodup hI) (I.mem_sortedFOrder hI)

/-- `Instance.sortedFSchedule` coincides with `Instance.phase2BatchSchedule` applied to
`I.sortedFPhase1`. -/
lemma Instance.sortedFSchedule_eq_phase2BatchSchedule (I : Instance) :
    I.sortedFSchedule = I.phase2BatchSchedule I.sortedFPhase1 := by
  rw [Instance.sortedFSchedule_def, Instance.phase2BatchSchedule_def, I.sortedFOrder_def]

/-- The static peak-sum `Sorted-F` schedule (static Phase 1 followed by Phase 2). -/
noncomputable def Instance.sortedFStaticSchedule (I : Instance) : Schedule I :=
  I.phase2Schedule I.sortedFStaticOrder

/-- Definitional unfolding of `Instance.sortedFStaticSchedule`. -/
lemma Instance.sortedFStaticSchedule_def (I : Instance) :
    I.sortedFStaticSchedule = I.phase2Schedule I.sortedFStaticOrder := by
  rfl

/-- `Instance.sortedFStaticSchedule` coincides with `Instance.phase2BatchSchedule` applied to
`I.sortedFStaticPhase1`. -/
lemma Instance.sortedFStaticSchedule_eq_phase2BatchSchedule (I : Instance) :
    I.sortedFStaticSchedule = I.phase2BatchSchedule I.sortedFStaticPhase1 := by
  rw [Instance.sortedFStaticSchedule_def, Instance.phase2BatchSchedule_def,
    I.sortedFStaticOrder_def, I.sortedFOrderFor_def, I.sortedFStaticPhase1_def]

/-- Static peak-sum `Sorted-F` always produces a feasible schedule on any valid instance. -/
theorem Instance.sortedFStaticSchedule_isFeasible {I : Instance} (hI : I.IsValid) :
    I.sortedFStaticSchedule.IsFeasible :=
  I.phase2Schedule_isFeasible hI (I.sortedFStaticOrder_nodup hI) (I.mem_sortedFStaticOrder hI)

/-! ### Non-Vacuity Intended-Domain Witness -/

/-- Concrete 2-request non-degenerate instance witnessing joint satisfiability of
`Instance.IsValid`, `Instance.sortedFSchedule_isFeasible`, and `Instance.optTel_pos`. -/
theorem valid_instance_nonvacuity_witness :
    let I : Instance := ⟨2, ![⟨2, 3⟩, ⟨5, 1⟩], 8⟩
    I.IsValid ∧ 0 < I.n ∧ I.sortedFSchedule.IsFeasible ∧ 0 < I.optTel := by
  let I : Instance := ⟨2, ![⟨2, 3⟩, ⟨5, 1⟩], 8⟩
  have hI : I.IsValid := by
    rw [Instance.isValid_iff]
    refine ⟨by simp [I], fun i ↦ ?_⟩
    fin_cases i <;> simp [I]
  exact ⟨hI, Nat.zero_lt_two, I.sortedFSchedule_isFeasible hI, I.optTel_pos hI Nat.zero_lt_two⟩

end Papers.arxiv_2508_06133
