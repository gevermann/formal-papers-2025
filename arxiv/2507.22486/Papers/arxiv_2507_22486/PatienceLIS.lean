module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Boneh, Shay Golan, Matan Kraus,
   "Deterministic Longest Common Subsequence Approximation in Near-Linear Time",
   arXiv:2507.22486, https://arxiv.org/abs/2507.22486. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2507_22486.Defs
import Mathlib.Data.List.Basic

/-!
# Static `O(m log m)` Patience Sorting for `LIS` and `LDS`

Implements the classical near-linear-time `O(m log m)` patience-sorting algorithm
([Knuth 1973], [Fredman 1975], cited in `main.tex:264`) for computing an exact longest
strictly increasing subsequence (`patienceLIS`) and longest strictly decreasing subsequence
(`patienceLDS`), with explicit operation counting in `Cslib.Algorithms.Lean.TimeM ℕ`.

We also provide `patienceLISBy` and `patienceLDSBy` for the sequence-induced order `<_π`
(`main.tex:283-287`), as well as rank-indexed `patienceLISPairsTimed` for computing `LIS_π`
directly from `(symbol, rank)` pairs in `O(m log(m + 1))` time.

## Main definitions

* `patienceLISTimed`, `patienceLIS`: timed and pure patience-sorting `LIS` over any linear order.
* `patienceLISPairsTimed`: timed `LIS` on `(α × ℕ)` pairs ordered by the `ℕ` key.
* `patienceLISBy`, `patienceLDSBy`: exact `LIS_π(y)` and `LDS_π(x)` over `[DecidableEq α]`.

## Main results

* `patienceLIS_spec`: `patienceLIS x` is a strictly increasing subsequence of `x` of exact
  length `lisLength (· < ·) x`.
* `patienceLISTimed_time_le`: `patienceLISTimed x` performs at most
  `x.length * (Nat.log 2 (x.length + 1) + 3) + 1` counted operations.
* `patienceLISBy_spec`, `patienceLDSBy_spec`: exactness of `patienceLISBy` and `patienceLDSBy`.
-/

public section

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean
open scoped List

section PatienceCore

variable {β : Type*} [LinearOrder β]

/-- Binary search returning the smallest index `pos ∈ [lo, hi]` with `a ≤ tails[pos].1`
(or `hi` if all entries in `[lo, hi)` are strictly less than `a`), charging `1` tick per
comparison. -/
private def lowerBoundTimed (tails : Array (β × List β)) (a : β) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if lo < hi then
    let mid := lo + (hi - lo) / 2
    match tails[mid]? with
    | some entry =>
      TimeM.tick 1 >>= fun _ =>
        if entry.1 < a then lowerBoundTimed tails a (mid + 1) hi
        else lowerBoundTimed tails a lo mid
    | none => pure lo
  else
    pure lo
termination_by hi - lo

private theorem lowerBoundTimed_spec (tails : Array (β × List β)) (a : β)
    (hsort : ∀ i j (hi : i < tails.size) (hj : j < tails.size),
      i < j → tails[i].1 < tails[j].1) :
    ∀ lo hi, lo ≤ hi → hi ≤ tails.size →
      let res := lowerBoundTimed tails a lo hi
      lo ≤ res.ret ∧ res.ret ≤ hi ∧
      (∀ j (hj : j < tails.size), lo ≤ j → j < res.ret → tails[j].1 < a) ∧
      (∀ j (hj : j < tails.size), res.ret ≤ j → j < hi → a ≤ tails[j].1) ∧
      res.time ≤ Nat.log 2 (hi - lo) + 1 := by
  intro lo hi hle hhi
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold lowerBoundTimed
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      set mid := lo + (hi - lo) / 2
      have hmid_lt : mid < tails.size := by omega
      have hget : tails[mid]? = some (tails[mid]'hmid_lt) := by
        simp [Array.getElem?_eq_getElem hmid_lt]
      rw [hget]
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      split_ifs with hcmp
      · have hsub : hi - (mid + 1) < d := by omega
        have hrec := ih (hi - (mid + 1)) hsub (mid + 1) hi (by omega) hhi rfl
        obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hrec
        refine ⟨by omega, hr2, fun j hj hjlo hjret => ?_, hr4, ?_⟩
        · by_cases hjm : j ≤ mid
          · rcases Nat.eq_or_lt_of_le hjm with rfl | hjm'
            · exact hcmp
            · exact lt_trans (hsort j mid hj hmid_lt hjm') hcmp
          · exact hr3 j hj (by omega) hjret
        · by_cases hzero : hi - (mid + 1) = 0
          · have hrec0 : (lowerBoundTimed tails a (mid + 1) hi).time = 0 := by
              unfold lowerBoundTimed
              have hnot : ¬ mid + 1 < hi := by omega
              simp [hnot]
            rw [hrec0]
            omega
          · have h2 : 2 * (hi - (mid + 1)) ≤ d := by omega
            have hstep : Nat.log 2 (hi - (mid + 1)) + 1 =
                Nat.log 2 (2 * (hi - (mid + 1))) := by
              rw [Nat.mul_comm, Nat.log_mul_base (by omega) hzero]
            have hlog : Nat.log 2 (hi - (mid + 1)) + 1 ≤ Nat.log 2 d :=
              hstep ▸ Nat.log_mono_right h2
            omega
      · have hsub : mid - lo < d := by omega
        have hrec := ih (mid - lo) hsub lo mid (by omega) (by omega) rfl
        obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hrec
        have hale : a ≤ (tails[mid]'hmid_lt).1 := not_lt.mp hcmp
        refine ⟨hr1, by omega, hr3, fun j hj hjret hjhi => ?_, ?_⟩
        · by_cases hjm : j < mid
          · exact hr4 j hj hjret hjm
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hjm) with rfl | hmj
            · exact hale
            · exact le_trans hale (le_of_lt (hsort mid j hmid_lt hj hmj))
        · by_cases hzero : mid - lo = 0
          · have hrec0 : (lowerBoundTimed tails a lo mid).time = 0 := by
              unfold lowerBoundTimed
              have hnot : ¬ lo < mid := by omega
              simp [hnot]
            rw [hrec0]
            omega
          · have h2 : 2 * (mid - lo) ≤ d := by omega
            have hstep : Nat.log 2 (mid - lo) + 1 = Nat.log 2 (2 * (mid - lo)) := by
              rw [Nat.mul_comm, Nat.log_mul_base (by omega) hzero]
            have hlog : Nat.log 2 (mid - lo) + 1 ≤ Nat.log 2 d :=
              hstep ▸ Nat.log_mono_right h2
            omega
    · simp only [hlt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨le_rfl, hle, fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, Nat.zero_le _⟩

/-- Single patience-sorting insertion step for element `a`. -/
private def patienceStepTimed (tails : Array (β × List β)) (a : β) :
    TimeM ℕ (Array (β × List β)) :=
  let lb := lowerBoundTimed tails a 0 tails.size
  let pos := lb.ret
  let prevRev : List β :=
    if 0 < pos then
      match tails[pos - 1]? with
      | some e => e.2
      | none => []
    else []
  let entry := (a, a :: prevRev)
  let next := if hlt : pos < tails.size then tails.set pos entry hlt else tails.push entry
  ⟨next, lb.time + 1⟩

/-- Invariant maintained by patience sorting after processing prefix `p`. -/
private structure PatienceInv (p : List β) (tails : Array (β × List β)) : Prop where
  sorted : ∀ i j (hi : i < tails.size) (hj : j < tails.size),
    i < j → tails[i].1 < tails[j].1
  sound : ∀ k (hk : k < tails.size),
    let r := tails[k].2
    r.reverse <+ p ∧ r.reverse.Pairwise (· < ·) ∧ r.length = k + 1 ∧
      r.head? = some tails[k].1
  complete : ∀ s : List β, (hne : s ≠ []) → s <+ p → s.Pairwise (· < ·) →
    ∃ hlen : s.length - 1 < tails.size,
      tails[s.length - 1].1 ≤ s.getLast hne

private theorem patienceInv_empty : PatienceInv ([] : List β) #[] where
  sorted := fun _ _ hi => by simp at hi
  sound := fun _ hk => by simp at hk
  complete := fun s hne hs => absurd (List.sublist_nil.mp hs) hne

private theorem pairwise_lt_append_singleton {s : List β} {a : β}
    (hs : s.Pairwise (· < ·)) (hlt : ∀ u ∈ s, u < a) :
    (s ++ [a]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hs, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩
  simp only [List.mem_singleton] at hv
  exact hv ▸ hlt u hu

private theorem forall_le_of_reverse_pairwise_lt {r : List β} {last : β}
    (hpw : r.reverse.Pairwise (· < ·)) (hhead : r.head? = some last) :
    ∀ u ∈ r.reverse, u ≤ last := by
  cases r with
  | nil => cases hhead
  | cons b rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.reverse_cons, List.pairwise_append] at hpw
    intro u hu
    rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact le_of_lt (hpw.2.2 u hu b List.mem_cons_self)
    · exact le_rfl

omit [LinearOrder β] in
private theorem sublist_append_singleton_cases {p s : List β} {a : β}
    (hs : s <+ p ++ [a]) :
    s <+ p ∨ ∃ s₀ : List β, s = s₀ ++ [a] ∧ s₀ <+ p := by
  have hrev : s.reverse <+ a :: p.reverse := by
    simpa [List.reverse_append] using hs.reverse
  cases hsr : s.reverse with
  | nil =>
    left
    have : s = [] := List.reverse_eq_nil_iff.mp hsr
    exact this ▸ List.nil_sublist p
  | cons b bs =>
    rw [hsr] at hrev
    cases hrev with
    | cons _ h =>
      left
      have h' := h.reverse
      simpa [← hsr] using h'
    | cons_cons _ h =>
      right
      refine ⟨bs.reverse, ?_, ?_⟩
      · have := congrArg List.reverse hsr
        simpa using this
      · simpa using h.reverse

private theorem patienceStepTimed_spec {p : List β} {tails : Array (β × List β)}
    (hinv : PatienceInv p tails) (a : β) :
    PatienceInv (p ++ [a]) (patienceStepTimed tails a).ret ∧
    (patienceStepTimed tails a).ret.size ≤ tails.size + 1 ∧
    (patienceStepTimed tails a).time ≤ Nat.log 2 tails.size + 2 := by
  have hlb := lowerBoundTimed_spec tails a hinv.sorted 0 tails.size (Nat.zero_le _) le_rfl
  obtain ⟨_, hpos_le, hlt_left, hge_right, htime⟩ := hlb
  set lb := lowerBoundTimed tails a 0 tails.size
  set pos := lb.ret
  let prevRev : List β :=
    if 0 < pos then
      match tails[pos - 1]? with
      | some e => e.2
      | none => []
    else []
  let entry : β × List β := (a, a :: prevRev)
  have hentry_sound :
      entry.2.reverse <+ p ++ [a] ∧
      entry.2.reverse.Pairwise (· < ·) ∧
      entry.2.length = pos + 1 ∧
      entry.2.head? = some a := by
    by_cases h0 : 0 < pos
    · have hm_lt : pos - 1 < tails.size := by omega
      have hget : tails[pos - 1]? = some (tails[pos - 1]'hm_lt) := by
        simp [Array.getElem?_eq_getElem hm_lt]
      have hprev_eq : prevRev = (tails[pos - 1]'hm_lt).2 := by
        simp [prevRev, h0, hget]
      obtain ⟨hsub, hpw, hlen, hhead⟩ := hinv.sound (pos - 1) hm_lt
      have hlt_a : (tails[pos - 1]'hm_lt).1 < a :=
        hlt_left (pos - 1) hm_lt (Nat.zero_le _) (by omega)
      have hall_lt : ∀ u ∈ (tails[pos - 1]'hm_lt).2.reverse, u < a := fun u hu =>
        lt_of_le_of_lt (forall_le_of_reverse_pairwise_lt hpw hhead u hu) hlt_a
      refine ⟨?_, ?_, ?_, rfl⟩
      · simpa [entry, hprev_eq, List.reverse_cons] using hsub.append (List.Sublist.refl [a])
      · simpa [entry, hprev_eq, List.reverse_cons] using pairwise_lt_append_singleton hpw hall_lt
      · simp [entry, hprev_eq, hlen]; omega
    · have hpos0 : pos = 0 := by omega
      have hprev_eq : prevRev = [] := by simp [prevRev, h0]
      refine ⟨?_, ?_, ?_, rfl⟩
      · simp [entry, hprev_eq]
      · simp [entry, hprev_eq]
      · simp [entry, hprev_eq, hpos0]
  have hcomplete_helper : ∀ (tails' : Array (β × List β))
      (hsz : tails.size ≤ tails'.size) (hpos_lt : pos < tails'.size),
      (∀ k (hk : k < tails.size), k ≠ pos →
        tails'[k]'(lt_of_lt_of_le hk hsz) = tails[k]) →
      (tails'[pos]'hpos_lt).1 = a →
      (∀ k (hk : k < tails.size),
        (tails'[k]'(lt_of_lt_of_le hk hsz)).1 ≤ tails[k].1) →
      ∀ s : List β, (hne : s ≠ []) → s <+ p ++ [a] → s.Pairwise (· < ·) →
        ∃ hlen : s.length - 1 < tails'.size,
          (tails'[s.length - 1]'hlen).1 ≤ s.getLast hne := by
    intro tails' hsz hpos_lt hother hpos_eq hle_old s hne hs hpw
    rcases sublist_append_singleton_cases hs with hsp | ⟨s₀, rfl, hs₀p⟩
    · obtain ⟨hl, hval⟩ := hinv.complete s hne hsp hpw
      exact ⟨lt_of_lt_of_le hl hsz, le_trans (hle_old _ hl) hval⟩
    · have hgetLast : (s₀ ++ [a]).getLast hne = a := List.getLast_append_singleton s₀
      rw [hgetLast]
      by_cases hs₀ : s₀ = []
      · subst hs₀
        have h0_lt : 0 < tails'.size := lt_of_le_of_lt (Nat.zero_le _) hpos_lt
        refine ⟨by simp [h0_lt], ?_⟩
        simp only [List.nil_append, List.length_singleton, Nat.sub_self]
        by_cases hp0 : pos = 0
        · simpa [hp0] using le_of_eq hpos_eq
        · have h0_old : 0 < tails.size := by omega
          rw [hother 0 h0_old (Ne.symm hp0)]
          exact le_of_lt (hlt_left 0 h0_old (Nat.zero_le _) (by omega))
      · have hpw_app := List.pairwise_append.mp hpw
        obtain ⟨hl₀, hval₀⟩ := hinv.complete s₀ hs₀ hs₀p hpw_app.1
        have hlast_lt : s₀.getLast hs₀ < a :=
          hpw_app.2.2 (s₀.getLast hs₀) (List.getLast_mem hs₀) a List.mem_cons_self
        have ht_lt : tails[s₀.length - 1].1 < a := lt_of_le_of_lt hval₀ hlast_lt
        have hlt_pos : s₀.length - 1 < pos := by
          by_contra hge
          exact not_lt.mpr (hge_right _ hl₀ (Nat.le_of_not_lt hge) hl₀) ht_lt
        have hlen_eq : (s₀ ++ [a]).length - 1 = s₀.length := by simp
        have hs₀_pos : 0 < s₀.length := List.length_pos_iff.mpr hs₀
        have hidx_le : s₀.length ≤ pos := by omega
        have hidx_lt : s₀.length < tails'.size := lt_of_le_of_lt hidx_le hpos_lt
        refine ⟨by rw [hlen_eq]; exact hidx_lt, ?_⟩
        simp only [hlen_eq]
        rcases Nat.eq_or_lt_of_le hidx_le with heq | hlt'
        · simpa [heq] using le_of_eq hpos_eq
        · have hidx_old : s₀.length < tails.size := lt_of_lt_of_le hlt' hpos_le
          rw [hother s₀.length hidx_old (ne_of_lt hlt')]
          exact le_of_lt (hlt_left s₀.length hidx_old (Nat.zero_le _) hlt')
  have htime_bound : lb.time + 1 ≤ Nat.log 2 tails.size + 2 := by
    simpa [Nat.sub_zero] using Nat.add_le_add_right htime 1
  unfold patienceStepTimed
  change PatienceInv (p ++ [a])
      (if hlt : pos < tails.size then tails.set pos entry hlt else tails.push entry) ∧
    (if hlt : pos < tails.size then tails.set pos entry hlt else tails.push entry).size ≤
      tails.size + 1 ∧
    lb.time + 1 ≤ Nat.log 2 tails.size + 2
  split_ifs with hlt
  · set tails' := tails.set pos entry hlt
    have hsz : tails'.size = tails.size := Array.size_set hlt
    have hget_set : ∀ k (hk : k < tails'.size),
        tails'[k] = if pos = k then entry else tails[k]'(hsz ▸ hk) := fun k hk => by
      simp [tails', Array.getElem_set]
    have hinv' : PatienceInv (p ++ [a]) tails' := {
      sorted := fun i j hi hj hij => by
        rw [hget_set i hi, hget_set j hj]
        have hijne : i ≠ j := ne_of_lt hij
        by_cases hip : pos = i
        · simp only [hip, hijne, ↓reduceIte]
          exact lt_of_le_of_lt (hge_right pos hlt le_rfl hlt)
            (hinv.sorted pos j hlt (hsz ▸ hj) (hip.symm ▸ hij))
        · by_cases hjp : pos = j
          · simp only [hjp, Ne.symm hijne, ↓reduceIte]
            exact hlt_left i (hsz ▸ hi) (Nat.zero_le _) (hjp.symm ▸ hij)
          · simp only [hip, hjp, ↓reduceIte]
            exact hinv.sorted i j (hsz ▸ hi) (hsz ▸ hj) hij
      sound := fun k hk => by
        rw [hget_set k hk]
        by_cases hkp : pos = k
        · simp only [hkp, ↓reduceIte]
          simpa [hkp] using hentry_sound
        · simp only [hkp, ↓reduceIte]
          obtain ⟨h1, h2, h3, h4⟩ := hinv.sound k (hsz ▸ hk)
          exact ⟨h1.trans (List.sublist_append_left p [a]), h2, h3, h4⟩
      complete := hcomplete_helper tails' (le_of_eq hsz.symm) (hsz ▸ hlt)
        (fun k hk hne => by
          rw [hget_set k (hsz.symm ▸ hk)]
          simp [Ne.symm hne])
        (by
          rw [hget_set pos (hsz ▸ hlt)]
          simp [entry])
        (fun k hk => by
          rw [hget_set k (hsz.symm ▸ hk)]
          by_cases hkp : pos = k
          · simp only [hkp, ↓reduceIte, entry]
            exact hge_right k hk (by omega) hk
          · simp [hkp])
    }
    exact ⟨hinv', by omega, htime_bound⟩
  · set tails' := tails.push entry
    have hpos_eq : pos = tails.size := by omega
    have hsz : tails'.size = tails.size + 1 := Array.size_push entry
    have hinv' : PatienceInv (p ++ [a]) tails' := {
      sorted := fun i j hi hj hij => by
        have hi_old : i < tails.size := by omega
        by_cases hjp : j = tails.size
        · simp only [tails', hjp, Array.getElem_push_lt hi_old, Array.getElem_push_eq]
          exact hlt_left i hi_old (Nat.zero_le _) (by omega)
        · have hj_old : j < tails.size := by omega
          simp only [tails', Array.getElem_push_lt hi_old, Array.getElem_push_lt hj_old]
          exact hinv.sorted i j hi_old hj_old hij
      sound := fun k hk => by
        by_cases hkp : k = tails.size
        · simpa [tails', hkp, Array.getElem_push_eq, hpos_eq] using hentry_sound
        · have hk_old : k < tails.size := by omega
          obtain ⟨h1, h2, h3, h4⟩ := hinv.sound k hk_old
          simpa [tails', Array.getElem_push_lt hk_old] using
            ⟨h1.trans (List.sublist_append_left p [a]), h2, h3, h4⟩
      complete := hcomplete_helper tails' (by omega) (by omega)
        (fun k hk _ => by simp [tails', Array.getElem_push_lt hk])
        (by simp [tails', hpos_eq, entry])
        (fun k hk => by simp [tails', Array.getElem_push_lt hk])
    }
    exact ⟨hinv', by omega, htime_bound⟩

/-- Fold `patienceStepTimed` left-to-right across `xs`. -/
private def patienceLoopTimed : List β → Array (β × List β) → TimeM ℕ (Array (β × List β))
  | [], tails => pure tails
  | a :: xs, tails =>
    let s := patienceStepTimed tails a
    let r := patienceLoopTimed xs s.ret
    ⟨r.ret, s.time + r.time⟩

private theorem patienceLoopTimed_spec (p xs : List β) (tails : Array (β × List β))
    (hinv : PatienceInv p tails) :
    PatienceInv (p ++ xs) (patienceLoopTimed xs tails).ret ∧
    (patienceLoopTimed xs tails).ret.size ≤ tails.size + xs.length ∧
    (patienceLoopTimed xs tails).time ≤
      xs.length * (Nat.log 2 (tails.size + xs.length) + 2) := by
  induction xs generalizing p tails with
  | nil =>
    simp [patienceLoopTimed, hinv]
  | cons a xs ih =>
    obtain ⟨hinv1, hsz1, ht1⟩ := patienceStepTimed_spec hinv a
    set step := patienceStepTimed tails a
    have hrec := ih (p ++ [a]) step.ret hinv1
    obtain ⟨hinv2, hsz2, ht2⟩ := hrec
    have happ : p ++ a :: xs = (p ++ [a]) ++ xs := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [happ]
      exact hinv2
    · change (patienceLoopTimed xs step.ret).ret.size ≤ tails.size + (xs.length + 1)
      omega
    · change step.time + (patienceLoopTimed xs step.ret).time ≤
        (xs.length + 1) * (Nat.log 2 (tails.size + (xs.length + 1)) + 2)
      have hlog1 : Nat.log 2 tails.size ≤ Nat.log 2 (tails.size + (xs.length + 1)) :=
        Nat.log_mono_right (by omega)
      have hlog2 : Nat.log 2 (step.ret.size + xs.length) ≤
          Nat.log 2 (tails.size + (xs.length + 1)) :=
        Nat.log_mono_right (by omega)
      have hmul : xs.length * (Nat.log 2 (step.ret.size + xs.length) + 2) ≤
          xs.length * (Nat.log 2 (tails.size + (xs.length + 1)) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      calc
        step.time + (patienceLoopTimed xs step.ret).time
          ≤ (Nat.log 2 tails.size + 2) +
              xs.length * (Nat.log 2 (step.ret.size + xs.length) + 2) :=
            Nat.add_le_add ht1 ht2
        _ ≤ (Nat.log 2 (tails.size + (xs.length + 1)) + 2) +
              xs.length * (Nat.log 2 (tails.size + (xs.length + 1)) + 2) :=
            Nat.add_le_add (by omega) hmul
        _ = (xs.length + 1) * (Nat.log 2 (tails.size + (xs.length + 1)) + 2) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Timed patience-sorting algorithm computing an exact longest strictly increasing
subsequence of `x` in `O(|x| log(|x| + 1))` counted operations. -/
def patienceLISTimed (x : List β) : TimeM ℕ (List β) :=
  let loop := patienceLoopTimed x #[]
  match loop.ret.back? with
  | none => ⟨[], loop.time + 1⟩
  | some e => ⟨e.2.reverse, loop.time + e.2.length + 1⟩

/-- Pure patience-sorting `LIS` of `x`. -/
def patienceLIS (x : List β) : List β :=
  (patienceLISTimed x).ret

/-- `patienceLIS x` is a strictly increasing subsequence of `x` of exact length
`lisLength (· < ·) x`. -/
theorem patienceLIS_spec (x : List β) :
    patienceLIS x <+ x ∧
    (patienceLIS x).Pairwise (· < ·) ∧
    (patienceLIS x).length = lisLength (· < ·) x := by
  have hloop := patienceLoopTimed_spec [] x #[] patienceInv_empty
  obtain ⟨hinv, _, _⟩ := hloop
  simp only [List.nil_append] at hinv
  set tails := (patienceLoopTimed x #[]).ret
  have hret : patienceLIS x = match tails.back? with
      | none => []
      | some e => e.2.reverse := by
    unfold patienceLIS patienceLISTimed
    dsimp only
    cases hback : tails.back? <;> rfl
  rw [hret]
  cases hback : tails.back? with
  | none =>
    have hsz0 : tails.size = 0 := by
      rw [Array.back?] at hback
      by_contra hne
      have hlt : tails.size - 1 < tails.size := by omega
      simp [Array.getElem?_eq_getElem hlt] at hback
    refine ⟨List.nil_sublist x, List.Pairwise.nil, ?_⟩
    symm
    obtain ⟨s, hs, hpw, hlen⟩ := exists_lis (· < ·) x
    cases s with
    | nil => exact hlen.symm
    | cons a rest =>
      obtain ⟨hcontra, _⟩ := hinv.complete (a :: rest) (List.cons_ne_nil _ _) hs hpw
      omega
  | some e =>
    have hpos : 0 < tails.size := by
      rw [Array.back?] at hback
      by_contra h0
      have : tails.size = 0 := by omega
      simp [this] at hback
    have hlast_lt : tails.size - 1 < tails.size := by omega
    have he_eq : e = tails[tails.size - 1]'hlast_lt := by
      rw [Array.back?, Array.getElem?_eq_getElem hlast_lt, Option.some.injEq] at hback
      exact hback.symm
    subst he_eq
    obtain ⟨hsub, hpw, hlen, _⟩ := hinv.sound (tails.size - 1) hlast_lt
    refine ⟨hsub, hpw, ?_⟩
    apply le_antisymm
    · exact length_le_lisLength hsub hpw
    · obtain ⟨s, hs, hspw, hslen⟩ := exists_lis (· < ·) x
      rw [← hslen, List.length_reverse, hlen]
      cases s with
      | nil => exact Nat.zero_le _
      | cons a rest =>
        obtain ⟨hl, _⟩ := hinv.complete (a :: rest) (List.cons_ne_nil _ _) hs hspw
        simp only [List.length_cons] at hl ⊢
        omega

/-- Operation-count bound for `patienceLISTimed x`: at most
`|x| * (log₂(|x| + 1) + 3) + 1` ticks. -/
theorem patienceLISTimed_time_le (x : List β) :
    (patienceLISTimed x).time ≤ x.length * (Nat.log 2 (x.length + 1) + 3) + 1 := by
  have hloop := patienceLoopTimed_spec [] x #[] patienceInv_empty
  obtain ⟨hinv, hsz, htime⟩ := hloop
  simp only [List.size_toArray, List.length_nil, Nat.zero_add] at hsz htime
  set tails := (patienceLoopTimed x #[]).ret
  have hlog : Nat.log 2 x.length ≤ Nat.log 2 (x.length + 1) :=
    Nat.log_mono_right (Nat.le_succ _)
  unfold patienceLISTimed
  dsimp only
  cases hback : tails.back? with
  | none =>
    dsimp only
    have hmul : x.length * (Nat.log 2 x.length + 2) ≤
        x.length * (Nat.log 2 (x.length + 1) + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  | some e =>
    dsimp only
    have hpos : 0 < tails.size := by
      rw [Array.back?] at hback
      by_contra h0
      have : tails.size = 0 := by omega
      simp [this] at hback
    have hlast_lt : tails.size - 1 < tails.size := by omega
    have he_eq : e = tails[tails.size - 1]'hlast_lt := by
      rw [Array.back?, Array.getElem?_eq_getElem hlast_lt, Option.some.injEq] at hback
      exact hback.symm
    subst he_eq
    have hlen_e : (tails[tails.size - 1]'hlast_lt).2.length ≤ x.length := by
      have := (hinv.sound (tails.size - 1) hlast_lt).2.2.1
      omega
    have hmul : x.length * (Nat.log 2 x.length + 2) + x.length ≤
        x.length * (Nat.log 2 (x.length + 1) + 3) := by
      calc
        x.length * (Nat.log 2 x.length + 2) + x.length
          = x.length * (Nat.log 2 x.length + 3) := by
            rw [Nat.mul_add, Nat.mul_add]
            omega
        _ ≤ x.length * (Nat.log 2 (x.length + 1) + 3) := Nat.mul_le_mul_left _ (by omega)
    omega

end PatienceCore

/-! ### Timed `LIS` on rank-tagged pairs and `LIS_π` / `LDS_π` -/

section RankPairs

/-- Key `(rank, revPos)` ordered lexicographically so that along strictly increasing positions
`i < j` (where `revPos = n - i > n - j`), `RankKey` comparison agrees with strict `<` on `rank`. -/
private structure RankKey where
  rank : ℕ
  revPos : ℕ
  deriving DecidableEq

private instance : LinearOrder RankKey where
  le a b := a.rank < b.rank ∨ (a.rank = b.rank ∧ a.revPos ≤ b.revPos)
  lt a b := a.rank < b.rank ∨ (a.rank = b.rank ∧ a.revPos < b.revPos)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨r1, p1⟩ <;> rcases h2 with h2 | ⟨r2, p2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (r2 ▸ h1)
    · exact Or.inl (r1 ▸ h2)
    · exact Or.inr ⟨r1.trans r2, le_trans p1 p2⟩
  le_antisymm a b h1 h2 := by
    cases a; cases b
    rcases h1 with h1 | ⟨r1, p1⟩ <;> rcases h2 with h2 | ⟨r2, p2⟩
    · omega
    · omega
    · omega
    · congr; exact le_antisymm p1 p2
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      rcases h with h | ⟨r, p⟩
      · exact ⟨Or.inl h, fun h' => by rcases h' with h' | ⟨r', _⟩ <;> omega⟩
      · exact ⟨Or.inr ⟨r, le_of_lt p⟩, fun h' => by rcases h' with h' | ⟨_, p'⟩ <;> omega⟩
    · rintro ⟨h1, h2⟩
      rcases h1 with h1 | ⟨r1, p1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨r1, lt_of_le_of_ne p1 fun heq => h2 (Or.inr ⟨r1.symm, le_of_eq heq.symm⟩)⟩
  le_total a b := by
    rcases lt_trichotomy a.rank b.rank with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.revPos b.revPos with hp | hp
      · exact Or.inl (Or.inr ⟨h, hp⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hp⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := fun a b =>
    inferInstanceAs (Decidable (a.rank < b.rank ∨ (a.rank = b.rank ∧ a.revPos ≤ b.revPos)))

/-- Compute an exact longest strictly increasing subsequence of a list of `(symbol, rank)` pairs
with respect to strict `<` on `rank`, in `O(m log(m + 1))` counted operations. -/
def patienceLISPairsTimed {α : Type*} (xs : List (α × ℕ)) : TimeM ℕ (List α) :=
  let n := xs.length
  let arr := xs.toArray
  let keys := (List.range n).map fun i =>
    match arr[i]? with
    | some (_, r) => RankKey.mk r (n - i)
    | none => RankKey.mk 0 (n - i)
  let lisRes := patienceLISTimed keys
  let out := lisRes.ret.filterMap fun k => (arr[n - k.revPos]?).map Prod.fst
  ⟨out, (n + 1) + lisRes.time + (lisRes.ret.length + 1)⟩

private theorem keys_of_pairs {α : Type*} (xs : List (α × ℕ)) :
    let n := xs.length
    let keys := (List.range n).map fun i =>
      match xs.toArray[i]? with
      | some (_, r) => RankKey.mk r (n - i)
      | none => RankKey.mk 0 (n - i)
    keys = (List.finRange n).map fun i => RankKey.mk (xs[i.val].2) (n - i.val) := by
  intro n keys
  refine List.ext_getElem (by simp [keys, n]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [keys] using h1
  simp only [keys, List.getElem_map, List.getElem_range, List.getElem_finRange]
  have hget : xs.toArray[i]? = some xs[i] := by simp
  simp [hget]

private theorem rankKey_lt_iff_of_idx_lt {n i j r₁ r₂ : ℕ} (hi : i < n) (hj : j < n)
    (hij : i < j) :
    RankKey.mk r₁ (n - i) < RankKey.mk r₂ (n - j) ↔ r₁ < r₂ := by
  change (r₁ < r₂ ∨ (r₁ = r₂ ∧ n - i < n - j)) ↔ r₁ < r₂
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · omega
  · exact Or.inl

/-- Exactness of `patienceLISPairsTimed`: it returns a sublist of `xs.map Prod.fst`
corresponding to a longest subsequence of `xs` with strictly increasing `.2` ranks. -/
theorem patienceLISPairsTimed_spec {α : Type*} (xs : List (α × ℕ)) :
    ∃ s : List (α × ℕ),
      s <+ xs ∧
      s.Pairwise (fun p q => p.2 < q.2) ∧
      s.map Prod.fst = (patienceLISPairsTimed xs).ret ∧
      s.length = lisLength (fun p q : α × ℕ => p.2 < q.2) xs := by
  set n := xs.length
  set keys : List RankKey := (List.range n).map fun i =>
    match xs.toArray[i]? with
    | some (_, r) => RankKey.mk r (n - i)
    | none => RankKey.mk 0 (n - i)
  have hkeys_eq : keys = (List.finRange n).map fun i => RankKey.mk xs[i.val].2 (n - i.val) :=
    keys_of_pairs xs
  obtain ⟨hsub_k, hpw_k, hlen_k⟩ := patienceLIS_spec keys
  have hsub_fin := List.sublist_map_iff.mp (hkeys_eq ▸ hsub_k)
  obtain ⟨idxs, hidxs_sub, hidxs_map_raw⟩ := hsub_fin
  have hidxs_map : idxs.map (fun i => RankKey.mk xs[i.val].2 (n - i.val)) = patienceLIS keys := by
    simpa [hkeys_eq] using hidxs_map_raw.symm
  have hidxs_pw : idxs.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).sublist hidxs_sub
  let s : List (α × ℕ) := idxs.map fun i => xs[i.val]
  have hs_sub : s <+ xs := by
    have h := hidxs_sub.map (fun i : Fin n => xs[i.val])
    have hfin_xs : (List.finRange n).map (fun i : Fin n => xs[i.val]) = xs := by
      refine List.ext_getElem (by simp [n]) fun i h1 h2 => ?_
      simp
    rwa [hfin_xs] at h
  have hs_pw : s.Pairwise (fun p q => p.2 < q.2) := by
    rw [List.pairwise_map]
    rw [← hidxs_map, List.pairwise_map] at hpw_k
    exact (hpw_k.and hidxs_pw).imp fun {i j} ⟨hk, hij⟩ =>
      (rankKey_lt_iff_of_idx_lt i.isLt j.isLt hij).mp hk
  have hret_eq : (patienceLISPairsTimed xs).ret =
      (patienceLIS keys).filterMap fun k => (xs.toArray[n - k.revPos]?).map Prod.fst := rfl
  have hs_fst : s.map Prod.fst = (patienceLISPairsTimed xs).ret := by
    rw [hret_eq, ← hidxs_map, List.filterMap_map, List.map_map]
    suffices ∀ l : List (Fin n),
        (l.map fun i : Fin n => xs[i.val].1) =
          l.filterMap fun i : Fin n => (xs.toArray[n - (n - i.val)]?).map Prod.fst from
      this idxs
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.filterMap_cons]
      have hsub_sub : n - (n - i.val) = i.val := by omega
      have hget : xs.toArray[i.val]? = some xs[i.val] := by simp
      rw [hsub_sub, hget, Option.map_some, ih]
  have hs_len : s.length = lisLength (fun p q : α × ℕ => p.2 < q.2) xs := by
    apply le_antisymm
    · exact length_le_lisLength hs_sub hs_pw
    · obtain ⟨t, ht_sub, ht_pw, ht_len⟩ := exists_lis (fun p q : α × ℕ => p.2 < q.2) xs
      have hfin_xs : (List.finRange n).map (fun i : Fin n => xs[i.val]) = xs := by
        refine List.ext_getElem (by simp [n]) fun i h1 h2 => ?_
        simp
      obtain ⟨tidxs, htidxs_sub, htidxs_map⟩ := List.sublist_map_iff.mp (hfin_xs.symm ▸ ht_sub)
      have htidxs_pw_idx : tidxs.Pairwise (· < ·) :=
        (List.pairwise_lt_finRange n).sublist htidxs_sub
      rw [htidxs_map, List.pairwise_map] at ht_pw
      let tk := tidxs.map fun i : Fin n => RankKey.mk xs[i.val].2 (n - i.val)
      have htk_sub : tk <+ keys := by
        rw [hkeys_eq]
        exact htidxs_sub.map _
      have htk_pw : tk.Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact (ht_pw.and htidxs_pw_idx).imp fun {i j} ⟨hr, hij⟩ =>
          (rankKey_lt_iff_of_idx_lt i.isLt j.isLt hij).mpr hr
      have hle_k : tk.length ≤ lisLength (· < ·) keys := length_le_lisLength htk_sub htk_pw
      have htk_len : tk.length = t.length := by rw [htidxs_map]; simp [tk]
      have hs_len_k : s.length = (patienceLIS keys).length := by
        rw [← hidxs_map]; simp [s]
      omega
  exact ⟨s, hs_sub, hs_pw, hs_fst, hs_len⟩

/-- Operation-count bound for `patienceLISPairsTimed`: `O(m log(m + 1))`. -/
theorem patienceLISPairsTimed_time_le {α : Type*} (xs : List (α × ℕ)) :
    (patienceLISPairsTimed xs).time ≤
      xs.length * (Nat.log 2 (xs.length + 1) + 5) + 3 := by
  set n := xs.length
  set keys : List RankKey := (List.range n).map fun i =>
    match xs.toArray[i]? with
    | some (_, r) => RankKey.mk r (n - i)
    | none => RankKey.mk 0 (n - i)
  have hkeys_len : keys.length = n := by simp [keys]
  have ht := patienceLISTimed_time_le keys
  have hlen_le : (patienceLIS keys).length ≤ n := by
    have hsub := (patienceLIS_spec keys).1
    exact hsub.length_le.trans (le_of_eq hkeys_len)
  change (n + 1) + (patienceLISTimed keys).time + ((patienceLIS keys).length + 1) ≤ _
  rw [hkeys_len] at ht
  have hcalc : n + (n * (Nat.log 2 (n + 1) + 3) + n) = n * (Nat.log 2 (n + 1) + 5) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  omega

/-! ### Exact `LIS_π` and `LDS_π` via patience sorting -/

variable {α : Type*} [DecidableEq α]

/-- Deterministic exact `LIS_π(y) = LIS_π(Project(y, π))` computed via patience sorting. -/
def patienceLISBy (π y : List α) : List α :=
  let proj := project y π.toFinset
  (patienceLISPairsTimed (proj.map fun a => (a, π.idxOf a))).ret

/-- Deterministic exact `LDS_π(x) = LDS_π(Project(x, π))` computed via patience sorting
on reversed ranks `π.length - π.idxOf a`. -/
def patienceLDSBy (π x : List α) : List α :=
  let proj := project x π.toFinset
  (patienceLISPairsTimed (proj.map fun a => (a, π.length - π.idxOf a))).ret

/-- Exactness of `patienceLISBy π y`. -/
theorem patienceLISBy_spec (π y : List α) :
    patienceLISBy π y <+ project y π.toFinset ∧
    (patienceLISBy π y).Pairwise (orderBy π) ∧
    (patienceLISBy π y).length = lisLengthBy π y := by
  set proj := project y π.toFinset
  set pairs := proj.map fun a => (a, π.idxOf a)
  obtain ⟨s, hs_sub, hs_pw, hs_fst, hs_len⟩ := patienceLISPairsTimed_spec pairs
  obtain ⟨u, hu_sub, rfl⟩ := List.sublist_map_iff.mp hs_sub
  have hu_eq : u = patienceLISBy π y := by
    have hmap : (u.map fun a => (a, π.idxOf a)).map Prod.fst = u := by
      simp [List.map_map, Function.comp_def]
    simpa [patienceLISBy, proj, pairs, hmap] using hs_fst
  have hu_mem : ∀ a ∈ u, a ∈ π := fun a ha =>
    List.mem_toFinset.mp (mem_project.mp (hu_sub.subset ha)).2
  have hu_pw : u.Pairwise (orderBy π) := by
    rw [List.pairwise_map] at hs_pw
    exact hs_pw.imp_of_mem fun ha hb hlt => ⟨hu_mem _ ha, hu_mem _ hb, hlt⟩
  have hlen_eq : lisLength (fun p q : α × ℕ => p.2 < q.2) pairs = lisLengthBy π y := by
    rw [lisLengthBy_eq]
    symm
    exact lisLength_map_of_order_iff (fun a => (a, π.idxOf a)) proj fun a ha b hb => by
      have ha' : a ∈ π := List.mem_toFinset.mp (mem_project.mp ha).2
      have hb' : b ∈ π := List.mem_toFinset.mp (mem_project.mp hb).2
      exact orderBy_iff_idxOf_lt ha' hb'
  rw [← hu_eq]
  refine ⟨hu_sub, hu_pw, ?_⟩
  rw [← hlen_eq, ← hs_len, List.length_map]

/-- Exactness of `patienceLDSBy π x`. -/
theorem patienceLDSBy_spec (π x : List α) :
    patienceLDSBy π x <+ project x π.toFinset ∧
    (patienceLDSBy π x).Pairwise (fun a b => orderBy π b a) ∧
    (patienceLDSBy π x).length = ldsLengthBy π x := by
  set proj := project x π.toFinset
  set pairs := proj.map fun a => (a, π.length - π.idxOf a)
  obtain ⟨s, hs_sub, hs_pw, hs_fst, hs_len⟩ := patienceLISPairsTimed_spec pairs
  obtain ⟨u, hu_sub, rfl⟩ := List.sublist_map_iff.mp hs_sub
  have hu_eq : u = patienceLDSBy π x := by
    have hmap : (u.map fun a => (a, π.length - π.idxOf a)).map Prod.fst = u := by
      simp [List.map_map, Function.comp_def]
    simpa [patienceLDSBy, proj, pairs, hmap] using hs_fst
  have hu_mem : ∀ a ∈ u, a ∈ π := fun a ha =>
    List.mem_toFinset.mp (mem_project.mp (hu_sub.subset ha)).2
  have hu_pw : u.Pairwise (fun a b => orderBy π b a) := by
    rw [List.pairwise_map] at hs_pw
    exact hs_pw.imp_of_mem fun {a b} ha hb hlt => by
      have ha' := hu_mem a ha
      have hb' := hu_mem b hb
      have hia : π.idxOf a < π.length := List.idxOf_lt_length_iff.mpr ha'
      have hib : π.idxOf b < π.length := List.idxOf_lt_length_iff.mpr hb'
      exact ⟨hb', ha', by omega⟩
  have hlen_eq : lisLength (fun p q : α × ℕ => p.2 < q.2) pairs = ldsLengthBy π x := by
    rw [ldsLengthBy_eq, ldsLength_eq]
    symm
    exact lisLength_map_of_order_iff (fun a => (a, π.length - π.idxOf a)) proj fun a ha b hb => by
      have ha' : a ∈ π := List.mem_toFinset.mp (mem_project.mp ha).2
      have hb' : b ∈ π := List.mem_toFinset.mp (mem_project.mp hb).2
      have hia : π.idxOf a < π.length := List.idxOf_lt_length_iff.mpr ha'
      have hib : π.idxOf b < π.length := List.idxOf_lt_length_iff.mpr hb'
      rw [orderBy_iff_idxOf_lt hb' ha']
      omega
  rw [← hu_eq]
  refine ⟨hu_sub, hu_pw, ?_⟩
  rw [← hlen_eq, ← hs_len, List.length_map]

end RankPairs

end Papers.arxiv_2507_22486
