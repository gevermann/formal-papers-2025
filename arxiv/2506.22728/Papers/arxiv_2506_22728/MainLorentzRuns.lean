module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22728.CrossingCount
public import Papers.arxiv_2506_22728.MainLorentzCrossing

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Main--Lorentz Run Reporting over General Unordered Alphabets (Section 4)

This module formalizes Algorithm 2 (`alg:ml-runs`), its shortest-period filter
`RemoveNonShortestPeriods`, Lemmas `lem:ml-filter-sound`, `lem:ml-filter-complete`,
`lem:ml-no-duplicates`, Theorem `theo:ml-runs-unordered`, and the resulting `O(n log n)`
equality-comparison upper bound for computing all `CC(w, k)` (`main.tex:793-939`) of Umezaki et
al. (`arXiv:2506.22728`).

## Main definitions

* `removeNonShortestPeriodsM`: `O(|I|)` integer-only shortest-period filter (`main.tex:822-840`).
* `mlRunsM`: Algorithm 2 (`alg:ml-runs`, `main.tex:798-842`) in `FreeM (EqStepOp n) (List Run)`.
* `computeCrossingUnorderedM`: composition of Algorithm 2 and Algorithm 1 (`main.tex:938`).

## Main results

* `lem_ml_filter_sound`: Lemma `lem:ml-filter-sound` (`main.tex:882-898`).
* `lem_ml_filter_complete`: Lemma `lem:ml-filter-complete` (`main.tex:900-911`).
* `lem_ml_no_duplicates`: Lemma `lem:ml-no-duplicates` (`main.tex:913-922`).
* `theo_ml_runs_unordered`: Theorem `theo:ml-runs-unordered` (`main.tex:924-935`): reports all runs
  without duplicates in `≤ 37 * n * (Nat.clog 2 n + 1)` RAM steps using equality comparisons
  only.
* `theo_C_general_unordered`: `O(n log n)` equality-comparison upper bound for all `CC(w, k)`
  (`main.tex:938`).
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib Cslib.Algorithms.Lean

/-! ### `RemoveNonShortestPeriods` (`main.tex:822-840`) -/

/-- Inner multiple-scanning loop of `RemoveNonShortestPeriods` (`main.tex:826-837`):
given an alive candidate `c` of period `q ≥ 1`, scans multiples `idx = 2q, 3q, ... ≤ P`, removing
any alive candidate `c'` contained in `[c.i, c.j]` and stopping as soon as a multiple removes no
alive candidate. -/
private def scanMultiplesM (P q : ℕ) (hq : 1 ≤ q) (c : Run) (idx : ℕ)
    (alive : Array (List Run)) : TimeM ℕ (Array (List Run)) :=
  if idx ≤ P then
    let L := alive.getD idx []
    let L' := L.filter fun c' => !(c.i ≤ c'.i ∧ c'.j ≤ c.j)
    let alive' := alive.set! idx L'
    if L'.length < L.length then
      TimeM.tick 1 >>= fun _ => scanMultiplesM P q hq c (idx + q) alive'
    else
      TimeM.tick 1 >>= fun _ => pure alive'
  else
    pure alive
termination_by P + 1 - idx

/-- Process all alive candidates in `cs` at period `q` (`main.tex:825-838`). -/
private def filterPeriodListM (P q : ℕ) (hq : 1 ≤ q) :
    List Run → Array (List Run) → TimeM ℕ (Array (List Run))
  | [], alive => pure alive
  | c :: cs, alive =>
    scanMultiplesM P q hq c (q + q) alive >>= fun alive' =>
      filterPeriodListM P q hq cs alive'

/-- Outer period loop `q = 1, ..., P` of `RemoveNonShortestPeriods` (`main.tex:824-839`). -/
private def filterOuterLoopM (P q : ℕ) (hq : 1 ≤ q) (alive : Array (List Run)) :
    TimeM ℕ (Array (List Run)) :=
  if hle : q ≤ P then
    TimeM.tick 1 >>= fun _ =>
      filterPeriodListM P q hq (alive.getD q []) alive >>= fun alive' =>
        filterOuterLoopM P (q + 1) (by omega) alive'
  else
    pure alive
termination_by P + 1 - q

/-- **Subroutine `RemoveNonShortestPeriods`** (`main.tex:822-840`): given `cand` of size `P + 1`
with `cand[p] = Cand_p(I)`, removes all candidates whose declared period is not the shortest period
of their interval in `O(P)` integer-only steps. -/
def removeNonShortestPeriodsM (cand : Array (List Run)) : TimeM ℕ (Array (List Run)) :=
  if cand.size ≤ 1 then pure cand
  else filterOuterLoopM (cand.size - 1) 1 le_rfl cand

/-! ### Amortized linear-time analysis of `RemoveNonShortestPeriods` (`main.tex:872-880`) -/

private def totalAlive (a : Array (List Run)) : ℕ :=
  (a.toList.map List.length).sum

private theorem list_sum_map_set {β : Type*} (l : List β) (f : β → ℕ) (idx : ℕ) (v : β)
    (hidx : idx < l.length) :
    ((l.set idx v).map f).sum + f (l[idx]'hidx) = (l.map f).sum + f v := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a xs ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have h := ih k (by simp at hidx; omega)
      omega

private theorem totalAlive_setBang_add (a : Array (List Run)) (idx : ℕ) (L' : List Run)
    (hidx : idx < a.size) :
    totalAlive (a.set! idx L') + (a.getD idx []).length = totalAlive a + L'.length := by
  unfold totalAlive
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some]
  exact list_sum_map_set a.toList List.length idx L' (by rwa [Array.length_toList])

private theorem array_getD_setBang_run (a : Array (List Run)) (idx k : ℕ) (v : List Run)
    (hidx : idx < a.size) (hk : k < a.size) :
    (a.set! idx v).getD k [] = if idx = k then v else a.getD k [] := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hk, Option.getD_some]
  by_cases heq : idx = k
  · subst heq; simp only [hidx, ↓reduceIte, Option.getD_some]
  · simp only [heq, ↓reduceIte, Option.getD_some]

private theorem scanMultiplesM_size_and_sublist (P q : ℕ) (hq : 1 ≤ q) (c : Run) (idx : ℕ)
    (alive : Array (List Run)) (hsz : alive.size = P + 1) :
    (scanMultiplesM P q hq c idx alive).ret.size = P + 1 ∧
    (∀ k < P + 1, ((scanMultiplesM P q hq c idx alive).ret.getD k []).Sublist (alive.getD k [])) ∧
    (∀ k < idx, (scanMultiplesM P q hq c idx alive).ret.getD k [] = alive.getD k []) := by
  fun_induction scanMultiplesM P q hq c idx alive with
  | case3 idx alive hnle =>
    rw [TimeM.ret_pure]
    exact ⟨hsz, fun _ _ => List.Sublist.refl _, fun _ _ => rfl⟩
  | case2 idx alive hle L L' alive' hnotlt =>
    rw [TimeM.ret_bind, TimeM.ret_pure]
    have hsz' : alive'.size = P + 1 := by
      dsimp only [alive']; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
    refine ⟨hsz', fun k hk => ?_, fun k hk => ?_⟩
    · dsimp only [alive']
      rw [array_getD_setBang_run alive idx k L' (by omega) (by omega)]
      split_ifs with heq
      · subst heq; exact List.filter_sublist
      · exact List.Sublist.refl _
    · dsimp only [alive']
      rw [array_getD_setBang_run alive idx k L' (by omega) (by omega)]
      have hne : idx ≠ k := by omega
      simp only [hne, ↓reduceIte]
  | case1 idx alive hle L L' alive' hlt ih =>
    rw [TimeM.ret_bind]
    have hsz' : alive'.size = P + 1 := by
      dsimp only [alive']; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
    obtain ⟨r1, r2, r3⟩ := ih hsz'
    refine ⟨r1, fun k hk => ?_, fun k hk => ?_⟩
    · refine (r2 k hk).trans ?_
      dsimp only [alive']
      rw [array_getD_setBang_run alive idx k L' (by omega) (by omega)]
      split_ifs with heq
      · subst heq; exact List.filter_sublist
      · exact List.Sublist.refl _
    · rw [r3 k (by omega)]
      dsimp only [alive']
      rw [array_getD_setBang_run alive idx k L' (by omega) (by omega)]
      have hne : idx ≠ k := by omega
      simp only [hne, ↓reduceIte]

private theorem scanMultiplesM_time_potential (P q : ℕ) (hq : 1 ≤ q) (c : Run) (idx : ℕ)
    (alive : Array (List Run)) (hsz : alive.size = P + 1) :
    (scanMultiplesM P q hq c idx alive).time +
      totalAlive (scanMultiplesM P q hq c idx alive).ret ≤ totalAlive alive + 1 := by
  fun_induction scanMultiplesM P q hq c idx alive with
  | case3 idx alive hnle =>
    rw [TimeM.time_pure, TimeM.ret_pure]; omega
  | case2 idx alive hle L L' alive' hnotlt =>
    rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
    have hadd := totalAlive_setBang_add alive idx L' (by omega)
    change totalAlive alive' + L.length = totalAlive alive + L'.length at hadd
    have hle_len : L'.length ≤ L.length := List.length_filter_le _ _
    omega
  | case1 idx alive hle L L' alive' hlt ih =>
    rw [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    have hsz' : alive'.size = P + 1 := by
      dsimp only [alive']; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
    have hadd := totalAlive_setBang_add alive idx L' (by omega)
    change totalAlive alive' + L.length = totalAlive alive + L'.length at hadd
    have hrec := ih hsz'
    omega

private theorem filterPeriodListM_size_sublist_time (P q : ℕ) (hq : 1 ≤ q)
    (cs : List Run) (alive : Array (List Run)) (hsz : alive.size = P + 1) :
    (filterPeriodListM P q hq cs alive).ret.size = P + 1 ∧
    (∀ k < P + 1, ((filterPeriodListM P q hq cs alive).ret.getD k []).Sublist (alive.getD k [])) ∧
    (filterPeriodListM P q hq cs alive).time +
      totalAlive (filterPeriodListM P q hq cs alive).ret ≤ totalAlive alive + cs.length := by
  induction cs generalizing alive with
  | nil =>
    rw [filterPeriodListM, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, fun _ _ => List.Sublist.refl _, by simp⟩
  | cons c cs ih =>
    rw [filterPeriodListM, TimeM.ret_bind, TimeM.time_bind]
    obtain ⟨hsz1, hsub1, _⟩ := scanMultiplesM_size_and_sublist P q hq c (q + q) alive hsz
    have hpot1 := scanMultiplesM_time_potential P q hq c (q + q) alive hsz
    obtain ⟨hsz2, hsub2, hpot2⟩ := ih _ hsz1
    refine ⟨hsz2, fun k hk => (hsub2 k hk).trans (hsub1 k hk), ?_⟩
    simp only [List.length_cons]
    omega

private theorem filterOuterLoopM_size_sublist_time (P q : ℕ) (hq : 1 ≤ q)
    (alive : Array (List Run)) (hsz : alive.size = P + 1)
    (hlen2 : ∀ k < P + 1, (alive.getD k []).length ≤ 2) :
    (filterOuterLoopM P q hq alive).ret.size = P + 1 ∧
    (∀ k < P + 1, ((filterOuterLoopM P q hq alive).ret.getD k []).Sublist (alive.getD k [])) ∧
    (filterOuterLoopM P q hq alive).time +
      totalAlive (filterOuterLoopM P q hq alive).ret ≤ totalAlive alive + 3 * (P + 1 - q) := by
  fun_induction filterOuterLoopM P q hq alive with
  | case2 q hq alive hnle =>
    rw [TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, fun _ _ => List.Sublist.refl _, by omega⟩
  | case1 q hq alive hle ih =>
    rw [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, TimeM.time_bind]
    obtain ⟨hsz1, hsub1, hpot1⟩ :=
      filterPeriodListM_size_sublist_time P q hq (alive.getD q []) alive hsz
    have hlen2' : ∀ k < P + 1,
        ((filterPeriodListM P q hq (alive.getD q []) alive).ret.getD k []).length ≤ 2 :=
      fun k hk => (hsub1 k hk).length_le.trans (hlen2 k hk)
    obtain ⟨hsz2, hsub2, hpot2⟩ := ih _ hsz1 hlen2'
    have hqlen : (alive.getD q []).length ≤ 2 := hlen2 q (by omega)
    exact ⟨hsz2, fun k hk => (hsub2 k hk).trans (hsub1 k hk), by omega⟩

private theorem totalAlive_le_two_mul (a : Array (List Run))
    (hlen2 : ∀ k < a.size, (a.getD k []).length ≤ 2) : totalAlive a ≤ 2 * a.size := by
  unfold totalAlive
  have h : ∀ (l : List (List Run)), (∀ x ∈ l, x.length ≤ 2) →
      (l.map List.length).sum ≤ 2 * l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := hl x (List.mem_cons_self ..)
      have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      omega
  rw [← Array.length_toList]
  refine h a.toList fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < a.size := by rwa [Array.length_toList] at hk
  have hget := hlen2 k hk'
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some,
    ← Array.getElem_toList hk'] at hget

/-- **Linear-time bound for `RemoveNonShortestPeriods`** (`main.tex:872-880`):
if `cand` has size `P + 1` and each fixed-period list has length `≤ 2`, then
`removeNonShortestPeriodsM cand` runs in `≤ 5 * P + 2` steps. -/
theorem removeNonShortestPeriodsM_time_le (cand : Array (List Run))
    (hlen2 : ∀ k < cand.size, (cand.getD k []).length ≤ 2) :
    (removeNonShortestPeriodsM cand).time ≤ 5 * cand.size := by
  unfold removeNonShortestPeriodsM
  split_ifs with h1
  · rw [TimeM.time_pure]; omega
  · have hsz : cand.size = (cand.size - 1) + 1 := by omega
    have hlen2' : ∀ k < (cand.size - 1) + 1, (cand.getD k []).length ≤ 2 := fun k hk =>
      hlen2 k (by omega)
    obtain ⟨_, _, hpot⟩ :=
      filterOuterLoopM_size_sublist_time (cand.size - 1) 1 le_rfl cand hsz hlen2'
    have hta := totalAlive_le_two_mul cand hlen2
    omega

/-! ### Correctness proof of `RemoveNonShortestPeriods` (`main.tex:850-871`) -/

private theorem hasPeriod_subslice {α : Type*} {w : List α} {i j i' j' q : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ i') (hij' : i' ≤ j') (hjj' : j' ≤ j) (hj : j ≤ w.length)
    (hper : HasPeriod (slice w i j) q) (hq : q ≤ j' + 1 - i') :
    HasPeriod (slice w i' j') q := by
  refine ⟨hper.pos, by rw [length_slice w (by omega) hij' (by omega)]; exact hq, fun t ht => ?_⟩
  rw [length_slice w (by omega) hij' (by omega)] at ht
  rw [getElem_slice w (by omega) hij' (by omega), getElem_slice w (by omega) hij' (by omega)]
  have hlen : (i' - i) + t + q < (slice w i j).length := by
    rw [length_slice w hi (by omega) hj]; omega
  have hp := hper.isPeriod (i' - i + t) hlen
  rw [getElem_slice w hi (by omega) hj, getElem_slice w hi (by omega) hj] at hp
  convert hp using 2 <;> omega

private theorem hasPeriod_mul {α : Type*} {s : List α} {q h : ℕ}
    (hper : HasPeriod s q) (hh : 1 ≤ h) (hle : h * q ≤ s.length) :
    HasPeriod s (h * q) := by
  refine ⟨by nlinarith [hper.pos], hle, fun t ht => ?_⟩
  induction h with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simpa using hper.isPeriod t (by simpa using ht)
    · have h1 := ih (by omega) (by nlinarith [hper.pos]) (by nlinarith [hper.pos])
      have h2 := hper.isPeriod (t + k * q) (by nlinarith [hper.pos])
      have heq : t + k * q + q = t + (k + 1) * q := by nlinarith
      exact h1.trans (by convert h2 using 2; exact heq.symm)

/-- Extend a `q`-periodic crossing interval `[i, j]` inside `[b, e]` to an `I`-local maximal
crossing interval of period `q` covering `[i, j]` (`main.tex:859`). -/
private theorem exists_local_max_crossing_extending {α : Type*} {w : List α} {b e i j q : ℕ}
    (hb : 1 ≤ b) (he : e ≤ w.length)
    (hbi : b ≤ i) (him : i ≤ (b + e) / 2) (hmj : (b + e) / 2 < j) (hje : j ≤ e)
    (hq1 : 1 ≤ q) (h2q : 2 * q ≤ j + 1 - i) (hper : HasPeriod (slice w i j) q) :
    ∃ i₀ j₀, i₀ ≤ i ∧ j ≤ j₀ ∧ IsLocalMaxCrossing w b e ⟨i₀, j₀, q⟩ := by
  have hgood_init : ∀ t, i ≤ t → t ≤ j - q → IsPGood w b e q t := by
    intro t ht1 ht2
    rw [isPGood_iff_of_bounds hb he (by omega) (by omega)]
    have hlen : t - i + q < (slice w i j).length := by
      rw [length_slice w (by omega) (by omega) (by omega)]; omega
    have hp := hper.isPeriod (t - i) hlen
    rw [getElem_slice w (by omega) (by omega) (by omega),
      getElem_slice w (by omega) (by omega) (by omega)] at hp
    convert hp using 2 <;> omega
  have hleft' : ∀ a, b ≤ a → a ≤ i → (∀ t, a ≤ t → t ≤ j - q → IsPGood w b e q t) →
      ∃ i₀, b ≤ i₀ ∧ i₀ ≤ a ∧ (∀ t, i₀ ≤ t → t ≤ j - q → IsPGood w b e q t) ∧
        (i₀ = b ∨ ¬ IsPGood w b e q (i₀ - 1)) := by
    intro a
    induction hk : a - b using Nat.strong_induction_on generalizing a with
    | ind k ih =>
      intro hba hai hgood
      by_cases hab : a = b
      · exact ⟨a, hba, le_rfl, hgood, Or.inl hab⟩
      · by_cases hprev : IsPGood w b e q (a - 1)
        · obtain ⟨i₀, h1, h2, h3, h4⟩ :=
            ih (a - 1 - b) (by omega) (a - 1) rfl (by omega) (by omega) fun t ht1 ht2 => by
              by_cases hteq : t = a - 1
              · exact hteq ▸ hprev
              · exact hgood t (by omega) ht2
          exact ⟨i₀, h1, by omega, h3, h4⟩
        · exact ⟨a, hba, le_rfl, hgood, Or.inr hprev⟩
  obtain ⟨i₀, hbi₀, hi₀i, hgoodL, hlmax⟩ := hleft' i hbi le_rfl hgood_init
  have hright' : ∀ c, j - q ≤ c → c + q ≤ e →
      (∀ t, i₀ ≤ t → t ≤ c → IsPGood w b e q t) →
      ∃ c₀, c ≤ c₀ ∧ c₀ + q ≤ e ∧ (∀ t, i₀ ≤ t → t ≤ c₀ → IsPGood w b e q t) ∧
        (c₀ + q = e ∨ ¬ IsPGood w b e q (c₀ + 1)) := by
    intro c
    induction hk : e - (c + q) using Nat.strong_induction_on generalizing c with
    | ind k ih =>
      intro hjc hce hgood
      by_cases hceq : c + q = e
      · exact ⟨c, le_rfl, hce, hgood, Or.inl hceq⟩
      · by_cases hnext : IsPGood w b e q (c + 1)
        · obtain ⟨c₀, hc1, hc2, hc3, hc4⟩ :=
            ih (e - (c + 1 + q)) (by omega) (c + 1) rfl (by omega) (by omega) fun t ht1 ht2 => by
              by_cases hteq : t = c + 1
              · exact hteq ▸ hnext
              · exact hgood t ht1 (by omega)
          exact ⟨c₀, by omega, hc2, hc3, hc4⟩
        · exact ⟨c, le_rfl, hce, hgood, Or.inr hnext⟩
  obtain ⟨c₀, hjc₀, hc₀e, hgoodR, hrmax⟩ := hright' (j - q) le_rfl (by omega) hgoodL
  refine ⟨i₀, c₀ + q, hi₀i, by omega, ?_⟩
  rw [isLocalMaxCrossing_iff_block hb he]
  dsimp only []
  refine ⟨hq1, by omega, by omega, by omega, hbi₀, by omega, by omega,
    by simpa only [Nat.add_sub_cancel] using hgoodR, hlmax,
    by simpa only [Nat.add_sub_cancel] using hrmax⟩

/-- Key step of `RemoveNonShortestPeriods` completeness (`main.tex:864-867`): if `⟨i₀, j₀, q⟩` is
an `I`-local maximal crossing interval of period `q` and `2 * (h * q) ≤ j₀ + 1 - i₀` (`h ≥ 2`),
then `⟨i₀, j₀, h * q⟩` is also an `I`-local maximal crossing interval! -/
private theorem isLocalMaxCrossing_mul {α : Type*} {w : List α} {b e i₀ j₀ q h : ℕ}
    (hb : 1 ≤ b) (he : e ≤ w.length)
    (hloc : IsLocalMaxCrossing w b e ⟨i₀, j₀, q⟩)
    (hh : 2 ≤ h) (h2hq : 2 * (h * q) ≤ j₀ + 1 - i₀) :
    IsLocalMaxCrossing w b e ⟨i₀, j₀, h * q⟩ := by
  rcases hloc with ⟨hbi, him, hmj, hje, hq1, _, hper, hlmax, hrmax⟩
  dsimp only [] at hbi him hmj hje hq1 hper hlmax hrmax
  have hhq1 : 1 ≤ h * q := by nlinarith
  have hhq_split : h * q = q + (h - 1) * q := by
    cases h with
    | zero => omega
    | succ k => simp [Nat.add_mul, Nat.add_comm]
  have hper_hq : HasPeriod (slice w i₀ j₀) (h * q) :=
    hasPeriod_mul hper (by omega) (by rw [length_slice w (by omega) (by omega) (by omega)]; omega)
  have hper_step : ∀ (t s : ℕ) (ht1 : i₀ ≤ t) (ht2 : t + s * q ≤ j₀),
      w[t - 1]'(by omega) = w[t - 1 + s * q]'(by omega) := by
    intro t s ht1 ht2
    induction s with
    | zero => simp
    | succ k ih =>
      have hkq_le : k * q ≤ (k + 1) * q := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h1 := ih (by omega)
      have hstep_eq : k * q + q = (k + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
      have hlen : (t - i₀ + k * q) + q < (slice w i₀ j₀).length := by
        rw [length_slice w (by omega) (by omega) (by omega)]; omega
      have h2 := hper.isPeriod (t - i₀ + k * q) hlen
      rw [getElem_slice w (by omega) (by omega) (by omega),
        getElem_slice w (by omega) (by omega) (by omega)] at h2
      have hstep : w[t - 1 + k * q]'(by omega) = w[t - 1 + (k + 1) * q]'(by omega) := by
        convert h2 using 2 <;> omega
      exact h1.trans hstep
  refine ⟨hbi, him, hmj, hje, hhq1, h2hq, hper_hq, ?_, ?_⟩
  · by_cases hib : i₀ = b
    · exact Or.inl hib
    · right
      have hnot : ¬ IsPGood w b e q (i₀ - 1) := hlmax.resolve_left hib
      intro hgood_hq
      dsimp only [] at hgood_hq
      apply hnot
      rw [isPGood_iff_of_bounds hb he (by omega) (by omega)] at hgood_hq ⊢
      have hshift := hper_step (i₀ - 1 + q) (h - 1) (by omega) (by omega)
      have heq1 : w[i₀ - 1 - 1 + q]'(by omega) = w[i₀ - 1 - 1 + h * q]'(by omega) := by
        convert hshift using 2 <;> omega
      exact hgood_hq.trans heq1.symm
  · by_cases hje_eq : j₀ = e
    · exact Or.inl hje_eq
    · right
      have hnot : ¬ IsPGood w b e q (j₀ + 1 - q) := hrmax.resolve_left hje_eq
      intro hgood_hq
      dsimp only [] at hgood_hq
      apply hnot
      rw [isPGood_iff_of_bounds hb he (by omega) (by omega)] at hgood_hq ⊢
      have hshift := hper_step (j₀ + 1 - h * q) (h - 1) (by omega) (by omega)
      have heq1 : w[j₀ + 1 - h * q - 1]'(by omega) = w[j₀ + 1 - q - 1]'(by omega) := by
        convert hshift using 2; omega
      have heq2 : w[j₀ + 1 - h * q - 1 + h * q]'(by omega) =
          w[j₀ + 1 - q - 1 + q]'(by omega) := by congr 1; omega
      exact heq1.symm.trans (hgood_hq.trans heq2)

/-- Two `I`-local maximal crossing intervals of the SAME period where one contains the other must
be identical (`isMaxPGoodBlock_unique`). -/
private theorem isLocalMaxCrossing_eq_of_subset {α : Type*} {w : List α} {b e : ℕ}
    {c₁ c₂ : Run} (hb : 1 ≤ b) (he : e ≤ w.length)
    (h1 : IsLocalMaxCrossing w b e c₁) (h2 : IsLocalMaxCrossing w b e c₂)
    (hp : c₁.p = c₂.p) (hi : c₁.i ≤ c₂.i) (hj : c₂.j ≤ c₁.j) : c₁ = c₂ := by
  rw [isLocalMaxCrossing_iff_block hb he] at h1 h2
  have hblk1 := h1.2.2.2.2
  have hblk2 := h2.2.2.2.2
  rw [hp] at hblk1
  have hx1 : c₁.i ≤ c₂.i ∧ c₂.i ≤ c₁.j - c₂.p := ⟨hi, by have := h2.2.2.2.1; omega⟩
  have hx2 : c₂.i ≤ c₂.i ∧ c₂.i ≤ c₂.j - c₂.p := ⟨le_rfl, by have := h2.2.2.2.1; omega⟩
  obtain ⟨heqi, heqc⟩ := isMaxPGoodBlock_unique hblk1 hblk2 hx1 hx2
  cases c₁; cases c₂
  simp only [Run.mk.injEq] at *
  exact ⟨heqi, by omega, hp⟩

/-- Safety & witness invariant for `RemoveNonShortestPeriods`:
every removed candidate `r` of period `p` was removed by some candidate `c` of strictly smaller
period `c.p < p` (either `< q₀`, or `= q₀` and in `processed`) containing `[r.i, r.j]`. -/
private structure FilterInv {α : Type*} (W : List α) (b e P q₀ : ℕ)
    (processed : List Run) (cand alive : Array (List Run)) : Prop where
  size_eq : alive.size = P + 1
  sublist : ∀ p < P + 1, (alive.getD p []).Sublist (cand.getD p [])
  deleted_witness : ∀ p, 1 ≤ p → p ≤ P → ∀ r ∈ cand.getD p [], r ∉ alive.getD p [] →
    ∃ c, IsLocalMaxCrossing W b e c ∧ c.p < p ∧ c.i ≤ r.i ∧ r.j ≤ c.j ∧
      (c.p < q₀ ∨ (c.p = q₀ ∧ c ∈ processed))

private theorem filterInv_smallest_alive {α : Type*} {W : List α} {b e P q₀ : ℕ}
    {processed : List Run} {cand alive : Array (List Run)}
    (hb : 1 ≤ b) (he : e ≤ W.length)
    (hcand : ∀ p, 1 ≤ p → p ≤ P → ∀ r ∈ cand.getD p [], r.p = p ∧ IsLocalMaxCrossing W b e r)
    (hinv : FilterInv W b e P q₀ processed cand alive)
    {p : ℕ} (hp1 : 1 ≤ p) (hpP : p ≤ P) {r : Run} (hr : r ∈ cand.getD p [])
    (hsmall : IsSmallestPeriod (slice W r.i r.j) r.p) :
    r ∈ alive.getD p [] := by
  by_contra hnot
  obtain ⟨c, hcloc, hcp, hci, hcj, _⟩ := hinv.deleted_witness p hp1 hpP r hr hnot
  have hrloc := (hcand p hp1 hpP r hr).2
  have hrp := (hcand p hp1 hpP r hr).1
  have hper_r : HasPeriod (slice W r.i r.j) c.p :=
    hasPeriod_subslice (by have := hcloc.1; omega) hci
      (by have := hrloc.2.1; have := hrloc.2.2.1; omega) hcj
      (by have := hcloc.2.2.2.1; omega) hcloc.2.2.2.2.2.2.1
      (by have := hrloc.2.2.2.2.2.1; omega)
  have hle := hsmall.2 c.p hper_r
  omega

private theorem scanMultiplesM_preserves_inv {α : Type*} {W : List α} {b e P q₀ : ℕ}
    (hq1 : 1 ≤ q₀) (c : Run) (hc_loc : IsLocalMaxCrossing W b e c) (hcp : c.p = q₀)
    (processed : List Run) (cand alive : Array (List Run))
    (hinv : FilterInv W b e P q₀ processed cand alive) (idx : ℕ) (hidx : q₀ < idx) :
    FilterInv W b e P q₀ (c :: processed) cand (scanMultiplesM P q₀ hq1 c idx alive).ret := by
  have hinv' : FilterInv W b e P q₀ (c :: processed) cand alive :=
    ⟨hinv.size_eq, hinv.sublist, fun p hp1 hpP r hr hnot => by
      obtain ⟨w, h1, h2, h3, h4, h5⟩ := hinv.deleted_witness p hp1 hpP r hr hnot
      refine ⟨w, h1, h2, h3, h4, h5.imp_right fun ⟨heq, hmem⟩ =>
        ⟨heq, List.mem_cons_of_mem c hmem⟩⟩⟩
  clear hinv
  fun_induction scanMultiplesM P q₀ hq1 c idx alive with
  | case3 idx alive hnle =>
    rw [TimeM.ret_pure]; exact hinv'
  | case2 idx alive hle L L' alive' hnotlt =>
    rw [TimeM.ret_bind, TimeM.ret_pure]
    have hsz := hinv'.size_eq
    have hsz' : alive'.size = P + 1 := by
      dsimp only [alive']; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
    refine ⟨hsz', fun p hp => ?_, fun p hp1 hpP r hr hnot => ?_⟩
    · dsimp only [alive']
      rw [array_getD_setBang_run alive idx p L' (by omega) (by omega)]
      split_ifs with heq
      · subst heq; exact List.filter_sublist.trans (hinv'.sublist idx hp)
      · exact hinv'.sublist p hp
    · dsimp only [alive'] at hnot
      rw [array_getD_setBang_run alive idx p L' (by omega) (by omega)] at hnot
      by_cases heq : idx = p
      · subst heq
        by_cases hmem : r ∈ alive.getD idx []
        · have hsub : c.i ≤ r.i ∧ r.j ≤ c.j := by
            by_contra hnc
            apply hnot
            simp only [↓reduceIte, L', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨hmem, hnc⟩
          exact ⟨c, hc_loc, by omega, hsub.1, hsub.2, Or.inr ⟨hcp, List.mem_cons_self ..⟩⟩
        · exact hinv'.deleted_witness idx hp1 hpP r hr hmem
      · simp only [heq, ↓reduceIte] at hnot
        exact hinv'.deleted_witness p hp1 hpP r hr hnot
  | case1 idx alive hle L L' alive' hlt ih =>
    rw [TimeM.ret_bind]
    have hsz := hinv'.size_eq
    have hsz' : alive'.size = P + 1 := by
      dsimp only [alive']; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
    refine ih (by omega) ⟨hsz', fun p hp => ?_, fun p hp1 hpP r hr hnot => ?_⟩
    · dsimp only [alive']
      rw [array_getD_setBang_run alive idx p L' (by omega) (by omega)]
      split_ifs with heq
      · subst heq; exact List.filter_sublist.trans (hinv'.sublist idx hp)
      · exact hinv'.sublist p hp
    · dsimp only [alive'] at hnot
      rw [array_getD_setBang_run alive idx p L' (by omega) (by omega)] at hnot
      by_cases heq : idx = p
      · subst heq
        by_cases hmem : r ∈ alive.getD idx []
        · have hsub : c.i ≤ r.i ∧ r.j ≤ c.j := by
            by_contra hnc
            apply hnot
            simp only [↓reduceIte, L', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨hmem, hnc⟩
          exact ⟨c, hc_loc, by omega, hsub.1, hsub.2, Or.inr ⟨hcp, List.mem_cons_self ..⟩⟩
        · exact hinv'.deleted_witness idx hp1 hpP r hr hmem
      · simp only [heq, ↓reduceIte] at hnot
        exact hinv'.deleted_witness p hp1 hpP r hr hnot

/-- If every intermediate multiple `h * q` (`h₀ ≤ h < k`) currently has an alive candidate
contained in `c`, then `scanMultiplesM P q hq c (h₀ * q) alive` reaches `k * q` and deletes every
candidate `r ∈ alive[k * q]` contained in `c` (`main.tex:863-870`). -/
private theorem scanMultiplesM_deletes_target (P q : ℕ) (hq : 1 ≤ q) (c : Run)
    {h₀ k : ℕ} (hk : h₀ ≤ k) (hkq : k * q ≤ P) (alive : Array (List Run))
    (hsz : alive.size = P + 1)
    (hmid : ∀ h, h₀ ≤ h → h < k → ∃ ch ∈ alive.getD (h * q) [], c.i ≤ ch.i ∧ ch.j ≤ c.j)
    {r : Run} (hsub : c.i ≤ r.i ∧ r.j ≤ c.j) :
    r ∉ (scanMultiplesM P q hq c (h₀ * q) alive).ret.getD (k * q) [] := by
  induction hd : k - h₀ generalizing h₀ alive with
  | zero =>
    have heq : h₀ = k := by omega
    subst heq
    rw [scanMultiplesM]
    simp only [hkq, ↓reduceIte]
    set L := alive.getD (h₀ * q) []
    set L' := L.filter fun c' => !(c.i ≤ c'.i ∧ c'.j ≤ c.j)
    set alive' := alive.set! (h₀ * q) L'
    have hsz' : alive'.size = P + 1 := by
      dsimp only [alive']; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
    have hr_not_L' : r ∉ L' := by
      intro hmem
      simp only [L', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hmem
      exact hmem.2 hsub
    split_ifs with hlt
    · rw [TimeM.ret_bind]
      have hkeep := (scanMultiplesM_size_and_sublist P q hq c (h₀ * q + q) alive' hsz').2.2
        (h₀ * q) (by omega)
      rw [hkeep]
      dsimp only [alive']
      rw [array_getD_setBang_run alive (h₀ * q) (h₀ * q) L' (by omega) (by omega)]
      simp only [↓reduceIte]
      exact hr_not_L'
    · rw [TimeM.ret_bind, TimeM.ret_pure]
      dsimp only [alive']
      rw [array_getD_setBang_run alive (h₀ * q) (h₀ * q) L' (by omega) (by omega)]
      simp only [↓reduceIte]
      exact hr_not_L'
  | succ d ih =>
    have hh₀_lt : h₀ < k := by omega
    have hh₀_le : h₀ * q ≤ P := by nlinarith
    obtain ⟨ch, hch_mem, hch_sub⟩ := hmid h₀ le_rfl hh₀_lt
    rw [scanMultiplesM]
    simp only [hh₀_le, ↓reduceIte]
    set L := alive.getD (h₀ * q) []
    set L' := L.filter fun c' => !(c.i ≤ c'.i ∧ c'.j ≤ c.j)
    set alive' := alive.set! (h₀ * q) L'
    have hlt_len : L'.length < L.length := by
      have hne_ch : ch ∉ L' := by
        intro hmem
        simp only [L', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hmem
        exact hmem.2 hch_sub
      have hlen_lt : L'.length ≠ L.length := by
        intro heq
        have hperm : L' = L := List.Sublist.eq_of_length List.filter_sublist heq
        exact hne_ch (hperm.symm ▸ hch_mem)
      have hle : L'.length ≤ L.length := List.length_filter_le _ L
      omega
    simp only [hlt_len, ↓reduceIte, TimeM.ret_bind]
    have hsz' : alive'.size = P + 1 := by
      dsimp only [alive']; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsz]
    have hstep_eq : h₀ * q + q = (h₀ + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
    rw [hstep_eq]
    refine ih (h₀ := h₀ + 1) (by omega) alive' hsz' (fun h hh1 hhk => ?_) (by omega)
    have hne : h₀ * q ≠ h * q := by nlinarith
    dsimp only [alive']
    rw [array_getD_setBang_run alive (h₀ * q) (h * q) L' (by omega) (by nlinarith)]
    simp only [hne, ↓reduceIte]
    exact hmid h (by omega) hhk

private theorem filterPeriodListM_spec {α : Type*} {W : List α} {b e P q : ℕ}
    (hb : 1 ≤ b) (he : e ≤ W.length) (hq1 : 1 ≤ q) (hqP : q ≤ P)
    (cand : Array (List Run))
    (hcand : ∀ p, 1 ≤ p → p ≤ P →
      (cand.getD p []).Nodup ∧
      ∀ r : Run, r ∈ cand.getD p [] ↔ r.p = p ∧ IsLocalMaxCrossing W b e r)
    (processed cs : List Run) (alive : Array (List Run))
    (hcs_nd : cs.Nodup) (hdisj : ∀ x ∈ cs, x ∉ processed)
    (hcs_sub : ∀ c ∈ cs, c ∈ cand.getD q [])
    (hinv : FilterInv W b e P q processed cand alive) :
    FilterInv W b e P q (cs.reverse ++ processed) cand (filterPeriodListM P q hq1 cs alive).ret ∧
    ∀ c ∈ cs, ∀ (k : ℕ), 2 ≤ k → k * q ≤ P →
      (∀ q' < q, 1 ≤ q' → ¬ HasPeriod (slice W c.i c.j) q') →
      ∀ r, c.i ≤ r.i ∧ r.j ≤ c.j →
        r ∉ (filterPeriodListM P q hq1 cs alive).ret.getD (k * q) [] := by
  induction cs generalizing processed alive with
  | nil =>
    rw [filterPeriodListM, TimeM.ret_pure]
    exact ⟨by simpa using hinv, fun _ h => by simp at h⟩
  | cons c cs ih =>
    rw [List.nodup_cons] at hcs_nd
    rw [filterPeriodListM, TimeM.ret_bind]
    have hc_mem := hcs_sub c (List.mem_cons_self ..)
    have ⟨hcp, hcloc⟩ := (hcand q hq1 hqP).2 c |>.mp hc_mem
    have hinv1 := scanMultiplesM_preserves_inv hq1 c hcloc hcp processed cand alive
      hinv (q + q) (by omega)
    have hdisj' : ∀ x ∈ cs, x ∉ c :: processed := fun x hx hmem => by
      rcases List.mem_cons.mp hmem with rfl | hproc
      · exact hcs_nd.1 hx
      · exact hdisj x (List.mem_cons_of_mem c hx) hproc
    obtain ⟨hinv2, hdel2⟩ := ih (c :: processed) _ hcs_nd.2 hdisj'
      (fun x hx => hcs_sub x (List.mem_cons_of_mem c hx)) hinv1
    refine ⟨by simpa [List.reverse_cons, List.append_assoc] using hinv2,
      fun c₀ hc₀ k hk hkq hmin r hsub => ?_⟩
    rcases List.mem_cons.mp hc₀ with hc₀_eq | hc₀_tail
    · subst c₀
      have hsublist := (filterPeriodListM_size_sublist_time P q hq1 cs
        (scanMultiplesM P q hq1 c (q + q) alive).ret hinv1.size_eq).2.1 (k * q) (by omega)
      intro hr_in
      have hr_in1 : r ∈ (scanMultiplesM P q hq1 c (q + q) alive).ret.getD (k * q) [] :=
        hsublist.subset hr_in
      have hmid : ∀ h, 2 ≤ h → h < k →
          ∃ ch ∈ alive.getD (h * q) [], c.i ≤ ch.i ∧ ch.j ≤ c.j := by
        intro h hh2 hhk
        let ch : Run := ⟨c.i, c.j, h * q⟩
        have hch_loc : IsLocalMaxCrossing W b e ch := by
          have h2hq : 2 * (h * q) ≤ c.j + 1 - c.i := by
            obtain ⟨hrp_eq, _, hrim, hmrj, _, _, h2r, _⟩ :=
              (hcand (k * q) (by nlinarith) hkq).2 r |>.mp
                ((hinv1.sublist (k * q) (by omega)).subset hr_in1)
            rw [hrp_eq] at h2r
            have hle_mul : h * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
            have := hsub.1; have := hsub.2
            omega
          have hc_eq : c = ⟨c.i, c.j, q⟩ := by
            rcases c with ⟨ci, cj, cp⟩; dsimp only at hcp ⊢; rw [hcp]
          exact isLocalMaxCrossing_mul hb he (hc_eq ▸ hcloc) hh2 h2hq
        have hch_cand : ch ∈ cand.getD (h * q) [] :=
          ((hcand (h * q) (by nlinarith) (by nlinarith)).2 ch).mpr ⟨rfl, hch_loc⟩
        have hch_alive : ch ∈ alive.getD (h * q) [] := by
          by_contra hnot
          obtain ⟨w, hwloc, hwp, hwi, hwj, hwq⟩ :=
            hinv.deleted_witness (h * q) (by nlinarith) (by nlinarith) ch hch_cand hnot
          rcases hwq with hwlt | ⟨hweq, hwproc⟩
          · have hper_c : HasPeriod (slice W c.i c.j) w.p :=
              hasPeriod_subslice (by have := hwloc.1; omega) hwi
                (by have := hcloc.2.1; have := hcloc.2.2.1; omega) hwj
                (by have := hwloc.2.2.2.1; omega) hwloc.2.2.2.2.2.2.1
                (by have := hcloc.2.2.2.2.2.1; omega)
            exact hmin w.p hwlt hwloc.2.2.2.2.1 hper_c
          · have heqc : w = c :=
              isLocalMaxCrossing_eq_of_subset hb he hwloc hcloc (hweq.trans hcp.symm) hwi hwj
            exact hdisj c (List.mem_cons_self ..) (heqc ▸ hwproc)
        exact ⟨ch, hch_alive, le_rfl, le_rfl⟩
      have h2q : q + q = 2 * q := by omega
      rw [h2q] at hr_in1
      exact scanMultiplesM_deletes_target P q hq1 c (h₀ := 2) hk hkq alive hinv.size_eq
        hmid hsub hr_in1
    · exact hdel2 c₀ hc₀_tail k hk hkq hmin r hsub

/-- **Correctness of `RemoveNonShortestPeriods`** (`main.tex:850-871`):
a candidate survives `removeNonShortestPeriodsM cand` if and only if its declared period `p` is the
shortest period of `slice W r.i r.j`. -/
theorem removeNonShortestPeriodsM_ret {α : Type*} {W : List α} {b e : ℕ}
    (hb : 1 ≤ b) (hbe : b < e) (he : e ≤ W.length)
    (cand : Array (List Run))
    (hsz : cand.size = (e + 1 - b) / 2 + 1)
    (hcand0 : cand.getD 0 [] = [])
    (hcand : ∀ p, 1 ≤ p → p ≤ (e + 1 - b) / 2 →
      (cand.getD p []).Nodup ∧
      ∀ r : Run, r ∈ cand.getD p [] ↔ r.p = p ∧ IsLocalMaxCrossing W b e r) :
    let res := (removeNonShortestPeriodsM cand).ret
    res.size = (e + 1 - b) / 2 + 1 ∧
    res.getD 0 [] = [] ∧
    ∀ p, 1 ≤ p → p ≤ (e + 1 - b) / 2 →
      (res.getD p []).Nodup ∧
      ∀ r : Run, r ∈ res.getD p [] ↔
        r.p = p ∧ IsLocalMaxCrossing W b e r ∧ IsSmallestPeriod (slice W r.i r.j) r.p := by
  set P := (e + 1 - b) / 2
  have hP1 : 1 ≤ P := by omega
  have houter : ∀ q (hq1 : 1 ≤ q) (hqle : q ≤ P + 1) (alive : Array (List Run)),
      FilterInv W b e P q [] cand alive →
      (∀ p, 1 ≤ p → p ≤ P → ∀ r ∈ alive.getD p [],
        ∀ q' < q, 1 ≤ q' → q' < p → ¬ HasPeriod (slice W r.i r.j) q') →
      let res := (filterOuterLoopM P q hq1 alive).ret
      FilterInv W b e P (P + 1) [] cand res ∧
      (∀ p, 1 ≤ p → p ≤ P → ∀ r ∈ res.getD p [],
        ∀ q' < p, 1 ≤ q' → ¬ HasPeriod (slice W r.i r.j) q') := by
    intro q hq1 hqle alive
    fun_induction filterOuterLoopM P q hq1 alive with
    | case2 q hq1 alive hnle =>
      intro hinv hno
      have hqeq : q = P + 1 := by omega
      subst hqeq
      rw [TimeM.ret_pure]
      exact ⟨hinv, fun p hp1 hpP r hr q' hqp hq'1 => hno p hp1 hpP r hr q' (by omega) hq'1 hqp⟩
    | case1 q hq1 alive hle ih =>
      intro hinv hno
      rw [TimeM.ret_bind, TimeM.ret_bind]
      have hcs_sub : ∀ c ∈ alive.getD q [], c ∈ cand.getD q [] := fun c hc =>
        (hinv.sublist q (by omega)).subset hc
      have hcs_nd : (alive.getD q []).Nodup :=
        (hinv.sublist q (by omega)).nodup (hcand q hq1 hle).1
      obtain ⟨hinv1, hdel1⟩ := filterPeriodListM_spec hb he hq1 hle cand hcand [] (alive.getD q [])
        alive hcs_nd (fun _ _ => List.not_mem_nil) hcs_sub hinv
      have hinv1' : FilterInv W b e P (q + 1) [] cand
          (filterPeriodListM P q hq1 (alive.getD q []) alive).ret :=
        ⟨hinv1.size_eq, hinv1.sublist, fun p hp1 hpP r hr hnot => by
          obtain ⟨c, h1, h2, h3, h4, h5⟩ := hinv1.deleted_witness p hp1 hpP r hr hnot
          refine ⟨c, h1, h2, h3, h4, Or.inl ?_⟩
          rcases h5 with hlt | ⟨heq, _⟩ <;> omega⟩
      have hno' : ∀ p, 1 ≤ p → p ≤ P →
          ∀ r ∈ (filterPeriodListM P q hq1 (alive.getD q []) alive).ret.getD p [],
            ∀ q' < q + 1, 1 ≤ q' → q' < p → ¬ HasPeriod (slice W r.i r.j) q' := by
        intro p hp1 hpP r hr q' hq'lt hq'1 hq'p hper_q'
        have hsub_step := (filterPeriodListM_size_sublist_time P q hq1 (alive.getD q []) alive
          hinv.size_eq).2.1 p (by omega)
        have hr_prev : r ∈ alive.getD p [] := hsub_step.subset hr
        by_cases hq'eq : q' = q
        · subst q'
          have hr_cand : r ∈ cand.getD p [] := (hinv.sublist p (by omega)).subset hr_prev
          have ⟨hrp, hrloc⟩ := (hcand p hp1 hpP).2 r |>.mp hr_cand
          have hsmall_r : IsSmallestPeriod (slice W r.i r.j) q :=
            ⟨hper_q', fun q'' hper'' => by
              by_contra hlt
              exact hno p hp1 hpP r hr_prev q'' (by omega) hper''.pos (by omega) hper''⟩
          have hg_per : HasPeriod (slice W r.i r.j) (Nat.gcd q p) := by
            have hle_len : q + p ≤ (slice W r.i r.j).length := by
              rw [length_slice W (by have := hrloc.1; omega)
                (by have := hrloc.2.1; have := hrloc.2.2.1; omega)
                (by have := hrloc.2.2.2.1; omega)]
              have := hrloc.2.2.2.2.2.1; omega
            have hper_p : HasPeriod (slice W r.i r.j) p := hrp ▸ hrloc.2.2.2.2.2.2.1
            exact weak_periodicity_lemma hper_q' hper_p hle_len
          have hdvd : q ∣ p := by
            have hle1 : q ≤ Nat.gcd q p := hsmall_r.2 _ hg_per
            have hle2 : Nat.gcd q p ≤ q := Nat.gcd_le_left p (by omega)
            have hgq : Nat.gcd q p = q := le_antisymm hle2 hle1
            rw [← hgq]
            exact Nat.gcd_dvd_right q p
          rcases hdvd with ⟨k, hkp⟩
          have hk2 : 2 ≤ k := by nlinarith
          obtain ⟨i₀, j₀, hi₀, hj₀, hloc_q⟩ := exists_local_max_crossing_extending hb he
            hrloc.1 hrloc.2.1 hrloc.2.2.1 hrloc.2.2.2.1 hq1
            (by have := hrloc.2.2.2.2.2.1; omega) hper_q'
          have hbi₀ : b ≤ i₀ := hloc_q.1
          have hj₀e : j₀ ≤ e := hloc_q.2.2.2.1
          let cq : Run := ⟨i₀, j₀, q⟩
          have hcq_cand : cq ∈ cand.getD q [] := ((hcand q hq1 hle).2 cq).mpr ⟨rfl, hloc_q⟩
          have hcq_min : ∀ q'' < q, 1 ≤ q'' → ¬ HasPeriod (slice W cq.i cq.j) q'' := by
            intro q'' hlt'' h1'' hper''
            have hper_r'' : HasPeriod (slice W r.i r.j) q'' :=
              hasPeriod_subslice (by omega) hi₀
                (by have := hrloc.2.1; have := hrloc.2.2.1; omega) hj₀
                (by omega) hper'' (by have := hrloc.2.2.2.2.2.1; omega)
            exact hno p hp1 hpP r hr_prev q'' hlt'' h1'' (by omega) hper_r''
          have hcq_small : IsSmallestPeriod (slice W cq.i cq.j) cq.p :=
            ⟨hloc_q.2.2.2.2.2.2.1, fun q'' hper'' => by
              change q ≤ q''
              by_contra hlt; exact hcq_min q'' (by omega) hper''.pos hper''⟩
          have hcq_alive : cq ∈ alive.getD q [] :=
            filterInv_smallest_alive hb he
              (fun p' hp1' hpP' r' hr' => (hcand p' hp1' hpP').2 r' |>.mp hr')
              hinv hq1 hle hcq_cand hcq_small
          have hkp' : k * q = p := by rw [Nat.mul_comm]; exact hkp.symm
          rw [← hkp'] at hr
          exact hdel1 cq hcq_alive k hk2 (by omega) hcq_min r ⟨hi₀, hj₀⟩ hr
        · exact hno p hp1 hpP r hr_prev q' (by omega) hq'1 hq'p hper_q'
      exact ih _ (by omega) hinv1' hno'
  have hinit_inv : FilterInv W b e P 1 [] cand cand :=
    ⟨hsz, fun _ _ => List.Sublist.refl _, fun _ _ _ _ hr hnot => (hnot hr).elim⟩
  have hinit_no : ∀ p, 1 ≤ p → p ≤ P → ∀ r ∈ cand.getD p [],
      ∀ q' < 1, 1 ≤ q' → q' < p → ¬ HasPeriod (slice W r.i r.j) q' := fun _ _ _ _ _ _ h1 h2 => by
    omega
  obtain ⟨hfin_inv, hfin_no⟩ := houter 1 le_rfl (by omega) cand hinit_inv hinit_no
  have hrem_eq : removeNonShortestPeriodsM cand = filterOuterLoopM P 1 le_rfl cand := by
    unfold removeNonShortestPeriodsM
    have hnot : ¬ cand.size ≤ 1 := by omega
    simp only [hnot, ↓reduceIte, show cand.size - 1 = P by omega]
  rw [hrem_eq]
  refine ⟨hfin_inv.size_eq, ?_, fun p hp1 hpP => ?_⟩
  · have hsub0 := hfin_inv.sublist 0 (by omega)
    rw [hcand0] at hsub0
    exact List.eq_nil_of_sublist_nil hsub0
  · refine ⟨(hfin_inv.sublist p (by omega)).nodup (hcand p hp1 hpP).1, fun r => ?_⟩
    constructor
    · intro hr
      have hr_cand := (hfin_inv.sublist p (by omega)).subset hr
      obtain ⟨hrp, hrloc⟩ := (hcand p hp1 hpP).2 r |>.mp hr_cand
      refine ⟨hrp, hrloc, hrloc.2.2.2.2.2.2.1, fun q' hper' => ?_⟩
      by_contra hlt
      exact hfin_no p hp1 hpP r hr q' (by omega) hper'.pos hper'
    · rintro ⟨hrp, hrloc, hsmall⟩
      have hr_cand : r ∈ cand.getD p [] := ((hcand p hp1 hpP).2 r).mpr ⟨hrp, hrloc⟩
      exact filterInv_smallest_alive hb he
        (fun p' hp1' hpP' r' hr' => (hcand p' hp1' hpP').2 r' |>.mp hr')
        hfin_inv hp1 hpP hr_cand hsmall

/-! ### Global maximality test & Algorithm 2 (`alg:ml-runs`, `main.tex:798-842`) -/

/-- Test global left and right maximality of a candidate `r = ⟨i, j, p⟩` in `w[1..n]` using at most
`2` equality queries (`main.tex:814`). -/
private def testGlobalMaxM (n : ℕ) (r : Run) : FreeM (EqStepOp n) Bool :=
  (if h : 1 < r.i ∧ r.i - 2 + r.p < n then
      askEqStep ⟨r.i - 2, by omega⟩ ⟨r.i - 2 + r.p, h.2⟩ >>= fun eq => pure (!eq)
    else
      tickStep >>= fun _ => pure true) >>= fun leftOk =>
  (if h : r.j < n ∧ r.p ≤ r.j then
      askEqStep ⟨r.j, h.1⟩ ⟨r.j - r.p, by omega⟩ >>= fun eq => pure (!eq)
    else
      tickStep >>= fun _ => pure true) >>= fun rightOk =>
  pure (leftOk && rightOk)

private theorem testGlobalMaxM_ramStepCount (n : ℕ) {α : Type*} [DecidableEq α] (w : Fin n → α)
    (r : Run) : ramStepCount w (testGlobalMaxM n r) = 2 := by
  unfold testGlobalMaxM
  rw [ramStepCount_bind]
  have h1 : ramStepCount w
      (if h : 1 < r.i ∧ r.i - 2 + r.p < n then
          askEqStep ⟨r.i - 2, by omega⟩ ⟨r.i - 2 + r.p, h.2⟩ >>= fun eq => pure (!eq)
        else tickStep >>= fun _ => pure true) = 1 := by
    split_ifs
    · simp only [ramStepCount_bind, ramStepCount_askEqStep, ramStepCount_pure, Nat.add_zero]
    · simp only [ramStepCount_bind, ramStepCount_tickStep, ramStepCount_pure, Nat.add_zero]
  have h2 : ∀ b : Bool, ramStepCount w
      ((if h : r.j < n ∧ r.p ≤ r.j then
          askEqStep ⟨r.j, h.1⟩ ⟨r.j - r.p, by omega⟩ >>= fun eq => pure (!eq)
        else tickStep >>= fun _ => pure true) >>= fun rightOk => pure (b && rightOk)) = 1 := by
    intro b
    rw [ramStepCount_bind]
    split_ifs
    · simp only [ramStepCount_bind, ramStepCount_askEqStep, ramStepCount_pure, Nat.add_zero]
    · simp only [ramStepCount_bind, ramStepCount_tickStep, ramStepCount_pure, Nat.add_zero]
  rw [h1, h2]

private theorem testGlobalMaxM_eval {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    {b e : ℕ} (hb : 1 ≤ b) (hen : e ≤ n) {r : Run}
    (hloc : IsLocalMaxCrossing (List.ofFn w) b e r)
    (hsmall : IsSmallestPeriod (slice (List.ofFn w) r.i r.j) r.p) :
    (testGlobalMaxM n r).eval (eqStepOracle w) = true ↔ IsRun (List.ofFn w) r := by
  rcases hloc with ⟨hbi, him, hmj, hje, hp1, h2p, _, _, _⟩
  unfold testGlobalMaxM
  simp only [FreeM.eval_bind, FreeM.eval_pure, Bool.and_eq_true]
  rw [isRun_iff]
  have hWlen : (List.ofFn w).length = n := List.length_ofFn
  have hL : ((if h : 1 < r.i ∧ r.i - 2 + r.p < n then
        askEqStep ⟨r.i - 2, by omega⟩ ⟨r.i - 2 + r.p, h.2⟩ >>= fun eq => pure (!eq)
      else tickStep >>= fun _ => pure true).eval (eqStepOracle w) = true) ↔
      (r.i = 1 ∨ ∀ (h1 : r.i - 2 < (List.ofFn w).length)
        (h2 : r.i - 2 + r.p < (List.ofFn w).length),
        (List.ofFn w)[r.i - 2]'h1 ≠ (List.ofFn w)[r.i - 2 + r.p]'h2) := by
    split_ifs with hcond
    · simp only [FreeM.eval_bind, eval_askEqStep, FreeM.eval_pure,
        Bool.not_eq_true', decide_eq_false_iff_not, List.getElem_ofFn]
      constructor
      · intro hne; exact Or.inr fun _ _ => hne
      · rintro (h | h)
        · omega
        · exact h (by omega) (by omega)
    · simp only [FreeM.eval_bind, FreeM.eval_pure, true_iff]
      exact Or.inl (by omega)
  have hR : ((if h : r.j < n ∧ r.p ≤ r.j then
        askEqStep ⟨r.j, h.1⟩ ⟨r.j - r.p, by omega⟩ >>= fun eq => pure (!eq)
      else tickStep >>= fun _ => pure true).eval (eqStepOracle w) = true) ↔
      (r.j = (List.ofFn w).length ∨
        ∀ (h1 : r.j < (List.ofFn w).length) (h2 : r.j - r.p < (List.ofFn w).length),
          (List.ofFn w)[r.j]'h1 ≠ (List.ofFn w)[r.j - r.p]'h2) := by
    split_ifs with hcond
    · simp only [FreeM.eval_bind, eval_askEqStep, FreeM.eval_pure,
        Bool.not_eq_true', decide_eq_false_iff_not, List.getElem_ofFn]
      constructor
      · intro hne; exact Or.inr fun _ _ => hne
      · rintro (h | h)
        · omega
        · exact h (by omega) (by omega)
    · simp only [FreeM.eval_bind, FreeM.eval_pure, true_iff]
      exact Or.inl (by omega)
  rw [hL, hR]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨by omega, by omega, by omega, h2p, hsmall, hl, hr⟩
  · rintro ⟨_, _, _, _, _, hl, hr⟩
    exact ⟨hl, hr⟩

/-- Filter a fixed-period candidate list by the global maximality test. -/
private def globalMaxFilterListM (n : ℕ) : List Run → FreeM (EqStepOp n) (List Run)
  | [] => pure []
  | r :: rs =>
    testGlobalMaxM n r >>= fun ok =>
      globalMaxFilterListM n rs >>= fun rest =>
        pure (if ok then r :: rest else rest)

private theorem globalMaxFilterListM_spec {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (rs : List Run) :
    ((globalMaxFilterListM n rs).eval (eqStepOracle w)).Sublist rs ∧
    (∀ r, r ∈ (globalMaxFilterListM n rs).eval (eqStepOracle w) ↔
      r ∈ rs ∧ (testGlobalMaxM n r).eval (eqStepOracle w) = true) ∧
    ramStepCount w (globalMaxFilterListM n rs) = 2 * rs.length := by
  induction rs with
  | nil =>
    simp [globalMaxFilterListM, ramStepCount_pure]
  | cons r rs ih =>
    unfold globalMaxFilterListM
    simp only [FreeM.eval_bind, FreeM.eval_pure, ramStepCount_bind, testGlobalMaxM_ramStepCount,
      ramStepCount_pure, Nat.add_zero, List.length_cons]
    obtain ⟨hsub, hmem, hram⟩ := ih
    refine ⟨?_, fun x => ?_, by omega⟩
    · split_ifs
      · exact hsub.cons_cons r
      · exact hsub.cons r
    · split_ifs with hok
      · simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨hx, hok'⟩)
          · exact ⟨Or.inl rfl, hok⟩
          · exact ⟨Or.inr hx, hok'⟩
        · rintro ⟨rfl | hx, hok'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hok'⟩
      · simp only [List.mem_cons, hmem]
        constructor
        · rintro ⟨hx, hok'⟩; exact ⟨Or.inr hx, hok'⟩
        · rintro ⟨rfl | hx, hok'⟩
          · exact (hok hok').elim
          · exact ⟨hx, hok'⟩

/-- Loop `p = 1..P` applying global maximality checks to all surviving candidates
(`main.tex:812-818`). -/
private def globalMaxFilterLoopM (n P p : ℕ) (arr : Array (List Run)) :
    FreeM (EqStepOp n) (List Run) :=
  if p ≤ P then
    tickStep >>= fun _ =>
      globalMaxFilterListM n (arr.getD p []) >>= fun cur =>
        globalMaxFilterLoopM n P (p + 1) arr >>= fun rest =>
          pure (cur ++ rest)
  else
    pure []
termination_by P + 1 - p

private theorem globalMaxFilterLoopM_spec {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (P p : ℕ) (arr : Array (List Run))
    (hp1 : 1 ≤ p) (hnd : ∀ k, p ≤ k → k ≤ P → (arr.getD k []).Nodup)
    (hlen2 : ∀ k, p ≤ k → k ≤ P → (arr.getD k []).length ≤ 2)
    (hper : ∀ k, p ≤ k → k ≤ P → ∀ r ∈ arr.getD k [], r.p = k) :
    ((globalMaxFilterLoopM n P p arr).eval (eqStepOracle w)).Nodup ∧
    (∀ r, r ∈ (globalMaxFilterLoopM n P p arr).eval (eqStepOracle w) ↔
      ∃ k, p ≤ k ∧ k ≤ P ∧ r ∈ arr.getD k [] ∧
        (testGlobalMaxM n r).eval (eqStepOracle w) = true) ∧
    ramStepCount w (globalMaxFilterLoopM n P p arr) ≤ 5 * (P + 1 - p) := by
  fun_induction globalMaxFilterLoopM n P p arr with
  | case2 p hnle =>
    simp only [FreeM.eval_pure, List.nodup_nil, List.not_mem_nil, false_iff, not_exists, not_and,
      ramStepCount_pure, Nat.zero_le, true_and, and_true]
    exact fun _ k hk1 hk2 => by omega
  | case1 p hle ih =>
    simp only [FreeM.eval_bind, FreeM.eval_pure, ramStepCount_bind, ramStepCount_tickStep,
      ramStepCount_pure, Nat.add_zero]
    obtain ⟨hsub_cur, hmem_cur, hram_cur⟩ := globalMaxFilterListM_spec w (arr.getD p [])
    obtain ⟨hnd_rest, hmem_rest, hram_rest⟩ := ih (by omega)
      (fun k hk1 hk2 => hnd k (by omega) hk2)
      (fun k hk1 hk2 => hlen2 k (by omega) hk2)
      (fun k hk1 hk2 => hper k (by omega) hk2)
    have hnd_cur : ((globalMaxFilterListM n (arr.getD p [])).eval (eqStepOracle w)).Nodup :=
      hsub_cur.nodup (hnd p le_rfl hle)
    refine ⟨?_, fun r => ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd_cur, hnd_rest, fun x hx1 y hy2 heq => ?_⟩
      subst heq
      have hx_in := (hmem_cur x).mp hx1 |>.1
      obtain ⟨k, hk1, hk2, hx_k, _⟩ := (hmem_rest x).mp hy2
      have h1 := hper p le_rfl hle x hx_in
      have h2 := hper k (by omega) hk2 x hx_k
      omega
    · rw [List.mem_append, hmem_cur, hmem_rest]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨k, hk1, hk2, h3, h4⟩)
        · exact ⟨p, le_rfl, hle, h1, h2⟩
        · exact ⟨k, by omega, hk2, h3, h4⟩
      · rintro ⟨k, hk1, hk2, h3, h4⟩
        by_cases hkp : k = p
        · subst hkp; exact Or.inl ⟨h3, h4⟩
        · exact Or.inr ⟨k, by omega, hk2, h3, h4⟩
    · have hlenp := hlen2 p le_rfl hle
      omega

/-- Recursive procedure `Process(b, e)` of Algorithm 2 (`main.tex:806-821`). -/
def mlProcessM (n b e : ℕ) (hb : 1 ≤ b) (hen : e ≤ n) : FreeM (EqStepOp n) (List Run) :=
  if hbe : b < e then
    let m := (b + e) / 2
    let P := (e + 1 - b) / 2
    mlCrossingCandidatesM n b e hb hbe hen >>= fun cand =>
    liftTimeM (removeNonShortestPeriodsM cand) >>= fun filtered =>
    globalMaxFilterLoopM n P 1 filtered >>= fun localRuns =>
    mlProcessM n b m hb (by omega) >>= fun leftRuns =>
    mlProcessM n (m + 1) e (by omega) hen >>= fun rightRuns =>
    pure (localRuns ++ leftRuns ++ rightRuns)
  else
    tickStep >>= fun _ => pure []
termination_by e - b

/-- **Algorithm 2 (`alg:ml-runs`)** (`main.tex:798-842`): reports all runs of `w : Fin n → α` over
an arbitrary unordered alphabet in `O(n log n)` time using equality comparisons only. -/
def mlRunsM (n : ℕ) : FreeM (EqStepOp n) (List Run) :=
  if 1 ≤ n then mlProcessM n 1 n le_rfl le_rfl else pure []

/-! ### Correctness and `O(n log n)` proof of Algorithm 2 (`main.tex:882-939`) -/

private theorem mlProcessM_spec {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (b e : ℕ) (hb : 1 ≤ b) (hen : e ≤ n) (hle : b ≤ e) :
    let res := (mlProcessM n b e hb hen).eval (eqStepOracle w)
    res.Nodup ∧
    (∀ r : Run, r ∈ res ↔ IsRun (List.ofFn w) r ∧ b ≤ r.i ∧ r.j ≤ e) ∧
    ramStepCount w (mlProcessM n b e hb hen) ≤
      37 * (e + 1 - b) * (Nat.clog 2 (e + 1 - b) + 1) := by
  fun_induction mlProcessM n b e hb hen with
  | case2 b e hb hen hnbe =>
    simp only [FreeM.eval_bind, FreeM.eval_pure, List.nodup_nil, List.not_mem_nil, false_iff,
      ramStepCount_bind, ramStepCount_tickStep, ramStepCount_pure, Nat.add_zero, true_and]
    refine ⟨fun r ⟨hr, hbi, hje⟩ => ?_, ?_⟩
    · have := hr.two_mul_p_le; have := hr.period_pos; omega
    · have hlen1 : e + 1 - b = 1 := by omega
      rw [hlen1]; simp
  | case1 b e hb hen hbe m P ihL ihR =>
    simp only [FreeM.eval_bind, FreeM.eval_pure, ramStepCount_bind, ramStepCount_pure,
      Nat.add_zero]
    have hWlen : (List.ofFn w).length = n := List.length_ofFn
    obtain ⟨hcand_sz, hcand0, hcand_p, hcand_ram, _⟩ :=
      lem_ml_crossing_representation w hb hbe hen
    set cand := (mlCrossingCandidatesM n b e hb hbe hen).eval (eqStepOracle w)
    have hcand0_getD : cand.getD 0 [] = [] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hcand0
    have hcand_p_getD : ∀ p, 1 ≤ p → p ≤ P →
        (cand.getD p []).Nodup ∧ (cand.getD p []).length ≤ 2 ∧
        ∀ r : Run, r ∈ cand.getD p [] ↔ r.p = p ∧ IsLocalMaxCrossing (List.ofFn w) b e r := by
      intro p hp1 hpP
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hcand_p p hp1 hpP
    have hcand_len2 : ∀ k < cand.size, (cand.getD k []).length ≤ 2 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rw [hcand0_getD]; exact Nat.zero_le _
      · exact (hcand_p_getD k (by omega) (by omega)).2.1
    have hrem_time := removeNonShortestPeriodsM_time_le cand hcand_len2
    obtain ⟨hfilt_sz, hfilt0, hfilt_p⟩ := removeNonShortestPeriodsM_ret hb hbe (by omega) cand
      hcand_sz hcand0_getD (fun p hp1 hpP => ⟨(hcand_p_getD p hp1 hpP).1,
        (hcand_p_getD p hp1 hpP).2.2⟩)
    set filtered := (removeNonShortestPeriodsM cand).ret
    have hfilt_eval : (liftTimeM (removeNonShortestPeriodsM cand)).eval (eqStepOracle w) =
        filtered := eval_liftTimeM w _
    have hfilt_ram : ramStepCount w (liftTimeM (removeNonShortestPeriodsM cand)) =
        (removeNonShortestPeriodsM cand).time := ramStepCount_liftTimeM w _
    rw [hfilt_eval, hfilt_ram]
    have hfilt_len2 : ∀ k, 1 ≤ k → k ≤ P → (filtered.getD k []).length ≤ 2 := by
      intro k hk1 hkP
      have hcard : (filtered.getD k []).toFinset.card ≤ (cand.getD k []).toFinset.card :=
        Finset.card_le_card fun x hx => by
          rw [List.mem_toFinset] at hx ⊢
          have h1 := ((hfilt_p k hk1 hkP).2 x).mp hx
          exact ((hcand_p_getD k hk1 hkP).2.2 x).mpr ⟨h1.1, h1.2.1⟩
      rw [List.toFinset_card_of_nodup (hfilt_p k hk1 hkP).1,
        List.toFinset_card_of_nodup (hcand_p_getD k hk1 hkP).1] at hcard
      exact hcard.trans (hcand_p_getD k hk1 hkP).2.1
    obtain ⟨hloc_nd, hloc_mem, hloc_ram⟩ := globalMaxFilterLoopM_spec w P 1 filtered le_rfl
      (fun k hk1 hkP => (hfilt_p k hk1 hkP).1)
      hfilt_len2
      (fun k hk1 hkP r hr => ((hfilt_p k hk1 hkP).2 r).mp hr |>.1)
    have hloc_iff : ∀ r, r ∈ (globalMaxFilterLoopM n P 1 filtered).eval (eqStepOracle w) ↔
        IsRun (List.ofFn w) r ∧ b ≤ r.i ∧ r.i ≤ m ∧ m < r.j ∧ r.j ≤ e := by
      intro r
      rw [hloc_mem]
      constructor
      · rintro ⟨k, hk1, hkP, hr_in, hok⟩
        obtain ⟨hrp, hrloc, hrsmall⟩ := ((hfilt_p k hk1 hkP).2 r).mp hr_in
        have hrun := (testGlobalMaxM_eval w hb hen hrloc hrsmall).mp hok
        exact ⟨hrun, hrloc.1, hrloc.2.1, hrloc.2.2.1, hrloc.2.2.2.1⟩
      · rintro ⟨hrun, hbi, him, hmj, hje⟩
        have h2p := hrun.two_mul_p_le
        have hp1 := hrun.period_pos
        have hloc_r : IsLocalMaxCrossing (List.ofFn w) b e r := by
          refine ⟨hbi, him, hmj, hje, hp1, h2p, hrun.hasPeriod, ?_, ?_⟩
          · by_cases hi : r.i = b
            · exact Or.inl hi
            · right; rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega)]
              have := hrun.left_maximal (by omega)
              convert this using 2
          · by_cases hj : r.j = e
            · exact Or.inl hj
            · right; rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega)]
              intro heq
              apply hrun.right_maximal (by omega)
              convert heq.symm using 2 <;> omega
        have hp_le : r.p ≤ P := isLocalMaxCrossing_period_le hloc_r
        have hr_in : r ∈ filtered.getD r.p [] :=
          ((hfilt_p r.p hp1 hp_le).2 r).mpr ⟨rfl, hloc_r, hrun.smallestPeriod⟩
        have hok := (testGlobalMaxM_eval w hb hen hloc_r hrun.smallestPeriod).mpr hrun
        exact ⟨r.p, hp1, hp_le, hr_in, hok⟩
    obtain ⟨hL_nd, hL_mem, hL_ram⟩ := ihL (by omega)
    obtain ⟨hR_nd, hR_mem, hR_ram⟩ := ihR (by omega)
    set locR := (globalMaxFilterLoopM n P 1 filtered).eval (eqStepOracle w)
    set leftR := (mlProcessM n b m hb (by omega)).eval (eqStepOracle w)
    set rightR := (mlProcessM n (m + 1) e (by omega) hen).eval (eqStepOracle w)
    refine ⟨?_, fun r => ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hloc_nd, hL_nd, fun x hx y hy heq => ?_⟩, hR_nd, fun x hx y hy heq => ?_⟩
      · subst heq
        have h1 := (hloc_iff x).mp hx
        have h2 := (hL_mem x).mp hy
        omega
      · subst heq
        have h2 := (hR_mem x).mp hy
        rcases List.mem_append.mp hx with hx1 | hx2
        · have h1 := (hloc_iff x).mp hx1; omega
        · have h1 := (hL_mem x).mp hx2
          have := h1.1.i_le_j; omega
    · simp only [List.mem_append, hloc_iff, hL_mem, hR_mem]
      constructor
      · rintro ((⟨hrun, hbi, _, _, hje⟩ | ⟨hrun, hbi, hjm⟩) | ⟨hrun, hmi, hje⟩)
        · exact ⟨hrun, hbi, hje⟩
        · exact ⟨hrun, hbi, by omega⟩
        · exact ⟨hrun, by omega, hje⟩
      · rintro ⟨hrun, hbi, hje⟩
        by_cases hjm : r.j ≤ m
        · exact Or.inl (Or.inr ⟨hrun, hbi, hjm⟩)
        · by_cases him : r.i ≤ m
          · exact Or.inl (Or.inl ⟨hrun, hbi, him, by omega, hje⟩)
          · exact Or.inr ⟨hrun, by omega, hje⟩
    · set L := e + 1 - b
      have hL2 : 2 ≤ L := by omega
      have hu_eq : m + 1 - b = (L + 1) / 2 := by omega
      have hv_eq : e + 1 - (m + 1) = L / 2 := by omega
      have hclog_step : Nat.clog 2 ((L + 1) / 2) + 1 = Nat.clog 2 L := by
        have h := Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < L)
        rw [show L + 2 - 1 = L + 1 by omega] at h
        exact h.symm
      have hclog_v : Nat.clog 2 (L / 2) + 1 ≤ Nat.clog 2 L := by
        have hmono : Nat.clog 2 (L / 2) ≤ Nat.clog 2 ((L + 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        omega
      rw [hu_eq] at hL_ram
      rw [hv_eq] at hR_ram
      have hL_bound : 37 * ((L + 1) / 2) * (Nat.clog 2 ((L + 1) / 2) + 1) =
          37 * ((L + 1) / 2) * Nat.clog 2 L := by rw [hclog_step]
      have hR_bound : 37 * (L / 2) * (Nat.clog 2 (L / 2) + 1) ≤
          37 * (L / 2) * Nat.clog 2 L := Nat.mul_le_mul_left _ hclog_v
      have hsum_uv : 37 * ((L + 1) / 2) * Nat.clog 2 L + 37 * (L / 2) * Nat.clog 2 L =
          37 * L * Nat.clog 2 L := by
        have huv : (L + 1) / 2 + L / 2 = L := by omega
        calc
          37 * ((L + 1) / 2) * Nat.clog 2 L + 37 * (L / 2) * Nat.clog 2 L
            = 37 * ((L + 1) / 2 + L / 2) * Nat.clog 2 L := by
                rw [Nat.mul_add, Nat.add_mul]
          _ = 37 * L * Nat.clog 2 L := by rw [huv]
      have hlocal_le : ramStepCount w (mlCrossingCandidatesM n b e hb hbe hen) +
          (removeNonShortestPeriodsM cand).time +
          ramStepCount w (globalMaxFilterLoopM n P 1 filtered) ≤ 37 * L := by
        have hP_le : P ≤ L / 2 := by omega
        omega
      have htot : 37 * L + 37 * L * Nat.clog 2 L = 37 * L * (Nat.clog 2 L + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      omega

/-- **Lemma `lem:ml-filter-sound`** (`main.tex:882-898`): every triple output by Algorithm 2
(`mlRunsM`) is a run of `w`. -/
theorem lem_ml_filter_sound {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    {r : Run} (hr : r ∈ (mlRunsM n).eval (eqStepOracle w)) :
    IsRun (List.ofFn w) r := by
  unfold mlRunsM at hr
  split_ifs at hr with hn
  · exact ((mlProcessM_spec w 1 n le_rfl le_rfl hn).2.1 r).mp hr |>.1
  · simp at hr

/-- **Lemma `lem:ml-filter-complete`** (`main.tex:900-911`): every run of `w` is output by
Algorithm 2 (`mlRunsM`). -/
theorem lem_ml_filter_complete {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    {r : Run} (hr : IsRun (List.ofFn w) r) :
    r ∈ (mlRunsM n).eval (eqStepOracle w) := by
  have h1 := hr.i_pos
  have h2 := hr.i_le_j
  have h3 := hr.j_le_length
  rw [List.length_ofFn] at h3
  have hn : 1 ≤ n := by omega
  unfold mlRunsM
  simp only [hn, ↓reduceIte]
  exact ((mlProcessM_spec w 1 n le_rfl le_rfl hn).2.1 r).mpr ⟨hr, h1, h3⟩

/-- **Lemma `lem:ml-no-duplicates`** (`main.tex:913-922`): no run is output more than once by
Algorithm 2 (`mlRunsM`). -/
theorem lem_ml_no_duplicates {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    ((mlRunsM n).eval (eqStepOracle w)).Nodup := by
  unfold mlRunsM
  split_ifs with hn
  · exact (mlProcessM_spec w 1 n le_rfl le_rfl hn).1
  · simp

/-- **Theorem `theo:ml-runs-unordered`** (`main.tex:924-935`): Algorithm 2 reports all runs of a
string of length `n` over an arbitrary unordered alphabet without duplicates in
`O(n log n)` (`≤ 37 * n * (Nat.clog 2 n + 1)`) RAM steps using equality comparisons only. -/
theorem theo_ml_runs_unordered {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    ((mlRunsM n).eval (eqStepOracle w)).Nodup ∧
    (∀ r, r ∈ (mlRunsM n).eval (eqStepOracle w) ↔ r ∈ runs (List.ofFn w)) ∧
    ramStepCount w (mlRunsM n) ≤ 37 * n * (Nat.clog 2 n + 1) ∧
    eqQueryCount w (mlRunsM n) ≤ 37 * n * (Nat.clog 2 n + 1) := by
  have hram : ramStepCount w (mlRunsM n) ≤ 37 * n * (Nat.clog 2 n + 1) := by
    unfold mlRunsM
    split_ifs with hn
    · have h := (mlProcessM_spec w 1 n le_rfl le_rfl hn).2.2
      simpa only [Nat.add_sub_cancel] using h
    · rw [ramStepCount_pure]; exact Nat.zero_le _
  refine ⟨lem_ml_no_duplicates w, fun r => ?_, hram,
    (eqQueryCount_le_ramStepCount w (mlRunsM n)).trans hram⟩
  rw [mem_runs_iff]
  exact ⟨lem_ml_filter_sound w, lem_ml_filter_complete w⟩

/-- **Equality-comparison `O(n log n)` algorithm for all `CC(w, k)`** (`main.tex:938`):
combines Algorithm 2 (`mlRunsM`) with Algorithm 1 (`computeCrossingFromRunsM`). -/
def computeCrossingUnorderedM (n : ℕ) : FreeM (EqStepOp n) (Array ℕ) :=
  mlRunsM n >>= fun rs => liftTimeM (computeCrossingFromRunsM n rs)

/-- **Consequence of Theorems `theo:ml-runs-unordered` and `theo:C_from_runs`** (`main.tex:938`):
all values `CC(w, 1), ..., CC(w, n)` over a general unordered alphabet are computed in `O(n log n)`
(`≤ 37 * n * (Nat.clog 2 n + 1) + 5 * n + 1`) RAM steps using equality comparisons only. -/
theorem theo_C_general_unordered {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α) :
    ((computeCrossingUnorderedM n).eval (eqStepOracle w)).toList =
      allCrossingCounts (List.ofFn w) ∧
    ramStepCount w (computeCrossingUnorderedM n) ≤ 37 * n * (Nat.clog 2 n + 1) + 5 * n + 1 ∧
    eqQueryCount w (computeCrossingUnorderedM n) ≤ 37 * n * (Nat.clog 2 n + 1) := by
  obtain ⟨hnd, hmem, hram_runs, heq_runs⟩ := theo_ml_runs_unordered w
  unfold computeCrossingUnorderedM
  rw [FreeM.eval_bind, eval_liftTimeM, ramStepCount_bind, ramStepCount_liftTimeM,
    eqQueryCount_bind, eqQueryCount_liftTimeM, Nat.add_zero]
  have hlen : (List.ofFn w).length = n := List.length_ofFn
  have hret := computeCrossingFromRunsM_ret (List.ofFn w)
    ((mlRunsM n).eval (eqStepOracle w)) hnd hmem
  have htime := computeCrossingFromRunsM_time_le (List.ofFn w)
    ((mlRunsM n).eval (eqStepOracle w)) hnd hmem
  rw [hlen] at hret htime
  exact ⟨hret, by omega, heq_runs⟩

end Papers.arxiv_2506_22728
