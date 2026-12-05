module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, Brittany Ohlinger,
   Jennifer Wilson, "Sequential Apportionment from Stationary Divisor Methods", arXiv:2512.20686
   (v2), https://arxiv.org/abs/2512.20686. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20686.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Properties of Stationary Divisor Sequential Apportionment

This module formalizes Section 2 of `arXiv:2512.20686v2`:
1. The exact shift correspondence between Adams' method (`c = 0`) and D'Hondt's
   method (`c = 1`) (`seqApport_adams_add`).
2. Relative large-party bias across cut points (`favorsLargeParties_stationary`)
   and lexicographical monotonicity of finite and infinite apportionment sequences
   in the cut point (`seqApportPrefix_antitone_cutPoint`, `seqApport_antitone_cutPoint`).
3. Weak proportionality of arbitrary divisor methods (`isDivisorApportionment_mul_period_iff`),
   the equivalence with sequential stationary divisor counts
   (`seqApportCount_isDivisorApportionment`), and exact periodicity with minimal period
   `P = (∑ i, p i) / gcd p` for positive integer vote totals (`seqApport_periodic`,
   `seqApport_minimalPeriod`).
4. Non-periodicity whenever some ratio `p i / p j` is irrational
   (`not_periodic_of_irrational_ratio`).

## Main declarations
* `Papers.«arxiv-2512.20686».seqApport_adams_lt`: first `n` seats under Adams (`c = 0`).
* `Papers.«arxiv-2512.20686».seqApport_adams_add`: Adams shifts D'Hondt by `n` steps.
* `Papers.«arxiv-2512.20686».favorsLargeParties_stationary`: larger `c` favors large parties.
* `Papers.«arxiv-2512.20686».seqApportPrefix_antitone_cutPoint`: prefix lex monotonicity in `c`.
* `Papers.«arxiv-2512.20686».seqApport_antitone_cutPoint`: infinite sequence lex monotonicity.
* `Papers.«arxiv-2512.20686».seqApportCount_isDivisorApportionment`: divisor characterization.
* `Papers.«arxiv-2512.20686».isDivisorApportionment_mul_period_iff`: weak proportionality.
* `Papers.«arxiv-2512.20686».seqApport_periodic`: periodicity with period `P`.
* `Papers.«arxiv-2512.20686».seqApport_minimalPeriod`: `P` divides every positive period.
* `Papers.«arxiv-2512.20686».not_periodic_of_irrational_ratio`: irrational vote ratios are
  never periodic.

## Source correspondence
* `jones-wilson-arxiv2.tex`, Section 2:
  Theorem 1, Corollary 1, Proposition 1, Proposition 2, Proposition 3, Theorem 2, and
  Proposition 4.
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Adams vs. D'Hondt Shift Correspondence (Theorem `jeff_adams`) -/

private lemma stationaryWinner_adams_init {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp_anti : Antitone p) (t : ℕ) (ht : t < n) :
    stationaryWinner p 0 (fun i : Fin n ↦ if i.1 < t then 1 else 0) = ⟨t, ht⟩ := by
  rw [stationaryWinner_eq_iff le_rfl]
  intro j hj
  have hwt : ((if (⟨t, ht⟩ : Fin n).1 < t then (1 : ℕ) else 0 : ℕ) : ℝ) + 0 = 0 := by
    simp
  by_cases hjt : j.1 < t
  · have hjp : ((if j.1 < t then (1 : ℕ) else 0 : ℕ) : ℝ) + 0 ≠ 0 := by simp [hjt]
    exact stationaryBeats_of_zero_pos hwt hjp
  · have hjz : ((if j.1 < t then (1 : ℕ) else 0 : ℕ) : ℝ) + 0 = 0 := by simp [hjt]
    rw [stationaryBeats_zero_zero_iff hp_anti hwt hjz]
    exact Fin.mk_lt_mk.mpr (lt_of_le_of_ne (not_lt.mp hjt) (fun h ↦ hj (Fin.ext h.symm)))

/-- Under Adams' method (`c = 0`), the first `k ≤ n` seat counts are `1` for parties `< k`
and `0` for parties `≥ k`. -/
lemma seqApportCount_adams_init {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp_anti : Antitone p)
    {k : ℕ} (hk : k ≤ n) (i : Fin n) :
    seqApportCount p 0 k i = if i.1 < k then 1 else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_le hk
    have hcnt : seqApportCount p 0 k = fun j : Fin n ↦ if j.1 < k then 1 else 0 :=
      funext (ih hk'.le)
    have hwin : seqApport p 0 k = ⟨k, hk'⟩ := by
      rw [seqApport_def, hcnt]
      exact stationaryWinner_adams_init hp_anti k hk'
    rw [seqApportCount_succ_apply, hwin, ih hk'.le i]
    by_cases hik : i.1 < k
    · have hne : i ≠ ⟨k, hk'⟩ := fun h ↦ by subst h; simp at hik
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp [hik, Nat.lt_succ_of_lt hik]
    · by_cases hieq : i = ⟨k, hk'⟩
      · subst hieq; simp
      · have hgt : k < i.1 := lt_of_le_of_ne (not_lt.mp hik)
          (fun h ↦ hieq (Fin.ext h.symm))
        have hnlt : ¬ i.1 < k + 1 := by omega
        simp [hik, hieq, hnlt]

/-- Under Adams' method (`c = 0`), the `k`-th seat for `k < n` goes to party `k`. -/
theorem seqApport_adams_lt {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp_anti : Antitone p)
    {k : ℕ} (hk : k < n) :
    seqApport p 0 k = ⟨k, hk⟩ := by
  have hcnt : seqApportCount p 0 k = fun j : Fin n ↦ if j.1 < k then 1 else 0 :=
    funext (seqApportCount_adams_init hp_anti hk.le)
  rw [seqApport_def, hcnt]
  exact stationaryWinner_adams_init hp_anti k hk

/-- After `n` seats under Adams' method (`c = 0`), every party has received `1` seat. -/
theorem seqApportCount_adams_eq {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp_anti : Antitone p) :
    seqApportCount p 0 n = fun _ ↦ 1 := by
  ext i
  rw [seqApportCount_adams_init hp_anti le_rfl i, ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]

private lemma stationaryWinner_adams_shift {n : ℕ} [NeZero n] (p : Fin n → ℝ)
    (a : Fin n → ℕ) :
    stationaryWinner p 0 (fun i ↦ a i + 1) = stationaryWinner p 1 a := by
  rw [stationaryWinner_eq_iff le_rfl]
  intro j hj
  have hwin := stationaryBeats_of_stationaryWinner zero_le_one (p := p) (a := a) hj
  set w := stationaryWinner p 1 a
  have h1w : (0 : ℝ) < ((a w + 1 : ℕ) : ℝ) + 0 := by positivity
  have h1j : (0 : ℝ) < ((a j + 1 : ℕ) : ℝ) + 0 := by positivity
  have h2w : (0 : ℝ) < (a w : ℝ) + 1 := by positivity
  have h2j : (0 : ℝ) < (a j : ℝ) + 1 := by positivity
  rw [stationaryBeats_iff_of_pos h1w h1j]
  rw [stationaryBeats_iff_of_pos h2w h2j] at hwin
  simpa [Nat.cast_add, Nat.cast_one, add_zero] using hwin

/-- After the first `n` seats, Adams' seat counts shift D'Hondt's by `1` per party. -/
theorem seqApportCount_adams_add {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp_anti : Antitone p)
    (k : ℕ) (i : Fin n) :
    seqApportCount p 0 (n + k) i = 1 + seqApportCount p 1 k i := by
  induction k generalizing i with
  | zero =>
    simp [seqApportCount_adams_eq hp_anti]
  | succ k ih =>
    have hcnt : seqApportCount p 0 (n + k) = fun j ↦ seqApportCount p 1 k j + 1 := by
      ext j; rw [ih j, add_comm]
    have hwin : seqApport p 0 (n + k) = seqApport p 1 k := by
      rw [seqApport_def, hcnt, stationaryWinner_adams_shift, ← seqApport_def]
    rw [← add_assoc, seqApportCount_succ_apply, seqApportCount_succ_apply, hwin, ih i]
    split_ifs <;> omega

/-- **Theorem `jeff_adams`**: After the initial `n` seats `0, 1, ..., n - 1`, Adams'
apportionment sequence coincides with D'Hondt's apportionment sequence. -/
theorem seqApport_adams_add {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp_anti : Antitone p)
    (k : ℕ) :
    seqApport p 0 (n + k) = seqApport p 1 k := by
  have hcnt : seqApportCount p 0 (n + k) = fun j ↦ seqApportCount p 1 k j + 1 := by
    ext j; rw [seqApportCount_adams_add hp_anti k j, add_comm]
  rw [seqApport_def, hcnt, stationaryWinner_adams_shift, ← seqApport_def]

/-- Finite prefix version of `seqApport_adams_add`. -/
theorem seqApportPrefix_adams_add {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp_anti : Antitone p)
    (h : ℕ) :
    seqApportPrefix p 0 (n + h) = List.finRange n ++ seqApportPrefix p 1 h := by
  apply List.ext_getElem
  · simp [length_seqApportPrefix]
  · intro i hi1 hi2
    rw [length_seqApportPrefix] at hi1
    simp only [getElem_seqApportPrefix]
    by_cases hin : i < n
    · rw [List.getElem_append_left (by simp [hin]), List.getElem_finRange]
      exact seqApport_adams_lt hp_anti hin
    · have hi' : n ≤ i := not_lt.mp hin
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi'
      rw [List.getElem_append_right (by simp [hi'])]
      simp only [List.length_finRange, getElem_seqApportPrefix, Nat.add_sub_cancel_right]
      rw [add_comm]
      exact seqApport_adams_add hp_anti k

/-! ### Relative Large-Party Bias and Lexicographical Ordering -/
/-! (Propositions `storder`, `ordering`) -/

/-- **Proposition `storder`**: For cut points `0 ≤ c' < c`, the stationary divisor
method with cut point `c` favors large parties relative to cut point `c'`. -/
theorem favorsLargeParties_stationary {c c' : ℝ} (hc'0 : 0 ≤ c') (hcc' : c' < c) :
    FavorsLargeParties (fun h p ↦ seqApportCount p c h) (fun h p ↦ seqApportCount p c' h) := by
  rw [favorsLargeParties_def]
  intro n _ h p hp _ i j hji
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hi_lt, hj_lt⟩
  have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hji
  have hc_pos : 0 < c := lt_of_le_of_lt hc'0 hcc'
  have hai' : 1 ≤ seqApportCount p c' h i := Nat.one_le_of_lt hi_lt
  have haj : 1 ≤ seqApportCount p c h j := Nat.one_le_of_lt hj_lt
  have h1 := seat_priority_ineq hc_pos.le hp hij.symm haj
  by_cases hc0 : c' = 0 ∧ seqApportCount p c' h i = 1
  · rcases hc0 with ⟨hc'z, hi1⟩
    subst hc'z
    have hai0 : seqApportCount p c h i = 0 := by omega
    have hle : p i * ((seqApportCount p c h j : ℝ) - 1 + c) ≤ p j * (0 + c) := by
      simpa [hai0] using h1
    have hcj : c ≤ (seqApportCount p c h j : ℝ) - 1 + c := by
      have : (1 : ℝ) ≤ seqApportCount p c h j := by exact_mod_cast haj
      linarith
    have hpi_le : p i * c ≤ p i * ((seqApportCount p c h j : ℝ) - 1 + c) :=
      mul_le_mul_of_nonneg_left hcj (hp i).le
    nlinarith [hp i, hp j]
  · have hden_i : (seqApportCount p c' h i : ℝ) - 1 + c' ≠ 0 := by
      intro hz
      have hsub_nonneg : (0 : ℝ) ≤ (seqApportCount p c' h i : ℝ) - 1 := by
        have : (1 : ℝ) ≤ seqApportCount p c' h i := by exact_mod_cast hai'
        linarith
      have h1_eq : (seqApportCount p c' h i : ℝ) - 1 = 0 := by linarith
      have hc'z : c' = 0 := by linarith
      have hi_eq : seqApportCount p c' h i = 1 := by
        have : (seqApportCount p c' h i : ℝ) = 1 := by linarith
        exact_mod_cast this
      exact hc0 ⟨hc'z, hi_eq⟩
    have h2 := seat_priority_ineq hc'0 hp hij hai'
    have hai_le : (seqApportCount p c h i : ℝ) ≤ (seqApportCount p c' h i : ℝ) - 1 := by
      have : seqApportCount p c h i + 1 ≤ seqApportCount p c' h i := hi_lt
      have : (seqApportCount p c h i : ℝ) + 1 ≤ seqApportCount p c' h i := by exact_mod_cast this
      linarith
    have haj'_le : (seqApportCount p c' h j : ℝ) ≤ (seqApportCount p c h j : ℝ) - 1 := by
      have : seqApportCount p c' h j + 1 ≤ seqApportCount p c h j := hj_lt
      have : (seqApportCount p c' h j : ℝ) + 1 ≤ seqApportCount p c h j := by exact_mod_cast this
      linarith
    have h1' : p i * ((seqApportCount p c h j : ℝ) - 1 + c) ≤
        p j * ((seqApportCount p c' h i : ℝ) - 1 + c) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) (hp j).le)
    have h2' : p j * ((seqApportCount p c' h i : ℝ) - 1 + c') ≤
        p i * ((seqApportCount p c h j : ℝ) - 1 + c') :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) (hp i).le)
    nlinarith

private lemma first_diff_seqApport_lt_false {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c c' : ℝ} (hc'0 : 0 ≤ c') (hcc' : c' < c)
    (h' : ℕ) (heq : ∀ t < h', seqApport p c' t = seqApport p c t)
    (hlt : seqApport p c' h' < seqApport p c h') :
    False := by
  have hcnt_eq : seqApportCount p c' h' = seqApportCount p c h' := by
    ext k
    rw [seqApportCount_eq_count, seqApportCount_eq_count]
    congr 1
    apply List.ext_getElem (by simp)
    intro t ht1 ht2
    rw [length_seqApportPrefix] at ht1
    simp only [getElem_seqApportPrefix]
    exact heq t ht1
  set j := seqApport p c' h'
  set i := seqApport p c h'
  have hji : j < i := hlt
  have hij : i ≠ j := ne_of_gt hji
  have hc_pos : 0 < c := lt_of_le_of_lt hc'0 hcc'
  have hbeats_c : stationaryBeats p c (seqApportCount p c h') i j :=
    stationaryBeats_seqApport hc_pos.le h' hij.symm
  have hbeats_c' : stationaryBeats p c' (seqApportCount p c' h') j i :=
    stationaryBeats_seqApport hc'0 h' hij
  have hci : (seqApportCount p c h' i : ℝ) + c ≠ 0 := by positivity
  have hcj : (seqApportCount p c h' j : ℝ) + c ≠ 0 := by positivity
  have hmul_c := mul_lt_mul_of_stationaryBeats_of_lt hji hci hcj hbeats_c
  rw [← hcnt_eq] at hmul_c
  have hpi_le_pj : p i ≤ p j := hp_anti hji.le
  by_cases hcz : c' = 0 ∧ seqApportCount p c' h' j = 0
  · rcases hcz with ⟨hc'z, hj0⟩
    subst hc'z
    have hc_le : p j * c ≤ p j * ((seqApportCount p 0 h' i : ℝ) + c) :=
      mul_le_mul_of_nonneg_left
        (by linarith [Nat.cast_nonneg (α := ℝ) (seqApportCount p 0 h' i)]) (hp j).le
    have hci_pos : p j * c < p i * (0 + c) := by
      have h0 : (seqApportCount p 0 h' j : ℝ) = 0 := by simp [hj0]
      rw [h0] at hmul_c
      linarith
    nlinarith [hp i, hp j]
  · have hc'j_pos : (seqApportCount p c' h' j : ℝ) + c' ≠ 0 := by
      intro hz
      have h0 : (seqApportCount p c' h' j : ℝ) = 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) (seqApportCount p c' h' j)]
      have hc'z : c' = 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) (seqApportCount p c' h' j)]
      exact hcz ⟨hc'z, by exact_mod_cast h0⟩
    have hmul_c' := mul_le_mul_of_stationaryBeats hc'0 hp hbeats_c'
    have hsub : (c - c') * (p j - p i) < 0 := by nlinarith
    have hnonneg : 0 ≤ (c - c') * (p j - p i) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- **Proposition `ordering` (infinite sequences)**: Increasing the cut point `c` moves the
infinite sequential apportionment sequence lexicographically downward (larger parties receive
seats earlier). -/
theorem seqApport_antitone_cutPoint {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    (hp_anti : Antitone p) {c c' : ℝ} (hc'0 : 0 ≤ c') (hcc' : c' ≤ c) :
    toLex (seqApport p c) ≤ toLex (seqApport p c') := by
  rcases eq_or_lt_of_le hcc' with rfl | hlt
  · exact le_rfl
  · rw [← not_lt]
    intro hpi
    obtain ⟨h', heq, hlt'⟩ := hpi
    exact first_diff_seqApport_lt_false hp hp_anti hc'0 hlt h' heq hlt'

/-- **Proposition `ordering` (finite prefixes)**: For every house size `h`, increasing `c`
moves `seqApportPrefix p c h` downward in lexicographic list order. -/
theorem seqApportPrefix_antitone_cutPoint {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    (hp_anti : Antitone p) {c c' : ℝ} (hc'0 : 0 ≤ c') (hcc' : c' ≤ c) (h : ℕ) :
    seqApportPrefix p c h ≤ seqApportPrefix p c' h := by
  rcases eq_or_lt_of_le hcc' with rfl | hlt
  · exact le_rfl
  · rw [← not_lt]
    intro hlist
    have hlex : List.Lex (· < ·) (seqApportPrefix p c' h) (seqApportPrefix p c h) :=
      (List.lt_iff_lex_lt _ _).mp hlist
    have hex : ∃ k < h, (∀ t < k, seqApport p c' t = seqApport p c t) ∧
        seqApport p c' k < seqApport p c k := by
      have aux : ∀ (m : ℕ) (l₁ l₂ : List (Fin n)), l₁.length = m → l₂.length = m →
          List.Lex (· < ·) l₁ l₂ → ∃ k < m, (∀ t < k, l₁[t]! = l₂[t]!) ∧ l₁[k]! < l₂[k]! := by
        intro m
        induction m with
        | zero =>
          intro l₁ l₂ hl₁ hl₂ hlex'
          cases l₁ <;> cases l₂ <;> simp_all
        | succ m ih =>
          intro l₁ l₂ hl₁ hl₂ hlex'
          cases l₁ with
          | nil => exact False.elim (Nat.succ_ne_zero m (by simpa using hl₁.symm))
          | cons a t₁ =>
            cases l₂ with
            | nil => exact False.elim (Nat.succ_ne_zero m (by simpa using hl₂.symm))
            | cons b t₂ =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₁ hl₂
              cases hlex' with
              | rel hab => exact ⟨0, Nat.succ_pos m, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, hab⟩
              | cons htail =>
                obtain ⟨k, hk, hpre, hlt_k⟩ := ih t₁ t₂ hl₁ hl₂ htail
                refine ⟨k + 1, Nat.succ_lt_succ hk, fun t ht ↦ ?_, hlt_k⟩
                rcases t with _ | t
                · rfl
                · exact hpre t (Nat.succ_lt_succ_iff.mp ht)
      obtain ⟨k, hk, hpre, hlt_k⟩ := aux h (seqApportPrefix p c' h) (seqApportPrefix p c h)
        (length_seqApportPrefix _ _ _) (length_seqApportPrefix _ _ _) hlex
      refine ⟨k, hk, fun t ht ↦ ?_, ?_⟩
      · have h1 := hpre t ht
        simpa [seqApportPrefix_def, ht.trans hk] using h1
      · simpa [seqApportPrefix_def, hk] using hlt_k
    obtain ⟨k, _, heq, hlt_k⟩ := hex
    exact first_diff_seqApport_lt_false hp hp_anti hc'0 hlt k heq hlt_k

/-- Every stationary sequence is lexicographically bounded between D'Hondt (`c = 1`) and
Adams (`c = 0`). -/
theorem seqApport_dhondt_le_le_adams {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    toLex (seqApport p 1) ≤ toLex (seqApport p c) ∧
      toLex (seqApport p c) ≤ toLex (seqApport p 0) :=
  ⟨seqApport_antitone_cutPoint hp hp_anti hc0 hc1,
   seqApport_antitone_cutPoint hp hp_anti le_rfl hc0⟩

/-! ### Divisor Characterization and Weak Proportionality (Proposition `prop:weakprop`) -/

/-- Every sequential stationary allocation `seqApportCount p c h` satisfies the divisor
apportionment inequalities for `stationaryRounding c` whenever `0 < c` or `n ≤ h`. -/
theorem seqApportCount_isDivisorApportionment {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c)
    (h : ℕ) (hcond : 0 < c ∨ n ≤ h) :
    IsDivisorApportionment (stationaryRounding c) h p (seqApportCount p c h) := by
  rw [isDivisorApportionment_def]
  refine ⟨sum_seqApportCount p c h, ?_⟩
  set a := seqApportCount p c h
  have hden_pos : ∀ i : Fin n, 0 < (a i : ℝ) + c := by
    intro i
    rcases hcond with hcpos | hnh
    · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hcpos
    · by_cases hc_zero : c = 0
      · subst hc_zero
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnh
        have h_adams : 1 ≤ a i := by
          change 1 ≤ seqApportCount p 0 (n + r) i
          rw [seqApportCount_adams_add hp_anti r i]
          omega
        have : (1 : ℝ) ≤ a i := by exact_mod_cast h_adams
        linarith
      · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (lt_of_le_of_ne hc0 (Ne.symm hc_zero))
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ p j / ((a j : ℝ) + c))
  have hM_pos : 0 < M := by
    have hle : p 0 / ((a 0 : ℝ) + c) ≤ M :=
      Finset.le_sup' (fun j : Fin n ↦ p j / ((a j : ℝ) + c)) (Finset.mem_univ 0)
    exact lt_of_lt_of_le (div_pos (hp 0) (hden_pos 0)) hle
  refine ⟨M, hM_pos, fun i ↦ ?_⟩
  have hi_le_M : p i / ((a i : ℝ) + c) ≤ M :=
    Finset.le_sup' (fun j : Fin n ↦ p j / ((a j : ℝ) + c)) (Finset.mem_univ i)
  have hupper : p i / M ≤ (a i : ℝ) + c := by
    rw [div_le_iff₀ hM_pos]
    rw [div_le_iff₀ (hden_pos i)] at hi_le_M
    linarith
  constructor
  · intro hai0
    simp only [stationaryRounding_apply, Nat.cast_one, sub_self, zero_add]
    simpa [hai0] using hupper
  · intro hai1
    simp only [stationaryRounding_apply, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_⟩
    · by_cases hnonpos : (a i : ℝ) - 1 + c ≤ 0
      · exact hnonpos.trans (div_pos (hp i) hM_pos).le
      · have hpos_den : 0 < (a i : ℝ) - 1 + c := lt_of_not_ge hnonpos
        rw [le_div_iff₀ hM_pos]
        obtain ⟨j, _, hjM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : Fin n ↦ p j / ((a j : ℝ) + c))
        have hM_eq : M = p j / ((a j : ℝ) + c) := hjM
        rw [hM_eq, mul_div_assoc', div_le_iff₀ (hden_pos j)]
        by_cases hij : i = j
        · subst hij
          have hle : (a i : ℝ) - 1 + c ≤ (a i : ℝ) + c := by linarith
          nlinarith [hp i]
        · have := seat_priority_ineq hc0 hp hij hai1
          linarith
    · linarith

private lemma gcd_pos_of_pos {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k) :
    0 < Finset.univ.gcd p := by
  rw [Nat.pos_iff_ne_zero]
  exact Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ 0, (hp 0).ne'⟩

private lemma div_gcd_pos_of_pos {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k)
    (i : Fin n) :
    1 ≤ p i / Finset.univ.gcd p :=
  Nat.div_pos (Nat.le_of_dvd (hp i) (Finset.gcd_dvd (Finset.mem_univ i))) (gcd_pos_of_pos hp)

private lemma cast_eq_gcd_mul_div {n : ℕ} {p : Fin n → ℕ} (i : Fin n) :
    (p i : ℝ) = ((Finset.univ.gcd p : ℕ) : ℝ) * ((p i / Finset.univ.gcd p : ℕ) : ℝ) := by
  have h : Finset.univ.gcd p * (p i / Finset.univ.gcd p) = p i :=
    Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  exact_mod_cast h.symm

/-- **Proposition `prop:weakprop` (general divisor methods)**: For any rounding rule `f` and
positive integer votes `p` with `d = gcd p` and `Pvec = p / d`, the unique divisor
apportionment at house size `m * ∑ Pvec` (`m ≥ 1`) is `m • Pvec`. -/
theorem isDivisorApportionment_mul_period_iff {n : ℕ} [NeZero n] {f : ℕ → ℝ}
    (hf : IsRoundingRule f) {p : Fin n → ℕ} (hp : ∀ k, 0 < p k) {m : ℕ} (hm : 1 ≤ m)
    (a : Fin n → ℕ) :
    let d := Finset.univ.gcd p
    let Pvec : Fin n → ℕ := fun i ↦ p i / d
    let P := ∑ i, Pvec i
    IsDivisorApportionment f (m * P) (fun i ↦ (p i : ℝ)) a ↔ a = fun i ↦ m * Pvec i := by
  intro d Pvec P
  rw [isRoundingRule_def] at hf
  have hd_pos : 0 < d := gcd_pos_of_pos hp
  have hPvec_pos : ∀ i, 1 ≤ Pvec i := div_gcd_pos_of_pos hp
  have hp_eq : ∀ i : Fin n, (p i : ℝ) = (d : ℝ) * (Pvec i : ℝ) := cast_eq_gcd_mul_div
  have hsum_Pvec : ∑ i, m * Pvec i = m * P := by
    rw [← Finset.mul_sum]
  rw [isDivisorApportionment_def]
  constructor
  · rintro ⟨hsum_a, d_div, hd_div_pos, hdiv⟩
    set d₀ : ℝ := (d : ℝ) / (m : ℝ)
    rcases lt_trichotomy d_div d₀ with hlt | heq | hgt
    · have hge : ∀ i, m * Pvec i ≤ a i := by
        intro i
        by_contra hlt_i
        have hle_i : a i + 1 ≤ m * Pvec i := Nat.succ_le_of_lt (not_le.mp hlt_i)
        have hup : (p i : ℝ) / d_div ≤ f (a i + 1) := by
          rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
          · simpa [h0] using (hdiv i).1 h0
          · exact ((hdiv i).2 hpos).2
        have hf_up : f (a i + 1) ≤ ((a i + 1 : ℕ) : ℝ) := (hf.1 (a i + 1) (by omega)).2
        have hle_R : ((a i + 1 : ℕ) : ℝ) ≤ (m * Pvec i : ℕ) := by exact_mod_cast hle_i
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        have hratio : ((m * Pvec i : ℕ) : ℝ) < (p i : ℝ) / d_div := by
          rw [lt_div_iff₀ hd_div_pos, hp_eq i]
          have hP_pos : (0 : ℝ) < Pvec i := by exact_mod_cast hPvec_pos i
          have h1 : d_div * (m : ℝ) < (d : ℝ) := by
            have := mul_lt_mul_of_pos_right hlt hm_pos
            rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
          have h2 := mul_lt_mul_of_pos_right h1 hP_pos
          push_cast; linarith
        linarith
      ext i
      by_contra hne
      have hlt_sum : ∑ k, m * Pvec k < ∑ k, a k :=
        Finset.sum_lt_sum (fun k _ ↦ hge k)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hge i) (Ne.symm hne)⟩
      omega
    · have hratio_eq : ∀ i, (p i : ℝ) / d_div = ((m * Pvec i : ℕ) : ℝ) := by
        intro i
        rw [heq, hp_eq i, div_div_eq_mul_div]
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        push_cast
        field_simp [hd_ne]
      by_contra hne
      have hex_gt : ∃ i, m * Pvec i < a i := by
        by_contra hnone
        push Not at hnone
        have hle : ∀ i, a i ≤ m * Pvec i := hnone
        have heq_all : ∀ i, a i = m * Pvec i := by
          intro i
          by_contra hne_i
          have hlt_sum : ∑ k, a k < ∑ k, m * Pvec k :=
            Finset.sum_lt_sum (fun k _ ↦ hle k)
              ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne_i⟩
          omega
        exact hne (funext heq_all)
      have hex_lt : ∃ j, a j < m * Pvec j := by
        by_contra hnone
        push Not at hnone
        obtain ⟨i, hi⟩ := hex_gt
        have hlt_sum : ∑ k, m * Pvec k < ∑ k, a k :=
          Finset.sum_lt_sum (fun k _ ↦ hnone k) ⟨i, Finset.mem_univ i, hi⟩
        omega
      obtain ⟨i, hi⟩ := hex_gt
      obtain ⟨j, hj⟩ := hex_lt
      have hai_ge : 1 ≤ a i := by omega
      have hlo_i := ((hdiv i).2 hai_ge).1
      rw [hratio_eq i] at hlo_i
      have hi_R : ((m * Pvec i : ℕ) : ℝ) ≤ (a i : ℝ) - 1 := by
        have : m * Pvec i ≤ a i - 1 := by omega
        have : ((m * Pvec i : ℕ) : ℝ) ≤ ((a i - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub hai_ge, Nat.cast_one] at this
      have hfa_i : f (a i) = (a i : ℝ) - 1 :=
        le_antisymm (hlo_i.trans hi_R) (hf.1 (a i) hai_ge).1
      have hup_j : (p j : ℝ) / d_div ≤ f (a j + 1) := by
        rcases Nat.eq_zero_or_pos (a j) with h0 | hpos
        · simpa [h0] using (hdiv j).1 h0
        · exact ((hdiv j).2 hpos).2
      rw [hratio_eq j] at hup_j
      have hj_R : ((a j + 1 : ℕ) : ℝ) ≤ ((m * Pvec j : ℕ) : ℝ) := by
        have : a j + 1 ≤ m * Pvec j := by omega
        exact_mod_cast this
      have hfb_j : f (a j + 1) = ((a j + 1 : ℕ) : ℝ) :=
        le_antisymm (hf.1 (a j + 1) (by omega)).2 (hj_R.trans hup_j)
      exact hf.2 ⟨a i, a j + 1, hai_ge, by omega, hfa_i, hfb_j⟩
    · have hle : ∀ i, a i ≤ m * Pvec i := by
        intro i
        by_contra hlt_i
        have hgt_i : m * Pvec i + 1 ≤ a i := Nat.succ_le_of_lt (not_le.mp hlt_i)
        have hai_pos : 1 ≤ a i := by omega
        have hlo : f (a i) ≤ (p i : ℝ) / d_div := ((hdiv i).2 hai_pos).1
        have hf_lo : (a i : ℝ) - 1 ≤ f (a i) := (hf.1 (a i) hai_pos).1
        have hge_R : ((m * Pvec i : ℕ) : ℝ) ≤ (a i : ℝ) - 1 := by
          have : m * Pvec i ≤ a i - 1 := by omega
          have : ((m * Pvec i : ℕ) : ℝ) ≤ ((a i - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub hai_pos, Nat.cast_one] at this
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        have hP_pos : (0 : ℝ) < Pvec i := by exact_mod_cast hPvec_pos i
        have hratio : (p i : ℝ) / d_div < ((m * Pvec i : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hd_div_pos, hp_eq i]
          have h1 : (d : ℝ) < d_div * (m : ℝ) := by
            have := mul_lt_mul_of_pos_right hgt hm_pos
            rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
          have h2 := mul_lt_mul_of_pos_right h1 hP_pos
          push_cast; linarith
        linarith
      ext i
      by_contra hne
      have hlt_sum : ∑ k, a k < ∑ k, m * Pvec k :=
        Finset.sum_lt_sum (fun k _ ↦ hle k)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
      omega
  · rintro rfl
    refine ⟨hsum_Pvec, (d : ℝ) / (m : ℝ), div_pos (by exact_mod_cast hd_pos)
      (by exact_mod_cast hm), fun i ↦ ?_⟩
    have hm_pos : 1 ≤ m * Pvec i := Nat.mul_pos hm (hPvec_pos i)
    have hratio : (p i : ℝ) / ((d : ℝ) / (m : ℝ)) = ((m * Pvec i : ℕ) : ℝ) := by
      rw [hp_eq i, div_div_eq_mul_div]
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      push_cast
      field_simp [hd_ne]
    refine ⟨fun h0 ↦ absurd h0 (Nat.ne_of_gt hm_pos), fun _ ↦ ?_⟩
    rw [hratio]
    refine ⟨(hf.1 (m * Pvec i) hm_pos).2, ?_⟩
    have := (hf.1 (m * Pvec i + 1) (by omega)).1
    push_cast at this ⊢
    linarith

/-- **Proposition `prop:weakprop` (stationary sequential version)**: For all `c ∈ [0, 1]` and
all `m : ℕ`, after `m * P` seats, party `i` receives exactly `m * (p i / gcd p)` seats. -/
theorem seqApportCount_mul_period {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k)
    (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) :
    let d := Finset.univ.gcd p
    let Pvec : Fin n → ℕ := fun i ↦ p i / d
    let P := ∑ i, Pvec i
    seqApportCount (fun i ↦ (p i : ℝ)) c (m * P) = fun i ↦ m * Pvec i := by
  intro d Pvec P
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; simp
  · have hPvec_pos : ∀ i, 1 ≤ Pvec i := div_gcd_pos_of_pos hp
    have hn_le_P : n ≤ P := by
      calc n = ∑ _ : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, Pvec i := Finset.sum_le_sum fun i _ ↦ hPvec_pos i
    have hn_le_mP : n ≤ m * P := le_trans hn_le_P (Nat.le_mul_of_pos_left P hm)
    have hdiv := seqApportCount_isDivisorApportionment (p := fun i ↦ (p i : ℝ))
      (fun k ↦ by exact_mod_cast hp k) (fun _ _ hij ↦ Nat.cast_le.mpr (hp_anti hij))
      hc0 (m * P) (Or.inr hn_le_mP)
    exact (isDivisorApportionment_mul_period_iff (isRoundingRule_stationaryRounding hc0 hc1)
      hp hm _).mp hdiv

/-! ### Periodicity for Integer Votes (Theorem `periodic`) -/

private lemma stationaryWinner_add_mul_period {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (m : ℕ) (a : Fin n → ℕ) :
    let d := Finset.univ.gcd p
    let Pvec : Fin n → ℕ := fun i ↦ p i / d
    stationaryWinner (fun i ↦ (p i : ℝ)) c (fun i ↦ m * Pvec i + a i) =
      stationaryWinner (fun i ↦ (p i : ℝ)) c a := by
  intro d Pvec
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hPvec_pos : ∀ i, 1 ≤ Pvec i := div_gcd_pos_of_pos hp
  have hp_eq : ∀ i : Fin n, (p i : ℝ) = (d : ℝ) * (Pvec i : ℝ) := cast_eq_gcd_mul_div
  have hp_real_anti : Antitone (fun i ↦ (p i : ℝ)) :=
    fun _ _ h ↦ Nat.cast_le.mpr (hp_anti h)
  rw [stationaryWinner_eq_iff hc0]
  intro j hj
  have hbeats := stationaryBeats_of_stationaryWinner hc0 (p := fun i ↦ (p i : ℝ)) (a := a) hj
  set w := stationaryWinner (fun i ↦ (p i : ℝ)) c a
  have hw_pos : 0 < ((m * Pvec w + a w : ℕ) : ℝ) + c := by
    have h1 : 1 ≤ m * Pvec w := Nat.mul_pos hm (hPvec_pos w)
    have h2 : (1 : ℝ) ≤ ((m * Pvec w + a w : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ m * Pvec w + a w)
    linarith
  have hj_pos : 0 < ((m * Pvec j + a j : ℕ) : ℝ) + c := by
    have h1 : 1 ≤ m * Pvec j := Nat.mul_pos hm (hPvec_pos j)
    have h2 : (1 : ℝ) ≤ ((m * Pvec j + a j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ m * Pvec j + a j)
    linarith
  rw [stationaryBeats_iff_of_pos hw_pos hj_pos]
  have hcancel : (p j : ℝ) * (m : ℝ) * (Pvec w : ℝ) = (p w : ℝ) * (m : ℝ) * (Pvec j : ℝ) := by
    rw [hp_eq j, hp_eq w]; ring
  by_cases haw : (a w : ℝ) + c = 0 <;> by_cases haj : (a j : ℝ) + c = 0
  · have hwj : w < j := (stationaryBeats_zero_zero_iff hp_real_anti haw haj).mp hbeats
    right
    refine ⟨?_, hwj⟩
    have haw0 : (a w : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have hc_z : c = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have haj0 : (a j : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a j)]
    push_cast
    rw [haw0, haj0, hc_z]
    nlinarith [hcancel]
  · left
    have haw0 : (a w : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have hc_z : c = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have haj_pos : 0 < (a j : ℝ) := by
      have : (a j : ℝ) ≠ 0 := by intro h; apply haj; linarith
      exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm this)
    have hpw_pos : (0 : ℝ) < p w := by exact_mod_cast hp w
    push_cast
    rw [haw0, hc_z]
    nlinarith [hcancel]
  · exact absurd hbeats (not_stationaryBeats_of_pos_zero haw haj)
  · have haw_pos : 0 < (a w : ℝ) + c :=
      lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hc0) (Ne.symm haw)
    have haj_pos : 0 < (a j : ℝ) + c :=
      lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hc0) (Ne.symm haj)
    rw [stationaryBeats_iff_of_pos haw_pos haj_pos] at hbeats
    push_cast
    rcases hbeats with hlt | ⟨heq, hlt_idx⟩
    · left; nlinarith [hcancel]
    · right; exact ⟨by nlinarith [hcancel], hlt_idx⟩

private lemma seqApportCount_add_mul_period {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (m k : ℕ) :
    let d := Finset.univ.gcd p
    let Pvec : Fin n → ℕ := fun i ↦ p i / d
    let P := ∑ i, Pvec i
    seqApportCount (fun i ↦ (p i : ℝ)) c (m * P + k) =
      fun i ↦ m * Pvec i + seqApportCount (fun i ↦ (p i : ℝ)) c k i := by
  intro d Pvec P
  induction k with
  | zero =>
    simpa using seqApportCount_mul_period hp hp_anti hc0 hc1 m
  | succ k ih =>
    have hwin : seqApport (fun i ↦ (p i : ℝ)) c (m * P + k) =
        seqApport (fun i ↦ (p i : ℝ)) c k := by
      rw [seqApport_def, ih, stationaryWinner_add_mul_period hp hp_anti hc0 m, ← seqApport_def]
    ext i
    rw [← add_assoc, seqApportCount_succ_apply, seqApportCount_succ_apply, hwin, ih]
    simp only
    split_ifs <;> omega

/-- **Theorem `periodic` (periodicity)**: For positive integer votes `p` and `c ∈ [0, 1]`,
the apportionment sequence `seqApport p c` is periodic with period
`P = ∑ i, p i / gcd p` (which equals `(∑ i, p i) / gcd p`). -/
theorem seqApport_periodic {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k)
    (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Function.Periodic (seqApport (fun i ↦ (p i : ℝ)) c) (∑ i, p i / Finset.univ.gcd p) := by
  intro k
  rw [add_comm, seqApport_def, ← one_mul (∑ i, p i / Finset.univ.gcd p),
    seqApportCount_add_mul_period hp hp_anti hc0 hc1 1 k,
    stationaryWinner_add_mul_period hp hp_anti hc0 1, ← seqApport_def]

/-- Equivalence between `∑ i, p i / gcd p` and `(∑ i, p i) / gcd p`. -/
lemma sum_div_gcd_eq_div_gcd {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k) :
    ∑ i, p i / Finset.univ.gcd p = (∑ i, p i) / Finset.univ.gcd p := by
  set d := Finset.univ.gcd p
  have hd_pos : 0 < d := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ 0, (hp 0).ne'⟩
  have hd_dvd : ∀ i : Fin n, d ∣ p i := fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
  have hsum : ∑ i, p i = d * ∑ i, p i / d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Nat.mul_div_cancel' (hd_dvd i)).symm
  rw [hsum, Nat.mul_div_cancel_left _ hd_pos]

private lemma periodic_nat_gcd {α : Type*} {f : ℕ → α} :
    ∀ A B : ℕ, Function.Periodic f A → Function.Periodic f B →
      Function.Periodic f (Nat.gcd A B) := by
  intro A
  induction A using Nat.strong_induction_on with
  | ind A ih =>
    intro B hA hB
    rcases Nat.eq_zero_or_pos A with rfl | hApos
    · simpa using hB
    · have hmod : Function.Periodic f (B % A) := by
        intro x
        have h1 := hB x
        have h2 : f (x + B % A + (B / A) * A) = f (x + B % A) := by
          simpa using (hA.nat_mul (B / A)) (x + B % A)
        have hsum : x + B % A + B / A * A = x + B := by
          rw [add_assoc, mul_comm (B / A) A, Nat.mod_add_div]
        rw [hsum] at h2
        exact h2.symm.trans h1
      have hlt : B % A < A := Nat.mod_lt B hApos
      rw [Nat.gcd_rec]
      exact ih (B % A) hlt A hmod hA

private lemma seqApportCount_mul_of_periodic {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ}
    {Q : ℕ} (hper : Function.Periodic (seqApport p c) Q) (m : ℕ) :
    seqApportCount p c (m * Q) = fun i ↦ m * seqApportCount p c Q i := by
  have hadd : ∀ k : ℕ, seqApportCount p c (k + Q) =
      fun i ↦ seqApportCount p c k i + seqApportCount p c Q i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      ext i
      have hsucc : k + 1 + Q = (k + Q) + 1 := by omega
      rw [hsucc, seqApportCount_succ_apply, seqApportCount_succ_apply, hper k, ih]
      simp only
      split_ifs <;> omega
  induction m with
  | zero => ext i; simp
  | succ m ih =>
    ext i
    rw [Nat.succ_mul, hadd (m * Q), ih]
    ring

/-- **Theorem `periodic` (minimality)**: The period `P = ∑ i, p i / gcd p` divides every
positive period `Q` of `seqApport p c`, and in particular `P ≤ Q`. -/
theorem seqApport_minimalPeriod {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k)
    (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {Q : ℕ} (hQ : 0 < Q)
    (hper : Function.Periodic (seqApport (fun i ↦ (p i : ℝ)) c) Q) :
    ∑ i, p i / Finset.univ.gcd p ∣ Q ∧ ∑ i, p i / Finset.univ.gcd p ≤ Q := by
  set d := Finset.univ.gcd p
  set Pvec : Fin n → ℕ := fun i ↦ p i / d
  set P := ∑ i, Pvec i
  have hd_pos : 0 < d := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ 0, (hp 0).ne'⟩
  have hd_dvd : ∀ i, d ∣ p i := fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
  have hP_pos : 0 < P :=
    Finset.sum_pos (fun i _ ↦ Nat.div_pos (Nat.le_of_dvd (hp i) (hd_dvd i)) hd_pos)
      Finset.univ_nonempty
  have hPper : Function.Periodic (seqApport (fun i ↦ (p i : ℝ)) c) P :=
    seqApport_periodic hp hp_anti hc0 hc1
  set G := Nat.gcd Q P
  have hGper : Function.Periodic (seqApport (fun i ↦ (p i : ℝ)) c) G :=
    periodic_nat_gcd Q P hper hPper
  have hG_dvd_P : G ∣ P := Nat.gcd_dvd_right Q P
  obtain ⟨lam, hlam⟩ := hG_dvd_P
  rw [mul_comm] at hlam
  have hcnt_P := seqApportCount_mul_period hp hp_anti hc0 hc1 1
  have hcnt_lamG := seqApportCount_mul_of_periodic hGper lam
  have hcnt_eq : (fun i ↦ Pvec i) = fun i ↦ lam * seqApportCount (fun i ↦ (p i : ℝ)) c G i := by
    calc (fun i ↦ Pvec i) = fun i ↦ 1 * Pvec i := by ext i; simp
      _ = seqApportCount (fun i ↦ (p i : ℝ)) c (1 * P) := hcnt_P.symm
      _ = seqApportCount (fun i ↦ (p i : ℝ)) c (lam * G) := by rw [one_mul, hlam]
      _ = fun i ↦ lam * seqApportCount (fun i ↦ (p i : ℝ)) c G i := hcnt_lamG
  have hlam_dvd : ∀ i : Fin n, lam ∣ Pvec i := fun i ↦ ⟨_, congrFun hcnt_eq i⟩
  have hgcd_Pvec : Finset.univ.gcd Pvec = 1 := by
    have hmul : Finset.univ.gcd (fun i ↦ d * Pvec i) = d * Finset.univ.gcd Pvec := by
      simpa using (Finset.gcd_mul_left (s := Finset.univ) (f := Pvec) (a := d))
    have hpeq : (fun i ↦ d * Pvec i) = p := funext fun i ↦ Nat.mul_div_cancel' (hd_dvd i)
    rw [hpeq] at hmul
    have hmul' : d * 1 = d * Finset.univ.gcd Pvec := by simpa [d] using hmul
    exact (Nat.mul_left_cancel hd_pos hmul').symm
  have hlam_dvd_one : lam ∣ 1 := by
    rw [← hgcd_Pvec]
    exact Finset.dvd_gcd fun i _ ↦ hlam_dvd i
  have hlam_one : lam = 1 := Nat.dvd_one.mp hlam_dvd_one
  have hG_eq_P : G = P := by rw [hlam, hlam_one, one_mul]
  have hPdvdQ : P ∣ Q := hG_eq_P ▸ Nat.gcd_dvd_left Q P
  exact ⟨hPdvdQ, Nat.le_of_dvd hQ hPdvdQ⟩

/-! ### Non-Periodicity for Irrational Vote Ratios -/

/-- If some ratio `p i / p j` is irrational, then `seqApport p c` is not periodic under any
stationary divisor method `0 ≤ c`. -/
theorem not_periodic_of_irrational_ratio {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    {c : ℝ} (hc0 : 0 ≤ c) (hirr : ∃ i j : Fin n, Irrational (p i / p j)) :
    ¬ ∃ P : ℕ, 0 < P ∧ Function.Periodic (seqApport p c) P := by
  rintro ⟨P, hPpos, hper⟩
  obtain ⟨i, j, hij_irr⟩ := hirr
  have hij : i ≠ j := by
    rintro rfl
    rw [div_self (hp i).ne'] at hij_irr
    exact hij_irr ⟨1, by simp⟩
  set a := seqApportCount p c P
  have ha_pos : ∀ k : Fin n, 1 ≤ a k := by
    intro k
    obtain ⟨h, hh⟩ := seqApportCount_unbounded hp hc0 k 1
    by_contra hk0
    have hkz : a k = 0 := Nat.eq_zero_of_not_pos (fun hpos ↦ hk0 hpos)
    have hq : h ≤ (h + 1) * P := by nlinarith [hPpos]
    have hle := seqApportCount_mono p c k hq
    dsimp only at hle
    rw [seqApportCount_mul_of_periodic hper (h + 1)] at hle
    dsimp only at hle
    change seqApportCount p c h k ≤ (h + 1) * a k at hle
    rw [hkz, mul_zero] at hle
    omega
  have hineq1 : ∀ m : ℕ, 1 ≤ m →
      p i * ((m * a j : ℕ) - 1 + c) ≤ p j * ((m * a i : ℕ) + c) := by
    intro m hm
    have hpos_i : 1 ≤ seqApportCount p c (m * P) j := by
      rw [seqApportCount_mul_of_periodic hper m]
      exact Nat.mul_pos hm (ha_pos j)
    have h := seat_priority_ineq hc0 hp hij.symm hpos_i
    simpa [seqApportCount_mul_of_periodic hper m] using h
  have hineq2 : ∀ m : ℕ, 1 ≤ m →
      p j * ((m * a i : ℕ) - 1 + c) ≤ p i * ((m * a j : ℕ) + c) := by
    intro m hm
    have hpos_i : 1 ≤ seqApportCount p c (m * P) i := by
      rw [seqApportCount_mul_of_periodic hper m]
      exact Nat.mul_pos hm (ha_pos i)
    have h := seat_priority_ineq hc0 hp hij hpos_i
    simpa [seqApportCount_mul_of_periodic hper m] using h
  have hle1 : p i * (a j : ℝ) ≤ p j * (a i : ℝ) := by
    by_contra hlt
    have hdiff_pos : 0 < p i * (a j : ℝ) - p j * (a i : ℝ) := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (p i * (1 - c) + p j * c) /
      (p i * (a j : ℝ) - p j * (a i : ℝ)) + 1)
    have hm1 : 1 ≤ m := by
      have hnum : 0 ≤ max 0 (p i * (1 - c) + p j * c) := le_max_left _ _
      have hpos : (0 : ℝ) < max 0 (p i * (1 - c) + p j * c) /
          (p i * (a j : ℝ) - p j * (a i : ℝ)) + 1 := by positivity
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans hpos hm))
    have hstep := hineq1 m hm1
    push_cast at hstep
    have hmul : max 0 (p i * (1 - c) + p j * c) <
        (m : ℝ) * (p i * (a j : ℝ) - p j * (a i : ℝ)) := by
      rw [← div_lt_iff₀ hdiff_pos]
      linarith
    have hle_max := le_max_right (0 : ℝ) (p i * (1 - c) + p j * c)
    linarith
  have hle2 : p j * (a i : ℝ) ≤ p i * (a j : ℝ) := by
    by_contra hlt
    have hdiff_pos : 0 < p j * (a i : ℝ) - p i * (a j : ℝ) := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (p j * (1 - c) + p i * c) /
      (p j * (a i : ℝ) - p i * (a j : ℝ)) + 1)
    have hm1 : 1 ≤ m := by
      have hnum : 0 ≤ max 0 (p j * (1 - c) + p i * c) := le_max_left _ _
      have hpos : (0 : ℝ) < max 0 (p j * (1 - c) + p i * c) /
          (p j * (a i : ℝ) - p i * (a j : ℝ)) + 1 := by positivity
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans hpos hm))
    have hstep := hineq2 m hm1
    push_cast at hstep
    have hmul : max 0 (p j * (1 - c) + p i * c) <
        (m : ℝ) * (p j * (a i : ℝ) - p i * (a j : ℝ)) := by
      rw [← div_lt_iff₀ hdiff_pos]
      linarith
    have hle_max := le_max_right (0 : ℝ) (p j * (1 - c) + p i * c)
    linarith
  have heq : p i / p j = (((a i : ℚ) / (a j : ℚ) : ℚ) : ℝ) := by
    have haj_pos : (0 : ℝ) < a j := by exact_mod_cast ha_pos j
    push_cast
    rw [div_eq_div_iff (hp j).ne' haj_pos.ne']
    rw [mul_comm (a i : ℝ) (p j)]
    exact le_antisymm hle1 hle2
  exact hij_irr ⟨(a i : ℚ) / (a j : ℚ), heq.symm⟩

end Papers.arxiv_2512_20686
