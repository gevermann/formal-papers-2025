module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11318.SuffixRanges
import CslibFrontier.Foundations.Data.List.Lex

/-!
# Slow and Fast Suffix Range Search Algorithms (`alg:sr_slow`, `alg:sr_fast`, `lem:sr_faster`)

This module formalizes Lemma 10 (`lem:sr_faster`, `main.tex:531-538`) and the Appendix
(`alg:sr_slow`, `main.tex:671-707`; `alg:sr_fast`, `main.tex:725-779`) of Bruno Monteiro and
Vinicius dos Santos, *"String Matching with a Dynamic Pattern"* (`arXiv:2506.11318`).

## Main definitions

* `Papers.arxiv_2506_11318.longestOccurringPrefix`: length of the longest prefix of `P`
  occurring in `T`.
* `Papers.arxiv_2506_11318.srSlowFirst`: Algorithm 2 (`alg:sr_slow`, `main.tex:671-707`),
  computing the first index of `SR(P, T)` (or `|T|`) in `O(|P| log |T|)` comparisons.
* `Papers.arxiv_2506_11318.FastSearchResult`, `srFastFirst`, `srFastRange`: repaired
  Algorithm 3 (`alg:sr_fast`, `main.tex:725-779`, using `m = |P|` instead of literal `m = |T|`
  at `main.tex:762`) and full `O(log |T| + ℓ)` suffix-range search (`lem:sr_faster`).
* `Papers.arxiv_2506_11318.srFastFirstLiteral`: literal `main.tex:762` version for the
  discrepancy counterexample.

## Main results

* `srSlowFirst_spec`, `srSlowFirst_cost_le` (`alg:sr_slow`).
* `srFastFirst_spec`, `srFastFirst_cost_le`, `srFastRange_eq_suffixRange`, `srFastRange_cost_le`
  (`alg:sr_fast`, `lem:sr_faster`).
* `alg_sr_fast_literal_counterexample`: concrete witness on `T = [0, 1, 2], P = [1]` showing
  literal `m = |T|` at `main.tex:762` returns `2` instead of `1`.
-/

public section

namespace Papers.arxiv_2506_11318

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Longest Occurring Prefix and Lexicographic LCP Helpers -/

section Helpers

variable {α : Type*} [LinearOrder α]

/-- Lexicographic order characterized via `List.lcpLen`: `u ≤ v` iff either `u` is a prefix of
`v` (`lcpLen u v = |u|`), or they first differ at `m = lcpLen u v` with `u[m] < v[m]`. -/
theorem le_iff_lcpLen_eq_or_lt (u v : List α) :
    u ≤ v ↔
      List.lcpLen u v = u.length ∨
        ∃ a b, u[List.lcpLen u v]? = some a ∧ v[List.lcpLen u v]? = some b ∧ a < b := by
  induction u generalizing v with
  | nil =>
    simp [List.isPrefix_le List.nil_prefix]
  | cons x xs ih =>
    cases v with
    | nil =>
      constructor
      · intro h
        exact absurd h (not_le_of_gt (show ([] : List α) < x :: xs from List.Lex.nil))
      · rintro (h | ⟨a, b, _, hb, _⟩)
        · simp only [List.lcpLen_nil_right, List.length_cons] at h
          omega
        · simp only [List.lcpLen_nil_right, List.getElem?_nil, reduceCtorEq] at hb
    | cons y ys =>
      rw [List.cons_le_cons_iff', List.lcpLen_cons_cons]
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · have hne : x ≠ y := hxy.ne
        rw [ite_eq_right hne]
        constructor
        · intro _; exact Or.inr ⟨x, y, rfl, rfl, hxy⟩
        · intro _; exact Or.inl hxy
      · rw [ite_eq_left rfl]
        simp only [lt_self_iff_false, true_and, false_or, List.length_cons,
          Nat.add_right_cancel_iff, List.getElem?_cons_succ]
        exact ih ys
      · have hne : x ≠ y := hyx.ne'
        rw [ite_eq_right hne]
        constructor
        · rintro (h | ⟨heq, _⟩)
          · exact absurd h (not_lt_of_gt hyx)
          · exact (hne heq).elim
        · rintro (h | ⟨a, b, ha, hb, hab⟩)
          · simp only [List.length_cons] at h; omega
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha hb
            exact absurd hab (not_lt_of_gt hyx)

/-- Strict LCP inequality: if `u` and `v` agree on more characters than `v` and `w`, then
`lcpLen u w = lcpLen v w`. -/
theorem lcpLen_eq_of_lcpLen_lt {u v w : List α} (h : List.lcpLen v w < List.lcpLen u v) :
    List.lcpLen u w = List.lcpLen v w := by
  apply le_antisymm
  · by_contra hgt
    have h1 : List.lcpLen v w + 1 ≤ List.lcpLen u w := by omega
    have h2 : List.lcpLen v w + 1 ≤ List.lcpLen u v := h
    rw [List.lcpLen_comm u v] at h2
    have h3 := le_lcpLen_trans h2 h1
    omega
  · exact le_lcpLen_trans h.le le_rfl

/-- Helper downward scan computing the longest prefix of `P` occurring in `T`. -/
private def longestOccPrefixAux (T P : List α) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Occurs (P.take (k + 1)) T then k + 1 else longestOccPrefixAux T P k

/-- Length of the longest prefix of `P` that occurs in `T`. -/
def longestOccurringPrefix (T P : List α) : ℕ :=
  longestOccPrefixAux T P P.length

private theorem longestOccPrefixAux_le (T P : List α) (k : ℕ) :
    longestOccPrefixAux T P k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [longestOccPrefixAux]
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ k)

/-- `longestOccurringPrefix T P ≤ |P|`. -/
theorem longestOccurringPrefix_le (T P : List α) :
    longestOccurringPrefix T P ≤ P.length :=
  longestOccPrefixAux_le T P P.length

private theorem longestOccPrefixAux_occurs (T P : List α) (k : ℕ)
    (hpos : 0 < longestOccPrefixAux T P k) :
    Occurs (P.take (longestOccPrefixAux T P k)) T := by
  induction k with
  | zero => simp [longestOccPrefixAux] at hpos
  | succ k ih =>
    dsimp only [longestOccPrefixAux] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · exact h
    · exact ih hpos

/-- Whenever `longestOccurringPrefix T P > 0`, that prefix occurs in `T`. -/
theorem occurs_take_longestOccurringPrefix (T P : List α)
    (hpos : 0 < longestOccurringPrefix T P) :
    Occurs (P.take (longestOccurringPrefix T P)) T :=
  longestOccPrefixAux_occurs T P P.length hpos

private theorem le_longestOccPrefixAux (T P : List α) {k m : ℕ} (hm : m ≤ k)
    (hocc : Occurs (P.take m) T) : m ≤ longestOccPrefixAux T P k := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact Nat.zero_le _
  | succ k ih =>
    dsimp only [longestOccPrefixAux]
    split_ifs with h
    · exact hm
    · rcases eq_or_lt_of_le hm with rfl | hlt
      · exact (h hocc).elim
      · exact ih (by omega)

/-- Any occurring prefix `P.take m` (`m ≤ |P|`) satisfies `m ≤ longestOccurringPrefix T P`. -/
theorem le_longestOccurringPrefix_of_occurs (T P : List α) {m : ℕ} (hm : m ≤ P.length)
    (hocc : Occurs (P.take m) T) : m ≤ longestOccurringPrefix T P :=
  le_longestOccPrefixAux T P hm hocc

/-- For every suffix `T.drop SA[r]`, `lcpLen P (T.drop SA[r]) ≤ longestOccurringPrefix T P`. -/
theorem lcpLen_le_longestOccurringPrefix (T P : List α) {r : ℕ} (hr : r < T.length) :
    List.lcpLen P (T.drop ((suffixArray T)[r]'(by rw [length_sa]; exact hr))) ≤
      longestOccurringPrefix T P := by
  set m := List.lcpLen P (T.drop ((suffixArray T)[r]'(by rw [length_sa]; exact hr)))
  have hm_le : m ≤ P.length := List.lcpLen_le_length_left _ _
  apply le_longestOccurringPrefix_of_occurs T P hm_le
  obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp (le_refl m)
  refine occurs_iff.mpr ⟨(suffixArray T)[r]'(by rw [length_sa]; exact hr), sa_getElem_lt T hr, ?_⟩
  rw [List.prefix_iff_eq_take, List.length_take_of_le hm_le]
  exact htake

/-- For nonempty `T`, `longestOccurringPrefix T P = |P|` iff `Occurs P T`. -/
theorem longestOccurringPrefix_eq_length_iff (T P : List α) (hT : T ≠ []) :
    longestOccurringPrefix T P = P.length ↔ Occurs P T := by
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos P.length with h0 | hpos
    · have hP : P = [] := List.eq_nil_of_length_eq_zero h0
      subst hP
      exact occurs_iff.mpr ⟨0, List.length_pos_of_ne_nil hT, List.nil_prefix⟩
    · have h := occurs_take_longestOccurringPrefix T P (by omega)
      rwa [heq, List.take_length] at h
  · intro hocc
    apply le_antisymm (longestOccurringPrefix_le T P)
    exact le_longestOccurringPrefix_of_occurs T P le_rfl (by rwa [List.take_length])

/-- For any nonempty `T`, `longestOccurringPrefix T P` is attained as `lcpLen P (T.drop SA[r])`
for some suffix rank `r < |T|`. -/
theorem exists_lcpLen_eq_longestOccurringPrefix (T P : List α) (hT : T ≠ []) :
    ∃ (r : ℕ) (hr : r < T.length),
      List.lcpLen P (T.drop ((suffixArray T)[r]'(by rw [length_sa]; exact hr))) =
        longestOccurringPrefix T P := by
  rcases Nat.eq_zero_or_pos (longestOccurringPrefix T P) with h0 | hpos
  · refine ⟨0, List.length_pos_of_ne_nil hT, ?_⟩
    have hle := lcpLen_le_longestOccurringPrefix T P (r := 0) (List.length_pos_of_ne_nil hT)
    omega
  · obtain ⟨i, hi, hpre⟩ := occurs_iff.mp (occurs_take_longestOccurringPrefix T P hpos)
    refine ⟨(isa T)[i]'(by rw [size_isa]; exact hi), isa_lt T hi, ?_⟩
    rw [sa_isa T hi]
    apply le_antisymm
    · have h := lcpLen_le_longestOccurringPrefix T P (isa_lt T hi)
      rwa [sa_isa T hi] at h
    · rw [List.le_lcpLen_iff]
      have hlen : (P.take (longestOccurringPrefix T P)).length = longestOccurringPrefix T P :=
        List.length_take_of_le (longestOccurringPrefix_le T P)
      refine ⟨longestOccurringPrefix_le T P, by rw [← hlen]; exact hpre.length_le, ?_⟩
      simpa only [hlen] using List.prefix_iff_eq_take.mp hpre

end Helpers

/-! ## Appendix Algorithm 2: Slow Suffix Range Search (`alg:sr_slow`, `main.tex:671-707`) -/

section SlowSearch

variable {α : Type*} [LinearOrder α]

/-- Binary-search loop of Algorithm 2 (`alg:sr_slow`, `main.tex:689-696`), returning
`(R_final, iterations)`. -/
def srSlowLoop (T P : List α) (L R : ℕ) : ℕ × ℕ :=
  if h : L + 1 < R then
    let M := (L + R) / 2
    if P ≤ T.drop (suffixArray T)[M]! then
      let res := srSlowLoop T P L M
      (res.1, res.2 + 1)
    else
      let res := srSlowLoop T P M R
      (res.1, res.2 + 1)
  else
    (R, 0)
termination_by R - L
decreasing_by all_goals omega

/-- **Algorithm 2** (`alg:sr_slow`, `main.tex:671-707`):
computes the first index of `SR(P, T)` (or `|T|` if `P` does not occur in `T`), together with
a character-comparison cost upper bound (`(iters + 2) * (|P| + 1)`). -/
def srSlowFirst (T P : List α) : ℕ × ℕ :=
  if T.length = 0 then
    (0, 0)
  else if List.lcpLen P (T.drop (suffixArray T)[0]!) = P.length then
    (0, P.length + 1)
  else
    let res := srSlowLoop T P 0 (T.length - 1)
    let cost := (res.2 + 2) * (P.length + 1)
    if List.lcpLen P (T.drop (suffixArray T)[res.1]!) < P.length then
      (T.length, cost)
    else
      (res.1, cost)

/-- `srSlowLoop` executes at most `Nat.log 2 (R - L - 1) + 1` iterations when `L + 1 < R`. -/
private theorem srSlowLoop_iters_le (T P : List α) (L R : ℕ) :
    (srSlowLoop T P L R).2 ≤ if L + 1 < R then Nat.log 2 (R - L - 1) + 1 else 0 := by
  fun_induction srSlowLoop T P L R with
  | case1 L R hlt M hle res ih =>
    simp only [hlt, ↓reduceIte]
    dsimp only [res]
    split_ifs at ih with hsub
    · have hpos : 0 < M - L - 1 := by omega
      have hle2 : (M - L - 1) * 2 ≤ R - L - 1 := by omega
      have hlog := Nat.log_mono_right (b := 2) hle2
      rw [Nat.log_mul_base (by decide) hpos.ne'] at hlog
      omega
    · omega
  | case2 L R hlt M hgt res ih =>
    simp only [hlt, ↓reduceIte]
    dsimp only [res]
    split_ifs at ih with hsub
    · have hpos : 0 < R - M - 1 := by omega
      have hle2 : (R - M - 1) * 2 ≤ R - L - 1 := by omega
      have hlog := Nat.log_mono_right (b := 2) hle2
      rw [Nat.log_mul_base (by decide) hpos.ne'] at hlog
      omega
    · omega
  | case3 L R hnot =>
    simp only [hnot, ↓reduceIte, le_rfl]

/-- `srSlowLoop` returns a final index `R' ≤ R`. -/
private theorem srSlowLoop_fst_le (T P : List α) (L R : ℕ) (hLR : L ≤ R) :
    (srSlowLoop T P L R).1 ≤ R := by
  fun_induction srSlowLoop T P L R with
  | case1 L R hlt M _ _ ih => exact (ih (by omega)).trans (by omega)
  | case2 L R hlt M _ _ ih => exact ih (by omega)
  | case3 _ _ _ => exact le_rfl

/-- Loop invariant for `srSlowLoop`: preserves `L < R`, `T_{SA[L]} < P`, and `P ≤ T_{SA[R]}`
when they hold initially, terminating with `R_end = L_end + 1`. -/
private theorem srSlowLoop_spec (T P : List α) (L R : ℕ) (hLR : L < R) (hR : R < T.length)
    (hLlt : T.drop (suffixArray T)[L]! < P)
    (hRge : P ≤ T.drop (suffixArray T)[R]!) :
    0 < (srSlowLoop T P L R).1 ∧ (srSlowLoop T P L R).1 < T.length ∧
      T.drop (suffixArray T)[(srSlowLoop T P L R).1 - 1]! < P ∧
      P ≤ T.drop (suffixArray T)[(srSlowLoop T P L R).1]! := by
  fun_induction srSlowLoop T P L R with
  | case1 L R hlt M hle _ ih =>
    exact ih (by omega) (by omega) hLlt hle
  | case2 L R hlt M hgt _ ih =>
    exact ih (by omega) hR (lt_of_not_ge hgt) hRge
  | case3 L R hnot =>
    have hL : L = R - 1 := by omega
    exact ⟨by omega, hR, hL ▸ hLlt, hRge⟩

/-- **Algorithm 2 (correctness)** (`alg:sr_slow`, `main.tex:671-707`):
for nonempty `T`, `srSlowFirst T P` returns the first index of `SR(P, T)` if `P` occurs in `T`,
and `|T|` otherwise. -/
theorem srSlowFirst_spec (T P : List α) (hT : T ≠ []) :
    (Occurs P T → (srSlowFirst T P).1 = (suffixRange T P).1) ∧
    (¬ Occurs P T → (srSlowFirst T P).1 = T.length) := by
  have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
  have hTne : T.length ≠ 0 := hTpos.ne'
  dsimp only [srSlowFirst]
  rw [ite_eq_right hTne]
  have h0_eq : List.lcpLen P (T.drop (suffixArray T)[0]!) = P.length ↔
      P <+: T.drop ((suffixArray T)[0]'(by rw [length_sa]; exact hTpos)) := by
    rw [getElem!_pos (suffixArray T) 0 (by rw [length_sa]; exact hTpos)]
    constructor
    · intro heq
      have h := List.le_lcpLen_iff.mp heq.ge
      rw [List.prefix_iff_eq_take, ← h.2.2, List.take_length]
    · intro hpre
      apply le_antisymm (List.lcpLen_le_length_left _ _)
      rw [List.le_lcpLen_iff]
      exact ⟨le_rfl, hpre.length_le,
        (List.take_length (l := P)).trans (List.prefix_iff_eq_take.mp hpre)⟩
  have hfind_lo : Occurs P T → ¬ List.lcpLen P (T.drop (suffixArray T)[0]!) = P.length →
      (srSlowLoop T P 0 (T.length - 1)).1 = (suffixRange T P).1 := by
    intro hocc h0
    obtain ⟨_, h2, hspec⟩ := suffixRange_spec T P
    set lo := (suffixRange T P).1
    have hlt : lo < (suffixRange T P).2 := (occurs_iff_suffixRange_lt T P).mp hocc
    have hlo_lt : lo < T.length := by omega
    have hlo_pos : 0 < lo := by
      by_contra h
      have hlo0 : lo = 0 := by omega
      exact h0 (h0_eq.mpr ((hspec 0 hTpos).mpr ⟨by omega, by omega⟩))
    have hlo_pre : P <+: T.drop ((suffixArray T)[lo]'(by rw [length_sa]; exact hlo_lt)) :=
      (hspec lo hlo_lt).mpr ⟨le_rfl, hlt⟩
    have hLlt : T.drop (suffixArray T)[0]! < P := by
      rw [getElem!_pos (suffixArray T) 0 (by rw [length_sa]; exact hTpos)]
      by_contra hge
      exact h0 (h0_eq.mpr (hlo_pre.of_le_of_le (not_lt.mp hge)
        (sa_drop_lt_drop T hlo_pos hlo_lt).le))
    have hRge : P ≤ T.drop (suffixArray T)[T.length - 1]! := by
      rw [getElem!_pos (suffixArray T) (T.length - 1) (by rw [length_sa]; omega)]
      have hle1 := List.isPrefix_le hlo_pre
      rcases eq_or_lt_of_le (show lo ≤ T.length - 1 by omega) with heq | hlt'
      · simpa only [← heq] using hle1
      · exact hle1.trans (sa_drop_lt_drop T hlt' (by omega)).le
    obtain ⟨hRpos, hRlt, hRprev, hRcurr⟩ := srSlowLoop_spec T P 0 (T.length - 1)
      (by omega) (by omega) hLlt hRge
    set R' := (srSlowLoop T P 0 (T.length - 1)).1
    rw [getElem!_pos (suffixArray T) (R' - 1) (by rw [length_sa]; omega)] at hRprev
    rw [getElem!_pos (suffixArray T) R' (by rw [length_sa]; exact hRlt)] at hRcurr
    apply le_antisymm
    · by_contra hgt
      have hle : T.drop ((suffixArray T)[lo]'(by rw [length_sa]; exact hlo_lt)) ≤
          T.drop ((suffixArray T)[R' - 1]'(by rw [length_sa]; omega)) := by
        rcases eq_or_lt_of_le (show lo ≤ R' - 1 by omega) with heq | hlt'
        · simp only [heq, le_rfl]
        · exact (sa_drop_lt_drop T hlt' (by omega)).le
      exact not_lt_of_ge ((List.isPrefix_le hlo_pre).trans hle) hRprev
    · by_contra hlt'
      have hpre' : P <+: T.drop ((suffixArray T)[R']'(by rw [length_sa]; exact hRlt)) :=
        hlo_pre.of_le_of_le hRcurr (sa_drop_lt_drop T (by omega) hlo_lt).le
      have := (hspec R' hRlt).mp hpre'
      omega
  split_ifs with h0 hcheck
  · constructor
    · intro _
      obtain ⟨_, _, hspec⟩ := suffixRange_spec T P
      have := (hspec 0 hTpos).mp (h0_eq.mp h0)
      omega
    · intro hno
      exact (hno (occurs_iff.mpr ⟨(suffixArray T)[0]'(by rw [length_sa]; exact hTpos),
        sa_getElem_lt T hTpos, h0_eq.mp h0⟩)).elim
  · refine ⟨fun hocc => ?_, fun _ => rfl⟩
    have hR_eq := hfind_lo hocc h0
    have hlt : (suffixRange T P).1 < (suffixRange T P).2 := (occurs_iff_suffixRange_lt T P).mp hocc
    have h2 := (suffixRange_spec T P).2.1
    have hlo_lt : (suffixRange T P).1 < T.length := by omega
    have hpre := ((suffixRange_spec T P).2.2 _ hlo_lt).mpr ⟨le_rfl, hlt⟩
    rw [hR_eq, getElem!_pos (suffixArray T) _ (by rw [length_sa]; exact hlo_lt)] at hcheck
    have hge : P.length ≤
        List.lcpLen P (T.drop ((suffixArray T)[(suffixRange T P).1]'(by
          rw [length_sa]; exact hlo_lt))) := by
      rw [List.le_lcpLen_iff]
      exact ⟨le_rfl, hpre.length_le,
        (List.take_length (l := P)).trans (List.prefix_iff_eq_take.mp hpre)⟩
    omega
  · refine ⟨fun hocc => hfind_lo hocc h0, fun hno => ?_⟩
    have hR_bound : (srSlowLoop T P 0 (T.length - 1)).1 < T.length :=
      Nat.lt_of_le_of_lt (srSlowLoop_fst_le T P 0 (T.length - 1) (Nat.zero_le _)) (by omega)
    rw [getElem!_pos (suffixArray T) _ (by rw [length_sa]; exact hR_bound)] at hcheck
    obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp (not_lt.mp hcheck)
    have hpre : P <+: T.drop ((suffixArray T)[(srSlowLoop T P 0 (T.length - 1)).1]'(by
        rw [length_sa]; exact hR_bound)) := by
      rw [List.prefix_iff_eq_take, ← htake, List.take_length]
    exact (hno (occurs_iff.mpr ⟨_, sa_getElem_lt T hR_bound, hpre⟩)).elim

/-- **Algorithm 2 (time complexity bound)** (`alg:sr_slow`, `main.tex:677`):
`srSlowFirst T P` performs at most `(Nat.log 2 |T| + 3) * (|P| + 1)` character comparisons
(`O(|P| log |T|)`). -/
theorem srSlowFirst_cost_le (T P : List α) :
    (srSlowFirst T P).2 ≤ (Nat.log 2 T.length + 3) * (P.length + 1) := by
  have hlog : (srSlowLoop T P 0 (T.length - 1)).2 ≤ Nat.log 2 T.length + 1 := by
    have h := srSlowLoop_iters_le T P 0 (T.length - 1)
    split_ifs at h with hlt
    · have hm : Nat.log 2 (T.length - 1 - 0 - 1) ≤ Nat.log 2 T.length :=
        Nat.log_mono_right (by omega)
      omega
    · omega
  dsimp only [srSlowFirst]
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)

end SlowSearch

/-! ## Appendix Algorithm 3 & Lemma 10: Fast Suffix Range Search (`alg:sr_fast`, `lem:sr_faster`) -/

section FastSearch

variable {α : Type*} [LinearOrder α]

/-- Result record of Algorithm 3 (`alg:sr_fast`, `main.tex:725-779`):
carries the first index of `SR(P, T)` (or `|T|`), the longest occurring prefix length `plcp`,
a suffix-array witness index achieving `plcp`, and the exact step count (O(1) RMQ queries plus
naive character comparisons). -/
@[ext]
structure FastSearchResult where
  /-- First index of `SR(P, T)`, or `|T|` if `P` does not occur in `T`. -/
  firstIdx : ℕ
  /-- Length `ℓ` of the longest prefix of `P` that occurs in `T`. -/
  plcp : ℕ
  /-- A suffix-array rank `w < |T|` with `lcpLen P (T.drop SA[w]) = plcp` (when `T ≠ []`). -/
  witnessIdx : ℕ
  /-- Total work: number of O(1) RMQ queries plus naive character comparisons. -/
  cost : ℕ
  deriving DecidableEq, Repr

/-- Boolean branch predicate for repaired Algorithm 3 (`main.tex:762`, using `m = |P|` instead
of literal `m = |T|`): returns `true` iff `P ≤ T_{SA[M]}` given `m = lcpLen P T_{SA[M]}`. -/
private def fastGoLeft (T P : List α) (M m : ℕ) : Bool :=
  decide (m = P.length) ||
    match P[m]?, T[(suffixArray T)[M]! + m]? with
    | some a, some b => decide (a < b)
    | _, _ => false

/-- Core binary-search loop of repaired Algorithm 3 (`alg:sr_fast`, `main.tex:745-767`),
returning `(L_end, R_end, l_end, r_end, loop_cost)`. -/
def srFastLoop (T P : List α) (L R l r : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  if L + 1 < R then
    let M := (L + R) / 2
    let pair :=
      if r ≤ l then
        let d := lcpSA T L M
        if d < l then (d, 1)
        else
          let extra := List.lcpLen (P.drop l) (T.drop ((suffixArray T)[M]! + l))
          (l + extra, extra + 2)
      else
        let d := lcpSA T R M
        if d < r then (d, 1)
        else
          let extra := List.lcpLen (P.drop r) (T.drop ((suffixArray T)[M]! + r))
          (r + extra, extra + 2)
    let m := pair.1
    let stepCost := pair.2
    if fastGoLeft T P M m then
      let res := srFastLoop T P L M l m
      (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2 + stepCost)
    else
      let res := srFastLoop T P M R m r
      (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2 + stepCost)
  else
    (L, R, l, r, 0)
termination_by R - L
decreasing_by all_goals omega

/-- **Repaired Algorithm 3** (`alg:sr_fast`, `main.tex:725-779`, repaired `m = |P|` at line 762):
computes the first index of `SR(P, T)` (or `|T|`), the longest occurring prefix length `ℓ`,
a witness suffix-array rank achieving `ℓ`, and the exact comparison/RMQ cost. -/
def srFastFirst (T P : List α) : FastSearchResult :=
  if T.length = 0 then
    ⟨0, 0, 0, 0⟩
  else
    let l₀ := List.lcpLen P (T.drop (suffixArray T)[0]!)
    let r₀ := List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!)
    let initCost := (l₀ + 1) + (r₀ + 1)
    if l₀ = P.length then
      ⟨0, P.length, 0, initCost⟩
    else
      let res := srFastLoop T P 0 (T.length - 1) l₀ r₀
      let L := res.1
      let R := res.2.1
      let l := res.2.2.1
      let r := res.2.2.2.1
      let loopCost := res.2.2.2.2
      let plcp := max l r
      let witness := if r ≤ l then L else R
      let firstIdx := if plcp < P.length then T.length else R
      ⟨firstIdx, plcp, witness, initCost + loopCost⟩

/-- Helper: `fastGoLeft T P M m = true` iff `P ≤ T_{SA[M]}` when `m = lcpLen P T_{SA[M]}`. -/
private theorem fastGoLeft_iff (T P : List α) {M m : ℕ} (hM : M < T.length)
    (hm : m = List.lcpLen P (T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hM)))) :
    fastGoLeft T P M m = true ↔
      P ≤ T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hM)) := by
  dsimp only [fastGoLeft]
  rw [Bool.or_eq_true, decide_eq_true_eq, le_iff_lcpLen_eq_or_lt, ← hm,
    getElem!_pos (suffixArray T) M (by rw [length_sa]; exact hM)]
  have hget : T[(suffixArray T)[M]'(by rw [length_sa]; exact hM) + m]? =
      (T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hM)))[m]? := by
    rw [List.getElem?_drop]
  rw [hget]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · cases hp : P[m]? with
      | none => rw [hp] at h; cases h
      | some a =>
        cases ht : (T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hM)))[m]? with
        | none => rw [hp, ht] at h; cases h
        | some b =>
          rw [hp, ht, decide_eq_true_eq] at h
          exact Or.inr ⟨a, b, rfl, rfl, h⟩
  · rintro (h | ⟨a, b, ha, hb, hab⟩)
    · exact Or.inl h
    · right; rw [ha, hb, decide_eq_true_eq]; exact hab

/-- Helper: key step correctness of `srFastLoop` (`case:sa_range_1` & `case:sa_range_2`,
`main.tex:713-719`): computes exact `m = lcpLen P (T.drop SA[M])` and satisfies the potential
step inequality `max l r + stepCost ≤ max l' r' + 2`. -/
private theorem srFast_step_correct (T P : List α) {L M R l r : ℕ}
    (hLM : L < M) (hMR : M < R) (hR : R < T.length)
    (hl : l = List.lcpLen P (T.drop ((suffixArray T)[L]'(by rw [length_sa]; omega))))
    (hr : r = List.lcpLen P (T.drop ((suffixArray T)[R]'(by rw [length_sa]; exact hR)))) :
    let sM := T.drop ((suffixArray T)[M]'(by rw [length_sa]; omega))
    let pair :=
      if r ≤ l then
        let d := lcpSA T L M
        if d < l then (d, 1)
        else
          let extra := List.lcpLen (P.drop l) (T.drop ((suffixArray T)[M]! + l))
          (l + extra, extra + 2)
      else
        let d := lcpSA T R M
        if d < r then (d, 1)
        else
          let extra := List.lcpLen (P.drop r) (T.drop ((suffixArray T)[M]! + r))
          (r + extra, extra + 2)
    pair.1 = List.lcpLen P sM ∧
      (P ≤ sM → max l r + pair.2 ≤ max l pair.1 + 2) ∧
      (¬ P ≤ sM → max l r + pair.2 ≤ max pair.1 r + 2) := by
  have hMlt : M < T.length := by omega
  have hLlt : L < T.length := by omega
  set sL := T.drop ((suffixArray T)[L]'(by rw [length_sa]; exact hLlt))
  set sM := T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hMlt))
  set sR := T.drop ((suffixArray T)[R]'(by rw [length_sa]; exact hR))
  have hsLM : sL < sM := sa_drop_lt_drop T hLM hMlt
  have hsMR : sM < sR := sa_drop_lt_drop T hMR hR
  have hlcpLM_eq : lcpSA T L M = List.lcpLen sL sM := lcpSA_eq T hLlt hMlt
  have hlcpRM_eq : lcpSA T R M = List.lcpLen sR sM := lcpSA_eq T hR hMlt
  dsimp only
  by_cases hrl : r ≤ l
  · rw [ite_eq_left hrl]
    by_cases hd : lcpSA T L M < l
    · rw [ite_eq_left hd]
      rw [hlcpLM_eq] at hd ⊢
      have hm : List.lcpLen P sM = List.lcpLen sL sM :=
        lcpLen_eq_of_lcpLen_lt (hl ▸ hd)
      refine ⟨hm.symm, fun _ => by omega, fun hnot => ?_⟩
      have hlt_PsM : P < sM := by
        have h1 := List.le_lcpLen_iff.mp (show List.lcpLen sL sM + 1 ≤ List.lcpLen P sL by omega)
        have h2 := (le_iff_lcpLen_eq_or_lt sL sM).mp hsLM.le
        rcases h2 with hlen | ⟨a, b, ha, hb, hab⟩
        · omega
        · have hPa : P[List.lcpLen sL sM]? = some a := by
            have htk := congrArg (·[List.lcpLen sL sM]?) h1.2.2
            rw [List.getElem?_take_of_lt (Nat.lt_succ_self _),
              List.getElem?_take_of_lt (Nat.lt_succ_self _)] at htk
            exact htk.trans ha
          have hle := (le_iff_lcpLen_eq_or_lt P sM).mpr (Or.inr ⟨a, b, hm ▸ hPa, hm ▸ hb, hab⟩)
          refine lt_of_le_of_ne hle fun heq => ?_
          rw [heq, List.lcpLen_self] at hm
          have hlen_sM : List.lcpLen sL sM < sM.length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.mp hge)] at hb
            cases hb
          omega
      exact (hnot hlt_PsM.le).elim
    · rw [ite_eq_right hd]
      rw [hlcpLM_eq] at hd
      have hle_PM : l ≤ List.lcpLen P sM := le_lcpLen_trans hl.le (not_lt.mp hd)
      have hm :
          l + List.lcpLen (P.drop l) (T.drop ((suffixArray T)[M]! + l)) = List.lcpLen P sM := by
        rw [getElem!_pos (suffixArray T) M (by rw [length_sa]; exact hMlt),
          ← List.drop_drop, ← List.lcpLen_eq_add_lcpLen_drop hle_PM]
      exact ⟨hm, fun _ => by omega, fun _ => by omega⟩
  · rw [ite_eq_right hrl]
    by_cases hd : lcpSA T R M < r
    · rw [ite_eq_left hd]
      rw [hlcpRM_eq] at hd ⊢
      have hm : List.lcpLen P sM = List.lcpLen sR sM :=
        lcpLen_eq_of_lcpLen_lt (hr ▸ hd)
      refine ⟨hm.symm, fun hle => ?_, fun _ => by omega⟩
      have hlt_sMP : sM < P := by
        have hcomm : List.lcpLen sM sR = List.lcpLen sR sM := List.lcpLen_comm sM sR
        have h1 := List.le_lcpLen_iff.mp (show List.lcpLen sR sM + 1 ≤ List.lcpLen P sR by omega)
        have h2 := (le_iff_lcpLen_eq_or_lt sM sR).mp hsMR.le
        rw [hcomm] at h2
        rcases h2 with hlen | ⟨a, b, ha, hb, hab⟩
        · have hle_sMP : sM ≤ P := (le_iff_lcpLen_eq_or_lt sM P).mpr
            (Or.inl (by rw [List.lcpLen_comm, hm, hlen]))
          refine lt_of_le_of_ne hle_sMP fun heq => ?_
          have hlen_P : List.lcpLen sR sM + 1 ≤ P.length := h1.1
          rw [← heq] at hlen_P
          omega
        · have hPb : P[List.lcpLen sR sM]? = some b := by
            have htk := congrArg (·[List.lcpLen sR sM]?) h1.2.2
            rw [List.getElem?_take_of_lt (Nat.lt_succ_self _),
              List.getElem?_take_of_lt (Nat.lt_succ_self _)] at htk
            exact htk.trans hb
          have hle_sMP : sM ≤ P := (le_iff_lcpLen_eq_or_lt sM P).mpr
            (Or.inr ⟨a, b, by rw [List.lcpLen_comm, hm]; exact ha,
              by rw [List.lcpLen_comm, hm]; exact hPb, hab⟩)
          refine lt_of_le_of_ne hle_sMP fun heq => ?_
          rw [← heq] at hPb
          have : a = b := Option.some.inj (ha.symm.trans hPb)
          exact hab.ne this
      exact (not_lt_of_ge hle hlt_sMP).elim
    · rw [ite_eq_right hd]
      rw [hlcpRM_eq] at hd
      have hle_PM : r ≤ List.lcpLen P sM := le_lcpLen_trans hr.le (not_lt.mp hd)
      have hm :
          r + List.lcpLen (P.drop r) (T.drop ((suffixArray T)[M]! + r)) = List.lcpLen P sM := by
        rw [getElem!_pos (suffixArray T) M (by rw [length_sa]; exact hMlt),
          ← List.drop_drop, ← List.lcpLen_eq_add_lcpLen_drop hle_PM]
      exact ⟨hm, fun _ => by omega, fun _ => by omega⟩

/-- Combined correctness & cost-potential invariant for `srFastLoop`. -/
private theorem srFastLoop_inv (T P : List α) (L R l r : ℕ)
    (hLR : L ≤ R) (hR : R < T.length)
    (hl : l = List.lcpLen P (T.drop (suffixArray T)[L]!))
    (hr : r = List.lcpLen P (T.drop (suffixArray T)[R]!))
    (hl_lt : l < P.length)
    (hL_ord : L = 0 ∨ T.drop (suffixArray T)[L]! < P)
    (hR_ord : R = T.length - 1 ∨ P ≤ T.drop (suffixArray T)[R]!) :
    let res := srFastLoop T P L R l r
    let L' := res.1
    let R' := res.2.1
    let l' := res.2.2.1
    let r' := res.2.2.2.1
    let c := res.2.2.2.2
    L' ≤ R' ∧ R' ≤ L' + 1 ∧ R' < T.length ∧
      l' = List.lcpLen P (T.drop (suffixArray T)[L']!) ∧
      r' = List.lcpLen P (T.drop (suffixArray T)[R']!) ∧
      l' < P.length ∧
      (L' = 0 ∨ T.drop (suffixArray T)[L']! < P) ∧
      (R' = T.length - 1 ∨ P ≤ T.drop (suffixArray T)[R']!) ∧
      max l r + c ≤ max l' r' + (if L + 1 < R then 2 * (Nat.log 2 (R - L - 1) + 1) else 0) := by
  fun_induction srFastLoop T P L R l r with
  | case1 L R l r hlt M pair m stepCost hgo res ih =>
    have hMlt : M < T.length := by omega
    have hLlt : L < T.length := by omega
    have hl' : l = List.lcpLen P (T.drop ((suffixArray T)[L]'(by rw [length_sa]; exact hLlt))) := by
      rwa [getElem!_pos (suffixArray T) L (by rw [length_sa]; exact hLlt)] at hl
    have hr' : r = List.lcpLen P (T.drop ((suffixArray T)[R]'(by rw [length_sa]; exact hR))) := by
      rwa [getElem!_pos (suffixArray T) R (by rw [length_sa]; exact hR)] at hr
    have hstep := srFast_step_correct T P (L := L) (M := M) (R := R)
      (by omega) (by omega) hR hl' hr'
    have hm_eq : m = List.lcpLen P (T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hMlt))) :=
      hstep.1
    have hPle : P ≤ T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hMlt)) :=
      (fastGoLeft_iff T P hMlt hm_eq).mp hgo
    have hcost_step : max l r + stepCost ≤ max l m + 2 := hstep.2.1 hPle
    have hm_bang : m = List.lcpLen P (T.drop (suffixArray T)[M]!) := by
      rwa [getElem!_pos (suffixArray T) M (by rw [length_sa]; exact hMlt)]
    have hPle_bang : P ≤ T.drop (suffixArray T)[M]! := by
      rwa [getElem!_pos (suffixArray T) M (by rw [length_sa]; exact hMlt)]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih (by omega) hMlt hl hm_bang hl_lt hL_ord (Or.inr hPle_bang)
    dsimp only [res]
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    simp only [hlt, ↓reduceIte]
    split_ifs at h9 with hsub
    · have hpos : 0 < M - L - 1 := by omega
      have hle2 : (M - L - 1) * 2 ≤ R - L - 1 := by omega
      have hlog := Nat.log_mono_right (b := 2) hle2
      rw [Nat.log_mul_base (by decide) hpos.ne'] at hlog
      omega
    · omega
  | case2 L R l r hlt M pair m stepCost hgo res ih =>
    have hMlt : M < T.length := by omega
    have hLlt : L < T.length := by omega
    have hl' : l = List.lcpLen P (T.drop ((suffixArray T)[L]'(by rw [length_sa]; exact hLlt))) := by
      rwa [getElem!_pos (suffixArray T) L (by rw [length_sa]; exact hLlt)] at hl
    have hr' : r = List.lcpLen P (T.drop ((suffixArray T)[R]'(by rw [length_sa]; exact hR))) := by
      rwa [getElem!_pos (suffixArray T) R (by rw [length_sa]; exact hR)] at hr
    have hstep := srFast_step_correct T P (L := L) (M := M) (R := R)
      (by omega) (by omega) hR hl' hr'
    have hm_eq : m = List.lcpLen P (T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hMlt))) :=
      hstep.1
    have hPnot : ¬ P ≤ T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hMlt)) := fun h =>
      hgo ((fastGoLeft_iff T P hMlt hm_eq).mpr h)
    have hm_lt : m < P.length := by
      have hle := List.lcpLen_le_length_left P
        (T.drop ((suffixArray T)[M]'(by rw [length_sa]; exact hMlt)))
      rcases eq_or_lt_of_le (hm_eq ▸ hle) with heq | hlt'
      · exact (hPnot ((le_iff_lcpLen_eq_or_lt P _).mpr (Or.inl (hm_eq ▸ heq)))).elim
      · exact hlt'
    have hcost_step : max l r + stepCost ≤ max m r + 2 := hstep.2.2 hPnot
    have hm_bang : m = List.lcpLen P (T.drop (suffixArray T)[M]!) := by
      rwa [getElem!_pos (suffixArray T) M (by rw [length_sa]; exact hMlt)]
    have hPlt_bang : T.drop (suffixArray T)[M]! < P := by
      rw [getElem!_pos (suffixArray T) M (by rw [length_sa]; exact hMlt)]
      exact lt_of_not_ge hPnot
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih (by omega) hR hm_bang hr hm_lt (Or.inr hPlt_bang) hR_ord
    dsimp only [res]
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    simp only [hlt, ↓reduceIte]
    split_ifs at h9 with hsub
    · have hpos : 0 < R - M - 1 := by omega
      have hle2 : (R - M - 1) * 2 ≤ R - L - 1 := by omega
      have hlog := Nat.log_mono_right (b := 2) hle2
      rw [Nat.log_mul_base (by decide) hpos.ne'] at hlog
      omega
    · omega
  | case3 L R l r hnot =>
    dsimp only
    refine ⟨hLR, by omega, hR, hl, hr, hl_lt, hL_ord, hR_ord, ?_⟩
    simp only [hnot, ↓reduceIte, Nat.add_zero, le_rfl]

/-- **Algorithm 3 (correctness)** (`alg:sr_fast`, `main.tex:725-779`):
for nonempty `T`, `srFastFirst T P` simultaneously computes:
1. `plcp`: the exact length `longestOccurringPrefix T P` (`main.tex:770`);
2. `witnessIdx < |T|`: a suffix-array rank with `lcpLen P (T.drop SA[witnessIdx]!) = plcp`;
3. `firstIdx`: the first index of `SR(P, T)` if `P` occurs in `T`, and `|T|` otherwise. -/
theorem srFastFirst_spec (T P : List α) (hT : T ≠ []) :
    let res := srFastFirst T P
    res.plcp = longestOccurringPrefix T P ∧
      res.witnessIdx < T.length ∧
      List.lcpLen P (T.drop (suffixArray T)[res.witnessIdx]!) = res.plcp ∧
      (Occurs P T → res.firstIdx = (suffixRange T P).1) ∧
      (¬ Occurs P T → res.firstIdx = T.length) := by
  have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
  have hTne : T.length ≠ 0 := hTpos.ne'
  dsimp only [srFastFirst]
  rw [ite_eq_right hTne]
  have h0_eq : List.lcpLen P (T.drop (suffixArray T)[0]!) =
      List.lcpLen P (T.drop ((suffixArray T)[0]'(by rw [length_sa]; exact hTpos))) := by
    rw [getElem!_pos (suffixArray T) 0 (by rw [length_sa]; exact hTpos)]
  by_cases h0 : List.lcpLen P (T.drop (suffixArray T)[0]!) = P.length
  · rw [ite_eq_left h0]
    have hpre0 : P <+: T.drop ((suffixArray T)[0]'(by rw [length_sa]; exact hTpos)) := by
      have h := List.le_lcpLen_iff.mp (h0_eq ▸ h0).ge
      rw [List.prefix_iff_eq_take, ← h.2.2, List.take_length]
    have hocc : Occurs P T :=
      occurs_iff.mpr ⟨(suffixArray T)[0]'(by rw [length_sa]; exact hTpos),
        sa_getElem_lt T hTpos, hpre0⟩
    refine ⟨((longestOccurringPrefix_eq_length_iff T P hT).mpr hocc).symm, hTpos, h0, fun _ => ?_,
      fun hno => (hno hocc).elim⟩
    dsimp only
    obtain ⟨_, _, hspec⟩ := suffixRange_spec T P
    have := (hspec 0 hTpos).mp hpre0
    omega
  · rw [ite_eq_right h0]
    have hl0_lt : List.lcpLen P (T.drop (suffixArray T)[0]!) < P.length :=
      lt_of_le_of_ne (List.lcpLen_le_length_left _ _) h0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
      srFastLoop_inv T P 0 (T.length - 1)
        (List.lcpLen P (T.drop (suffixArray T)[0]!))
        (List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!))
        (Nat.zero_le _) (by omega) rfl rfl hl0_lt (Or.inl rfl) (Or.inl rfl)
    set res := srFastLoop T P 0 (T.length - 1)
      (List.lcpLen P (T.drop (suffixArray T)[0]!))
      (List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!))
    set L := res.1
    set R := res.2.1
    set l := res.2.2.1
    set r := res.2.2.2.1
    have hL_lt : L < T.length := by omega
    have h4' :
        l = List.lcpLen P (T.drop ((suffixArray T)[L]'(by rw [length_sa]; exact hL_lt))) := by
      rwa [getElem!_pos (suffixArray T) L (by rw [length_sa]; exact hL_lt)] at h4
    have h5' :
        r = List.lcpLen P (T.drop ((suffixArray T)[R]'(by rw [length_sa]; exact h3))) := by
      rwa [getElem!_pos (suffixArray T) R (by rw [length_sa]; exact h3)] at h5
    have hplcp : max l r = longestOccurringPrefix T P := by
      apply le_antisymm
      · exact max_le (h4' ▸ lcpLen_le_longestOccurringPrefix T P hL_lt)
          (h5' ▸ lcpLen_le_longestOccurringPrefix T P h3)
      · obtain ⟨k, hk, hklcp⟩ := exists_lcpLen_eq_longestOccurringPrefix T P hT
        rw [← hklcp]
        rcases le_or_gt k L with hkL | hkL
        · rcases h7 with hL0 | hLlt
          · have hk0 : k = 0 := by omega
            subst hk0
            have h40 :
                l = List.lcpLen P
                  (T.drop ((suffixArray T)[0]'(by rw [length_sa]; exact hTpos))) := by
              simpa only [hL0] using h4'
            rw [← h40]; exact le_max_left _ _
          · rw [getElem!_pos (suffixArray T) L (by rw [length_sa]; exact hL_lt)] at hLlt
            have hs_le : T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) ≤
                T.drop ((suffixArray T)[L]'(by rw [length_sa]; exact hL_lt)) := by
              rcases eq_or_lt_of_le hkL with rfl | hlt'
              · exact le_rfl
              · exact (sa_drop_lt_drop T hlt' hL_lt).le
            have hle := List.lcpLen_le_lcpLen_of_le_of_le_right hs_le hLlt.le
            rw [List.lcpLen_comm _ P, List.lcpLen_comm _ P, ← h4'] at hle
            exact hle.trans (le_max_left _ _)
        · have hRk : R ≤ k := by omega
          rcases h8 with hRend | hRge
          · have hkR : k = R := by omega
            subst hkR
            rw [← h5']; exact le_max_right _ _
          · rw [getElem!_pos (suffixArray T) R (by rw [length_sa]; exact h3)] at hRge
            have hs_le : T.drop ((suffixArray T)[R]'(by rw [length_sa]; exact h3)) ≤
                T.drop ((suffixArray T)[k]'(by rw [length_sa]; exact hk)) := by
              rcases eq_or_lt_of_le hRk with rfl | hlt'
              · exact le_rfl
              · exact (sa_drop_lt_drop T hlt' hk).le
            have hle := List.lcpLen_le_lcpLen_of_le_of_le_left hRge hs_le
            rw [← h5'] at hle
            exact hle.trans (le_max_right _ _)
    have hwit_lt : (if r ≤ l then L else R) < T.length := by split_ifs <;> omega
    have hwit_lcp :
        List.lcpLen P (T.drop (suffixArray T)[if r ≤ l then L else R]!) = max l r := by
      split_ifs with hrl
      · rw [← h4, max_eq_left hrl]
      · rw [← h5, max_eq_right (le_of_not_ge hrl)]
    refine ⟨hplcp, hwit_lt, hwit_lcp, fun hocc => ?_, fun hno => ?_⟩
    · have hplcp_eq : max l r = P.length :=
        hplcp.trans ((longestOccurringPrefix_eq_length_iff T P hT).mpr hocc)
      have hnot_lt : ¬ max l r < P.length := by omega
      dsimp only
      rw [ite_eq_right hnot_lt]
      have hr_eq : r = P.length := by omega
      have hR_pre : P <+: T.drop ((suffixArray T)[R]'(by rw [length_sa]; exact h3)) := by
        have h := List.le_lcpLen_iff.mp (h5' ▸ hr_eq).ge
        rw [List.prefix_iff_eq_take, ← h.2.2, List.take_length]
      obtain ⟨_, h2sr, hspec⟩ := suffixRange_spec T P
      have hR_mem := (hspec R h3).mp hR_pre
      have hlo_lt : (suffixRange T P).1 < T.length := by
        have := (occurs_iff_suffixRange_lt T P).mp hocc
        omega
      apply le_antisymm _ hR_mem.1
      by_contra hgt
      have hL_pre : P <+: T.drop ((suffixArray T)[L]'(by rw [length_sa]; exact hL_lt)) :=
        (hspec L hL_lt).mpr ⟨by omega, by omega⟩
      have hl_ge : P.length ≤ l := by
        rw [h4', List.le_lcpLen_iff]
        exact ⟨le_rfl, hL_pre.length_le,
          (List.take_length (l := P)).trans (List.prefix_iff_eq_take.mp hL_pre)⟩
      omega
    · have hplcp_lt : max l r < P.length := by
        have hle := longestOccurringPrefix_le T P
        have hne : longestOccurringPrefix T P ≠ P.length := fun heq =>
          hno ((longestOccurringPrefix_eq_length_iff T P hT).mp heq)
        omega
      dsimp only
      rw [ite_eq_left hplcp_lt]

/-- **Lemma 10 & Algorithm 3 (time complexity bound)** (`lem:sr_faster`, `alg:sr_fast`,
`main.tex:531-538, 725-779`):
`srFastFirst T P` incurs total work at most `3 * ℓ + 2 * Nat.log 2 |T| + 4` where
`ℓ = longestOccurringPrefix T P` (`O(log |T| + ℓ)`). -/
theorem srFastFirst_cost_le (T P : List α) :
    (srFastFirst T P).cost ≤ 3 * longestOccurringPrefix T P + 2 * Nat.log 2 T.length + 4 := by
  by_cases hT : T = []
  · subst hT; simp [srFastFirst]
  · have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
    have hTne : T.length ≠ 0 := hTpos.ne'
    dsimp only [srFastFirst]
    rw [ite_eq_right hTne]
    have h0_eq : List.lcpLen P (T.drop (suffixArray T)[0]!) =
        List.lcpLen P (T.drop ((suffixArray T)[0]'(by rw [length_sa]; exact hTpos))) := by
      rw [getElem!_pos (suffixArray T) 0 (by rw [length_sa]; exact hTpos)]
    have hlast_eq : List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!) =
        List.lcpLen P (T.drop ((suffixArray T)[T.length - 1]'(by rw [length_sa]; omega))) := by
      rw [getElem!_pos (suffixArray T) (T.length - 1) (by rw [length_sa]; omega)]
    have hl0_le : List.lcpLen P (T.drop (suffixArray T)[0]!) ≤ longestOccurringPrefix T P := by
      rw [h0_eq]; exact lcpLen_le_longestOccurringPrefix T P hTpos
    have hr0_le :
        List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!) ≤ longestOccurringPrefix T P := by
      rw [hlast_eq]; exact lcpLen_le_longestOccurringPrefix T P (by omega)
    by_cases h0 : List.lcpLen P (T.drop (suffixArray T)[0]!) = P.length
    · rw [ite_eq_left h0]
      dsimp only
      omega
    · rw [ite_eq_right h0]
      dsimp only
      have hl0_lt : List.lcpLen P (T.drop (suffixArray T)[0]!) < P.length :=
        lt_of_le_of_ne (List.lcpLen_le_length_left _ _) h0
      obtain ⟨h1, _, h3, h4, h5, _, _, _, hcost⟩ :=
        srFastLoop_inv T P 0 (T.length - 1)
          (List.lcpLen P (T.drop (suffixArray T)[0]!))
          (List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!))
          (Nat.zero_le _) (by omega) rfl rfl hl0_lt (Or.inl rfl) (Or.inl rfl)
      set res := srFastLoop T P 0 (T.length - 1)
        (List.lcpLen P (T.drop (suffixArray T)[0]!))
        (List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!))
      have hLlt : res.1 < T.length := by omega
      have h4' : res.2.2.1 ≤ longestOccurringPrefix T P := by
        rw [h4, getElem!_pos (suffixArray T) res.1 (by rw [length_sa]; exact hLlt)]
        exact lcpLen_le_longestOccurringPrefix T P hLlt
      have h5' : res.2.2.2.1 ≤ longestOccurringPrefix T P := by
        rw [h5, getElem!_pos (suffixArray T) res.2.1 (by rw [length_sa]; exact h3)]
        exact lcpLen_le_longestOccurringPrefix T P h3
      split_ifs at hcost with hlt
      · have hlog : Nat.log 2 (T.length - 1 - 0 - 1) ≤ Nat.log 2 T.length :=
          Nat.log_mono_right (by omega)
        omega
      · omega

/-- **Lemma 10 (full suffix range in `O(log |T| + ℓ)`)** (`lem:sr_faster`, `main.tex:531-534`):
combines `srFastFirst` with `extendSuffixRange` (Lemma 5) to compute `SR(P, T)` and its total
step cost `O(log |T| + ℓ)`. -/
def srFastRange (T P : List α) : (ℕ × ℕ) × ℕ :=
  let res := srFastFirst T P
  if res.firstIdx = T.length then
    ((0, 0), res.cost)
  else
    (extendSuffixRange T res.firstIdx P.length, res.cost + 2 * (Nat.log 2 T.length + 1))

/-- `srFastRange T P` computes `suffixRange T P` exactly. -/
theorem srFastRange_eq_suffixRange (T P : List α) :
    (srFastRange T P).1 = suffixRange T P := by
  by_cases hT : T = []
  · subst hT
    have hno : ¬ Occurs P [] := fun h => by obtain ⟨i, hi, _⟩ := occurs_iff.mp h; simp at hi
    rw [suffixRange_eq_zero_of_not_occurs hno]
    simp [srFastRange, srFastFirst]
  · obtain ⟨_, _, _, hocc, hno⟩ := srFastFirst_spec T P hT
    dsimp only [srFastRange]
    by_cases ho : Occurs P T
    · have hfirst := hocc ho
      have hlt : (suffixRange T P).1 < T.length := by
        have := (occurs_iff_suffixRange_lt T P).mp ho
        have := (suffixRange_spec T P).2.1
        omega
      rw [ite_eq_right (by omega : (srFastFirst T P).firstIdx ≠ T.length), hfirst]
      have hpre := ((suffixRange_spec T P).2.2 _ hlt).mpr
        ⟨le_rfl, (occurs_iff_suffixRange_lt T P).mp ho⟩
      exact extendSuffixRange_eq_suffixRange T P hlt hpre
    · rw [ite_eq_left (hno ho), suffixRange_eq_zero_of_not_occurs ho]

/-- **Lemma 10 (cost bound)** (`lem:sr_faster`, `main.tex:531-534`):
`srFastRange T P` runs in at most `3 * ℓ + 4 * Nat.log 2 |T| + 6` steps (`O(log |T| + ℓ)`). -/
theorem srFastRange_cost_le (T P : List α) :
    (srFastRange T P).2 ≤ 3 * longestOccurringPrefix T P + 4 * Nat.log 2 T.length + 6 := by
  have h := srFastFirst_cost_le T P
  dsimp only [srFastRange]
  split_ifs <;> omega

/-- Literal branch condition from `alg:sr_fast:762` (`m = |T|` instead of `m = |P|`). -/
private def fastGoLeftLiteral (T P : List α) (M m : ℕ) : Bool :=
  decide (m = T.length) ||
    match P[m]?, T[(suffixArray T)[M]! + m]? with
    | some a, some b => decide (a < b)
    | _, _ => false

/-- Literal transcription of Algorithm 3's loop (`alg:sr_fast`, `main.tex:745-767`). -/
def srFastLoopLiteral (T P : List α) (L R l r : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if L + 1 < R then
    let M := (L + R) / 2
    let m :=
      if r ≤ l then
        let d := lcpSA T L M
        if d < l then d else l + List.lcpLen (P.drop l) (T.drop ((suffixArray T)[M]! + l))
      else
        let d := lcpSA T R M
        if d < r then d else r + List.lcpLen (P.drop r) (T.drop ((suffixArray T)[M]! + r))
    if fastGoLeftLiteral T P M m then srFastLoopLiteral T P L M l m
    else srFastLoopLiteral T P M R m r
  else
    (L, R, l, r)
termination_by R - L
decreasing_by all_goals omega

/-- Literal transcription of Algorithm 3 (`alg:sr_fast`, `main.tex:725-779`). -/
def srFastFirstLiteral (T P : List α) : ℕ :=
  if T.length = 0 then 0
  else
    let l₀ := List.lcpLen P (T.drop (suffixArray T)[0]!)
    let r₀ := List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!)
    if l₀ = P.length then 0
    else
      let res := srFastLoopLiteral T P 0 (T.length - 1) l₀ r₀
      let plcp := max res.2.2.1 res.2.2.2
      if plcp < P.length then T.length else res.2.1

/-- Counterexample for literal Algorithm 3 (`alg:sr_fast`, `main.tex:762`):
for `T = [0, 1, 2]` (`"abc"`) and `P = [1]` (`"b"`), `SR(P, T) = [1, 2)` (first index `1`),
yet `srFastFirstLiteral T P = 2 ≠ 1` because at `M = 1` we have `m = 1 = |P| < |T| = 3`,
causing the literal `m = |T|` guard to fail and step right instead of left. -/
theorem alg_sr_fast_literal_counterexample :
    let T : List ℕ := [0, 1, 2]
    let P : List ℕ := [1]
    suffixRange T P = (1, 2) ∧
      (srFastFirst T P).firstIdx = 1 ∧
      srFastFirstLiteral T P = 2 ∧
      srFastFirstLiteral T P ≠ (suffixRange T P).1 := by
  let T : List ℕ := [0, 1, 2]
  let P : List ℕ := [1]
  have hsa : suffixArray T = [0, 1, 2] :=
    suffixArray_unique (isSuffixArray_sa T) (by decide : IsSuffixArray T [0, 1, 2])
  have hsr : suffixRange T P = (1, 2) := by
    refine suffixRange_eq_of_spec (by omega) (by decide) fun k hk => ?_
    have hcheck : ∀ k : Fin 3, P <+: T.drop ([0, 1, 2] : List ℕ)[k.1] ↔ 1 ≤ k.1 ∧ k.1 < 2 := by
      decide
    simpa only [hsa] using hcheck ⟨k, hk⟩
  have hrep : (srFastFirst T P).firstIdx = 1 := by
    have hocc : Occurs P T := (occurs_iff_suffixRange_lt T P).mpr (by rw [hsr]; omega)
    rw [(srFastFirst_spec T P (by decide)).2.2.2.1 hocc, hsr]
  have hlit : srFastFirstLiteral T P = 2 := by
    have hstep : srFastLoopLiteral T P 0 2 0 0 = (1, 2, 1, 0) := by
      rw [srFastLoopLiteral, ite_eq_left (by omega : (0 : ℕ) + 1 < 2)]
      have hd : lcpSA T 0 1 = 0 := by
        rw [lcpSA_eq T (by decide) (by decide)]
        simp only [hsa, T, List.getElem_cons_zero, List.getElem_cons_succ, List.drop_zero,
          List.drop_succ_cons, List.lcpLen_cons_cons]
        decide
      have hmid : (0 + 2) / 2 = 1 := rfl
      dsimp only
      rw [hmid, ite_eq_left (le_refl 0), hd, ite_eq_right (by omega : ¬ (0 < 0))]
      have hextra : 0 + List.lcpLen (P.drop 0) (T.drop ((suffixArray T)[1]! + 0)) = 1 := by
        rw [hsa]
        simp only [P, T, List.drop_zero, show ([0, 1, 2] : List ℕ)[1]! = 1 from rfl, Nat.add_zero,
          List.drop_succ_cons, List.lcpLen_cons_cons_self, List.lcpLen_nil_left]
      rw [hextra]
      have hgo : fastGoLeftLiteral T P 1 1 = false := by
        dsimp only [fastGoLeftLiteral]; rw [hsa]; decide
      rw [hgo]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [srFastLoopLiteral, ite_eq_right (by omega : ¬ (1 + 1 < 2))]
    dsimp only [srFastFirstLiteral]
    have hl0 : List.lcpLen P (T.drop (suffixArray T)[0]!) = 0 := by
      rw [hsa]
      simp only [P, T, show ([0, 1, 2] : List ℕ)[0]! = 0 from rfl, List.drop_zero,
        List.lcpLen_cons_cons]
      decide
    have hr0 : List.lcpLen P (T.drop (suffixArray T)[T.length - 1]!) = 0 := by
      rw [hsa]
      simp only [P, T, show ([0, 1, 2] : List ℕ)[[0, 1, 2].length - 1]! = 2 from rfl,
        List.drop_succ_cons, List.drop_zero, List.lcpLen_cons_cons]
      decide
    rw [hl0, hr0, show T.length - 1 = 2 from rfl, hstep]
    decide
  refine ⟨hsr, hrep, hlit, ?_⟩
  rw [hsr, hlit]
  decide

end FastSearch

end Papers.arxiv_2506_11318
