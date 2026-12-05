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

public import Papers.arxiv_2507_22486.Defs
public import Papers.arxiv_2507_22486.PatienceLIS
public import Papers.arxiv_2507_22486.AugAVLTree
public import Papers.arxiv_2507_22486.OccDS
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Near-Linear Time Subroutines via `AugAVLTree` and `OccIndex`

Implements the deterministic near-linear-time helper routines used by `Approx-LCS`
(`alg:warmup`) and `Better-Approx-LCS` (`alg:better`) in `arXiv:2507.22486`, tracking exact
tree/array/list step counts in `Cslib.Algorithms.Lean.TimeM ℕ`:

## Main definitions

* `buildCountMapTimed`: constructs a balanced-tree symbol-frequency map in `O(m log(m + 1))`.
* `bestMatchTimed`: computes `BestMatch(x, y)` (`lem:BestMatch`, `main.tex:242-250`) in
  `O((|x| + |y|) log(|x| + |y| + 1))`.
* `rfTimed`: computes `RF(x)` (`main.tex:324`) in `O(|x| log(|x| + 1))`.
* `filterFreqAtLeastTimed`: computes `Project(x, Σ_{[f..n]}(x))` (`main.tex:575, 586`) in
  `O(|x| log(|x| + 1))`.
* `lisByTimed`, `ldsByTimed`: compute exact `LIS_π(y)` and `LDS_π(x)` in
  `O((|π| + |y|) log(|π| + |y| + 1))` using a rank `AugAVLTree` and `patienceLISPairsTimed`.
* `lisByOccTimed`: computes exact `LIS_{π'}(Project(y, π'))` using `OccIndex` (`lem:occ-ds`,
  `main.tex:399-401`) in `O((|π'| + |Project(y, π')|) log(|y| + 1))` time without scanning `y`.

## Main results

* `bestMatchTimed_spec`, `rfTimed_spec`, `filterFreqAtLeastTimed_spec`, `lisByTimed_spec`,
  `ldsByTimed_spec`, `lisByOccTimed_spec`: exact functional correctness and `O(· log ·)`
  operation-count bounds.
* `foldl_eraseIdx_reverse_occ`: deleting all indices of `σ` in descending order yields
  `xs.filter (· ≠ σ)` (correctness of `Exclude` via `OccIndex.deleteTimed`, `main.tex:402-404`).
-/

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean
open scoped List

public section

variable {α : Type*} [LinearOrder α]

/-! ### Balanced-Tree Frequency Map (`O(m log(m + 1))`) -/

private theorem replicate_sublist_of_le_count {x : List α} {σ : α} {k : ℕ}
    (hk : k ≤ x.count σ) : List.replicate k σ <+ x := by
  induction x generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; exact List.nil_sublist []
  | cons a rest ih =>
    by_cases h : a = σ
    · subst h
      cases k with
      | zero => exact List.nil_sublist _
      | succ k' =>
        rw [List.count_cons_self] at hk
        exact (ih (by omega)).cons_cons a
    · rw [List.count_cons_of_ne h] at hk
      exact (ih hk).cons a

/-- Increment the stored count of `σ` in a frequency map `t`. -/
def incCountTimed (σ : α) (t : AugAVLTree α ℕ) : TimeM ℕ (AugAVLTree α ℕ) :=
  let lk := t.lookupTimed σ
  let c := lk.ret.getD 0
  let ins := t.insertTimed σ (c + 1)
  ⟨ins.ret, lk.time + ins.time⟩

/-- Build a balanced-tree frequency table mapping every symbol `σ ∈ xs` to `xs.count σ`. -/
def buildCountMapTimed : List α → TimeM ℕ (AugAVLTree α ℕ)
  | [] => ⟨.nil, 1⟩
  | a :: rest =>
    let r := buildCountMapTimed rest
    let u := incCountTimed a r.ret
    ⟨u.ret, r.time + u.time⟩

/-- Representation invariant and `O(m log(m + 1))` time bound for `buildCountMapTimed`. -/
theorem buildCountMapTimed_spec (xs : List α) :
    let res := buildCountMapTimed xs
    res.ret.Valid ∧
    res.ret.cachedSize ≤ xs.length ∧
    (∀ σ c, (σ, c) ∈ res.ret.toList ↔ σ ∈ xs ∧ c = xs.count σ) ∧
    res.time ≤ xs.length * (4 * Nat.log 2 (xs.length + 1) + 2) + 1 := by
  induction xs with
  | nil =>
    exact ⟨AugAVLTree.valid_nil, Nat.zero_le _,
      fun _ _ => by simp [buildCountMapTimed], by simp [buildCountMapTimed]⟩
  | cons a rest ih =>
    obtain ⟨hv, hsz, hmem, htime⟩ := ih
    set t := (buildCountMapTimed rest).ret
    have hlk := AugAVLTree.lookupTimed_spec hv a
    have hcur : (t.lookupTimed a).ret.getD 0 = rest.count a := by
      cases h : (t.lookupTimed a).ret with
      | none =>
        have hnot : a ∉ t.toList.map Prod.fst := hlk.2.1.mp h
        have ha_not : a ∉ rest := by
          intro harest
          have hm : (a, rest.count a) ∈ t.toList := (hmem a (rest.count a)).mpr ⟨harest, rfl⟩
          exact hnot (List.mem_map.mpr ⟨(a, rest.count a), hm, rfl⟩)
        simp [List.count_eq_zero.mpr ha_not]
      | some c =>
        have hm := (hlk.1 c).mp h
        exact ((hmem a c).mp hm).2
    have hv' : (t.insertTimed a ((t.lookupTimed a).ret.getD 0 + 1)).ret.Valid :=
      AugAVLTree.insertTimed_valid hv a _
    have hmem' : ∀ σ c,
        (σ, c) ∈ (t.insertTimed a ((t.lookupTimed a).ret.getD 0 + 1)).ret.toList ↔
          σ ∈ a :: rest ∧ c = (a :: rest).count σ := by
      intro σ c
      rw [AugAVLTree.mem_toList_insertTimed hv, hcur]
      by_cases hσ : σ = a
      · subst hσ
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false,
          List.mem_cons_self, List.count_cons_self]
      · simp only [hσ, false_and, ne_eq, not_false_eq_true, true_and, false_or,
          hmem, List.mem_cons, List.count_cons_of_ne (Ne.symm hσ)]
    have hsz' : (t.insertTimed a ((t.lookupTimed a).ret.getD 0 + 1)).ret.cachedSize ≤
        (a :: rest).length := by
      rw [← hv'.2.length_toList]
      have hnd : ((t.insertTimed a ((t.lookupTimed a).ret.getD 0 + 1)).ret.toList.map
          Prod.fst).Nodup :=
        (AugAVLTree.pairwise_lt_map_fst_toList hv'.1.ordered).imp fun h => ne_of_lt h
      have hsub : (t.insertTimed a ((t.lookupTimed a).ret.getD 0 + 1)).ret.toList.map Prod.fst ⊆
          a :: rest := by
        intro σ hσ
        obtain ⟨⟨_, c⟩, hm, rfl⟩ := List.mem_map.mp hσ
        exact ((hmem' _ c).mp hm).1
      calc
        _ = ((t.insertTimed a _).ret.toList.map Prod.fst).length := (List.length_map _).symm
        _ = ((t.insertTimed a _).ret.toList.map Prod.fst).toFinset.card :=
            (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (a :: rest).toFinset.card := Finset.card_le_card fun σ hσ =>
            List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hσ))
        _ ≤ (a :: rest).length := List.toFinset_card_le _
    have hh : t.cachedHeight ≤ 2 * Nat.log 2 ((a :: rest).length + 1) := by
      have h1 := hv.cachedHeight_le_two_mul_log
      have h2 : Nat.log 2 (t.cachedSize + 1) ≤ Nat.log 2 ((a :: rest).length + 1) :=
        Nat.log_mono_right (by simp; omega)
      omega
    have ht_ins := AugAVLTree.insertTimed_time_le hv a ((t.lookupTimed a).ret.getD 0 + 1)
    have ht_lk := hlk.2.2
    have hlog_mono : Nat.log 2 (rest.length + 1) ≤ Nat.log 2 ((a :: rest).length + 1) :=
      Nat.log_mono_right (by simp)
    have htime' : (buildCountMapTimed (a :: rest)).time ≤
        (a :: rest).length * (4 * Nat.log 2 ((a :: rest).length + 1) + 2) + 1 := by
      dsimp only [buildCountMapTimed, incCountTimed]
      have hmul : rest.length * (4 * Nat.log 2 (rest.length + 1) + 2) ≤
          rest.length * (4 * Nat.log 2 ((a :: rest).length + 1) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hadd : (a :: rest).length * (4 * Nat.log 2 ((a :: rest).length + 1) + 2) =
          rest.length * (4 * Nat.log 2 ((a :: rest).length + 1) + 2) +
            (4 * Nat.log 2 ((a :: rest).length + 1) + 2) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp only [t] at hh ht_ins ht_lk
      omega
    exact ⟨hv', hsz', hmem', htime'⟩

/-! ### Timed `BestMatch(x, y)` (`lem:BestMatch`, `main.tex:242-250`) -/

private def bestMatchScanTimed (my : AugAVLTree α ℕ) :
    List (α × ℕ) → Option (α × ℕ) → TimeM ℕ (Option (α × ℕ))
  | [], best => ⟨best, 1⟩
  | (σ, cx) :: rest, best =>
    let lk := my.lookupTimed σ
    let m := min cx (lk.ret.getD 0)
    let best' :=
      match best with
      | none => some (σ, m)
      | some (_, b) => if b < m then some (σ, m) else best
    let tail := bestMatchScanTimed my rest best'
    ⟨tail.ret, lk.time + tail.time + 1⟩

private theorem bestMatchScanTimed_spec {my : AugAVLTree α ℕ}
    (hmyV : my.Valid) :
    ∀ (entries : List (α × ℕ)) (best : Option (α × ℕ)),
      (bestMatchScanTimed my entries best).time ≤
        entries.length * (my.cachedHeight + 2) + 1 := by
  intro entries
  induction entries with
  | nil => intro _; simp [bestMatchScanTimed]
  | cons hd rest ih =>
    intro best
    rcases hd with ⟨σ, cx⟩
    have hlk := (AugAVLTree.lookupTimed_spec hmyV σ).2.2
    dsimp only [bestMatchScanTimed]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hlk (ih _)) 1) ?_
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem bestMatchScanTimed_correct {x y : List α} {my : AugAVLTree α ℕ}
    (hmyV : my.Valid)
    (hmyM : ∀ σ c, (σ, c) ∈ my.toList ↔ σ ∈ y ∧ c = y.count σ) :
    ∀ (entries : List (α × ℕ)) (best : Option (α × ℕ)),
      (∀ p ∈ entries, p.2 = x.count p.1) →
      (∀ b k, best = some (b, k) → k = matchCount x y b) →
      (∀ b k, (bestMatchScanTimed my entries best).ret = some (b, k) →
        k = matchCount x y b ∧
        (∀ b₀ k₀, best = some (b₀, k₀) → k₀ ≤ k) ∧
        (∀ p ∈ entries, matchCount x y p.1 ≤ k)) ∧
      ((bestMatchScanTimed my entries best).ret = none → best = none ∧ entries = []) := by
  intro entries
  induction entries with
  | nil =>
    intro best _ hbest
    dsimp only [bestMatchScanTimed]
    exact ⟨fun b k h => ⟨hbest b k h, fun _ _ h0 => by rw [h] at h0; cases h0; exact le_rfl,
      fun _ hp => nomatch hp⟩, fun h => ⟨h, rfl⟩⟩
  | cons hd rest ih =>
    intro best hent hbest
    rcases hd with ⟨σ, cx⟩
    have hcx : cx = x.count σ := hent (σ, cx) List.mem_cons_self
    have hlk := AugAVLTree.lookupTimed_spec hmyV σ
    have hcy : (my.lookupTimed σ).ret.getD 0 = y.count σ := by
      cases h : (my.lookupTimed σ).ret with
      | none =>
        have hnot : σ ∉ my.toList.map Prod.fst := hlk.2.1.mp h
        have hny : σ ∉ y := fun hy =>
          hnot (List.mem_map.mpr ⟨(σ, y.count σ), (hmyM σ _).mpr ⟨hy, rfl⟩, rfl⟩)
        simp [List.count_eq_zero.mpr hny]
      | some c => exact ((hmyM σ c).mp ((hlk.1 c).mp h)).2
    have hm_eq : min cx ((my.lookupTimed σ).ret.getD 0) = matchCount x y σ := by
      rw [hcx, hcy]; rfl
    have hrest_ent : ∀ p ∈ rest, p.2 = x.count p.1 :=
      fun p hp => hent p (List.mem_cons_of_mem _ hp)
    dsimp only [bestMatchScanTimed]
    cases best with
    | none =>
      dsimp only
      have hspec := ih (some (σ, min cx ((my.lookupTimed σ).ret.getD 0))) hrest_ent
        (fun _ _ h0 => by cases h0; exact hm_eq)
      refine ⟨fun b k h => ?_, fun h => by cases (hspec.2 h).1⟩
      obtain ⟨h1, h2, h3⟩ := hspec.1 b k h
      refine ⟨h1, (fun _ _ h0 => by cases h0), fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hm_eq ▸ h2 σ _ rfl
      · exact h3 p hp'
    | some p₀ =>
      rcases p₀ with ⟨b₀, k₀⟩
      dsimp only
      have hk₀ : k₀ = matchCount x y b₀ := hbest b₀ k₀ rfl
      split_ifs with hlt
      · have hspec := ih (some (σ, min cx ((my.lookupTimed σ).ret.getD 0))) hrest_ent
          (fun _ _ h0 => by cases h0; exact hm_eq)
        refine ⟨fun b k h => ?_, fun h => by cases (hspec.2 h).1⟩
        obtain ⟨h1, h2, h3⟩ := hspec.1 b k h
        have hm_le : min cx ((my.lookupTimed σ).ret.getD 0) ≤ k := h2 σ _ rfl
        refine ⟨h1, fun _ _ h0 => by cases h0; omega, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hm_eq ▸ hm_le
        · exact h3 p hp'
      · have hspec := ih (some (b₀, k₀)) hrest_ent (fun _ _ h0 => by cases h0; exact hk₀)
        refine ⟨fun b k h => ?_, fun h => by cases (hspec.2 h).1⟩
        obtain ⟨h1, h2, h3⟩ := hspec.1 b k h
        have hk₀_le : k₀ ≤ k := h2 b₀ k₀ rfl
        refine ⟨h1, fun _ _ h0 => by cases h0; exact hk₀_le, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [← hm_eq]; omega
        · exact h3 p hp'

/-- Near-linear-time computation of `BestMatch(x, y)` (`lem:BestMatch`, `main.tex:242-250`)
using balanced-tree frequency maps. -/
def bestMatchTimed (x y : List α) : TimeM ℕ (List α) :=
  let mx := buildCountMapTimed x
  let my := buildCountMapTimed y
  let entries := mx.ret.toListTimed
  let scan := bestMatchScanTimed my.ret entries.ret none
  match scan.ret with
  | none => ⟨[], mx.time + my.time + entries.time + scan.time + 1⟩
  | some (σ, k) => ⟨List.replicate k σ, mx.time + my.time + entries.time + scan.time + k + 1⟩

/-- Correctness, optimality (`∀ σ, Match(x, y, σ) ≤ |ret|`), and `O(n log(n + 1))` time bound
for `bestMatchTimed`. -/
theorem bestMatchTimed_spec (x y : List α) :
    let res := bestMatchTimed x y
    res.ret <+ x ∧ res.ret <+ y ∧
    (∀ σ, matchCount x y σ ≤ res.ret.length) ∧
    res.time ≤ (x.length + y.length) * (6 * Nat.log 2 (x.length + y.length + 1) + 10) + 6 := by
  obtain ⟨hmxV, hmxSz, hmxM, hmxT⟩ := buildCountMapTimed_spec x
  obtain ⟨hmyV, hmySz, hmyM, hmyT⟩ := buildCountMapTimed_spec y
  obtain ⟨hentRet, hentT⟩ := AugAVLTree.toListTimed_spec (buildCountMapTimed x).ret hmxV.2
  have hscanT := bestMatchScanTimed_spec hmyV (buildCountMapTimed x).ret.toListTimed.ret none
  have hentProp : ∀ p ∈ (buildCountMapTimed x).ret.toListTimed.ret, p.2 = x.count p.1 := by
    intro p hp
    rw [hentRet] at hp
    exact ((hmxM p.1 p.2).mp hp).2
  have hscanC := bestMatchScanTimed_correct (x := x) hmyV hmyM _ none hentProp
    (fun _ _ h => by cases h)
  have hlen_ent : (buildCountMapTimed x).ret.toListTimed.ret.length ≤ x.length := by
    rw [hentRet, hmxV.2.length_toList]; exact hmxSz
  set n := x.length + y.length
  have hlogx : Nat.log 2 (x.length + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  have hlogy : Nat.log 2 (y.length + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  have hhmy : (buildCountMapTimed y).ret.cachedHeight ≤ 2 * Nat.log 2 (n + 1) :=
    hmyV.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hscanT' : (bestMatchScanTimed (buildCountMapTimed y).ret
      (buildCountMapTimed x).ret.toListTimed.ret none).time ≤
      x.length * (2 * Nat.log 2 (n + 1) + 2) + 1 := by
    have h1 := Nat.mul_le_mul hlen_ent (Nat.add_le_add_right hhmy 2)
    omega
  have hmxT' : (buildCountMapTimed x).time ≤ x.length * (4 * Nat.log 2 (n + 1) + 2) + 1 := by
    have := Nat.mul_le_mul_left x.length (show 4 * Nat.log 2 (x.length + 1) + 2 ≤
      4 * Nat.log 2 (n + 1) + 2 by omega)
    omega
  have hmyT' : (buildCountMapTimed y).time ≤ y.length * (4 * Nat.log 2 (n + 1) + 2) + 1 := by
    have := Nat.mul_le_mul_left y.length (show 4 * Nat.log 2 (y.length + 1) + 2 ≤
      4 * Nat.log 2 (n + 1) + 2 by omega)
    omega
  have hentT' : (buildCountMapTimed x).ret.toListTimed.time ≤ 3 * x.length + 1 := by omega
  have hsum_base :
      (buildCountMapTimed x).time + (buildCountMapTimed y).time +
        (buildCountMapTimed x).ret.toListTimed.time +
        (bestMatchScanTimed (buildCountMapTimed y).ret
          (buildCountMapTimed x).ret.toListTimed.ret none).time + x.length + 1 ≤
      n * (6 * Nat.log 2 (n + 1) + 10) + 6 := by
    have hx_part :
        x.length * (4 * Nat.log 2 (n + 1) + 2) + x.length * (2 * Nat.log 2 (n + 1) + 2) +
          4 * x.length ≤ x.length * (6 * Nat.log 2 (n + 1) + 10) := by
      have : x.length * (6 * Nat.log 2 (n + 1) + 10) =
          x.length * (4 * Nat.log 2 (n + 1) + 2) + x.length * (2 * Nat.log 2 (n + 1) + 2) +
            6 * x.length := by ring
      omega
    have hy_part :
        y.length * (4 * Nat.log 2 (n + 1) + 2) ≤ y.length * (6 * Nat.log 2 (n + 1) + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsplit : n * (6 * Nat.log 2 (n + 1) + 10) =
        x.length * (6 * Nat.log 2 (n + 1) + 10) + y.length * (6 * Nat.log 2 (n + 1) + 10) :=
      Nat.add_mul _ _ _
    omega
  dsimp only [bestMatchTimed]
  cases h : (bestMatchScanTimed (buildCountMapTimed y).ret
      (buildCountMapTimed x).ret.toListTimed.ret none).ret with
  | none =>
    dsimp only
    have hent_nil : (buildCountMapTimed x).ret.toList = [] := by
      rw [← hentRet]; exact (hscanC.2 h).2
    have hx_nil : x = [] := by
      cases hx : x with
      | nil => rfl
      | cons a rest =>
        have hm : (a, (a :: rest).count a) ∈ (buildCountMapTimed x).ret.toList :=
          (hmxM a _).mpr ⟨hx ▸ List.mem_cons_self, by rw [hx]⟩
        rw [hent_nil] at hm; cases hm
    subst hx_nil
    exact ⟨List.nil_sublist _, List.nil_sublist _,
      fun σ => by simp [matchCount_nil_left], by omega⟩
  | some p =>
    rcases p with ⟨σ, k⟩
    dsimp only
    obtain ⟨hk_eq, _, hall⟩ := hscanC.1 σ k h
    have hkx : k ≤ x.count σ := hk_eq ▸ Nat.min_le_left _ _
    have hky : k ≤ y.count σ := hk_eq ▸ Nat.min_le_right _ _
    have hsub_x : List.replicate k σ <+ x := replicate_sublist_of_le_count hkx
    have hsub_y : List.replicate k σ <+ y := replicate_sublist_of_le_count hky
    have hall_σ : ∀ τ, matchCount x y τ ≤ (List.replicate k σ).length := by
      intro τ
      rw [List.length_replicate]
      by_cases hτx : τ ∈ x
      · exact hall (τ, x.count τ) (by rw [hentRet]; exact (hmxM τ _).mpr ⟨hτx, rfl⟩)
      · rw [matchCount_eq_zero_of_not_mem_left hτx]; exact Nat.zero_le _
    have hk_le_x : k ≤ x.length := by
      have := hsub_x.length_le; simp only [List.length_replicate] at this; exact this
    refine ⟨hsub_x, hsub_y, hall_σ, by omega⟩

/-! ### Timed `RF(x)` (`main.tex:324`) and Frequency Filtering (`main.tex:575, 586`) -/

private def rfLoopTimed : List α → AugAVLTree α Unit → List α → TimeM ℕ (List α)
  | [], _, revAcc => ⟨revAcc.reverse, revAcc.length + 1⟩
  | a :: rest, seen, revAcc =>
    let lk := seen.lookupTimed a
    match lk.ret with
    | some () =>
      let tail := rfLoopTimed rest seen revAcc
      ⟨tail.ret, lk.time + tail.time + 1⟩
    | none =>
      let ins := seen.insertTimed a ()
      let tail := rfLoopTimed rest ins.ret (a :: revAcc)
      ⟨tail.ret, lk.time + ins.time + tail.time + 1⟩

private theorem rfLoopTimed_spec :
    ∀ (xs revAcc : List α) (seen : AugAVLTree α Unit),
      seen.Valid →
      (∀ σ, σ ∈ seen.toList.map Prod.fst ↔ σ ∈ revAcc) →
      revAcc.Nodup →
      let res := rfLoopTimed xs seen revAcc
      res.ret = List.eraseDupsBy.loop (· == ·) xs revAcc ∧
      res.time ≤
        xs.length * (4 * Nat.log 2 (revAcc.length + xs.length + 1) + 4) +
          (revAcc.length + xs.length) + 1 := by
  intro xs
  induction xs with
  | nil =>
    intro revAcc seen _ _ _
    simp [rfLoopTimed, List.eraseDupsBy.loop]
  | cons a rest ih =>
    intro revAcc seen hv hseen hnd
    have hlk := AugAVLTree.lookupTimed_spec hv a
    have hsz_le : seen.cachedSize ≤ revAcc.length := by
      rw [← hv.2.length_toList]
      have hnd_s : (seen.toList.map Prod.fst).Nodup :=
        (AugAVLTree.pairwise_lt_map_fst_toList hv.1.ordered).imp fun h => ne_of_lt h
      calc
        seen.toList.length = (seen.toList.map Prod.fst).length := (List.length_map _).symm
        _ = (seen.toList.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd_s).symm
        _ ≤ revAcc.toFinset.card := Finset.card_le_card fun σ hσ =>
            List.mem_toFinset.mpr ((hseen σ).mp (List.mem_toFinset.mp hσ))
        _ ≤ revAcc.length := List.toFinset_card_le _
    have hh : seen.cachedHeight ≤ 2 * Nat.log 2 (revAcc.length + (a :: rest).length + 1) :=
      hv.cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by simp; omega)))
    dsimp only [rfLoopTimed]
    cases h : (seen.lookupTimed a).ret with
    | some u =>
      rcases u with ⟨⟩
      dsimp only
      have ha_seen : a ∈ revAcc :=
        (hseen a).mp (List.mem_map.mpr ⟨(a, ()), (hlk.1 ()).mp h, rfl⟩)
      obtain ⟨ht_ret, ht_t⟩ := ih revAcc seen hv hseen hnd
      refine ⟨?_, ?_⟩
      · rw [ht_ret]
        have hany : revAcc.any (fun b => a == b) = true :=
          List.any_eq_true.mpr ⟨a, ha_seen, beq_self_eq_true a⟩
        conv_rhs => unfold List.eraseDupsBy.loop
        simp [hany]
      · have hlog : Nat.log 2 (revAcc.length + rest.length + 1) ≤
            Nat.log 2 (revAcc.length + (rest.length + 1) + 1) :=
          Nat.log_mono_right (by omega)
        have hmul := Nat.mul_le_mul_left rest.length
          (show 4 * Nat.log 2 (revAcc.length + rest.length + 1) + 4 ≤
            4 * Nat.log 2 (revAcc.length + (rest.length + 1) + 1) + 4 by omega)
        have hsplit :
            (rest.length + 1) * (4 * Nat.log 2 (revAcc.length + (rest.length + 1) + 1) + 4) =
            rest.length * (4 * Nat.log 2 (revAcc.length + (rest.length + 1) + 1) + 4) +
              (4 * Nat.log 2 (revAcc.length + (rest.length + 1) + 1) + 4) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hlk_t := hlk.2.2
        simp only [List.length_cons] at hh ⊢
        omega
    | none =>
      dsimp only
      have ha_not : a ∉ revAcc := fun hm => (hlk.2.1.mp h) ((hseen a).mpr hm)
      have hv' := AugAVLTree.insertTimed_valid hv a ()
      have hseen' : ∀ σ, σ ∈ (seen.insertTimed a ()).ret.toList.map Prod.fst ↔ σ ∈ a :: revAcc := by
        intro σ
        simp only [List.mem_map, Prod.exists, AugAVLTree.mem_toList_insertTimed hv, List.mem_cons]
        constructor
        · rintro ⟨σ', ⟨⟩, ⟨h1, _⟩ | ⟨_, hm⟩, rfl⟩
          · exact Or.inl h1
          · exact Or.inr ((hseen _).mp (List.mem_map.mpr ⟨(_, ()), hm, rfl⟩))
        · rintro (rfl | hσ)
          · exact ⟨σ, (), Or.inl ⟨rfl, trivial⟩, rfl⟩
          · obtain ⟨⟨σ', ⟨⟩⟩, hm, rfl⟩ := List.mem_map.mp ((hseen σ).mpr hσ)
            have hne : σ' ≠ a := fun heq => ha_not (heq ▸ hσ)
            exact ⟨σ', (), Or.inr ⟨hne, hm⟩, rfl⟩
      have hnd' : (a :: revAcc).Nodup := List.nodup_cons.mpr ⟨ha_not, hnd⟩
      obtain ⟨ht_ret, ht_t⟩ := ih (a :: revAcc) (seen.insertTimed a ()).ret hv' hseen' hnd'
      refine ⟨?_, ?_⟩
      · rw [ht_ret]
        have hany : revAcc.any (fun b => a == b) = false := by
          rw [Bool.eq_false_iff]
          intro htrue
          obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp htrue
          exact ha_not ((beq_iff_eq.mp hab).symm ▸ hb)
        conv_rhs => unfold List.eraseDupsBy.loop
        simp [hany]
      · have hlen_eq : (a :: revAcc).length + rest.length = revAcc.length + (a :: rest).length := by
          simp; omega
        rw [hlen_eq] at ht_t
        have hlk_t := hlk.2.2
        have hins_t := AugAVLTree.insertTimed_time_le hv a ()
        have hsplit :
            (a :: rest).length * (4 * Nat.log 2 (revAcc.length + (a :: rest).length + 1) + 4) =
            rest.length * (4 * Nat.log 2 (revAcc.length + (a :: rest).length + 1) + 4) +
              (4 * Nat.log 2 (revAcc.length + (a :: rest).length + 1) + 4) := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- Near-linear-time computation of `RF(x)` (`main.tex:324`). -/
def rfTimed (x : List α) : TimeM ℕ (List α) :=
  rfLoopTimed x .nil []

/-- Exactness (`(rfTimed x).ret = rf x`) and `O(|x| log(|x| + 1))` time bound for `rfTimed`. -/
theorem rfTimed_spec (x : List α) :
    (rfTimed x).ret = rf x ∧
    (rfTimed x).time ≤ x.length * (4 * Nat.log 2 (x.length + 1) + 5) + 1 := by
  obtain ⟨hret, ht⟩ :=
    rfLoopTimed_spec x [] .nil AugAVLTree.valid_nil (fun _ => by simp) List.nodup_nil
  refine ⟨?_, ?_⟩
  · rw [rf_eq_eraseDups]
    simpa [rfTimed, List.eraseDups, List.eraseDupsBy] using hret
  · simp only [rfTimed, List.length_nil, Nat.zero_add] at ht ⊢
    have hmul : x.length * (4 * Nat.log 2 (x.length + 1) + 4) + x.length =
        x.length * (4 * Nat.log 2 (x.length + 1) + 5) := by ring
    omega

/-! ### Timed Frequency Filtering (`Project(x, Σ_{[f..n]}(x))`, `main.tex:575, 586`) -/

private def filterByCountMapTimed (mx : AugAVLTree α ℕ) (f : ℕ) : List α → TimeM ℕ (List α)
  | [] => ⟨[], 1⟩
  | a :: rest =>
    let lk := mx.lookupTimed a
    let tail := filterByCountMapTimed mx f rest
    if f ≤ lk.ret.getD 0 then
      ⟨a :: tail.ret, lk.time + tail.time + 1⟩
    else
      ⟨tail.ret, lk.time + tail.time + 1⟩

/-- Near-linear-time computation of `Project(x, Σ_{[f..n]}(x))` (`main.tex:575, 586`). -/
def filterFreqAtLeastTimed (x : List α) (f : ℕ) : TimeM ℕ (List α) :=
  let mx := buildCountMapTimed x
  let flt := filterByCountMapTimed mx.ret f x
  ⟨flt.ret, mx.time + flt.time⟩

/-- Exactness and `O(|x| log(|x| + 1))` time bound for `filterFreqAtLeastTimed`. -/
theorem filterFreqAtLeastTimed_spec (x : List α) (f : ℕ) :
    (filterFreqAtLeastTimed x f).ret = project x (freqAtLeast x f) ∧
    (filterFreqAtLeastTimed x f).time ≤ x.length * (6 * Nat.log 2 (x.length + 1) + 4) + 2 := by
  obtain ⟨hmxV, hmxSz, hmxM, hmxT⟩ := buildCountMapTimed_spec x
  set mx := (buildCountMapTimed x).ret
  have hloop : ∀ ys : List α, (∀ a ∈ ys, a ∈ x) →
      (filterByCountMapTimed mx f ys).ret = project ys (freqAtLeast x f) ∧
      (filterByCountMapTimed mx f ys).time ≤ ys.length * (mx.cachedHeight + 2) + 1 := by
    intro ys
    induction ys with
    | nil => intro _; simp [filterByCountMapTimed]
    | cons a rest ih =>
      intro hsub
      obtain ⟨ht_ret, ht_t⟩ := ih fun b hb => hsub b (List.mem_cons_of_mem _ hb)
      have ha_x : a ∈ x := hsub a List.mem_cons_self
      have hlk := AugAVLTree.lookupTimed_spec hmxV a
      have hc : (mx.lookupTimed a).ret.getD 0 = x.count a := by
        have hsome : (mx.lookupTimed a).ret = some (x.count a) :=
          (hlk.1 (x.count a)).mpr ((hmxM a (x.count a)).mpr ⟨ha_x, rfl⟩)
        simp [hsome]
      have hmem_f : a ∈ freqAtLeast x f ↔ f ≤ x.count a := by
        rw [mem_freqAtLeast]
        exact ⟨fun h => h.2, fun h => ⟨ha_x, h⟩⟩
      dsimp only [filterByCountMapTimed]
      rw [hc]
      split_ifs with hf
      · refine ⟨?_, ?_⟩
        · rw [ht_ret, project_cons]; simp [hmem_f.mpr hf]
        · dsimp only; have := hlk.2.2; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · refine ⟨?_, ?_⟩
        · have hnf : a ∉ freqAtLeast x f := fun hm => hf (hmem_f.mp hm)
          rw [ht_ret, project_cons]; simp [hnf]
        · dsimp only; have := hlk.2.2; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨hret, ht_f⟩ := hloop x fun _ h => h
  have hh : mx.cachedHeight ≤ 2 * Nat.log 2 (x.length + 1) :=
    hmxV.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hmul : x.length * (mx.cachedHeight + 2) ≤ x.length * (2 * Nat.log 2 (x.length + 1) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsum : x.length * (4 * Nat.log 2 (x.length + 1) + 2) +
      x.length * (2 * Nat.log 2 (x.length + 1) + 2) =
      x.length * (6 * Nat.log 2 (x.length + 1) + 4) := by ring
  exact ⟨hret, by dsimp only [filterFreqAtLeastTimed]; dsimp only [mx] at ht_f hmul; omega⟩

/-! ### Timed Rank Map, `lisByTimed`, `ldsByTimed`, and `lisByOccTimed` -/

private def buildRankMapLoop : List α → ℕ → AugAVLTree α ℕ → TimeM ℕ (AugAVLTree α ℕ)
  | [], _, t => ⟨t, 1⟩
  | a :: rest, r, t =>
    let ins := t.insertTimed a r
    let tail := buildRankMapLoop rest (r + 1) ins.ret
    ⟨tail.ret, ins.time + tail.time⟩

/-- Build a balanced-tree rank map assigning each symbol `σ ∈ π` its index `π.idxOf σ`
(for `π.Nodup`). -/
def buildRankMapTimed (π : List α) : TimeM ℕ (AugAVLTree α ℕ) :=
  buildRankMapLoop π 0 .nil

private theorem buildRankMapLoop_spec :
    ∀ (ys : List α) (base : ℕ) (t : AugAVLTree α ℕ),
      t.Valid →
      t.cachedSize ≤ base →
      ys.Nodup →
      (∀ σ ∈ ys, σ ∉ t.toList.map Prod.fst) →
      let res := buildRankMapLoop ys base t
      res.ret.Valid ∧
      res.ret.cachedSize ≤ base + ys.length ∧
      (∀ σ r, (σ, r) ∈ res.ret.toList ↔
        (σ, r) ∈ t.toList ∨ (σ ∈ ys ∧ r = base + ys.idxOf σ)) ∧
      res.time ≤ ys.length * (2 * Nat.log 2 (base + ys.length + 1) + 1) + 1 := by
  intro ys
  induction ys with
  | nil =>
    intro base t hv hsz _ _
    exact ⟨hv, by simpa [buildRankMapLoop] using hsz,
      fun _ _ => by simp [buildRankMapLoop], by simp [buildRankMapLoop]⟩
  | cons a rest ih =>
    intro base t hv hsz hnd hdisj
    rw [List.nodup_cons] at hnd
    have hv' := AugAVLTree.insertTimed_valid hv a base
    have ha_not : a ∉ t.toList.map Prod.fst := hdisj a List.mem_cons_self
    have hsz' : (t.insertTimed a base).ret.cachedSize ≤ base + 1 := by
      rw [← hv'.2.length_toList]
      have hsub : (t.insertTimed a base).ret.toList.map Prod.fst ⊆
          a :: t.toList.map Prod.fst := by
        intro σ hσ
        obtain ⟨⟨_, r⟩, hm, rfl⟩ := List.mem_map.mp hσ
        rw [AugAVLTree.mem_toList_insertTimed hv] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨_, hm'⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(_, r), hm', rfl⟩)
      have hnd' : ((t.insertTimed a base).ret.toList.map Prod.fst).Nodup :=
        (AugAVLTree.pairwise_lt_map_fst_toList hv'.1.ordered).imp fun h => ne_of_lt h
      calc
        _ = ((t.insertTimed a base).ret.toList.map Prod.fst).length := (List.length_map _).symm
        _ = ((t.insertTimed a base).ret.toList.map Prod.fst).toFinset.card :=
            (List.toFinset_card_of_nodup hnd').symm
        _ ≤ (a :: t.toList.map Prod.fst).toFinset.card := Finset.card_le_card fun σ hσ =>
            List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hσ))
        _ ≤ (a :: t.toList.map Prod.fst).length := List.toFinset_card_le _
        _ = t.toList.length + 1 := by simp
        _ = t.cachedSize + 1 := by rw [hv.2.length_toList]
        _ ≤ base + 1 := by omega
    have hdisj' : ∀ σ ∈ rest, σ ∉ (t.insertTimed a base).ret.toList.map Prod.fst := by
      intro σ hσ hm
      obtain ⟨⟨_, r⟩, hm', rfl⟩ := List.mem_map.mp hm
      rw [AugAVLTree.mem_toList_insertTimed hv] at hm'
      rcases hm' with ⟨rfl, _⟩ | ⟨_, hm''⟩
      · exact hnd.1 hσ
      · exact hdisj _ (List.mem_cons_of_mem _ hσ) (List.mem_map.mpr ⟨(_, r), hm'', rfl⟩)
    obtain ⟨hv_f, hsz_f, hmem_f, ht_f⟩ := ih (base + 1) _ hv' hsz' hnd.2 hdisj'
    have hlen_eq : base + 1 + rest.length = base + (a :: rest).length := by simp; omega
    refine ⟨hv_f, hlen_eq ▸ hsz_f, ?_, ?_⟩
    · intro σ r
      dsimp only [buildRankMapLoop]
      rw [hmem_f, AugAVLTree.mem_toList_insertTimed hv]
      by_cases hσ : σ = a
      · subst hσ
        have hnot_t : ∀ r', (σ, r') ∉ t.toList := fun r' hm =>
          ha_not (List.mem_map.mpr ⟨(σ, r'), hm, rfl⟩)
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, hnd.1,
          hnot_t, false_or, List.mem_cons_self, List.idxOf_cons_self, Nat.add_zero]
      · simp only [hσ, false_and, ne_eq, not_false_eq_true, true_and, false_or,
          List.mem_cons, List.idxOf_cons_ne _ (Ne.symm hσ)]
        have : base + 1 + rest.idxOf σ = base + (rest.idxOf σ + 1) := by omega
        rw [this]
    · have hh : t.cachedHeight ≤ 2 * Nat.log 2 (base + (a :: rest).length + 1) :=
        hv.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by simp; omega)))
      have hins := AugAVLTree.insertTimed_time_le hv a base
      rw [hlen_eq] at ht_f
      dsimp only [buildRankMapLoop]
      have hsplit : (a :: rest).length * (2 * Nat.log 2 (base + (a :: rest).length + 1) + 1) =
          rest.length * (2 * Nat.log 2 (base + (a :: rest).length + 1) + 1) +
            (2 * Nat.log 2 (base + (a :: rest).length + 1) + 1) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Exact rank-map specification and `O(|π| log(|π| + 1))` bound for `buildRankMapTimed`. -/
theorem buildRankMapTimed_spec {π : List α} (hnd : π.Nodup) :
    let res := buildRankMapTimed π
    res.ret.Valid ∧
    res.ret.cachedSize ≤ π.length ∧
    (∀ σ r, (σ, r) ∈ res.ret.toList ↔ σ ∈ π ∧ r = π.idxOf σ) ∧
    res.time ≤ π.length * (2 * Nat.log 2 (π.length + 1) + 1) + 1 := by
  have h := buildRankMapLoop_spec π 0 .nil AugAVLTree.valid_nil (Nat.zero_le 0) hnd (by simp)
  simpa [buildRankMapTimed] using h

private def tagRanksTimed (rm : AugAVLTree α ℕ) (rev? : Bool) (lenπ : ℕ) :
    List α → TimeM ℕ (List (α × ℕ))
  | [] => ⟨[], 1⟩
  | a :: rest =>
    let lk := rm.lookupTimed a
    let tail := tagRanksTimed rm rev? lenπ rest
    match lk.ret with
    | none => ⟨tail.ret, lk.time + tail.time + 1⟩
    | some r =>
      let key := if rev? then lenπ - r else r
      ⟨(a, key) :: tail.ret, lk.time + tail.time + 1⟩

private theorem tagRanksTimed_spec {π : List α} {rm : AugAVLTree α ℕ}
    (hrmV : rm.Valid) (hrmM : ∀ σ r, (σ, r) ∈ rm.toList ↔ σ ∈ π ∧ r = π.idxOf σ)
    (rev? : Bool) (ys : List α) :
    (tagRanksTimed rm rev? π.length ys).ret =
      (project ys π.toFinset).map (fun a => (a, if rev? then π.length - π.idxOf a else π.idxOf a)) ∧
    (tagRanksTimed rm rev? π.length ys).time ≤ ys.length * (rm.cachedHeight + 2) + 1 := by
  induction ys with
  | nil => simp [tagRanksTimed]
  | cons a rest ih =>
    have hlk := AugAVLTree.lookupTimed_spec hrmV a
    dsimp only [tagRanksTimed]
    cases h : (rm.lookupTimed a).ret with
    | none =>
      dsimp only
      have ha_not : a ∉ π := fun hm =>
        (hlk.2.1.mp h) (List.mem_map.mpr ⟨(a, π.idxOf a), (hrmM a _).mpr ⟨hm, rfl⟩, rfl⟩)
      refine ⟨?_, ?_⟩
      · rw [ih.1, project_cons]; simp [ha_not]
      · have := hlk.2.2; have := ih.2; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | some r =>
      dsimp only
      obtain ⟨ha_in, rfl⟩ := (hrmM a r).mp ((hlk.1 r).mp h)
      refine ⟨?_, ?_⟩
      · rw [ih.1, project_cons]; simp [ha_in]
      · have := hlk.2.2; have := ih.2; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Timed exact `LIS_π(y)` using a rank `AugAVLTree` and `patienceLISPairsTimed`
(`main.tex:355, 381`). -/
def lisByTimed (π y : List α) : TimeM ℕ (List α) :=
  let rm := buildRankMapTimed π
  let tagged := tagRanksTimed rm.ret false π.length y
  let lis := patienceLISPairsTimed tagged.ret
  ⟨lis.ret, rm.time + tagged.time + lis.time⟩

/-- Timed exact `LDS_π(x)` using a rank `AugAVLTree` and `patienceLISPairsTimed`. -/
def ldsByTimed (π x : List α) : TimeM ℕ (List α) :=
  let rm := buildRankMapTimed π
  let tagged := tagRanksTimed rm.ret true π.length x
  let lds := patienceLISPairsTimed tagged.ret
  ⟨lds.ret, rm.time + tagged.time + lds.time⟩

private theorem patienceLISPairsTimed_idxOf_spec (π y : List α) :
    let out := (patienceLISPairsTimed ((project y π.toFinset).map fun a => (a, π.idxOf a))).ret
    out <+ project y π.toFinset ∧ out.Pairwise (orderBy π) ∧ out.length = lisLengthBy π y := by
  set proj := project y π.toFinset
  set pairs := proj.map fun a => (a, π.idxOf a)
  obtain ⟨s, hs_sub, hs_pw, hs_fst, hs_len⟩ := patienceLISPairsTimed_spec pairs
  obtain ⟨u, hu_sub, rfl⟩ := List.sublist_map_iff.mp hs_sub
  have hu_eq : u = (patienceLISPairsTimed pairs).ret := by
    have hmap : (u.map fun a => (a, π.idxOf a)).map Prod.fst = u := by
      simp [List.map_map, Function.comp_def]
    simpa [hmap] using hs_fst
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

private theorem patienceLISPairsTimed_revIdxOf_spec (π x : List α) :
    let out :=
      (patienceLISPairsTimed ((project x π.toFinset).map fun a => (a, π.length - π.idxOf a))).ret
    out <+ project x π.toFinset ∧
    out.Pairwise (fun a b => orderBy π b a) ∧
    out.length = ldsLengthBy π x := by
  set proj := project x π.toFinset
  set pairs := proj.map fun a => (a, π.length - π.idxOf a)
  obtain ⟨s, hs_sub, hs_pw, hs_fst, hs_len⟩ := patienceLISPairsTimed_spec pairs
  obtain ⟨u, hu_sub, rfl⟩ := List.sublist_map_iff.mp hs_sub
  have hu_eq : u = (patienceLISPairsTimed pairs).ret := by
    have hmap : (u.map fun a => (a, π.length - π.idxOf a)).map Prod.fst = u := by
      simp [List.map_map, Function.comp_def]
    simpa [hmap] using hs_fst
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

/-- Exactness and `O((|π| + |y|) log(|π| + |y| + 1))` bound for `lisByTimed`. -/
theorem lisByTimed_spec {π : List α} (hnd : π.Nodup) (y : List α) :
    (lisByTimed π y).ret <+ project y π.toFinset ∧
    (lisByTimed π y).ret.Pairwise (orderBy π) ∧
    (lisByTimed π y).ret.length = lisLengthBy π y ∧
    (lisByTimed π y).time ≤
      (π.length + y.length) * (3 * Nat.log 2 (π.length + y.length + 1) + 8) + 5 := by
  obtain ⟨hrmV, hrmSz, hrmM, hrmT⟩ := buildRankMapTimed_spec hnd
  obtain ⟨htagR, htagT⟩ := tagRanksTimed_spec hrmV hrmM false y
  have hlisT := patienceLISPairsTimed_time_le
    (tagRanksTimed (buildRankMapTimed π).ret false π.length y).ret
  have hlen_tag :
      (tagRanksTimed (buildRankMapTimed π).ret false π.length y).ret.length ≤ y.length := by
    rw [htagR, List.length_map]; exact (project_sublist y _).length_le
  set m := π.length + y.length
  have hlogπ : Nat.log 2 (π.length + 1) ≤ Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
  have hlogt : Nat.log 2
      ((tagRanksTimed (buildRankMapTimed π).ret false π.length y).ret.length + 1) ≤
      Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
  have hhrm : (buildRankMapTimed π).ret.cachedHeight ≤ 2 * Nat.log 2 (m + 1) :=
    hrmV.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hspec : (lisByTimed π y).ret <+ project y π.toFinset ∧
      (lisByTimed π y).ret.Pairwise (orderBy π) ∧
      (lisByTimed π y).ret.length = lisLengthBy π y := by
    dsimp only [lisByTimed]
    rw [htagR]
    simpa using patienceLISPairsTimed_idxOf_spec π y
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  dsimp only [lisByTimed]
  have h1 : π.length * (2 * Nat.log 2 (π.length + 1) + 1) ≤
      π.length * (3 * Nat.log 2 (m + 1) + 8) := Nat.mul_le_mul_left _ (by omega)
  have h2 : y.length * ((buildRankMapTimed π).ret.cachedHeight + 2) ≤
      y.length * (2 * Nat.log 2 (m + 1) + 2) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (tagRanksTimed (buildRankMapTimed π).ret false π.length y).ret.length *
      (Nat.log 2 ((tagRanksTimed (buildRankMapTimed π).ret false π.length y).ret.length + 1) + 5) ≤
      y.length * (Nat.log 2 (m + 1) + 5) := Nat.mul_le_mul hlen_tag (by omega)
  have hy : y.length * (2 * Nat.log 2 (m + 1) + 2) + y.length * (Nat.log 2 (m + 1) + 5) ≤
      y.length * (3 * Nat.log 2 (m + 1) + 8) := by
    have : y.length * (3 * Nat.log 2 (m + 1) + 8) =
        y.length * (2 * Nat.log 2 (m + 1) + 2) + y.length * (Nat.log 2 (m + 1) + 5) +
          y.length := by ring
    omega
  have hsplit : m * (3 * Nat.log 2 (m + 1) + 8) =
      π.length * (3 * Nat.log 2 (m + 1) + 8) + y.length * (3 * Nat.log 2 (m + 1) + 8) :=
    Nat.add_mul _ _ _
  omega

/-- Exactness and `O((|π| + |x|) log(|π| + |x| + 1))` bound for `ldsByTimed`. -/
theorem ldsByTimed_spec {π : List α} (hnd : π.Nodup) (x : List α) :
    (ldsByTimed π x).ret <+ project x π.toFinset ∧
    (ldsByTimed π x).ret.Pairwise (fun a b => orderBy π b a) ∧
    (ldsByTimed π x).ret.length = ldsLengthBy π x ∧
    (ldsByTimed π x).time ≤
      (π.length + x.length) * (3 * Nat.log 2 (π.length + x.length + 1) + 8) + 5 := by
  obtain ⟨hrmV, hrmSz, hrmM, hrmT⟩ := buildRankMapTimed_spec hnd
  obtain ⟨htagR, htagT⟩ := tagRanksTimed_spec hrmV hrmM true x
  have hldsT := patienceLISPairsTimed_time_le
    (tagRanksTimed (buildRankMapTimed π).ret true π.length x).ret
  have hlen_tag :
      (tagRanksTimed (buildRankMapTimed π).ret true π.length x).ret.length ≤ x.length := by
    rw [htagR, List.length_map]; exact (project_sublist x _).length_le
  set m := π.length + x.length
  have hlogπ : Nat.log 2 (π.length + 1) ≤ Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
  have hlogt : Nat.log 2
      ((tagRanksTimed (buildRankMapTimed π).ret true π.length x).ret.length + 1) ≤
      Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
  have hhrm : (buildRankMapTimed π).ret.cachedHeight ≤ 2 * Nat.log 2 (m + 1) :=
    hrmV.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hspec : (ldsByTimed π x).ret <+ project x π.toFinset ∧
      (ldsByTimed π x).ret.Pairwise (fun a b => orderBy π b a) ∧
      (ldsByTimed π x).ret.length = ldsLengthBy π x := by
    dsimp only [ldsByTimed]
    rw [htagR]
    simpa using patienceLISPairsTimed_revIdxOf_spec π x
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  dsimp only [ldsByTimed]
  have h1 : π.length * (2 * Nat.log 2 (π.length + 1) + 1) ≤
      π.length * (3 * Nat.log 2 (m + 1) + 8) := Nat.mul_le_mul_left _ (by omega)
  have h2 : x.length * ((buildRankMapTimed π).ret.cachedHeight + 2) ≤
      x.length * (2 * Nat.log 2 (m + 1) + 2) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (tagRanksTimed (buildRankMapTimed π).ret true π.length x).ret.length *
      (Nat.log 2 ((tagRanksTimed (buildRankMapTimed π).ret true π.length x).ret.length + 1) + 5) ≤
      x.length * (Nat.log 2 (m + 1) + 5) := Nat.mul_le_mul hlen_tag (by omega)
  have hx : x.length * (2 * Nat.log 2 (m + 1) + 2) + x.length * (Nat.log 2 (m + 1) + 5) ≤
      x.length * (3 * Nat.log 2 (m + 1) + 8) := by
    have : x.length * (3 * Nat.log 2 (m + 1) + 8) =
        x.length * (2 * Nat.log 2 (m + 1) + 2) + x.length * (Nat.log 2 (m + 1) + 5) +
          x.length := by ring
    omega
  have hsplit : m * (3 * Nat.log 2 (m + 1) + 8) =
      π.length * (3 * Nat.log 2 (m + 1) + 8) + x.length * (3 * Nat.log 2 (m + 1) + 8) :=
    Nat.add_mul _ _ _
  omega

/-! ### Projected `LIS_{π'}(y)` via `OccIndex` (`main.tex:399-401`) -/

private def insertOccIdxsTimed (σ : α) (r : ℕ) :
    List ℕ → AugAVLTree ℕ (α × ℕ) → TimeM ℕ (AugAVLTree ℕ (α × ℕ))
  | [], t => ⟨t, 1⟩
  | i :: rest, t =>
    let ins := t.insertTimed i (σ, r)
    let tail := insertOccIdxsTimed σ r rest ins.ret
    ⟨tail.ret, ins.time + tail.time⟩

omit [LinearOrder α] in
private theorem insertOccIdxsTimed_spec {y : List α} (σ : α) (r : ℕ) :
    ∀ (idxs : List ℕ) (t : AugAVLTree ℕ (α × ℕ)),
      t.Valid →
      (∀ e ∈ t.toList, e.1 < y.length) →
      (∀ i ∈ idxs, i < y.length ∧ i ∉ t.toList.map Prod.fst) →
      idxs.Nodup →
      let res := insertOccIdxsTimed σ r idxs t
      res.ret.Valid ∧
      (∀ e ∈ res.ret.toList, e.1 < y.length) ∧
      (∀ i v, (i, v) ∈ res.ret.toList ↔ (i, v) ∈ t.toList ∨ (i ∈ idxs ∧ v = (σ, r))) ∧
      res.time ≤ idxs.length * (2 * Nat.log 2 (y.length + 1) + 1) + 1 := by
  intro idxs
  induction idxs with
  | nil =>
    intro t hv hlt _ _
    exact ⟨hv, hlt, fun _ _ => by simp [insertOccIdxsTimed], by simp [insertOccIdxsTimed]⟩
  | cons i rest ih =>
    intro t hv hlt hrest hnd
    rw [List.nodup_cons] at hnd
    have ⟨hi_lt, hi_not⟩ := hrest i List.mem_cons_self
    have hv' := AugAVLTree.insertTimed_valid hv i (σ, r)
    have hlt' : ∀ e ∈ (t.insertTimed i (σ, r)).ret.toList, e.1 < y.length := by
      intro e he
      rcases e with ⟨k, v⟩
      rw [AugAVLTree.mem_toList_insertTimed hv] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨_, hm⟩
      · exact hi_lt
      · exact hlt (k, v) hm
    have hrest' : ∀ j ∈ rest,
        j < y.length ∧ j ∉ (t.insertTimed i (σ, r)).ret.toList.map Prod.fst := by
      intro j hj
      have ⟨hj_lt, hj_not⟩ := hrest j (List.mem_cons_of_mem _ hj)
      refine ⟨hj_lt, fun hm => ?_⟩
      obtain ⟨⟨_, v⟩, hm', rfl⟩ := List.mem_map.mp hm
      rw [AugAVLTree.mem_toList_insertTimed hv] at hm'
      rcases hm' with ⟨rfl, _⟩ | ⟨_, hm''⟩
      · exact hnd.1 hj
      · exact hj_not (List.mem_map.mpr ⟨(_, v), hm'', rfl⟩)
    obtain ⟨hv_f, hlt_f, hmem_f, ht_f⟩ := ih _ hv' hlt' hrest' hnd.2
    have hsz_t : t.cachedSize ≤ y.length := by
      rw [← hv.2.length_toList]
      have hnd_t : (t.toList.map Prod.fst).Nodup :=
        (AugAVLTree.pairwise_lt_map_fst_toList hv.1.ordered).imp fun h => ne_of_lt h
      have hsub : (t.toList.map Prod.fst).toFinset ⊆ Finset.range y.length := fun k hk => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
        exact Finset.mem_range.mpr (hlt e he)
      calc
        t.toList.length = (t.toList.map Prod.fst).length := (List.length_map _).symm
        _ = (t.toList.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd_t).symm
        _ ≤ (Finset.range y.length).card := Finset.card_le_card hsub
        _ = y.length := Finset.card_range _
    have hh_t : t.cachedHeight ≤ 2 * Nat.log 2 (y.length + 1) :=
      hv.cachedHeight_le_two_mul_log.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
    have hins := AugAVLTree.insertTimed_time_le hv i (σ, r)
    refine ⟨hv_f, hlt_f, ?_, ?_⟩
    · intro k v
      dsimp only [insertOccIdxsTimed]
      rw [hmem_f, AugAVLTree.mem_toList_insertTimed hv]
      by_cases hki : k = i
      · subst hki
        have hnot_t : ∀ v', (k, v') ∉ t.toList := fun v' hm =>
          hi_not (List.mem_map.mpr ⟨(k, v'), hm, rfl⟩)
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, hnd.1, hnot_t,
          false_or, List.mem_cons_self]
      · simp only [hki, false_and, ne_eq, not_false_eq_true, true_and, false_or, List.mem_cons]
    · dsimp only [insertOccIdxsTimed]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private def collectOccTreeTimed (occY : OccIndex α) :
    List α → ℕ → AugAVLTree ℕ (α × ℕ) → TimeM ℕ (AugAVLTree ℕ (α × ℕ))
  | [], _, t => ⟨t, 1⟩
  | σ :: rest, r, t =>
    let occ := occY.occTimed σ
    let ins := insertOccIdxsTimed σ r occ.ret t
    let tail := collectOccTreeTimed occY rest (r + 1) ins.ret
    ⟨tail.ret, occ.time + ins.time + tail.time⟩

private theorem collectOccTreeTimed_spec {y : List α} {occY : OccIndex α}
    (hrY : OccIndex.Rep y occY) :
    ∀ (τ : List α) (base : ℕ) (t : AugAVLTree ℕ (α × ℕ)),
      t.Valid →
      (∀ e ∈ t.toList, e.1 < y.length ∧ y[e.1]? = some e.2.1) →
      τ.Nodup →
      (∀ e ∈ t.toList, e.2.1 ∉ τ) →
      let res := collectOccTreeTimed occY τ base t
      res.ret.Valid ∧
      (∀ i v, (i, v) ∈ res.ret.toList ↔
        (i, v) ∈ t.toList ∨
          (i < y.length ∧ y[i]? = some v.1 ∧ v.1 ∈ τ ∧ v.2 = base + τ.idxOf v.1)) ∧
      res.time ≤
        τ.length * (2 * Nat.log 2 (y.length + 1) + 6) +
        (project y τ.toFinset).length * (4 * Nat.log 2 (y.length + 1) + 6) + 1 := by
  intro τ
  induction τ with
  | nil =>
    intro base t hv _ _ _
    exact ⟨hv, fun _ _ => by simp [collectOccTreeTimed], by simp [collectOccTreeTimed]⟩
  | cons σ rest ih =>
    intro base t hv htprop hnd hdisj
    rw [List.nodup_cons] at hnd
    obtain ⟨hoccR, hoccT⟩ := OccIndex.occTimed_spec hrY σ
    set idxs := (occY.occTimed σ).ret
    have hidxs_len : idxs.length = y.count σ := by
      rw [hoccR]
      clear hoccR hoccT idxs
      -- Length of `filter (y[i]? = some σ)` over `List.range y.length` equals `y.count σ`.
      have hgen : ∀ (l : List α),
          ((List.range l.length).filter fun i => decide (l[i]? = some σ)).length = l.count σ := by
        intro l
        induction l with
        | nil => simp
        | cons b tl ihl =>
          rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
          simp only [List.getElem?_cons_zero, Option.some.injEq, Function.comp_def,
            List.getElem?_cons_succ]
          by_cases hb : b = σ
          · subst hb; simp [List.count_cons_self, ihl]
          · simp [List.count_cons_of_ne hb, hb, ihl]
      exact hgen y
    have hidxs_nd : idxs.Nodup := by
      rw [hoccR]
      exact (List.pairwise_lt_range.filter _).imp fun h => ne_of_lt h
    have hidxs_ok : ∀ i ∈ idxs, i < y.length ∧ i ∉ t.toList.map Prod.fst := by
      intro i hi
      rw [hoccR, List.mem_filter] at hi
      have hilt : i < y.length := List.mem_range.mp hi.1
      have hyi : y[i]? = some σ := by simpa using hi.2
      refine ⟨hilt, fun hm => ?_⟩
      obtain ⟨e, he, hfst⟩ := List.mem_map.mp hm
      have he_y := (htprop e he).2
      rw [hfst, hyi, Option.some.injEq] at he_y
      exact hdisj e he (he_y ▸ List.mem_cons_self)
    obtain ⟨hv', _, hmem', hinsT⟩ :=
      insertOccIdxsTimed_spec (y := y) σ base idxs t hv
        (fun e he => (htprop e he).1) hidxs_ok hidxs_nd
    have htprop' : ∀ e ∈ (insertOccIdxsTimed σ base idxs t).ret.toList,
        e.1 < y.length ∧ y[e.1]? = some e.2.1 := by
      intro e he
      rcases e with ⟨i, ⟨a, r⟩⟩
      rw [hmem'] at he
      rcases he with hm | ⟨hi, hpair⟩
      · exact htprop (i, (a, r)) hm
      · cases hpair
        rw [hoccR, List.mem_filter] at hi
        exact ⟨List.mem_range.mp hi.1, by simpa using hi.2⟩
    have hdisj' : ∀ e ∈ (insertOccIdxsTimed σ base idxs t).ret.toList, e.2.1 ∉ rest := by
      intro e he
      rcases e with ⟨i, ⟨a, r⟩⟩
      rw [hmem'] at he
      rcases he with hm | ⟨_, hpair⟩
      · exact fun hmr => hdisj (i, (a, r)) hm (List.mem_cons_of_mem _ hmr)
      · cases hpair; exact hnd.1
    obtain ⟨hv_f, hmem_f, ht_f⟩ := ih (base + 1) _ hv' htprop' hnd.2 hdisj'
    refine ⟨hv_f, ?_, ?_⟩
    · intro i v
      dsimp only [collectOccTreeTimed]
      rw [hmem_f, hmem']
      constructor
      · rintro ((hm | ⟨hi, rfl⟩) | ⟨hilt, hyi, hvrest, hr⟩)
        · exact Or.inl hm
        · rw [hoccR, List.mem_filter] at hi
          refine Or.inr ⟨List.mem_range.mp hi.1, by simpa using hi.2, List.mem_cons_self, ?_⟩
          simp
        · refine Or.inr ⟨hilt, hyi, List.mem_cons_of_mem _ hvrest, ?_⟩
          have hne : v.1 ≠ σ := fun heq => hnd.1 (heq ▸ hvrest)
          rw [List.idxOf_cons_ne _ hne.symm]; omega
      · rintro (hm | ⟨hilt, hyi, hvmem, hr⟩)
        · exact Or.inl (Or.inl hm)
        · rcases List.mem_cons.mp hvmem with hσ | hvrest
          · have hv1 : v.1 = σ := hσ
            have hr0 : v.2 = base := by rw [hv1, List.idxOf_cons_self] at hr; omega
            have hi : i ∈ idxs := by
              rw [hoccR, List.mem_filter]
              exact ⟨List.mem_range.mpr hilt, by simp [hyi, hv1]⟩
            exact Or.inl (Or.inr ⟨hi, Prod.ext hv1 hr0⟩)
          · have hne : v.1 ≠ σ := fun heq => hnd.1 (heq ▸ hvrest)
            rw [List.idxOf_cons_ne _ hne.symm] at hr
            exact Or.inr ⟨hilt, hyi, hvrest, by omega⟩
    · have hproj_split : (project y (σ :: rest).toFinset).length =
          y.count σ + (project y rest.toFinset).length := by
        rw [length_project_eq_sum_count, length_project_eq_sum_count]
        by_cases hσy : σ ∈ y
        · have hmemS : σ ∈ y.toFinset.filter (· ∈ (σ :: rest).toFinset) := by
            simp [hσy]
          have hnotS : σ ∉ y.toFinset.filter (· ∈ rest.toFinset) := by
            simp [hnd.1]
          have hfin_eq : y.toFinset.filter (· ∈ (σ :: rest).toFinset) =
              insert σ (y.toFinset.filter (· ∈ rest.toFinset)) := by
            ext a
            simp only [Finset.mem_filter, List.mem_toFinset, List.toFinset_cons,
              Finset.mem_insert]
            constructor
            · rintro ⟨hay, rfl | har⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hay, har⟩
            · rintro (rfl | ⟨hay, har⟩)
              · exact ⟨hσy, Or.inl rfl⟩
              · exact ⟨hay, Or.inr har⟩
          rw [hfin_eq, Finset.sum_insert hnotS]
        · have h0 : y.count σ = 0 := List.count_eq_zero.mpr hσy
          have hfin_eq : y.toFinset.filter (· ∈ (σ :: rest).toFinset) =
              y.toFinset.filter (· ∈ rest.toFinset) := by
            ext a
            simp only [Finset.mem_filter, List.mem_toFinset, List.toFinset_cons,
              Finset.mem_insert]
            exact ⟨fun ⟨hay, ha⟩ => ⟨hay, ha.resolve_left (fun h => hσy (h ▸ hay))⟩,
              fun ⟨hay, ha⟩ => ⟨hay, Or.inr ha⟩⟩
          rw [h0, Nat.zero_add, hfin_eq]
      dsimp only [collectOccTreeTimed]
      rw [hidxs_len] at hinsT
      dsimp only [idxs] at hinsT ht_f
      have h1 : (y.count σ + 1) * (2 * Nat.log 2 (y.length + 1) + 5) =
          y.count σ * (2 * Nat.log 2 (y.length + 1) + 5) +
            (2 * Nat.log 2 (y.length + 1) + 5) := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : y.count σ * (2 * Nat.log 2 (y.length + 1) + 5) +
          y.count σ * (2 * Nat.log 2 (y.length + 1) + 1) =
          y.count σ * (4 * Nat.log 2 (y.length + 1) + 6) := by ring
      have h3 : (σ :: rest).length * (2 * Nat.log 2 (y.length + 1) + 6) =
          rest.length * (2 * Nat.log 2 (y.length + 1) + 6) +
            (2 * Nat.log 2 (y.length + 1) + 6) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      have h4 : (project y (σ :: rest).toFinset).length * (4 * Nat.log 2 (y.length + 1) + 6) =
          y.count σ * (4 * Nat.log 2 (y.length + 1) + 6) +
            (project y rest.toFinset).length * (4 * Nat.log 2 (y.length + 1) + 6) := by
        rw [hproj_split, Nat.add_mul]
      omega

/-- Compute exact `LIS_{π'}(Project(y, π'))` using `OccIndex` (`lem:occ-ds`, `main.tex:399-401`)
in `O((|π'| + |Project(y, π')|) log(|y| + 1))` counted operations. -/
def lisByOccTimed (π' : List α) (occY : OccIndex α) : TimeM ℕ (List α) :=
  let tree := collectOccTreeTimed occY π' 0 .nil
  let entries := tree.ret.toListTimed
  let pairs := entries.ret.map Prod.snd
  let lis := patienceLISPairsTimed pairs
  ⟨lis.ret, tree.time + entries.time + pairs.length + 1 + lis.time⟩

private theorem eq_of_pairwise_fst_lt {ν : Type*} :
    ∀ {l₁ l₂ : List (ℕ × ν)},
      (l₁.map Prod.fst).Pairwise (· < ·) →
      (l₂.map Prod.fst).Pairwise (· < ·) →
      (∀ p, p ∈ l₁ ↔ p ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, hmem => by
    rw [List.map_cons, List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha2
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (lt_trans hlt (h₂.1 a.1 (List.mem_map.mpr ⟨a, ha2, rfl⟩))) (lt_irrefl _)
      · rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha2
        · rfl
        · exact absurd (heq ▸ h₂.1 a.1 (List.mem_map.mpr ⟨a, ha2, rfl⟩)) (lt_irrefl _)
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb1
        · exact absurd hgt (lt_irrefl _)
        · exact absurd (lt_trans hgt (h₁.1 b.1 (List.mem_map.mpr ⟨b, hb1, rfl⟩))) (lt_irrefl _)
    subst hab
    congr 1
    refine eq_of_pairwise_fst_lt h₁.2 h₂.2 fun p => ?_
    constructor
    · intro hp
      rcases List.mem_cons.mp ((hmem p).mp (List.mem_cons_of_mem a hp)) with rfl | hp2
      · exact absurd (h₁.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) (lt_irrefl _)
      · exact hp2
    · intro hp
      rcases List.mem_cons.mp ((hmem p).mpr (List.mem_cons_of_mem a hp)) with rfl | hp1
      · exact absurd (h₂.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) (lt_irrefl _)
      · exact hp1

private theorem project_eq_map_filter_range (y : List α) (S : Finset α) :
    project y S =
      ((List.range y.length).filterMap fun i =>
        match y[i]? with
        | some a => if a ∈ S then some a else none
        | none => none) := by
  induction y with
  | nil => simp
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, Function.comp_def, List.getElem?_cons_succ]
    rw [project_cons]
    by_cases ha : a ∈ S <;> simp [ha, ih]

/-- Exactness and `O((|π'| + |Project(y, π')|) log(|y| + 1))` operation-count bound
(`main.tex:399-401`). -/
theorem lisByOccTimed_spec {y π' : List α} {occY : OccIndex α}
    (hrY : OccIndex.Rep y occY) (hnd : π'.Nodup) :
    (lisByOccTimed π' occY).ret <+ project y π'.toFinset ∧
    (lisByOccTimed π' occY).ret.Pairwise (orderBy π') ∧
    (lisByOccTimed π' occY).ret.length = lisLengthBy π' y ∧
    (lisByOccTimed π' occY).time ≤
      π'.length * (2 * Nat.log 2 (y.length + 1) + 6) +
      (project y π'.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 15) + 6 := by
  obtain ⟨hv, hmem, htreeT⟩ :=
    collectOccTreeTimed_spec hrY π' 0 .nil AugAVLTree.valid_nil (by simp) hnd (by simp)
  set t := (collectOccTreeTimed occY π' 0 .nil).ret
  obtain ⟨hentR, hentT⟩ := AugAVLTree.toListTimed_spec t hv.2
  -- Show `t.toList.map Prod.snd = (project y π'.toFinset).map fun a => (a, π'.idxOf a)`.
  let rhs : List (ℕ × (α × ℕ)) :=
    (List.range y.length).filterMap fun i =>
      match y[i]? with
      | some a => if a ∈ π' then some (i, (a, π'.idxOf a)) else none
      | none => none
  have hrhs_pw : (rhs.map Prod.fst).Pairwise (· < ·) := by
    have hsub : rhs.map Prod.fst <+ List.range y.length := by
      have haux : ∀ l : List ℕ,
          ((l.filterMap fun i =>
            match y[i]? with
            | some a => if a ∈ π' then some (i, (a, π'.idxOf a)) else none
            | none => none).map Prod.fst) <+ l := by
        intro l
        induction l with
        | nil => simp
        | cons i rest ih =>
          simp only [List.filterMap_cons]
          cases h : y[i]? with
          | none => exact ih.cons i
          | some a =>
            dsimp only
            split_ifs
            · simp only [List.map_cons]; exact ih.cons_cons i
            · exact ih.cons i
      exact haux (List.range y.length)
    exact List.pairwise_lt_range.sublist hsub
  have ht_eq_rhs : t.toList = rhs := by
    refine eq_of_pairwise_fst_lt (AugAVLTree.pairwise_lt_map_fst_toList hv.1.ordered) hrhs_pw ?_
    rintro ⟨i, ⟨a, r⟩⟩
    rw [hmem]
    simp only [AugAVLTree.toList_nil, List.not_mem_nil, false_or, Nat.zero_add,
      rhs, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨hilt, hyi, ha, rfl⟩
      exact ⟨i, hilt, by simp [hyi, ha]⟩
    · rintro ⟨j, hjlt, hmatch⟩
      cases hj : y[j]? with
      | none => rw [hj] at hmatch; cases hmatch
      | some b =>
        rw [hj] at hmatch
        dsimp only at hmatch
        split_ifs at hmatch with hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
        rcases hmatch with ⟨rfl, rfl, rfl⟩
        exact ⟨hjlt, hj, hb, rfl⟩
  have hpairs_eq : t.toList.map Prod.snd =
      (project y π'.toFinset).map fun a => (a, π'.idxOf a) := by
    rw [ht_eq_rhs, project_eq_map_filter_range]
    have haux : ∀ l : List ℕ,
        (l.filterMap fun i =>
          match y[i]? with
          | some a => if a ∈ π' then some (i, (a, π'.idxOf a)) else none
          | none => none).map Prod.snd =
        (l.filterMap fun i =>
          match y[i]? with
          | some a => if a ∈ π'.toFinset then some a else none
          | none => none).map (fun a => (a, π'.idxOf a)) := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ih =>
        simp only [List.filterMap_cons]
        cases y[i]? with
        | none => exact ih
        | some a =>
          dsimp only
          by_cases ha : a ∈ π'
          · simp [ha, ih]
          · simp [ha, ih]
    exact haux (List.range y.length)
  have hlen_t : t.cachedSize = (project y π'.toFinset).length := by
    rw [← hv.2.length_toList, ← List.length_map (f := Prod.snd), hpairs_eq, List.length_map]
  have hlen_proj_le : (project y π'.toFinset).length ≤ y.length := (project_sublist y _).length_le
  have hlisT := patienceLISPairsTimed_time_le (t.toListTimed.ret.map Prod.snd)
  have hpairs_len : (t.toListTimed.ret.map Prod.snd).length = (project y π'.toFinset).length := by
    rw [hentR, hpairs_eq, List.length_map]
  have hspec : (lisByOccTimed π' occY).ret <+ project y π'.toFinset ∧
      (lisByOccTimed π' occY).ret.Pairwise (orderBy π') ∧
      (lisByOccTimed π' occY).ret.length = lisLengthBy π' y := by
    dsimp only [lisByOccTimed]
    rw [hentR, hpairs_eq]
    exact patienceLISPairsTimed_idxOf_spec π' y
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  dsimp only [lisByOccTimed]
  rw [hpairs_len] at hlisT ⊢
  rw [hlen_t] at hentT
  dsimp only [t] at hentT hlisT hpairs_len
  have hlog : Nat.log 2 ((project y π'.toFinset).length + 1) ≤ Nat.log 2 (y.length + 1) :=
    Nat.log_mono_right (by omega)
  have hmul : (project y π'.toFinset).length *
      (Nat.log 2 ((project y π'.toFinset).length + 1) + 5) ≤
      (project y π'.toFinset).length * (Nat.log 2 (y.length + 1) + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsum :
      (project y π'.toFinset).length * (4 * Nat.log 2 (y.length + 1) + 6) +
        3 * (project y π'.toFinset).length + (project y π'.toFinset).length +
        (project y π'.toFinset).length * (Nat.log 2 (y.length + 1) + 5) =
      (project y π'.toFinset).length * (5 * Nat.log 2 (y.length + 1) + 15) := by ring
  omega

/-! ### Reverse-Index Deletion Lemma (`Exclude` via `OccIndex.deleteTimed`) -/

omit [LinearOrder α] in
private theorem eraseIdx_append_singleton_of_lt {l : List α} {a : α} {i : ℕ} (hi : i < l.length) :
    (l ++ [a]).eraseIdx i = l.eraseIdx i ++ [a] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.cons_append, List.eraseIdx_cons_succ]
      congr 1
      exact ih (by simpa using hi)

omit [LinearOrder α] in
private theorem foldl_eraseIdx_append_singleton {l : List α} {a : α} :
    ∀ {idxs : List ℕ}, (∀ i ∈ idxs, i < l.length) →
      idxs.Pairwise (· > ·) →
      idxs.foldl List.eraseIdx (l ++ [a]) = idxs.foldl List.eraseIdx l ++ [a]
  | [], _, _ => rfl
  | i :: rest, hlt, hpw => by
    rw [List.pairwise_cons] at hpw
    have hi : i < l.length := hlt i List.mem_cons_self
    simp only [List.foldl_cons, eraseIdx_append_singleton_of_lt hi]
    refine foldl_eraseIdx_append_singleton ?_ hpw.2
    intro j hj
    have hj_lt : j < i := hpw.1 j hj
    rw [List.length_eraseIdx_of_lt hi]
    omega

/-- Deleting all occurrences of `σ` in `xs` in strictly descending index order yields
`xs.filter (· ≠ σ)` (correctness of `Exclude` via `OccIndex`, `main.tex:402-404`). -/
theorem foldl_eraseIdx_reverse_occ (xs : List α) (σ : α) :
    (((List.range xs.length).filter fun i => decide (xs[i]? = some σ)).reverse).foldl
        List.eraseIdx xs =
      xs.filter fun a => decide (a ≠ σ) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have hlen : (l ++ [a]).length = l.length + 1 := by simp
    have hfilt :
        ((List.range (l ++ [a]).length).filter fun i => decide ((l ++ [a])[i]? = some σ)) =
          ((List.range l.length).filter fun i => decide (l[i]? = some σ)) ++
            if a = σ then [l.length] else [] := by
      rw [hlen, List.range_succ, List.filter_append]
      congr 1
      · refine List.filter_congr fun i hi => ?_
        have hilt : i < l.length := List.mem_range.mp hi
        rw [List.getElem?_append_left hilt]
      · simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
        by_cases ha : a = σ <;> simp [ha]
    rw [hfilt, List.reverse_append]
    by_cases ha : a = σ
    · subst ha
      simp only [↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.foldl_cons]
      have her : (l ++ [a]).eraseIdx l.length = l := by
        rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_zero]
        simp
      rw [her, ih, List.filter_append]
      simp
    · simp only [ha, ↓reduceIte, List.reverse_nil, List.nil_append]
      have hpw_rev : (((List.range l.length).filter fun i =>
          decide (l[i]? = some σ)).reverse).Pairwise (· > ·) := by
        rw [List.pairwise_reverse]
        exact List.pairwise_lt_range.filter _
      have hlt_all : ∀ i ∈ ((List.range l.length).filter fun i =>
          decide (l[i]? = some σ)).reverse, i < l.length := by
        intro i hi
        rw [List.mem_reverse, List.mem_filter] at hi
        exact List.mem_range.mp hi.1
      rw [foldl_eraseIdx_append_singleton hlt_all hpw_rev, ih, List.filter_append]
      simp [ha]

end

end Papers.arxiv_2507_22486
