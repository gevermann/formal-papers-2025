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

public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import CslibFrontier.Foundations.Data.List.EraseDups
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Foundations.Combinatorics.ErdosSzekeres
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Order.Lattice.Nat

/-!
# Preliminaries for Deterministic Near-Linear-Time LCS Approximation

Core definitions and combinatorial preliminaries from Section 2 (`sec:prelim`) of
Boneh, Golan, and Kraus, *Deterministic Longest Common Subsequence Approximation in
Near-Linear Time* (`arXiv:2507.22486`).

We reuse `Cslib.Algorithms.Lean.EditDistance.lcsLength` and `lcs` for longest common
subsequences, `List.eraseDups` (via `CslibFrontier.Foundations.Data.List.EraseDups`) for
first-occurrence repetition-free reductions `RF`, and
`CslibFrontier.Foundations.Combinatorics.ErdosSzekeres` for Erdős–Szekeres (`lem:ES`).

## Main definitions

* `matchCount`, `bestMatch`: single-symbol match count `Match(x, y, σ)` and best
  single-symbol common subsequence `BestMatch(x, y)` (`lem:BestMatch`).
* `project`, `exclude`, `rf`: symbol-set projection `Project(x, S)`, exclusion
  `Exclude(x, S)`, and first-occurrence repetition-free reduction `RF(x)`.
* `freqInRange`, `freqAtLeast`: symbol frequency buckets `Σ_{[a..b)}(x)` and `Σ_{[f..n]}(x)`.
* `orderBy`, `lisLength`, `ldsLength`, `lisLengthBy`, `ldsLengthBy`: total order `<_π`
  induced by a repetition-free sequence `π`, and longest increasing/decreasing subsequence
  lengths `|LIS_≺(x)|`, `|LDS_≺(x)|`, `|LIS_π(x)|`, `|LDS_π(x)|`.

## Main results

* `bestMatch_sublist_left`, `bestMatch_sublist_right`, `matchCount_le_length_bestMatch`:
  correctness and optimality of `BestMatch`.
* `sublist_iff_pairwise_orderBy`, `orderBy_subseq_rev_iff`: bridge lemmas between
  `<`-increasing/`<`-decreasing subsequences and induced sequence orders.
* `erdos_szekeres_list`, `erdos_szekeres_orderBy`: Erdős–Szekeres theorem (`lem:ES`).
-/

public section

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean.EditDistance
open scoped List

section MatchAndFilter

variable {α : Type*} [DecidableEq α]

/-! ### `Match` and `BestMatch` -/

/-- Number of matched occurrences `Match(x, y, σ) = min(#_σ(x), #_σ(y))`
(`main.tex:244-245`). -/
@[expose] def matchCount (x y : List α) (σ : α) : ℕ :=
  min (x.count σ) (y.count σ)

/-- `Match([], y, σ) = 0`. -/
@[simp] theorem matchCount_nil_left (y : List α) (σ : α) : matchCount [] y σ = 0 := by
  simp [matchCount]

/-- If `σ ∉ x`, then `Match(x, y, σ) = 0`. -/
theorem matchCount_eq_zero_of_not_mem_left {x y : List α} {σ : α} (h : σ ∉ x) :
    matchCount x y σ = 0 := by
  simp [matchCount, List.count_eq_zero.mpr h]

private theorem replicate_sublist_of_le_count {x : List α} {σ : α} {k : ℕ}
    (hk : k ≤ x.count σ) : List.replicate k σ <+ x := by
  induction x generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact List.Sublist.slnil
  | cons a xs ih =>
    by_cases h : a = σ
    · subst h
      rw [List.count_cons_self] at hk
      cases k with
      | zero => exact List.nil_sublist _
      | succ k =>
        rw [List.replicate_succ]
        exact (ih (by omega)).cons_cons a
    · rw [List.count_cons_of_ne h] at hk
      exact (ih hk).cons a

/-- Helper scanning candidate symbols to pick one maximizing `matchCount x y σ`. -/
private def bestMatchScan (x y : List α) : List α → Option (α × ℕ) → Option (α × ℕ)
  | [], acc => acc
  | σ :: rest, none => bestMatchScan x y rest (some (σ, matchCount x y σ))
  | σ :: rest, some (b, c) =>
    let k := matchCount x y σ
    if c < k then bestMatchScan x y rest (some (σ, k))
    else bestMatchScan x y rest (some (b, c))

private theorem bestMatchScan_spec (x y : List α) (l : List α) (acc : Option (α × ℕ))
    (hacc : ∀ b c, acc = some (b, c) → c = matchCount x y b) :
    (∀ b c, bestMatchScan x y l acc = some (b, c) →
      c = matchCount x y b ∧
      (∀ b₀ c₀, acc = some (b₀, c₀) → c₀ ≤ c) ∧
      ∀ σ ∈ l, matchCount x y σ ≤ c) ∧
    (bestMatchScan x y l acc = none → acc = none ∧ l = []) := by
  induction l generalizing acc with
  | nil =>
    refine ⟨fun b c h => ?_, fun h => ⟨h, rfl⟩⟩
    exact ⟨hacc b c h, fun _ _ h₀ => by rw [h₀] at h; cases h; exact le_rfl,
      fun _ hmem => by cases hmem⟩
  | cons σ rest ih =>
    cases acc with
    | none =>
      have hspec := ih (some (σ, matchCount x y σ)) (fun _ _ h => by cases h; rfl)
      refine ⟨fun b c h => ?_, fun h => by cases (hspec.2 h).1⟩
      obtain ⟨h1, h2, h3⟩ := hspec.1 b c h
      refine ⟨h1, (fun _ _ h₀ => by cases h₀), fun τ hτ => ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact h2 τ (matchCount x y τ) rfl
      · exact h3 τ hτ
    | some p =>
      rcases p with ⟨b₀, c₀⟩
      simp only [bestMatchScan]
      split_ifs with hlt
      · have hspec := ih (some (σ, matchCount x y σ)) (fun _ _ h => by cases h; rfl)
        refine ⟨fun b c h => ?_, fun h => by cases (hspec.2 h).1⟩
        obtain ⟨h1, h2, h3⟩ := hspec.1 b c h
        have hσ : matchCount x y σ ≤ c := h2 σ (matchCount x y σ) rfl
        refine ⟨h1, fun _ _ h₀ => by cases h₀; omega, fun τ hτ => ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hσ
        · exact h3 τ hτ
      · have hspec := ih (some (b₀, c₀)) hacc
        refine ⟨fun b c h => ?_, fun h => by cases (hspec.2 h).1⟩
        obtain ⟨h1, h2, h3⟩ := hspec.1 b c h
        have hc₀ : c₀ ≤ c := h2 b₀ c₀ rfl
        refine ⟨h1, fun _ _ h₀ => by cases h₀; exact hc₀, fun τ hτ => ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hτ
        · omega
        · exact h3 τ hτ

/-- Longest single-symbol common subsequence `BestMatch(x, y)` (`lem:BestMatch`,
`main.tex:247-250`). -/
def bestMatch (x y : List α) : List α :=
  match bestMatchScan x y x none with
  | none => []
  | some (σ, k) => List.replicate k σ

/-- `bestMatch x y` is a subsequence of `x`. -/
theorem bestMatch_sublist_left (x y : List α) : bestMatch x y <+ x := by
  unfold bestMatch
  cases h : bestMatchScan x y x none with
  | none => exact List.nil_sublist x
  | some p =>
    rcases p with ⟨σ, k⟩
    have hspec := (bestMatchScan_spec x y x none (fun _ _ h₀ => by cases h₀)).1 σ k h
    rw [hspec.1]
    exact replicate_sublist_of_le_count (Nat.min_le_left _ _)

/-- `bestMatch x y` is a subsequence of `y`. -/
theorem bestMatch_sublist_right (x y : List α) : bestMatch x y <+ y := by
  unfold bestMatch
  cases h : bestMatchScan x y x none with
  | none => exact List.nil_sublist y
  | some p =>
    rcases p with ⟨σ, k⟩
    have hspec := (bestMatchScan_spec x y x none (fun _ _ h₀ => by cases h₀)).1 σ k h
    rw [hspec.1]
    exact replicate_sublist_of_le_count (Nat.min_le_right _ _)

/-- Every symbol's match count is bounded by `|BestMatch(x, y)|`. -/
theorem matchCount_le_length_bestMatch (x y : List α) (σ : α) :
    matchCount x y σ ≤ (bestMatch x y).length := by
  unfold bestMatch
  by_cases hmem : σ ∈ x
  · cases h : bestMatchScan x y x none with
    | none =>
      have hx := ((bestMatchScan_spec x y x none (fun _ _ h₀ => by cases h₀)).2 h).2
      subst hx
      cases hmem
    | some p =>
      rcases p with ⟨b, c⟩
      have hspec := (bestMatchScan_spec x y x none (fun _ _ h₀ => by cases h₀)).1 b c h
      simpa using hspec.2.2 σ hmem
  · have hc : x.count σ = 0 := List.count_eq_zero.mpr hmem
    simp [matchCount, hc]

/-- If `k` upper-bounds `Match(x, y, σ)` for every symbol `σ`, then `|BestMatch(x, y)| ≤ k`. -/
theorem length_bestMatch_le_of_forall_matchCount_le {x y : List α} {k : ℕ}
    (h : ∀ σ, matchCount x y σ ≤ k) : (bestMatch x y).length ≤ k := by
  unfold bestMatch
  cases hs : bestMatchScan x y x none with
  | none => exact Nat.zero_le k
  | some p =>
    rcases p with ⟨σ, m⟩
    have hspec := (bestMatchScan_spec x y x none (fun _ _ h₀ => by cases h₀)).1 σ m hs
    simpa [hspec.1] using h σ

/-- For any common subsequence `z` of `x` and `y` and any symbol `σ`,
`#_σ(z) ≤ |BestMatch(x, y)|`. -/
theorem count_le_length_bestMatch_of_sublist {x y z : List α} (hx : z <+ x) (hy : z <+ y)
    (σ : α) : z.count σ ≤ (bestMatch x y).length := by
  have h1 : z.count σ ≤ x.count σ := hx.count_le σ
  have h2 : z.count σ ≤ y.count σ := hy.count_le σ
  exact (Nat.le_min.mpr ⟨h1, h2⟩).trans (matchCount_le_length_bestMatch x y σ)

/-- If `|LCS(x, y)| ≥ 1`, then `|BestMatch(x, y)| ≥ 1`. -/
theorem one_le_length_bestMatch_of_pos_lcsLength {x y : List α} (h : 0 < lcsLength x y) :
    1 ≤ (bestMatch x y).length := by
  obtain ⟨hx, hy, hlen⟩ := lcs_spec x y
  cases hl : lcs x y with
  | nil =>
    rw [hl, List.length_nil] at hlen
    omega
  | cons σ rest =>
    have hcnt : 1 ≤ (lcs x y).count σ := by
      rw [hl, List.count_cons_self]
      omega
    exact hcnt.trans (count_le_length_bestMatch_of_sublist hx hy σ)

/-! ### `Project`, `Exclude`, `RF`, and frequency buckets -/

/-- Projection `Project(x, S)`: the subsequence of `x` retaining only symbols in `S`
(`main.tex:276`). -/
@[expose] def project (x : List α) (S : Finset α) : List α :=
  x.filter fun σ => decide (σ ∈ S)

/-- Exclusion `Exclude(x, S)`: the subsequence of `x` retaining only symbols outside `S`
(`main.tex:277`). -/
@[expose] def exclude (x : List α) (S : Finset α) : List α :=
  x.filter fun σ => decide (σ ∉ S)

/-- First-occurrence repetition-free reduction `RF(x)` (`main.tex:324`). -/
@[expose] def rf (x : List α) : List α :=
  x.eraseDups

/-- Symbols occurring in `x` with frequency in `[a, b)` (`Σ_{[a..b)}(x)`, `main.tex:565`). -/
@[expose] def freqInRange (x : List α) (a b : ℕ) : Finset α :=
  x.toFinset.filter fun σ => a ≤ x.count σ ∧ x.count σ < b

/-- Symbols occurring in `x` at least `f` times (`Σ_{[f..n]}(x)`, `main.tex:575`). -/
@[expose] def freqAtLeast (x : List α) (f : ℕ) : Finset α :=
  x.toFinset.filter fun σ => f ≤ x.count σ

@[simp] theorem project_nil (S : Finset α) : project ([] : List α) S = [] := rfl

/-- Step equation for `project` on `a :: xs`. -/
theorem project_cons (a : α) (xs : List α) (S : Finset α) :
    project (a :: xs) S = if a ∈ S then a :: project xs S else project xs S := by
  unfold project
  by_cases ha : a ∈ S <;> simp [ha]

@[simp] theorem exclude_nil (S : Finset α) : exclude ([] : List α) S = [] := rfl

/-- Step equation for `exclude` on `a :: xs`. -/
theorem exclude_cons (a : α) (xs : List α) (S : Finset α) :
    exclude (a :: xs) S = if a ∈ S then exclude xs S else a :: exclude xs S := by
  unfold exclude
  by_cases ha : a ∈ S <;> simp [ha]

/-- Projecting onto `T` after excluding a disjoint set `S` is the same as projecting directly. -/
theorem project_exclude_of_disjoint (x : List α) {S T : Finset α} (h : Disjoint S T) :
    project (exclude x S) T = project x T := by
  unfold project exclude
  rw [List.filter_filter]
  refine List.filter_congr fun a _ => ?_
  by_cases h1 : a ∈ T
  · have h2 : a ∉ S := Finset.disjoint_right.mp h h1
    simp [h1, h2]
  · simp [h1]

/-- Excluding a singleton `{σ}` equals filtering out `σ`. -/
theorem exclude_singleton (x : List α) (σ : α) :
    exclude x {σ} = x.filter (fun a => decide (a ≠ σ)) := by
  unfold exclude
  refine List.filter_congr fun a _ => by simp

/-- Membership characterization for `freqInRange x a b`. -/
theorem mem_freqInRange {x : List α} {a b : ℕ} {σ : α} :
    σ ∈ freqInRange x a b ↔ σ ∈ x ∧ a ≤ x.count σ ∧ x.count σ < b := by
  simp [freqInRange]

/-- Membership characterization for `freqAtLeast x f`. -/
theorem mem_freqAtLeast {x : List α} {f : ℕ} {σ : α} :
    σ ∈ freqAtLeast x f ↔ σ ∈ x ∧ f ≤ x.count σ := by
  simp [freqAtLeast]

/-- `rf x` equals `x.eraseDups`. -/
theorem rf_eq_eraseDups (x : List α) : rf x = x.eraseDups := rfl

@[simp] theorem rf_nil : rf ([] : List α) = [] := rfl

theorem project_sublist (x : List α) (S : Finset α) : project x S <+ x :=
  List.filter_sublist

theorem exclude_sublist (x : List α) (S : Finset α) : exclude x S <+ x :=
  List.filter_sublist

theorem mem_project {x : List α} {S : Finset α} {σ : α} :
    σ ∈ project x S ↔ σ ∈ x ∧ σ ∈ S := by
  simp [project]

theorem mem_exclude {x : List α} {S : Finset α} {σ : α} :
    σ ∈ exclude x S ↔ σ ∈ x ∧ σ ∉ S := by
  simp [exclude]

theorem length_project_add_length_exclude (x : List α) (S : Finset α) :
    (project x S).length + (exclude x S).length = x.length := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    unfold project exclude at ih ⊢
    by_cases h : a ∈ S
    · simp only [List.filter_cons, decide_eq_true_eq.mpr h, decide_eq_false (not_not.mpr h),
        ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · simp only [List.filter_cons, decide_eq_false h, decide_eq_true_eq.mpr h,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

theorem project_sublist_of_sublist {x y : List α} (h : x <+ y) (S : Finset α) :
    project x S <+ project y S :=
  h.filter _

theorem exclude_sublist_of_sublist {x y : List α} (h : x <+ y) (S : Finset α) :
    exclude x S <+ exclude y S :=
  h.filter _

theorem project_sublist_of_subset (x : List α) {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂) :
    project x S₁ <+ project x S₂ := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    simp only [project, List.filter_cons]
    by_cases h1 : a ∈ S₁
    · have h2 : a ∈ S₂ := h h1
      simp only [decide_eq_true_eq.mpr h1, decide_eq_true_eq.mpr h2, ↓reduceIte]
      exact ih.cons_cons a
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : a ∈ S₂
      · simp only [decide_eq_true_eq.mpr h2, ↓reduceIte]
        exact ih.cons a
      · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem exclude_exclude (x : List α) (S₁ S₂ : Finset α) :
    exclude (exclude x S₁) S₂ = exclude x (S₁ ∪ S₂) := by
  unfold exclude
  rw [List.filter_filter]
  refine List.filter_congr fun a _ => ?_
  by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]

theorem exclude_empty (x : List α) : exclude x ∅ = x := by
  simp [exclude]

theorem project_eq_self_of_subset {x : List α} {S : Finset α} (h : ∀ a ∈ x, a ∈ S) :
    project x S = x :=
  List.filter_eq_self.mpr fun a ha => decide_eq_true (h a ha)

theorem count_project (x : List α) (S : Finset α) (σ : α) :
    (project x S).count σ = if σ ∈ S then x.count σ else 0 := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    unfold project at ih ⊢
    by_cases ha : a ∈ S
    · simp only [List.filter_cons, decide_eq_true_eq.mpr ha, ↓reduceIte]
      by_cases hσ : a = σ
      · subst hσ
        simp only [ha, ↓reduceIte, List.count_cons_self] at ih ⊢
        omega
      · rw [List.count_cons_of_ne hσ, List.count_cons_of_ne hσ, ih]
    · simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
      by_cases hσ : a = σ
      · subst hσ
        simp only [ha, ↓reduceIte] at ih ⊢
        exact ih
      · rw [List.count_cons_of_ne hσ, ih]

theorem count_exclude (x : List α) (S : Finset α) (σ : α) :
    (exclude x S).count σ = if σ ∈ S then 0 else x.count σ := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    unfold exclude at ih ⊢
    by_cases ha : a ∈ S
    · simp only [List.filter_cons, decide_eq_false (not_not.mpr ha), Bool.false_eq_true, ↓reduceIte]
      by_cases hσ : a = σ
      · subst hσ
        simp only [ha, ↓reduceIte] at ih ⊢
        exact ih
      · rw [List.count_cons_of_ne hσ, ih]
    · simp only [List.filter_cons, decide_eq_true_eq.mpr ha, ↓reduceIte]
      by_cases hσ : a = σ
      · subst hσ
        simp only [ha, ↓reduceIte, List.count_cons_self] at ih ⊢
        omega
      · rw [List.count_cons_of_ne hσ, List.count_cons_of_ne hσ, ih]

theorem rf_sublist (x : List α) : rf x <+ x :=
  List.eraseDups_sublist x

theorem nodup_rf (x : List α) : (rf x).Nodup :=
  List.nodup_eraseDups x

@[simp] theorem mem_rf {x : List α} {σ : α} : σ ∈ rf x ↔ σ ∈ x :=
  List.mem_eraseDups

@[simp] theorem toFinset_rf (x : List α) : (rf x).toFinset = x.toFinset :=
  List.toFinset_eraseDups x

theorem length_rf (x : List α) : (rf x).length = x.toFinset.card :=
  List.length_eraseDups x

theorem rf_eq_nil_iff {x : List α} : rf x = [] ↔ x = [] := by
  constructor
  · intro h
    cases x with
    | nil => rfl
    | cons a xs =>
      have : a ∈ rf (a :: xs) := mem_rf.mpr List.mem_cons_self
      rw [h] at this
      cases this
  · rintro rfl; rfl

/-- Total length of a list equals the sum of symbol multiplicities over `x.toFinset`. -/
theorem length_eq_sum_count (x : List α) :
    x.length = ∑ σ ∈ x.toFinset, x.count σ := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · have hfin : (a :: xs).toFinset = xs.toFinset := by
        ext b
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun h => h.elim (fun h => h ▸ ha) id, Or.inr⟩
      rw [hfin, List.length_cons, ih]
      have hmem : a ∈ xs.toFinset := List.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ (fun σ => xs.count σ) hmem,
        ← Finset.add_sum_erase _ (fun σ => (a :: xs).count σ) hmem]
      rw [List.count_cons_self]
      have hrest :
          ∑ σ ∈ xs.toFinset.erase a, (a :: xs).count σ =
            ∑ σ ∈ xs.toFinset.erase a, xs.count σ := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hne : a ≠ σ := (Finset.mem_erase.mp hσ).1.symm
        rw [List.count_cons_of_ne hne]
      rw [hrest]
      omega
    · have hnot : a ∉ xs.toFinset := by simpa using ha
      rw [List.toFinset_cons, Finset.sum_insert hnot, List.length_cons, ih,
        List.count_cons_self, List.count_eq_zero.mpr ha]
      have hrest :
          ∑ σ ∈ xs.toFinset, (a :: xs).count σ = ∑ σ ∈ xs.toFinset, xs.count σ := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hne : a ≠ σ := fun h => hnot (h ▸ hσ)
        rw [List.count_cons_of_ne hne]
      rw [hrest]
      omega

/-- Length of `project x S` equals the sum of counts over `x.toFinset ∩ S`. -/
theorem length_project_eq_sum_count (x : List α) (S : Finset α) :
    (project x S).length = ∑ σ ∈ x.toFinset.filter (· ∈ S), x.count σ := by
  rw [length_eq_sum_count (project x S)]
  have hfin : (project x S).toFinset = x.toFinset.filter (· ∈ S) := by
    ext σ
    simp [mem_project]
  rw [hfin]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [count_project]
  simp only [(Finset.mem_filter.mp hσ).2, ↓reduceIte]

/-- If every symbol of a repetition-free list `π` occurs at least `f` times in `x`, then
`π.length * f ≤ (project x π.toFinset).length`. -/
theorem mul_le_length_project_of_forall_le_count {x π : List α} {f : ℕ}
    (hπ : π.Nodup) (hcnt : ∀ σ ∈ π, f ≤ x.count σ) :
    π.length * f ≤ (project x π.toFinset).length := by
  rw [length_project_eq_sum_count]
  have hsub : π.toFinset.filter (fun σ => σ ∈ x) ⊆ x.toFinset.filter (· ∈ π.toFinset) := by
    intro σ hσ
    simp only [Finset.mem_filter, List.mem_toFinset] at hσ ⊢
    exact ⟨hσ.2, hσ.1⟩
  have hle :
      ∑ σ ∈ π.toFinset, f ≤ ∑ σ ∈ x.toFinset.filter (· ∈ π.toFinset), x.count σ := by
    calc
      ∑ σ ∈ π.toFinset, f
        ≤ ∑ σ ∈ π.toFinset, x.count σ :=
          Finset.sum_le_sum fun σ hσ => hcnt σ (List.mem_toFinset.mp hσ)
      _ = ∑ σ ∈ π.toFinset.filter (fun σ => σ ∈ x), x.count σ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun σ hσ hnot => ?_
          have hnx : σ ∉ x := fun hx => hnot (Finset.mem_filter.mpr ⟨hσ, hx⟩)
          exact List.count_eq_zero.mpr hnx
      _ ≤ ∑ σ ∈ x.toFinset.filter (· ∈ π.toFinset), x.count σ :=
          Finset.sum_le_sum_of_subset hsub
  simpa [List.toFinset_card_of_nodup hπ] using hle

/-- If every symbol in a nonempty list `x` occurs strictly fewer than `B` times (as a real),
then `|x| < |RF(x)| * B`. -/
theorem length_lt_mul_rf_of_forall_count_lt {x : List α} {B : ℝ}
    (hne : x ≠ []) (hcnt : ∀ σ ∈ x, (x.count σ : ℝ) < B) :
    (x.length : ℝ) < (rf x).length * B := by
  have hneS : x.toFinset.Nonempty := by
    cases x with
    | nil => exact absurd rfl hne
    | cons a xs => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
  rw [length_eq_sum_count x, length_rf, Nat.cast_sum]
  calc
    (∑ σ ∈ x.toFinset, (x.count σ : ℝ))
      < ∑ _σ ∈ x.toFinset, B :=
        Finset.sum_lt_sum_of_nonempty hneS fun σ hσ => hcnt σ (List.mem_toFinset.mp hσ)
    _ = (x.toFinset.card : ℝ) * B := by simp

/-! ### Induced order `<_π` -/

/-- Strict order `<_π` induced by a repetition-free sequence `π`: `σ <_π σ'` iff both
occur in `π` and `σ` appears strictly before `σ'` (`main.tex:283-284`). -/
@[expose] def orderBy (π : List α) (a b : α) : Prop :=
  a ∈ π ∧ b ∈ π ∧ π.idxOf a < π.idxOf b

instance (π : List α) : DecidableRel (orderBy π) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Characterization of `orderBy π a b` when both `a` and `b` occur in `π`. -/
theorem orderBy_iff_idxOf_lt {π : List α} {a b : α} (ha : a ∈ π) (hb : b ∈ π) :
    orderBy π a b ↔ π.idxOf a < π.idxOf b := by
  simp [orderBy, ha, hb]

theorem orderBy_irrefl (π : List α) (a : α) : ¬ orderBy π a a := by
  rintro ⟨_, _, h⟩
  exact Nat.lt_irrefl _ h

theorem orderBy_trans {π : List α} {a b c : α}
    (h1 : orderBy π a b) (h2 : orderBy π b c) : orderBy π a c :=
  ⟨h1.1, h2.2.1, Nat.lt_trans h1.2.2 h2.2.2⟩

theorem orderBy_asymm {π : List α} {a b : α} (h : orderBy π a b) : ¬ orderBy π b a :=
  fun h' => Nat.lt_asymm h.2.2 h'.2.2

theorem nodup_of_pairwise_orderBy {π s : List α} (h : s.Pairwise (orderBy π)) : s.Nodup :=
  h.imp fun {a b} hab (heq : a = b) => orderBy_irrefl π b (heq ▸ hab)

theorem nodup_of_pairwise_rev_orderBy {π s : List α}
    (h : s.Pairwise (fun a b => orderBy π b a)) : s.Nodup :=
  h.imp fun {a b} hab (heq : a = b) => orderBy_irrefl π b (heq ▸ hab)

/-- If `s` is a sublist of a repetition-free `π`, then `s` is strictly `<_π`-increasing. -/
theorem pairwise_orderBy_of_sublist {π s : List α} (hπ : π.Nodup) (hs : s <+ π) :
    s.Pairwise (orderBy π) := by
  induction hs with
  | slnil => exact List.Pairwise.nil
  | @cons l₁ l₂ a h ih =>
    obtain ⟨ha, hl₂⟩ := List.nodup_cons.mp hπ
    refine (ih hl₂).imp fun {u v} huv => ?_
    refine ⟨List.mem_cons_of_mem a huv.1, List.mem_cons_of_mem a huv.2.1, ?_⟩
    have hua : u ≠ a := fun heq => ha (heq ▸ huv.1)
    have hva : v ≠ a := fun heq => ha (heq ▸ huv.2.1)
    rw [List.idxOf_cons_ne _ hua.symm, List.idxOf_cons_ne _ hva.symm]
    exact Nat.succ_lt_succ huv.2.2
  | @cons_cons l₁ l₂ a h ih =>
    obtain ⟨ha, hl₂⟩ := List.nodup_cons.mp hπ
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, ?_⟩
    · have hb₂ : b ∈ l₂ := h.subset hb
      have hba : b ≠ a := fun heq => ha (heq ▸ hb₂)
      refine ⟨List.mem_cons_self, List.mem_cons_of_mem a hb₂, ?_⟩
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm]
      exact Nat.zero_lt_succ _
    · refine (ih hl₂).imp fun {u v} huv => ?_
      refine ⟨List.mem_cons_of_mem a huv.1, List.mem_cons_of_mem a huv.2.1, ?_⟩
      have hua : u ≠ a := fun heq => ha (heq ▸ huv.1)
      have hva : v ≠ a := fun heq => ha (heq ▸ huv.2.1)
      rw [List.idxOf_cons_ne _ hua.symm, List.idxOf_cons_ne _ hva.symm]
      exact Nat.succ_lt_succ huv.2.2

/-- Any sequence of elements of `π` that is strictly `<_π`-increasing is a subsequence of `π`. -/
theorem sublist_of_pairwise_orderBy {π s : List α} (hπ : π.Nodup)
    (hmem : ∀ a ∈ s, a ∈ π) (hp : s.Pairwise (orderBy π)) : s <+ π := by
  induction π generalizing s with
  | nil =>
    cases s with
    | nil => exact List.Sublist.slnil
    | cons a _ => cases hmem a List.mem_cons_self
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hπ
    cases s with
    | nil => exact List.nil_sublist _
    | cons b bs =>
      rw [List.pairwise_cons] at hp
      by_cases hba : b = a
      · subst hba
        have hbs_mem : ∀ c ∈ bs, c ∈ rest := by
          intro c hc
          have hbc := hp.1 c hc
          have hne : c ≠ b := fun heq => orderBy_irrefl _ _ (heq ▸ hbc)
          exact (List.mem_cons.mp (hmem c (List.mem_cons_of_mem _ hc))).resolve_left hne
        have hbs_pw : bs.Pairwise (orderBy rest) := by
          refine hp.2.imp_of_mem fun {u v} hu hv huv => ?_
          have hu' : u ∈ rest := hbs_mem u hu
          have hv' : v ∈ rest := hbs_mem v hv
          have hu_ne : u ≠ b := fun heq => ha (heq ▸ hu')
          have hv_ne : v ≠ b := fun heq => ha (heq ▸ hv')
          have hidx := huv.2.2
          rw [List.idxOf_cons_ne _ hu_ne.symm, List.idxOf_cons_ne _ hv_ne.symm] at hidx
          exact ⟨hu', hv', Nat.lt_of_succ_lt_succ hidx⟩
        exact (ih hrest hbs_mem hbs_pw).cons_cons b
      · have hb_rest : b ∈ rest := (List.mem_cons.mp (hmem b List.mem_cons_self)).resolve_left hba
        have hall_rest : ∀ c ∈ b :: bs, c ∈ rest := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hcb
          · exact hb_rest
          · have hbc := hp.1 c hcb
            have hca : c ≠ a := by
              intro heq
              have hidx := hbc.2.2
              rw [heq, List.idxOf_cons_self] at hidx
              omega
            exact (List.mem_cons.mp (hmem c hc)).resolve_left hca
        have hpw_rest : (b :: bs).Pairwise (orderBy rest) := by
          refine (List.pairwise_cons.mpr hp).imp_of_mem fun {u v} hu hv huv => ?_
          have hu' : u ∈ rest := hall_rest u hu
          have hv' : v ∈ rest := hall_rest v hv
          have hua : u ≠ a := fun heq => ha (heq ▸ hu')
          have hva : v ≠ a := fun heq => ha (heq ▸ hv')
          have hidx := huv.2.2
          rw [List.idxOf_cons_ne _ hua.symm, List.idxOf_cons_ne _ hva.symm] at hidx
          exact ⟨hu', hv', Nat.lt_of_succ_lt_succ hidx⟩
        exact (ih hrest hall_rest hpw_rest).cons a

/-- Characterization of subsequences of a repetition-free sequence `π` via `<_π`. -/
theorem sublist_iff_pairwise_orderBy {π s : List α} (hπ : π.Nodup) :
    s <+ π ↔ (∀ a ∈ s, a ∈ π) ∧ s.Pairwise (orderBy π) :=
  ⟨fun hs => ⟨fun _ ha => hs.subset ha, pairwise_orderBy_of_sublist hπ hs⟩,
   fun ⟨hmem, hp⟩ => sublist_of_pairwise_orderBy hπ hmem hp⟩

/-- Key order-reversal bridge (`main.tex:544, 689`): if `π'` is strictly `<_π`-decreasing,
then on elements of `π'`, `<_{π'}` coincides with `>_π`. -/
theorem orderBy_subseq_rev_iff {π π' : List α}
    (hdec : π'.Pairwise (fun a b => orderBy π b a))
    {a b : α} (ha : a ∈ π') (hb : b ∈ π') :
    orderBy π' a b ↔ orderBy π b a := by
  have hpair := List.pairwise_iff_getElem.mp hdec
  have hia : π'.idxOf a < π'.length := List.idxOf_lt_length_iff.mpr ha
  have hib : π'.idxOf b < π'.length := List.idxOf_lt_length_iff.mpr hb
  constructor
  · rintro ⟨_, _, hlt⟩
    have hord := hpair (π'.idxOf a) (π'.idxOf b) hia hib hlt
    simpa [List.getElem_idxOf] using hord
  · intro hba
    refine ⟨ha, hb, ?_⟩
    by_contra hnot
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hnot) with heq | hgt
    · have hab : a = b := by
        have := congrArg (fun k => π'[k]?) heq
        simp only [List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib,
          List.getElem_idxOf, Option.some.injEq] at this
        exact this.symm
      exact orderBy_irrefl π b (hab ▸ hba)
    · have hord := hpair (π'.idxOf b) (π'.idxOf a) hib hia hgt
      simp only [List.getElem_idxOf] at hord
      exact orderBy_asymm hba hord

end MatchAndFilter

/-! ### `LIS` and `LDS` lengths -/

section LIS

variable {α : Type*}

/-- Length of a longest `r`-increasing subsequence of `x`. -/
noncomputable def lisLength (r : α → α → Prop) (x : List α) : ℕ :=
  sSup {k : ℕ | ∃ s : List α, s <+ x ∧ s.Pairwise r ∧ s.length = k}

/-- Length of a longest `r`-decreasing subsequence of `x`. -/
noncomputable def ldsLength (r : α → α → Prop) (x : List α) : ℕ :=
  lisLength (fun a b => r b a) x

/-- `ldsLength` equals `lisLength` under the reversed relation. -/
theorem ldsLength_eq (r : α → α → Prop) (x : List α) :
    ldsLength r x = lisLength (fun a b => r b a) x := by rfl

private theorem bddAbove_lisSet (r : α → α → Prop) (x : List α) :
    BddAbove {k : ℕ | ∃ s : List α, s <+ x ∧ s.Pairwise r ∧ s.length = k} :=
  ⟨x.length, fun _ ⟨_, hs, _, hk⟩ => hk ▸ hs.length_le⟩

private theorem nonempty_lisSet (r : α → α → Prop) (x : List α) :
    {k : ℕ | ∃ s : List α, s <+ x ∧ s.Pairwise r ∧ s.length = k}.Nonempty :=
  ⟨0, [], List.nil_sublist x, List.Pairwise.nil, rfl⟩

/-- `lisLength r x` is the greatest length of an `r`-increasing subsequence of `x`. -/
theorem isGreatest_lisLength (r : α → α → Prop) (x : List α) :
    IsGreatest {k : ℕ | ∃ s : List α, s <+ x ∧ s.Pairwise r ∧ s.length = k} (lisLength r x) :=
  ⟨Nat.sSup_mem (nonempty_lisSet r x) (bddAbove_lisSet r x),
   fun _ hk => le_csSup (bddAbove_lisSet r x) hk⟩

theorem length_le_lisLength {r : α → α → Prop} {x s : List α}
    (hs : s <+ x) (hp : s.Pairwise r) : s.length ≤ lisLength r x :=
  (isGreatest_lisLength r x).2 ⟨s, hs, hp, rfl⟩

theorem exists_lis (r : α → α → Prop) (x : List α) :
    ∃ s : List α, s <+ x ∧ s.Pairwise r ∧ s.length = lisLength r x :=
  (isGreatest_lisLength r x).1

theorem isGreatest_ldsLength (r : α → α → Prop) (x : List α) :
    IsGreatest {k : ℕ | ∃ s : List α, s <+ x ∧ s.Pairwise (fun a b => r b a) ∧ s.length = k}
      (ldsLength r x) :=
  isGreatest_lisLength (fun a b => r b a) x

theorem length_le_ldsLength {r : α → α → Prop} {x s : List α}
    (hs : s <+ x) (hp : s.Pairwise (fun a b => r b a)) : s.length ≤ ldsLength r x :=
  length_le_lisLength hs hp

theorem exists_lds (r : α → α → Prop) (x : List α) :
    ∃ s : List α, s <+ x ∧ s.Pairwise (fun a b => r b a) ∧ s.length = ldsLength r x :=
  exists_lis (fun a b => r b a) x

theorem lisLength_le_length (r : α → α → Prop) (x : List α) : lisLength r x ≤ x.length := by
  obtain ⟨s, hs, _, hlen⟩ := exists_lis r x
  exact hlen ▸ hs.length_le

theorem ldsLength_le_length (r : α → α → Prop) (x : List α) : ldsLength r x ≤ x.length :=
  lisLength_le_length _ x

theorem lisLength_mono_sublist {r : α → α → Prop} {x y : List α} (h : x <+ y) :
    lisLength r x ≤ lisLength r y := by
  obtain ⟨s, hs, hp, hlen⟩ := exists_lis r x
  exact hlen ▸ length_le_lisLength (hs.trans h) hp

theorem ldsLength_mono_sublist {r : α → α → Prop} {x y : List α} (h : x <+ y) :
    ldsLength r x ≤ ldsLength r y :=
  lisLength_mono_sublist h

theorem one_le_ldsLength_of_ne_nil {r : α → α → Prop} {x : List α} (hx : x ≠ []) :
    1 ≤ ldsLength r x := by
  cases x with
  | nil => exact absurd rfl hx
  | cons a xs =>
    have hsub : [a] <+ a :: xs := List.singleton_sublist.mpr List.mem_cons_self
    exact length_le_ldsLength hsub (List.pairwise_singleton _ a)

theorem lisLength_map_of_order_iff {β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (x : List α) (hiff : ∀ a ∈ x, ∀ b ∈ x, r₁ a b ↔ r₂ (f a) (f b)) :
    lisLength r₁ x = lisLength r₂ (x.map f) := by
  apply le_antisymm
  · obtain ⟨s, hs, hp, hlen⟩ := exists_lis r₁ x
    have hp' : (s.map f).Pairwise r₂ := by
      rw [List.pairwise_map]
      exact hp.imp_of_mem fun ha hb hr => (hiff _ (hs.subset ha) _ (hs.subset hb)).mp hr
    have hsub : s.map f <+ x.map f := hs.map f
    simpa [hlen] using length_le_lisLength hsub hp'
  · obtain ⟨t, ht, hp, hlen⟩ := exists_lis r₂ (x.map f)
    obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.mp ht
    have hp' : s.Pairwise r₁ := by
      rw [List.pairwise_map] at hp
      exact hp.imp_of_mem fun ha hb hr => (hiff _ (hs.subset ha) _ (hs.subset hb)).mpr hr
    have hlen' : s.length = lisLength r₂ (x.map f) := by
      simpa [List.length_map] using hlen
    exact hlen' ▸ length_le_lisLength hs hp'

end LIS

section LISBy

variable {α : Type*} [DecidableEq α]

/-- Length `|LIS_π(x)| = |LIS_π(Project(x, π))|` (`main.tex:287`). -/
noncomputable def lisLengthBy (π x : List α) : ℕ :=
  lisLength (orderBy π) (project x π.toFinset)

/-- `lisLengthBy` expressed via `lisLength` on `project x π.toFinset`. -/
theorem lisLengthBy_eq (π x : List α) :
    lisLengthBy π x = lisLength (orderBy π) (project x π.toFinset) := by rfl

/-- Length `|LDS_π(x)| = |LDS_π(Project(x, π))|` (`main.tex:287`). -/
noncomputable def ldsLengthBy (π x : List α) : ℕ :=
  ldsLength (orderBy π) (project x π.toFinset)

/-- `ldsLengthBy` expressed via `ldsLength` on `project x π.toFinset`. -/
theorem ldsLengthBy_eq (π x : List α) :
    ldsLengthBy π x = ldsLength (orderBy π) (project x π.toFinset) := by rfl

theorem lisLengthBy_mono_sublist {π x y : List α} (h : x <+ y) :
    lisLengthBy π x ≤ lisLengthBy π y :=
  lisLength_mono_sublist (project_sublist_of_sublist h _)

theorem ldsLengthBy_mono_sublist {π x y : List α} (h : x <+ y) :
    ldsLengthBy π x ≤ ldsLengthBy π y :=
  ldsLength_mono_sublist (project_sublist_of_sublist h _)

theorem one_le_ldsLengthBy_of_mem {π x : List α} {a : α} (hax : a ∈ x) (haπ : a ∈ π) :
    1 ≤ ldsLengthBy π x := by
  have hmem : a ∈ project x π.toFinset := mem_project.mpr ⟨hax, List.mem_toFinset.mpr haπ⟩
  exact one_le_ldsLength_of_ne_nil (List.ne_nil_of_mem hmem)

end LISBy

/-! ### Erdős–Szekeres theorem (`lem:ES`) -/

section ErdosSzekeres

private theorem pairwise_pmap_pred {n : ℕ} (m : List (Fin (n + 1))) (hm : ∀ j ∈ m, j ≠ 0)
    (hpw : m.Pairwise (· < ·)) :
    (m.pmap (fun j h => j.pred h) hm).Pairwise (· < ·) := by
  induction m with
  | nil => exact List.Pairwise.nil
  | cons u us ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.pmap, List.pairwise_cons]
    refine ⟨fun v hv => ?_, ih (fun j hj => hm j (List.mem_cons_of_mem u hj)) hpw.2⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_pmap.mp hv
    have hlt : u.val < w.val := hpw.1 w hw
    change u.val - 1 < w.val - 1
    have hu0 : 0 < u.val := Nat.pos_of_ne_zero (fun h => hm u List.mem_cons_self (Fin.ext h))
    omega

private theorem map_getElem_cons_eq_pmap_pred {β : Type*} (a : β) (xs : List β)
    (m : List (Fin (xs.length + 1))) (hm : ∀ j ∈ m, j ≠ 0) :
    m.map (fun j : Fin (a :: xs).length => (a :: xs)[j.val]) =
      (m.pmap (fun j (hj : j ≠ 0) => j.pred hj) hm).map (fun j => xs[j.val]) := by
  induction m with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, List.pmap]
    have hu0 : u ≠ 0 := hm u List.mem_cons_self
    have hpred : (a :: xs)[u.val] = xs[(u.pred hu0).val] := by
      cases u using Fin.cases with
      | zero => exact absurd rfl hu0
      | succ u' => rfl
    rw [hpred, ih (fun j hj => hm j (List.mem_cons_of_mem u hj))]

/-- Indexing `x` along a strictly increasing list of valid indices produces a sublist of `x`. -/
private theorem map_getElem_sublist_of_pairwise_lt {β : Type*} (x : List β) :
    ∀ (l : List (Fin x.length)), l.Pairwise (· < ·) → l.map (fun i => x[i.val]) <+ x := by
  induction x with
  | nil =>
    intro l _
    cases l with
    | nil => exact List.Sublist.slnil
    | cons i _ => exact Fin.elim0 i
  | cons a xs ih =>
    intro l hl
    cases l with
    | nil => exact List.nil_sublist _
    | cons i is =>
      rw [List.pairwise_cons] at hl
      cases i using Fin.cases with
      | zero =>
        have his_pos : ∀ j ∈ is, j ≠ 0 := fun j hj h0 => by
          have hlt := hl.1 j hj
          rw [h0] at hlt
          exact lt_irrefl 0 hlt
        have hsub := ih _ (pairwise_pmap_pred is his_pos hl.2)
        rw [List.map_cons, map_getElem_cons_eq_pmap_pred a xs is his_pos]
        exact hsub.cons_cons a
      | succ i' =>
        have hall_pos : ∀ j ∈ i'.succ :: is, j ≠ 0 := by
          intro j hj h0
          rcases List.mem_cons.mp hj with rfl | hj
          · exact Fin.succ_ne_zero i' h0
          · have hlt := hl.1 j hj
            rw [h0] at hlt
            exact Nat.not_lt_zero _ hlt
        have hsub := ih _ (pairwise_pmap_pred (i'.succ :: is) hall_pos (List.pairwise_cons.mpr hl))
        rw [map_getElem_cons_eq_pmap_pred a xs (i'.succ :: is) hall_pos]
        exact hsub.cons a

/-- **Erdős–Szekeres theorem for repetition-free sequences** (`lem:ES`, `main.tex:292-296`):
for any repetition-free sequence `x` over a linear order, `|LIS(x)| * |LDS(x)| ≥ |x|`. -/
theorem erdos_szekeres_list {β : Type*} [LinearOrder β] {x : List β} (hx : x.Nodup) :
    x.length ≤ lisLength (· < ·) x * ldsLength (· < ·) x := by
  by_contra hlt
  push Not at hlt
  let f : Fin x.length → β := fun i => x[i.val]
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hx).mp hij)
  rcases exists_strictMonoOn_or_strictAntiOn_of_mul_lt hf hlt with
    ⟨t, ht, hmono⟩ | ⟨t, ht, hanti⟩
  · have hpw_idx : (t.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((t.pairwise_sort (· ≤ ·)).and (t.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ =>
        lt_of_le_of_ne h1 h2
    have hsub : (t.sort (· ≤ ·)).map (fun i => x[i.val]) <+ x :=
      map_getElem_sublist_of_pairwise_lt x _ hpw_idx
    have hpw : ((t.sort (· ≤ ·)).map fun i => x[i.val]).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hpw_idx.imp_of_mem fun {i j} hi hj hij =>
        hmono ((Finset.mem_sort (· ≤ ·)).mp hi) ((Finset.mem_sort (· ≤ ·)).mp hj) hij
    have hle := length_le_lisLength (r := (· < ·)) hsub hpw
    simp only [List.length_map, Finset.length_sort] at hle
    omega
  · have hpw_idx : (t.sort (· ≤ ·)).Pairwise (· < ·) :=
      ((t.pairwise_sort (· ≤ ·)).and (t.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ =>
        lt_of_le_of_ne h1 h2
    have hsub : (t.sort (· ≤ ·)).map (fun i => x[i.val]) <+ x :=
      map_getElem_sublist_of_pairwise_lt x _ hpw_idx
    have hpw : ((t.sort (· ≤ ·)).map fun i => x[i.val]).Pairwise (fun a b => b < a) := by
      rw [List.pairwise_map]
      exact hpw_idx.imp_of_mem fun {i j} hi hj hij =>
        hanti ((Finset.mem_sort (· ≤ ·)).mp hi) ((Finset.mem_sort (· ≤ ·)).mp hj) hij
    have hle := length_le_ldsLength (r := (· < ·)) hsub hpw
    simp only [List.length_map, Finset.length_sort] at hle
    omega

/-- **Erdős–Szekeres theorem under the induced order `<_π`** (`lem:ES`, `main.tex:292-296`):
if `x` is repetition-free and every symbol of `x` belongs to `π`, then
`|LIS_π(x)| * |LDS_π(x)| ≥ |x|`. -/
theorem erdos_szekeres_orderBy {α : Type*} [DecidableEq α] {π x : List α}
    (hx : x.Nodup) (hsub : ∀ a ∈ x, a ∈ π) :
    x.length ≤ lisLengthBy π x * ldsLengthBy π x := by
  have hproj : project x π.toFinset = x :=
    project_eq_self_of_subset fun a ha => List.mem_toFinset.mpr (hsub a ha)
  have hnodup_map : (x.map π.idxOf).Nodup := by
    refine hx.map_on fun a ha b hb heq => ?_
    have hia : π.idxOf a < π.length := List.idxOf_lt_length_iff.mpr (hsub a ha)
    have hib : π.idxOf b < π.length := List.idxOf_lt_length_iff.mpr (hsub b hb)
    have := congrArg (fun k => π[k]?) heq
    simp only [List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib,
      List.getElem_idxOf, Option.some.injEq] at this
    exact this
  have hlis : lisLengthBy π x = lisLength (· < ·) (x.map π.idxOf) := by
    unfold lisLengthBy
    rw [hproj]
    exact lisLength_map_of_order_iff π.idxOf x fun a ha b hb => by
      simp [orderBy, hsub a ha, hsub b hb]
  have hlds : ldsLengthBy π x = ldsLength (· < ·) (x.map π.idxOf) := by
    unfold ldsLengthBy ldsLength
    rw [hproj]
    exact lisLength_map_of_order_iff π.idxOf x fun a ha b hb => by
      simp [orderBy, hsub a ha, hsub b hb]
  rw [hlis, hlds]
  simpa using erdos_szekeres_list hnodup_map

end ErdosSzekeres

end Papers.arxiv_2507_22486
