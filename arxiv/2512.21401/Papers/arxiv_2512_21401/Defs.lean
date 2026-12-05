module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Chenchen Zhao, "Properties
   of plactic monoid centralizers", arXiv:2512.21401, https://arxiv.org/abs/2512.21401. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Plactic.Centralizer
public import PaperLib.Combinatorics.Plactic.DecreasingCentralizer
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.TFAE

/-!
# Shared Definitions, Notation, and Cited Propositions for `arxiv-2512.21401`

This module defines the paper-level vocabulary for Sagan--Zhao, *"Properties of plactic monoid
centralizers"* (`arXiv:2512.21401v1`), over canonical `PaperLib` carriers (`Plactic.wordPow`,
`Plactic.centralizer`, `Plactic.IsKStable`, `Plactic.IsStable`, `Plactic.IsStronglyStable`,
`Plactic.IsPacked`, `Plactic.decreasingWord`, `Plactic.insertionTableau`, `Plactic.greeneInc`,
`Plactic.greeneIncEnding`, `Plactic.centralizerCard`, and `Plactic.packedCentralizerOneCard`).

## Indexing convention
Paper tableau rows `R_i(w)` are 1-indexed (`i ≥ 1`), whereas `Plactic.insertionTableau w` is
0-indexed. `rowOf w i` returns `(Plactic.insertionTableau w).getD (i - 1) []` when `1 ≤ i` and
`[]` when `i = 0`, avoiding the `0 - 1 = 0` totalization collision.
-/

public section

namespace Papers.arxiv_2512_21401

open Plactic TauCeti

/-! ### Multiplicities, alphabet bounds, and restrictions -/

/-- Multiplicity `m_a(u)` of letter `a : ℕ+` in word `u : List ℕ+`. -/
@[expose] def mult (a : ℕ+) (u : List ℕ+) : ℕ :=
  u.count a

theorem mult_def (a : ℕ+) (u : List ℕ+) : mult a u = u.count a := rfl

@[simp]
theorem mult_nil (a : ℕ+) : mult a [] = 0 := rfl

@[simp]
theorem mult_singleton_self (a : ℕ+) : mult a [a] = 1 := by
  simp [mult]

@[simp]
theorem mult_append (a : ℕ+) (u v : List ℕ+) :
    mult a (u ++ v) = mult a u + mult a v := by
  simp [mult]

@[simp]
theorem mult_wordPow (a : ℕ+) (u : List ℕ+) (k : ℕ) :
    mult a (wordPow u k) = k * mult a u := by
  simp [mult]

theorem mult_pos_iff_mem {a : ℕ+} {u : List ℕ+} : 0 < mult a u ↔ a ∈ u := by
  simp [mult, List.count_pos_iff]

theorem mult_eq_zero_iff_notMem {a : ℕ+} {u : List ℕ+} : mult a u = 0 ↔ a ∉ u := by
  simp [mult, List.count_eq_zero]

theorem mult_eq_insertionTableau_flatten (a : ℕ+) (u : List ℕ+) :
    (insertionTableau u).flatten.count a = mult a u :=
  (flatten_insertionTableau_perm u).count_eq a

/-- Word alphabet bound `u ∈ [m]^*`, i.e., every letter of `u` is at most `m`. -/
@[expose] def isWordBounded (m : ℕ) (u : List ℕ+) : Prop :=
  ∀ x ∈ u, (x : ℕ) ≤ m

theorem isWordBounded_iff {m : ℕ} {u : List ℕ+} :
    isWordBounded m u ↔ ∀ x ∈ u, (x : ℕ) ≤ m := Iff.rfl

@[simp]
theorem isWordBounded_nil (m : ℕ) : isWordBounded m [] := by
  intro x hx; simp at hx

@[simp]
theorem isWordBounded_cons {m : ℕ} {x : ℕ+} {u : List ℕ+} :
    isWordBounded m (x :: u) ↔ (x : ℕ) ≤ m ∧ isWordBounded m u := by
  simp [isWordBounded]

theorem isWordBounded_append {m : ℕ} {u v : List ℕ+} :
    isWordBounded m (u ++ v) ↔ isWordBounded m u ∧ isWordBounded m v := by
  simp [isWordBounded, or_imp, forall_and]

theorem isWordBounded_wordPow {m : ℕ} {u : List ℕ+} (hu : isWordBounded m u) (k : ℕ) :
    isWordBounded m (wordPow u k) := by
  intro x hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hx
  · exact hu x ((mem_wordPow hk).mp hx)

theorem isWordBounded_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {u : List ℕ+}
    (hu : isWordBounded m₁ u) : isWordBounded m₂ u :=
  fun x hx ↦ (hu x hx).trans hm

/-- Restriction `\bar w` of `w : List ℕ+` to letters in `[m]` (`(x : ℕ) ≤ m`). -/
@[expose] def restrictLe (m : ℕ) (w : List ℕ+) : List ℕ+ :=
  w.filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m))

theorem restrictLe_def (m : ℕ) (w : List ℕ+) :
    restrictLe m w = w.filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m)) := rfl

@[simp]
theorem mem_restrictLe_iff {m : ℕ} {w : List ℕ+} {x : ℕ+} :
    x ∈ restrictLe m w ↔ x ∈ w ∧ (x : ℕ) ≤ m := by
  simp [restrictLe]

theorem isWordBounded_restrictLe (m : ℕ) (w : List ℕ+) :
    isWordBounded m (restrictLe m w) := fun _ hx ↦ (mem_restrictLe_iff.mp hx).2

@[simp]
theorem restrictLe_nil (m : ℕ) : restrictLe m [] = [] := rfl

@[simp]
theorem restrictLe_append (m : ℕ) (u v : List ℕ+) :
    restrictLe m (u ++ v) = restrictLe m u ++ restrictLe m v := by
  simp [restrictLe]

@[simp]
theorem restrictLe_wordPow (m : ℕ) (u : List ℕ+) (k : ℕ) :
    restrictLe m (wordPow u k) = wordPow (restrictLe m u) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [wordPow_succ, restrictLe_append, ih, wordPow_succ]

theorem restrictLe_eq_self {m : ℕ} {w : List ℕ+} (hw : isWordBounded m w) :
    restrictLe m w = w := by
  rw [restrictLe, List.filter_eq_self]
  intro x hx
  simp [hw x hx]

theorem mult_restrictLe {m : ℕ} {a : ℕ+} (ha : (a : ℕ) ≤ m) (w : List ℕ+) :
    mult a (restrictLe m w) = mult a w := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [restrictLe_def, List.filter_cons, mult_def, List.count_cons]
    have ih' : (xs.filter (fun y : ℕ+ ↦ decide ((y : ℕ) ≤ m))).count a = xs.count a := ih
    by_cases hx : (x : ℕ) ≤ m
    · simp only [decide_eq_true hx, ↓reduceIte, List.count_cons]
      omega
    · have hne : x ≠ a := fun h ↦ hx (h ▸ ha)
      simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne,
        Nat.add_zero]
      exact ih'

theorem knuthEquiv_restrictLe {m : ℕ} {u v : List ℕ+} (h : KnuthEquiv u v) :
    KnuthEquiv (restrictLe m u) (restrictLe m v) := by
  refine h.rec (fun _ _ hs ↦ ?_) (fun _ ↦ knuthEquiv_refl _) (fun _ _ _ ih ↦ knuthEquiv_symm ih)
    (fun _ _ _ _ _ ih1 ih2 ↦ knuthEquiv_trans ih1 ih2)
  cases hs with
  | @acb_cab x y a b c hab hbc =>
    by_cases hc : (c : ℕ) ≤ m
    · have hbm : (b : ℕ) ≤ m := le_trans (show (b : ℕ) ≤ (c : ℕ) from hbc.le) hc
      have ham : (a : ℕ) ≤ m := le_trans (show (a : ℕ) ≤ (b : ℕ) from hab) hbm
      simpa [restrictLe, List.filter_append, ham, hbm, hc] using
        knuthEquiv_acb_cab (restrictLe m x) (restrictLe m y) hab hbc
    · by_cases hb : (b : ℕ) ≤ m
      · have ham : (a : ℕ) ≤ m := le_trans (show (a : ℕ) ≤ (b : ℕ) from hab) hb
        simp [restrictLe, List.filter_append, ham, hb, hc]
      · by_cases ha : (a : ℕ) ≤ m <;>
          simp [restrictLe, List.filter_append, ha, hb, hc]
  | @bac_bca x y a b c hab hbc =>
    by_cases hc : (c : ℕ) ≤ m
    · have hbm : (b : ℕ) ≤ m := le_trans (show (b : ℕ) ≤ (c : ℕ) from hbc) hc
      have ham : (a : ℕ) ≤ m := le_trans (show (a : ℕ) ≤ (b : ℕ) from hab.le) hbm
      simpa [restrictLe, List.filter_append, ham, hbm, hc] using
        knuthEquiv_bac_bca (restrictLe m x) (restrictLe m y) hab hbc
    · by_cases hb : (b : ℕ) ≤ m
      · have ham : (a : ℕ) ≤ m := le_trans (show (a : ℕ) ≤ (b : ℕ) from hab.le) hb
        simp [restrictLe, List.filter_append, ham, hb, hc]
      · by_cases ha : (a : ℕ) ≤ m <;>
          simp [restrictLe, List.filter_append, ha, hb, hc]

private theorem sortedLE_filter {α : Type*} [Preorder α] (p : α → Bool) {l : List α}
    (h : l.SortedLE) : (l.filter p).SortedLE :=
  List.sortedLE_iff_pairwise.mpr ((List.sortedLE_iff_pairwise.mp h).sublist List.filter_sublist)

private theorem isRowAbove_cons_left {α : Type*} [LinearOrder α] {x : α} {xs ys : List α}
    (hsort : (x :: xs).SortedLE) (h : xs.IsRowAbove ys) : (x :: xs).IsRowAbove ys := by
  refine ⟨h.length_le.trans (Nat.le_succ _), fun j hj1 hj2 ↦ ?_⟩
  cases j with
  | zero =>
    have h0 : 0 < xs.length := Nat.lt_of_lt_of_le hj2 h.length_le
    have hx0 : x ≤ xs[0] := (List.sortedLE_cons.mp hsort).1 xs[0] (List.getElem_mem h0)
    exact hx0.trans_lt (h.getElem_lt 0 h0 hj2)
  | succ j =>
    have hjs : j + 1 < xs.length := Nat.lt_of_lt_of_le hj2 h.length_le
    have hxx : xs[j] ≤ xs[j + 1] :=
      (List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp (List.sortedLE_cons.mp hsort).2))
        j (j + 1) (Nat.lt_of_succ_lt hjs) hjs (Nat.lt_succ_self j)
    exact hxx.trans_lt (h.getElem_lt (j + 1) hjs hj2)

private theorem isRowAbove_filter_downward {α : Type*} [LinearOrder α] (p : α → Bool)
    (hp : ∀ ⦃a b : α⦄, a ≤ b → p b = true → p a = true) :
    ∀ {u r : List α}, u.SortedLE → u.IsRowAbove r → (u.filter p).IsRowAbove (r.filter p)
  | [], r, _, hu => by
    have hlen : r.length = 0 := by simpa using hu.length_le
    rw [List.length_eq_zero_iff.mp hlen]
    exact ⟨le_rfl, fun _ h₁ _ ↦ absurd h₁ (by simp)⟩
  | _ :: _, [], _, _ => by
    simp [List.isRowAbove_nil]
  | x :: xs, y :: ys, hsort, hu => by
    have hxs_sort : xs.SortedLE := (List.sortedLE_cons.mp hsort).2
    have hxy : x < y := hu.getElem_lt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hxs_above : xs.IsRowAbove ys :=
      ⟨Nat.succ_le_succ_iff.mp hu.length_le,
        fun j h₁ h₂ ↦ hu.getElem_lt (j + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)⟩
    have ih := isRowAbove_filter_downward p hp hxs_sort hxs_above
    by_cases hpy : p y = true
    · have hpx : p x = true := hp hxy.le hpy
      simp only [List.filter_cons, hpx, hpy, ↓reduceIte]
      refine ⟨Nat.succ_le_succ ih.length_le, fun j h₁ h₂ ↦ ?_⟩
      cases j with
      | zero => exact hxy
      | succ j => exact ih.getElem_lt j (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
    · have hpyf : p y = false := Bool.eq_false_iff.mpr hpy
      simp only [List.filter_cons, hpyf, Bool.false_eq_true, ↓reduceIte]
      by_cases hpx : p x = true
      · have hfx : (x :: xs).filter p = x :: xs.filter p := by simp [hpx]
        simp only [hpx, ↓reduceIte]
        exact isRowAbove_cons_left (hfx ▸ sortedLE_filter p hsort) ih
      · simp only [Bool.eq_false_iff.mpr hpx, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem pairwise_filter_isRowAbove {α : Type*} [LinearOrder α] (p : α → Bool)
    (hp : ∀ ⦃a b : α⦄, a ≤ b → p b = true → p a = true) :
    ∀ {T : List (List α)}, (∀ r ∈ T, r.SortedLE) → T.Pairwise List.IsRowAbove →
      (T.map (List.filter p)).Pairwise List.IsRowAbove
  | [], _, _ => List.Pairwise.nil
  | r :: rs, hsort, hpw => by
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun r' hr' ↦ ?_,
      pairwise_filter_isRowAbove p hp (fun s hs ↦ hsort s (List.mem_cons_of_mem _ hs)) hpw.2⟩
    rw [List.mem_map] at hr'
    obtain ⟨s, hs, rfl⟩ := hr'
    exact isRowAbove_filter_downward p hp (hsort r List.mem_cons_self) (hpw.1 s hs)

private theorem isTableauRows_filter_downward {α : Type*} [LinearOrder α] (p : α → Bool)
    (hp : ∀ ⦃a b : α⦄, a ≤ b → p b = true → p a = true) {T : List (List α)}
    (hT : T.IsTableauRows) :
    ((T.map (List.filter p)).filter (fun r ↦ !r.isEmpty)).IsTableauRows := by
  refine ⟨fun hmem ↦ by simp at hmem, fun r hr ↦ ?_, ?_⟩
  · rw [List.mem_filter, List.mem_map] at hr
    obtain ⟨⟨u, hu, rfl⟩, _⟩ := hr
    exact sortedLE_filter p (hT.sortedLE u hu)
  · rw [List.isChain_iff_pairwise]
    exact (pairwise_filter_isRowAbove p hp hT.sortedLE hT.isChain.pairwise).sublist
      List.filter_sublist

theorem insertionTableau_restrictLe_eq_filter (m : ℕ) (w : List ℕ+) :
    insertionTableau (restrictLe m w) =
      ((insertionTableau w).map (List.filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m))).filter
        (fun r ↦ !r.isEmpty) := by
  let p : ℕ+ → Bool := fun x ↦ decide ((x : ℕ) ≤ m)
  have hp : ∀ ⦃a b : ℕ+⦄, a ≤ b → p b = true → p a = true := fun a b hab hb ↦ by
    simp only [p, decide_eq_true_eq] at hb ⊢
    exact le_trans (show (a : ℕ) ≤ (b : ℕ) from hab) hb
  have htab := isTableauRows_insertionTableau w
  have hf_tab :
      (((insertionTableau w).map (List.filter p)).filter (fun r ↦ !r.isEmpty)).IsTableauRows :=
    isTableauRows_filter_downward p hp htab
  have hread_gen : ∀ L : List (List ℕ+),
      (rowReadingWord L).filter p =
        rowReadingWord ((L.map (List.filter p)).filter (fun r ↦ !r.isEmpty)) := by
    intro L
    rw [← List.reverse_reverse L]
    generalize hR : L.reverse = R
    clear hR L
    induction R with
    | nil => simp
    | cons r rs ih =>
      simp only [List.reverse_cons, rowReadingWord_append, rowReadingWord_singleton,
        List.filter_append, List.map_append, List.map_cons, List.map_nil, List.filter_cons,
        List.filter_nil, Bool.not_eq_true'] at ih ⊢
      rw [ih]
      by_cases hemp : (r.filter p).isEmpty
      · have hnil : r.filter p = [] := List.isEmpty_iff.mp hemp
        simp [hnil]
      · have hne : (r.filter p).isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp [hne]
  have hk := knuthEquiv_restrictLe (m := m) (knuthEquiv_rowReadingWord_insertionTableau w)
  rw [knuthEquiv_imp_insertionTableau_eq hk]
  change insertionTableau ((rowReadingWord (insertionTableau w)).filter p) = _
  rw [hread_gen (insertionTableau w), insertionTableau_rowReadingWord hf_tab]

/-! ### 1-indexed tableau rows, bounds, and singleton column counts -/

/-- The 1-indexed `i`-th row `R_i(w)` of `P(w)`, returning `[]` for `i = 0` or out-of-range
indices. -/
@[expose] noncomputable def rowOf (w : List ℕ+) (i : ℕ) : List ℕ+ :=
  if 1 ≤ i then (insertionTableau w).getD (i - 1) [] else []

theorem rowOf_def (w : List ℕ+) (i : ℕ) :
    rowOf w i = if 1 ≤ i then (insertionTableau w).getD (i - 1) [] else [] := rfl

@[simp]
theorem rowOf_zero (w : List ℕ+) : rowOf w 0 = [] := by
  simp [rowOf]

@[simp]
theorem rowOf_succ (w : List ℕ+) (i : ℕ) :
    rowOf w (i + 1) = (insertionTableau w).getD i [] := by
  simp [rowOf]

theorem rowOf_pos (w : List ℕ+) {i : ℕ} (hi : 1 ≤ i) :
    rowOf w i = (insertionTableau w).getD (i - 1) [] :=
  ite_eq_left hi

theorem rowOf_one (w : List ℕ+) :
    rowOf w 1 = (insertionTableau w).getD 0 [] := rfl

theorem rowOf_two (w : List ℕ+) :
    rowOf w 2 = (insertionTableau w).getD 1 [] := rfl

theorem rowOf_eq_of_knuthEquiv {u v : List ℕ+} (h : KnuthEquiv u v) (i : ℕ) :
    rowOf u i = rowOf v i := by
  simp [rowOf, knuthEquiv_imp_insertionTableau_eq h]

theorem sortedLE_rowOf (w : List ℕ+) (i : ℕ) : (rowOf w i).SortedLE := by
  cases i with
  | zero => rw [rowOf_zero]; exact List.sortedLE_nil
  | succ i =>
    rw [rowOf_succ]
    by_cases hi : i < (insertionTableau w).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (isTableauRows_insertionTableau w).sortedLE _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact List.sortedLE_nil

theorem length_rowOf_ge {w : List ℕ+} {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (rowOf w j).length ≤ (rowOf w i).length := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hij)
  simp only [rowOf_succ]
  have hij' : i' ≤ j' := by omega
  have hsg := (isTableauRows_insertionTableau w).sortedGE_map_length
  by_cases hj : j' < (insertionTableau w).length
  · have hi' : i' < (insertionTableau w).length := hij'.trans_lt hj
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj]
    rcases eq_or_lt_of_le hij' with rfl | hlt
    · exact le_rfl
    · have hpw := List.pairwise_iff_getElem.mp (List.sortedGE_iff_pairwise.mp hsg) i' j'
        (by simpa using hi') (by simpa using hj) hlt
      simpa using hpw
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp

/-- Predicate `max R_i(w) ≤ m` (`∀ x ∈ rowOf w i, (x : ℕ) ≤ m`). -/
@[expose] noncomputable def rowMaxBounded (w : List ℕ+) (i m : ℕ) : Prop :=
  ∀ x ∈ rowOf w i, (x : ℕ) ≤ m

theorem rowMaxBounded_def (w : List ℕ+) (i m : ℕ) :
    rowMaxBounded w i m = ∀ x ∈ rowOf w i, (x : ℕ) ≤ m := rfl

theorem rowMaxBounded_iff {w : List ℕ+} {i m : ℕ} :
    rowMaxBounded w i m ↔ ∀ x ∈ rowOf w i, (x : ℕ) ≤ m := Iff.rfl

@[simp]
theorem rowMaxBounded_zero (w : List ℕ+) (m : ℕ) : rowMaxBounded w 0 m := by
  intro x hx; simp at hx

private theorem getD_filter_map_filter_nonempty {α : Type*} (p : α → Bool) :
    ∀ (k : ℕ) (L : List (List α)), [] ∉ L →
      (∀ i < k, ∀ x ∈ L.getD i [], p x = true) →
      ∀ j < k, ((L.map (List.filter p)).filter (fun r ↦ !r.isEmpty)).getD j [] = L.getD j []
  | 0, _, _, _, _, hj => by omega
  | _ + 1, [], _, _, _, _ => by simp
  | k + 1, r :: rs, hnil, hall, j, hj => by
    have hr_ne : r ≠ [] := fun h ↦ hnil (h ▸ List.mem_cons_self)
    have hr_filt : r.filter p = r :=
      List.filter_eq_self.mpr fun x hx ↦ hall 0 (Nat.zero_lt_succ _) x hx
    have hne : (!r.isEmpty) = true := by simp [hr_ne]
    rw [List.map_cons, List.filter_cons, hr_filt]
    simp only [hne, ↓reduceIte]
    cases j with
    | zero => simp
    | succ j' =>
      exact getD_filter_map_filter_nonempty p k rs (fun h ↦ hnil (List.mem_cons_of_mem _ h))
        (fun i hi x hx ↦ hall (i + 1) (Nat.succ_lt_succ hi) x hx) j' (Nat.lt_of_succ_lt_succ hj)

theorem rowOf_restrictLe_of_forall_rowMaxBounded {m k : ℕ} {w : List ℕ+}
    (hw : ∀ i, 1 ≤ i → i ≤ k → rowMaxBounded w i m) :
    ∀ i, i ≤ k → rowOf (restrictLe m w) i = rowOf w i := by
  intro i hi
  cases i with
  | zero => simp
  | succ j =>
    rw [rowOf_succ, rowOf_succ, insertionTableau_restrictLe_eq_filter]
    refine getD_filter_map_filter_nonempty (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m)) k
      (insertionTableau w) (isTableauRows_insertionTableau w).nil_notMem (fun t ht x hx ↦ ?_)
      j (by omega)
    simpa only [decide_eq_true_eq] using hw (t + 1) (by omega) (by omega) x
      (by simpa [rowOf_succ] using hx)

private theorem three_le_of_mem_drop_two {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {r : List ℕ+} (hr : r ∈ T.drop 2) {x : ℕ+} (hx : x ∈ r) : 3 ≤ (x : ℕ) := by
  obtain ⟨k, hk, hrk⟩ := List.getElem_of_mem hr
  have hk2 : k + 2 < T.length := by rw [List.length_drop] at hk; omega
  have hr_eq : r = T[k + 2] := by rw [← hrk, List.getElem_drop]; congr 1; omega
  subst hr_eq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hpw := List.pairwise_iff_getElem.mp hT.isChain.pairwise
  have h12 : T[1].IsRowAbove T[k + 2] := hpw 1 (k + 2) (by omega) hk2 (by omega)
  have h01 : T[0].IsRowAbove T[1] := hpw 0 1 (by omega) (by omega) (by omega)
  have hj1 : j < T[1].length := hj.trans_le h12.length_le
  have hj0 : j < T[0].length := hj1.trans_le h01.length_le
  have h0_pos : 1 ≤ (T[0][j] : ℕ) := T[0][j].pos
  have h01_lt : (T[0][j] : ℕ) < (T[1][j] : ℕ) := h01.getElem_lt j hj0 hj1
  have h12_lt : (T[1][j] : ℕ) < (T[k + 2][j] : ℕ) := h12.getElem_lt j hj1 hj
  omega

theorem insertionTableau_restrictLe_two_eq_take {w : List ℕ+}
    (hw1 : rowMaxBounded w 1 2) (hw2 : rowMaxBounded w 2 2) :
    insertionTableau (restrictLe 2 w) = (insertionTableau w).take 2 := by
  set T := insertionTableau w with hT_def
  have hT := isTableauRows_insertionTableau w
  rw [insertionTableau_restrictLe_eq_filter]
  have hp1 : ∀ r ∈ T.take 2,
      r.filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ 2)) = r ∧ !r.isEmpty = true := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi2 : i < 2 := by rw [List.length_take] at hi; omega
    have hiT : i < T.length := by rw [List.length_take] at hi; omega
    rw [List.getElem_take]
    have hr_ne : T[i] ≠ [] := fun h ↦ hT.nil_notMem (h ▸ List.getElem_mem hiT)
    refine ⟨List.filter_eq_self.mpr fun x hx ↦ ?_, by simp [hr_ne]⟩
    simp only [decide_eq_true_eq]
    have hx' : x ∈ rowOf w (i + 1) := by
      rw [rowOf_succ, ← hT_def, List.getD_eq_getElem _ _ hiT]
      exact hx
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hw1 x hx'
    · exact hw2 x hx'
  have hp2 : ∀ r ∈ T.drop 2, r.filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ 2)) = [] := by
    intro r hr
    rw [List.filter_eq_nil_iff]
    intro x hx
    have h3 := three_le_of_mem_drop_two hT hr hx
    simp only [decide_eq_true_eq]
    omega
  change ((T.map (List.filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ 2))).filter
      (fun r ↦ !r.isEmpty)) = T.take 2
  conv_lhs => rw [← List.take_append_drop 2 T]
  rw [List.map_append, List.filter_append]
  have h1 : ((T.take 2).map (List.filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ 2))).filter
      (fun r ↦ !r.isEmpty) = T.take 2 := by
    have hm : (T.take 2).map (List.filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ 2)) = T.take 2 := by
      calc (T.take 2).map (List.filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ 2))
          = (T.take 2).map id := List.map_congr_left fun r hr ↦ (hp1 r hr).1
        _ = T.take 2 := List.map_id _
    rw [hm, List.filter_eq_self]
    intro r hr
    exact (hp1 r hr).2
  have h2 : ((T.drop 2).map (List.filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ 2))).filter
      (fun r ↦ !r.isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    simp [hp2 s hs]
  rw [h1, h2, List.append_nil]

/-- Count `c_a(u)` of singleton columns `[a]` in `P(u)`. -/
@[expose] noncomputable def singletonColCount (a : ℕ+) (u : List ℕ+) : ℕ :=
  (transposeTableau (insertionTableau u)).count [a]

theorem singletonColCount_def (a : ℕ+) (u : List ℕ+) :
    singletonColCount a u = (transposeTableau (insertionTableau u)).count [a] := rfl

@[simp]
theorem singletonColCount_nil (a : ℕ+) : singletonColCount a [] = 0 := by
  simp [singletonColCount]

theorem singletonColCount_eq_of_knuthEquiv (a : ℕ+) {u v : List ℕ+} (h : KnuthEquiv u v) :
    singletonColCount a u = singletonColCount a v := by
  simp [singletonColCount, knuthEquiv_imp_insertionTableau_eq h]

theorem singletonColCount_restrictLe_two (a : ℕ+) {w : List ℕ+}
    (hw1 : rowMaxBounded w 1 2) (hw2 : rowMaxBounded w 2 2) :
    singletonColCount a (restrictLe 2 w) = singletonColCount a w := by
  set T := insertionTableau w
  have hT := isTableauRows_insertionTableau w
  have hC := isTableauCols_transposeTableau hT
  have htake_tab : (T.take 2).IsTableauRows := by
    refine ⟨fun h ↦ hT.nil_notMem (List.mem_of_mem_take h),
      fun r hr ↦ hT.sortedLE r (List.mem_of_mem_take hr), ?_⟩
    rw [List.isChain_iff_pairwise]
    exact hT.isChain.pairwise.sublist (List.take_sublist 2 T)
  have hlen : (transposeTableau (T.take 2)).length = (transposeTableau T).length := by
    rw [length_transposeTableau, length_transposeTableau]
    cases T <;> simp
  have htrans : transposeTableau (T.take 2) = (transposeTableau T).map (List.take 2) := by
    refine List.ext_getElem (by simpa using hlen) fun j hj₁ hj₂ ↦ ?_
    rw [List.getElem_map]
    refine List.ext_getElem? fun i ↦ ?_
    rw [← List.getD_eq_getElem _ [] hj₁,
      getElem?_getD_transposeTableau htake_tab.sortedGE_map_length j i,
      List.getElem?_take]
    by_cases hi : i < 2
    · simp only [hi, ↓reduceIte]
      rw [← List.getD_eq_getElem _ [] (by simpa using hj₂),
        getElem?_getD_transposeTableau hT.sortedGE_map_length j i]
      by_cases hi2 : i < (T.take 2).length
      · have hiT : i < T.length := by rw [List.length_take] at hi2; omega
        rw [List.getD_eq_getElem _ _ hi2, List.getD_eq_getElem _ _ hiT, List.getElem_take]
      · have hiT : T.length ≤ i := by rw [List.length_take] at hi2; omega
        rw [List.getD_eq_default _ _ (not_lt.mp hi2), List.getD_eq_default _ _ hiT]
    · simp only [hi, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega)]
      simp
  have hcount : ∀ {C : List (List ℕ+)}, C.IsTableauCols →
      (C.map (List.take 2)).count [a] = C.count [a] := by
    intro C hC'
    induction C with
    | nil => simp
    | cons col cols ih =>
      have hcol_ne : col ≠ [] := fun h ↦ hC'.nil_notMem (h ▸ List.mem_cons_self)
      rw [List.map_cons, List.count_cons, List.count_cons, ih hC'.tail]
      have heq : (col.take 2 == [a]) = (col == [a]) := by
        rcases le_or_gt col.length 1 with hlen1 | hlen2
        · have h1 : col.length = 1 :=
            le_antisymm hlen1 (List.length_pos_of_ne_nil hcol_ne)
          rw [List.take_of_length_le (by omega)]
        · have ht2 : (col.take 2).length = 2 := by simp; omega
          have hne1 : col.take 2 ≠ [a] := fun h ↦ by
            have hl := congrArg List.length h
            simp [ht2] at hl
          have hne2 : col ≠ [a] := fun h ↦ by
            have hl := congrArg List.length h
            simp at hl
            omega
          simp [hne1, hne2]
      rw [heq]
  rw [singletonColCount, singletonColCount, insertionTableau_restrictLe_two_eq_take hw1 hw2,
    htrans, hcount hC]

/-! ### Permutations, Greene invariants, standardization, and refined counts -/

/-- Length `lwi_i(u)` of a longest weakly `i`-increasing subsequence of `u`. -/
@[expose] noncomputable def lwi (u : List ℕ+) (i : ℕ) : ℕ :=
  Plactic.greeneInc u i

theorem lwi_def (u : List ℕ+) (i : ℕ) : lwi u i = Plactic.greeneInc u i := rfl

/-- Length `lwi(u, a)` of a longest weakly increasing subsequence of `u` ending in `a`. -/
@[expose] noncomputable def lwiEnding (u : List ℕ+) (a : ℕ+) : ℕ :=
  Plactic.greeneIncEnding u a

theorem lwiEnding_def (u : List ℕ+) (a : ℕ+) :
    lwiEnding u a = Plactic.greeneIncEnding u a := rfl

/-- `IsPermWord m u` asserts `u ∈ 𝔖_m`, i.e., `u` is a one-line permutation of `[m]`. -/
@[expose] def IsPermWord (m : ℕ) (u : List ℕ+) : Prop :=
  u.Perm ((List.range m).map Nat.succPNat)

theorem isPermWord_def (m : ℕ) (u : List ℕ+) :
    IsPermWord m u = u.Perm ((List.range m).map Nat.succPNat) := rfl

theorem isPermWord_iff_length_and_isPacked {m : ℕ} {u : List ℕ+} :
    IsPermWord m u ↔ u.length = m ∧ IsPacked m u := by
  have hnodup : ((List.range m).map Nat.succPNat).Nodup :=
    List.nodup_range.map fun a b h ↦ by
      have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
      simp only [Nat.succPNat_coe] at this; omega
  have hlen_ref : ((List.range m).map Nat.succPNat).length = m := by simp
  have hmem_ref : ∀ a : ℕ+, a ∈ (List.range m).map Nat.succPNat ↔ (a : ℕ) ≤ m := by
    intro a
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; simp only [Nat.succPNat_coe]; omega
    · intro h
      refine ⟨(a : ℕ) - 1, by have := a.pos; omega,
        PNat.coe_injective (by rw [Nat.succPNat_coe]; have := a.pos; omega)⟩
  constructor
  · intro hp
    refine ⟨hp.length_eq.trans hlen_ref, ?_⟩
    rw [isPacked_iff]
    exact ⟨fun x hx ↦ (hmem_ref x).mp (hp.subset hx),
      fun a ha ↦ hp.symm.subset ((hmem_ref a).mpr ha)⟩
  · rintro ⟨hlen, hpack⟩
    rw [isPacked_iff] at hpack
    have hfin_eq : u.toFinset = ((List.range m).map Nat.succPNat).toFinset := by
      ext a
      simp only [List.mem_toFinset, hmem_ref]
      exact ⟨hpack.1 a, hpack.2 a⟩
    have hcard : u.dedup.length = u.length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup u), List.toFinset_dedup,
        hfin_eq, List.toFinset_card_of_nodup hnodup, hlen_ref, hlen]
    have hdedup : u.dedup = u := (List.dedup_sublist u).eq_of_length hcard
    have hu_nodup : u.Nodup := hdedup ▸ List.nodup_dedup u
    exact (List.perm_ext_iff_of_nodup hu_nodup hnodup).mpr fun a ↦
      ⟨fun ha ↦ (hmem_ref a).mpr (hpack.1 a ha), fun ha ↦ hpack.2 a ((hmem_ref a).mp ha)⟩

/-- Number of distinct letters appearing in `w`. -/
@[expose] def distinctCount (w : List ℕ+) : ℕ :=
  w.toFinset.card

theorem distinctCount_def (w : List ℕ+) : distinctCount w = w.toFinset.card := rfl

/-- Refined centralizer count `c_{n,m,k}(u)` of length-`n` words in `C(u)` with letters `≤ m`
and exactly `k` distinct letters. -/
@[expose] noncomputable def centralizerDistinctCard (n m k : ℕ) (u : List ℕ+) : ℕ :=
  Nat.card {w : List ℕ+ //
    w.length = n ∧ isWordBounded m w ∧ distinctCount w = k ∧ w ∈ centralizer u}

theorem centralizerDistinctCard_def (n m k : ℕ) (u : List ℕ+) :
    centralizerDistinctCard n m k u =
      Nat.card {w : List ℕ+ //
        w.length = n ∧ isWordBounded m w ∧ distinctCount w = k ∧ w ∈ centralizer u} := rfl

/-- Standardization `std(w)` replacing each letter by its 1-based rank among distinct letters of
`w`. -/
@[expose] noncomputable def stdWord (w : List ℕ+) : List ℕ+ :=
  let S : List ℕ+ := w.toFinset.sort (· ≤ ·)
  w.map fun a ↦ Nat.succPNat (S.idxOf a)

theorem stdWord_def (w : List ℕ+) :
    stdWord w = w.map fun a ↦ Nat.succPNat ((w.toFinset.sort (· ≤ ·)).idxOf a) := rfl

@[simp]
theorem length_stdWord (w : List ℕ+) : (stdWord w).length = w.length := by
  simp [stdWord]

/-! ### Open conjectures restated in paper namespace -/

/-- Conjecture (`[SW:cpm, Conjecture 7.2]`): every word `u : List ℕ+` is stable. -/
@[expose] def stabilityConjecture : Prop :=
  Plactic.SaganWilsonStabilityConjecture

/-- Conjecture (`ppm.tex` §3): every `m`-packed word (`1 ≤ m`) is `m`-stable. -/
@[expose] def mPackedStableConjecture : Prop :=
  Plactic.MPackedStableConjecture

/-- Conjecture (`ppm.tex` §4): for fixed `n ≥ 1`, `{b_{n,k}}_{k ≥ 1}` is log-concave. -/
@[expose] def logConcavePackedCentralizerConjecture : Prop :=
  Plactic.LogConcavePackedCentralizerConjecture

/-! ### Cited `[SW:cpm]` propositions (`ppm.tex` §§2--4) -/

/-- Proposition (`[SW:cpm, Theorem 5.2]`): every single-letter word `a` is strongly stable. -/
theorem prop_C_singleton (a : ℕ+) : IsStronglyStable [a] :=
  Plactic.stronglyStable_singleton a

/-- Proposition (`[SW:cpm, Lemma 3.3]`): if `w ∈ C(u)`, `u` has maximum `m` and contains the
decreasing subsequence `m, m - 1, …, m - k + 1` (`1 ≤ k ≤ m`), then every row `R_i(w)` for
`1 ≤ i ≤ k` has entries at most `m`. -/
theorem prop_row_cond {u w : List ℕ+} {m k : ℕ} (hw : w ∈ centralizer u)
    (hm : isWordBounded m u) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hsub : ((List.range k).reverse.map fun i ↦ Nat.succPNat (m - k + i)).Sublist u) :
    ∀ i, 1 ≤ i → i ≤ k → rowMaxBounded w i m := by
  intro i hi1 hik x hx
  have hx' : x ∈ (insertionTableau w).getD (i - 1) [] := by
    simpa [rowOf, hi1] using hx
  exact forall_mem_row_le_of_mem_centralizer_of_decreasingWord hw hm hk hkm hsub (i - 1)
    (by omega) x hx'

/-- Proposition (`[SW:cpm, Corollary 4.3]`): equivalence of `(a) w ∈ C(1)`, `(b)` `R_1(w)` consists
only of `1`s, and `(c) lwi(w) = lwi(w, 1)`. -/
theorem prop_C_one (w : List ℕ+) :
    [w ∈ centralizer [(1 : ℕ+)],
      ∀ x ∈ rowOf w 1, x = 1,
      lwi w 1 = lwiEnding w (1 : ℕ+)].TFAE := by
  tfae_have 1 ↔ 2 := by
    simpa [rowOf] using mem_centralizer_one_iff_forall_row0 w
  tfae_have 1 ↔ 3 := by
    simpa [lwi, lwiEnding] using mem_centralizer_one_iff_greeneInc w
  tfae_finish

/-- Proposition (`[SW:cpm, Theorem 5.3]`): `w ∈ C(δ_m)` iff `max R_i(w) ≤ m` for all
`1 ≤ i ≤ m`. -/
theorem prop_staircase (m : ℕ) (w : List ℕ+) :
    w ∈ centralizer (decreasingWord m) ↔ ∀ i, 1 ≤ i → i ≤ m → rowMaxBounded w i m := by
  rw [mem_centralizer_decreasingWord_iff]
  constructor
  · intro h i hi1 him x hx
    simpa [rowOf, hi1] using h (i - 1) (by omega) x (by simpa [rowOf, hi1] using hx)
  · intro h i hi x hx
    exact h (i + 1) (by omega) (by omega) x (by simpa [rowOf_succ] using hx)

end Papers.arxiv_2512_21401
