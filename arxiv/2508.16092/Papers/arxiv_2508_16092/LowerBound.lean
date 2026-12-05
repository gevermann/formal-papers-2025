module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Takuya Mieno, Shunsuke
   Inenaga, "On the number of MUSs crossing a position", arXiv:2508.16092,
   https://arxiv.org/abs/2508.16092. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16092.UpperBound

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound and Tight `Θ(√n)` Characterization

This module formalizes Section 3.2 (Lemma 3, `lem:lowerbound`, `main.tex:408-446`) and combines
it with the upper bound from `UpperBound.lean` to complete Theorem 1
(`theo:upper_bound_crossing_MUS`, `main.tex:190-194`) of Fujimaru, Mieno, and Inenaga,
*On the number of MUSs crossing a position* (`arXiv:2508.16092`).

## Main definitions

* `Papers.arxiv_2508_16092.lowerBoundBlock`: block `S_{m, k} = a b^k a b^{2m - k}`.
* `Papers.arxiv_2508_16092.lowerBoundString`: string
  `T_m = a b^{2m} a b^{2m+2} S_{m,1} ⋯ S_{m,m-1}` of length `2m² + 4m + 2`.
* `Papers.arxiv_2508_16092.lowerBoundPos`: 0-based position `2m + 3` (1-based `2m + 4`).
* `Papers.arxiv_2508_16092.lowerBoundMUS`: substring `b^i a b^{2m - i + 1}` for `2 ≤ i ≤ m - 1`.

## Main results

* `Papers.arxiv_2508_16092.length_lowerBoundString`: `|T_m| = 2m² + 4m + 2` for `m ≥ 1`.
* `Papers.arxiv_2508_16092.card_musCrossing_lowerBoundString_ge`:
  `m - 2 ≤ |MUS(T_m, 2m + 3)|` for `a ≠ b` and `m ≥ 2`.
* `Papers.arxiv_2508_16092.lem_lowerbound` (`lem:lowerbound`, `main.tex:410-414`):
  infinite family `(T_m, p_m)` satisfying `|MUS(T_m, p_m)| = Ω(√|T_m|)`.
* `Papers.arxiv_2508_16092.maxMusCrossing_isTheta` &
  `Papers.arxiv_2508_16092.theo_upper_bound_crossing_mus`
  (`theo:upper_bound_crossing_MUS`, `main.tex:190-194`): matching `O(√n)` upper bound and
  `Θ(√n)` tightness over any nontrivial alphabet.
-/

public section

namespace Papers.arxiv_2508_16092

universe u

variable {α : Type u}

/-! ### Lower-bound string family `T_m` -/

/-- Block `S_{m, k} = a b^k a b^{2m - k}` from Section 3.2 (`main.tex:419`). -/
def lowerBoundBlock (a b : α) (m k : ℕ) : List α :=
  [a] ++ List.replicate k b ++ [a] ++ List.replicate (2 * m - k) b

/-- Length of `lowerBoundBlock a b m k` is `2m + 2` whenever `k ≤ 2m`. -/
@[simp]
theorem length_lowerBoundBlock (a b : α) {m k : ℕ} (hk : k ≤ 2 * m) :
    (lowerBoundBlock a b m k).length = 2 * m + 2 := by
  simp only [lowerBoundBlock, List.length_append, List.length_singleton, List.length_replicate]
  omega

/-- Element access into `lowerBoundBlock a b m k` for `r < 2m + 2` and `k ≤ 2m`. -/
private lemma getElem?_lowerBoundBlock (a b : α) {m k r : ℕ}
    (hk : k ≤ 2 * m) (hr : r < 2 * m + 2) :
    (lowerBoundBlock a b m k)[r]? = some (if r = 0 ∨ r = k + 1 then a else b) := by
  unfold lowerBoundBlock
  by_cases hr0 : r = 0
  · subst hr0
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      true_or, ↓reduceIte]
  · simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hcons : ([a] ++ (List.replicate k b ++ ([a] ++ List.replicate (2 * m - k) b)))[r]? =
        (List.replicate k b ++ ([a] ++ List.replicate (2 * m - k) b))[r - 1]? := by
      cases r with
      | zero => exact absurd rfl hr0
      | succ r' => simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
          Nat.add_sub_cancel]
    have heq0 : (a :: (List.replicate k b ++ a :: List.replicate (2 * m - k) b))[r]? =
        (List.replicate k b ++ a :: List.replicate (2 * m - k) b)[r - 1]? := by
      simpa only [List.cons_append, List.nil_append] using hcons
    rw [heq0]
    by_cases hr1 : r - 1 < k
    · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hr1),
        List.getElem?_replicate]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hr1)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
      by_cases hr2 : r = k + 1
      · have hsub : r - 1 - k = 0 := by omega
        rw [hsub, List.getElem?_cons_zero]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hr2))]
      · have hsub : 1 ≤ r - 1 - k := by omega
        cases hd : r - 1 - k with
        | zero => omega
        | succ d =>
          rw [List.getElem?_cons_succ, List.getElem?_replicate]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- The lower-bound string `T_m = a b^{2m} a b^{2m+2} S_{m,1} S_{m,2} ⋯ S_{m,m-1}`
(`main.tex:417-419`). -/
def lowerBoundString (a b : α) (m : ℕ) : List α :=
  [a] ++ List.replicate (2 * m) b ++ [a] ++ List.replicate (2 * m + 2) b ++
    ((List.range' 1 (m - 1)).map (lowerBoundBlock a b m)).flatten

/-- Target 0-based position `2m + 3` in `T_m` (1-based `p = 2m + 4` in `main.tex:420`). -/
def lowerBoundPos (m : ℕ) : ℕ :=
  2 * m + 3

/-- Candidate MUS `b^i a b^{2m - i + 1}` for `2 ≤ i ≤ m - 1` (`main.tex:425`). -/
def lowerBoundMUS (a b : α) (m i : ℕ) : List α :=
  List.replicate i b ++ [a] ++ List.replicate (2 * m - i + 1) b

/-- Length of a flattened list of constant-length lists. -/
private lemma length_flatten_const {β : Type*} {L : List (List β)} {c : ℕ}
    (h : ∀ l ∈ L, l.length = c) :
    L.flatten.length = L.length * c := by
  induction L with
  | nil => simp only [List.flatten_nil, List.length_nil, zero_mul]
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h x List.mem_cons_self, ih (fun l hl ↦ h l (List.mem_cons_of_mem x hl)),
      Nat.add_mul, one_mul]
    omega

/-- Element access into a flattened list of constant-length lists. -/
private lemma getElem?_flatten_const {β : Type*} {L : List (List β)} {c q r : ℕ}
    (h : ∀ l ∈ L, l.length = c) (hq : q < L.length) (hr : r < c) :
    L.flatten[q * c + r]? = (L[q]'hq)[r]? := by
  induction L generalizing q with
  | nil => simp only [List.length_nil] at hq; omega
  | cons x xs ih =>
    have hx : x.length = c := h x List.mem_cons_self
    cases q with
    | zero =>
      simp only [List.flatten_cons, zero_mul, zero_add, List.getElem_cons_zero]
      exact List.getElem?_append_left (by omega)
    | succ q' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [hx]; nlinarith)]
      rw [hx]
      have hidx : (q' + 1) * c + r - c = q' * c + r := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hidx]
      exact ih (fun l hl ↦ h l (List.mem_cons_of_mem x hl))
        (by simp only [List.length_cons] at hq; omega)

/-- Exact length `|T_m| = 2m² + 4m + 2 = (m + 1) * (2m + 2)` for `m ≥ 1` (`main.tex:436`). -/
theorem length_lowerBoundString (a b : α) {m : ℕ} (hm : 1 ≤ m) :
    (lowerBoundString a b m).length = 2 * m ^ 2 + 4 * m + 2 := by
  unfold lowerBoundString
  have hconst : ∀ l ∈ (List.range' 1 (m - 1)).map (lowerBoundBlock a b m),
      l.length = 2 * m + 2 := by
    intro l hl
    rw [List.mem_map] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    rw [List.mem_range'] at hk
    exact length_lowerBoundBlock a b (by omega)
  simp only [List.length_append, List.length_singleton, List.length_replicate]
  rw [length_flatten_const hconst, List.length_map, List.length_range']
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hres : (1 + 2 * (m : ℤ) + 1 + (2 * m + 2) + ((m - 1 : ℕ) : ℤ) * (2 * m + 2)) =
      2 * (m : ℤ) ^ 2 + 4 * m + 2 := by rw [hm1]; ring
  exact_mod_cast hres

/-- Unified block-coordinate formula for characters of `T_m`: for `q ≤ m` and `r < 2m + 2`,
`T_m[q * (2m + 2) + r]` equals `a` iff `(q = 0 ∧ (r = 0 ∨ r = 2m + 1)) ∨ (2 ≤ q ∧ (r = 0 ∨ r = q))`,
and equals `b` otherwise. -/
private lemma getElem?_lowerBoundString_block (a b : α) {m q r : ℕ}
    (hm : 1 ≤ m) (hq : q ≤ m) (hr : r < 2 * m + 2) :
    (lowerBoundString a b m)[q * (2 * m + 2) + r]? =
      some (if (q = 0 ∧ (r = 0 ∨ r = 2 * m + 1)) ∨ (2 ≤ q ∧ (r = 0 ∨ r = q)) then a else b) := by
  set B := 2 * m + 2
  set pref := [a] ++ List.replicate (2 * m) b ++ [a] ++ List.replicate (2 * m + 2) b
  set tail := ((List.range' 1 (m - 1)).map (lowerBoundBlock a b m)).flatten
  have hpref_len : pref.length = 2 * B := by
    simp only [pref, B, List.length_append, List.length_singleton, List.length_replicate]
    omega
  have hT_eq : lowerBoundString a b m = pref ++ tail := rfl
  rw [hT_eq]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [zero_mul, zero_add]
    rw [List.getElem?_append_left (by omega)]
    have hpref_split : pref = ([a] ++ List.replicate (2 * m) b ++ [a]) ++ List.replicate B b := by
      simp only [pref, B, List.append_assoc]
    rw [hpref_split, List.getElem?_append_left (by
      simp only [List.length_append, List.length_singleton, List.length_replicate]; omega)]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero,
        true_and, true_or, ↓reduceIte]
    · by_cases hrlast : r = 2 * m + 1
      · subst hrlast
        have h1 : ([a] ++ List.replicate (2 * m) b ++ [a])[2 * m + 1]? = ([a])[0]? := by
          rw [List.getElem?_append_right (by
            simp only [List.length_append, List.length_singleton, List.length_replicate]; omega)]
          simp only [List.length_append, List.length_singleton, List.length_replicate,
            show 2 * m + 1 - (1 + 2 * m) = 0 by omega]
        rw [h1, List.getElem?_cons_zero]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨trivial, Or.inr rfl⟩))]
      · rw [List.getElem?_append_left (by
          simp only [List.length_append, List.length_singleton, List.length_replicate]; omega)]
        rw [List.getElem?_append_right (by simp only [List.length_singleton]; omega),
          List.length_singleton, List.getElem?_replicate]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · by_cases hq1 : q = 1
    · subst hq1
      simp only [one_mul]
      rw [List.getElem?_append_left (by omega)]
      have hpref_split : pref = ([a] ++ List.replicate (2 * m) b ++ [a]) ++ List.replicate B b := by
        simp only [pref, B, List.append_assoc]
      rw [hpref_split, List.getElem?_append_right (by
        simp only [List.length_append, List.length_singleton, List.length_replicate, B]; omega)]
      have hlen1 : ([a] ++ List.replicate (2 * m) b ++ [a]).length = B := by
        simp only [List.length_append, List.length_singleton, List.length_replicate, B]; omega
      rw [hlen1, Nat.add_sub_cancel_left, List.getElem?_replicate]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · have hq2 : 2 ≤ q := by omega
      rw [List.getElem?_append_right (by rw [hpref_len]; nlinarith)]
      rw [hpref_len]
      have hidx : q * B + r - 2 * B = (q - 2) * B + r := by
        have hqeq : q = (q - 2) + 2 := by omega
        conv_lhs => rw [hqeq, Nat.add_mul]
        omega
      rw [hidx]
      have hconst : ∀ l ∈ (List.range' 1 (m - 1)).map (lowerBoundBlock a b m), l.length = B := by
        intro l hl
        rw [List.mem_map] at hl
        obtain ⟨k, hk, rfl⟩ := hl
        rw [List.mem_range'] at hk
        exact length_lowerBoundBlock a b (by omega)
      have hq_lt : q - 2 < ((List.range' 1 (m - 1)).map (lowerBoundBlock a b m)).length := by
        rw [List.length_map, List.length_range']; omega
      rw [getElem?_flatten_const (c := B) hconst hq_lt hr]
      rw [List.getElem_map, List.getElem_range'_1]
      have hk_eq : 1 + (q - 2) = q - 1 := by omega
      rw [hk_eq]
      rw [getElem?_lowerBoundBlock a b (by omega) hr]
      have hcond : (r = 0 ∨ r = q - 1 + 1) ↔
          ((q = 0 ∧ (r = 0 ∨ r = 2 * m + 1)) ∨ (2 ≤ q ∧ (r = 0 ∨ r = q))) := by omega
      simp only [hcond]

/-- Element access into `lowerBoundMUS a b m i = b^i a b^{2m - i + 1}`. -/
private lemma getElem?_lowerBoundMUS (a b : α) {m i t : ℕ} (ht : t < 2 * m + 2) (hi : i ≤ 2 * m) :
    (lowerBoundMUS a b m i)[t]? = some (if t = i then a else b) := by
  unfold lowerBoundMUS
  have hlen1 : (List.replicate i b ++ [a]).length = i + 1 := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]
  by_cases hti : t < i
  · rw [List.getElem?_append_left (by omega)]
    rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hti)]
    rw [List.getElem?_replicate, ite_eq_left_of_eq_true _ _ (eq_true hti),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · by_cases hteq : t = i
    · subst hteq
      rw [List.getElem?_append_left (by omega)]
      rw [List.getElem?_append_right (by rw [List.length_replicate])]
      rw [List.length_replicate, Nat.sub_self, List.getElem?_cons_zero,
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [List.getElem?_append_right (by omega), hlen1, List.getElem?_replicate]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false hteq)]

/-- Length of `lowerBoundMUS a b m i` is `2m + 2` for `i ≤ 2m`. -/
private lemma length_lowerBoundMUS (a b : α) {m i : ℕ} (hi : i ≤ 2 * m) :
    (lowerBoundMUS a b m i).length = 2 * m + 2 := by
  simp only [lowerBoundMUS, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Helper evaluating `(lowerBoundString a b m)[idx]?` by decomposing `idx` modulo `2m + 2`. -/
private lemma getElem?_lowerBoundString (a b : α) {m idx : ℕ}
    (hm : 1 ≤ m) (hidx : idx < (lowerBoundString a b m).length) :
    (lowerBoundString a b m)[idx]? =
      some (if (idx / (2 * m + 2) = 0 ∧ (idx % (2 * m + 2) = 0 ∨ idx % (2 * m + 2) = 2 * m + 1)) ∨
          (2 ≤ idx / (2 * m + 2) ∧ (idx % (2 * m + 2) = 0 ∨ idx % (2 * m + 2) = idx / (2 * m + 2)))
        then a else b) := by
  have hlen := length_lowerBoundString a b hm
  set B := 2 * m + 2
  have hB : 0 < B := by omega
  have hq : idx / B ≤ m := by
    have hmul : (m + 1) * B = 2 * m ^ 2 + 4 * m + 2 := by simp only [B]; ring
    have hlt : idx < (m + 1) * B := by omega
    have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
    omega
  have hr : idx % B < B := Nat.mod_lt idx hB
  have hdivmod : idx / B * B + idx % B = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx B
  have hblk := getElem?_lowerBoundString_block a b hm hq hr
  rwa [hdivmod] at hblk

/-- `lowerBoundMUS a b m i` occurs at `2m + 1 - i` in `lowerBoundString a b m`. -/
private lemma mem_occPositions_lowerBoundMUS {a b : α} {m i : ℕ}
    (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    2 * m + 1 - i ∈ occPositions (lowerBoundString a b m) (lowerBoundMUS a b m i) := by
  have hm : 1 ≤ m := by omega
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  rw [mem_occPositions_iff_getElem?, length_lowerBoundString a b hm,
    length_lowerBoundMUS a b (by omega)]
  refine ⟨by omega, fun t ht ↦ ?_⟩
  rw [getElem?_lowerBoundMUS a b ht (by omega)]
  rw [getElem?_lowerBoundString a b hm (by rw [length_lowerBoundString a b hm]; omega)]
  set idx := 2 * m + 1 - i + t
  set B := 2 * m + 2
  by_cases hlt : idx < B
  · have hq : idx / B = 0 := Nat.div_eq_of_lt hlt
    have hr : idx % B = idx := Nat.mod_eq_of_lt hlt
    rw [hq, hr]
    congr 1
    exact if_congr (by omega) rfl rfl
  · have hlt2 : idx < 2 * B := by omega
    have hq : idx / B = 1 := by
      have h2 : idx - B < B := by omega
      have heq : idx = B * 1 + (idx - B) := by omega
      rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
    rw [hq]
    congr 1
    exact if_congr (by omega) rfl rfl

/-- `lowerBoundMUS a b m i` is unique in `lowerBoundString a b m` (`main.tex:430`). -/
private lemma isUnique_lowerBoundMUS {a b : α} (hab : a ≠ b) {m i : ℕ}
    (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    IsUnique (lowerBoundString a b m) (lowerBoundMUS a b m i) := by
  have hm : 1 ≤ m := by omega
  rw [isUnique_iff, occ_eq_one_iff]
  refine ⟨2 * m + 1 - i, mem_occPositions_lowerBoundMUS hi2 him, fun k hk ↦ ?_⟩
  have hlenT := length_lowerBoundString a b hm
  have hlenW := length_lowerBoundMUS a b (m := m) (i := i) (by omega)
  have hk_get := mem_occPositions_iff_getElem?.mp hk
  rw [hlenW] at hk_get
  set B := 2 * m + 2
  have hB : 0 < B := by omega
  -- Inspect the character at `t_a = k + i` (where the unique `a` of `w_i` sits).
  set ta := k + i
  have hta_lt : ta < (lowerBoundString a b m).length := by omega
  have hta_eq_a : (lowerBoundString a b m)[ta]? = some a := by
    have h1 := hk_get.2 i (by omega)
    rw [getElem?_lowerBoundMUS a b (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h1
    exact h1
  have hta_formula := getElem?_lowerBoundString a b hm hta_lt
  rw [hta_formula] at hta_eq_a
  set q := ta / B
  set r := ta % B
  have hta_eq : ta = q * B + r := by
    have := Nat.div_add_mod ta B; rw [Nat.mul_comm] at this; exact this.symm
  have hr_lt : r < B := Nat.mod_lt ta hB
  have hq_le : q ≤ m := by
    have hmul : (m + 1) * B = 2 * m ^ 2 + 4 * m + 2 := by simp only [B]; ring
    have hlt : ta < (m + 1) * B := by omega
    have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
    omega
  -- Helper: any position `x` in `[k, k + 2m + 2)` other than `ta` holds `b`, not `a`.
  have hne_a : ∀ x, k ≤ x → x < k + B → x ≠ ta → (lowerBoundString a b m)[x]? ≠ some a := by
    intro x hkx hxk hxt heq
    have h1 := hk_get.2 (x - k) (by omega)
    have hidx : k + (x - k) = x := by omega
    rw [hidx, getElem?_lowerBoundMUS a b (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h1
    exact hab (Option.some.inj (heq.symm.trans h1))
  -- From `hta_eq_a`, the condition for `a` at `(q, r)` must hold.
  have ha_cond : (q = 0 ∧ (r = 0 ∨ r = 2 * m + 1)) ∨ (2 ≤ q ∧ (r = 0 ∨ r = q)) := by
    by_contra hnot
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hta_eq_a
    exact hab (Option.some.inj hta_eq_a.symm)
  rcases ha_cond with ⟨hq0, hr0 | hr1⟩ | ⟨hq2, hr0 | hrq⟩
  · -- Case `q = 0, r = 0`: impossible since `ta = k + i ≥ 2`.
    rw [hq0, zero_mul] at hta_eq
    omega
  · -- Case `q = 0, r = 2m + 1`: `ta = 2m + 1`, so `k = 2m + 1 - i`.
    rw [hq0, zero_mul] at hta_eq
    omega
  · -- Case `2 ≤ q ≤ m, r = 0`: position `ta + q` has `(q, q)`, so holds `a`, contradicting `hne_a`.
    have hblk := getElem?_lowerBoundString_block a b hm hq_le (r := q) (by omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨hq2, Or.inr rfl⟩))] at hblk
    have hidx : q * B + q = ta + q := by omega
    rw [hidx] at hblk
    exact absurd hblk (hne_a (ta + q) (by omega) (by omega) (by omega))
  · -- Case `2 ≤ q ≤ m, r = q`: check `ta - q` (gives `i < q`) and either `q = m` or `ta + (B - q)`.
    by_cases hqi : q ≤ i
    · have hblk := getElem?_lowerBoundString_block a b hm hq_le (r := 0) (by omega)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨hq2, Or.inl rfl⟩))] at hblk
      have hidx : q * B + 0 = ta - q := by omega
      rw [hidx] at hblk
      exact absurd hblk (hne_a (ta - q) (by omega) (by omega) (by omega))
    · by_cases hqm : q = m
      · have hlen_mul : (m + 1) * B = 2 * m ^ 2 + 4 * m + 2 := by simp only [B]; ring
        have hstep : (m + 1) * B = m * B + B := by rw [Nat.add_mul, one_mul]
        rw [hqm, hrq] at hta_eq
        have hkB : k + B ≤ (m + 1) * B := by omega
        omega
      · have hq1_le : q + 1 ≤ m := by omega
        have hblk := getElem?_lowerBoundString_block a b hm hq1_le (r := 0) (by omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨by omega, Or.inl rfl⟩))] at hblk
        have hidx : (q + 1) * B + 0 = ta + (B - q) := by
          rw [Nat.add_mul, one_mul]; omega
        rw [hidx] at hblk
        exact absurd hblk (hne_a (ta + (B - q)) (by omega) (by omega) (by omega))

/-- `(lowerBoundMUS a b m i).dropLast` is a repeat in `lowerBoundString a b m` (`main.tex:433`). -/
private lemma isRepeat_dropLast_lowerBoundMUS {a b : α} {m i : ℕ}
    (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    IsRepeat (lowerBoundString a b m) (lowerBoundMUS a b m i).dropLast := by
  have hm : 1 ≤ m := by omega
  rw [isRepeat_iff, two_le_occ_iff]
  set k₁ := 2 * m + 1 - i
  set k₂ := (i + 1) * (2 * m + 2) + 1
  have hne : k₁ ≠ k₂ := by
    have hmul : 3 * (2 * m + 2) ≤ (i + 1) * (2 * m + 2) :=
      Nat.mul_le_mul_right (2 * m + 2) (by omega)
    omega
  refine ⟨k₁, k₂, ?_, ?_, hne⟩
  · -- First occurrence: prefix of the occurrence at `k₁`.
    have hocc := mem_occPositions_lowerBoundMUS (a := a) (b := b) hi2 him
    rw [mem_occPositions_iff_getElem?] at hocc ⊢
    rw [List.length_dropLast]
    refine ⟨by omega, fun t ht ↦ ?_⟩
    rw [List.getElem?_dropLast, ite_eq_left_of_eq_true _ _ (eq_true ht)]
    exact hocc.2 t (by omega)
  · -- Second occurrence: inside block `S_{m, i}` (chunk `q = i + 1`, starting at `r = 1`).
    rw [mem_occPositions_iff_getElem?, List.length_dropLast,
      length_lowerBoundMUS a b (by omega), length_lowerBoundString a b hm]
    have hmul : (m + 1) * (2 * m + 2) = 2 * m ^ 2 + 4 * m + 2 := by ring
    have hle_end : (i + 2) * (2 * m + 2) ≤ (m + 1) * (2 * m + 2) :=
      Nat.mul_le_mul_right (2 * m + 2) (by omega)
    have hexp : (i + 2) * (2 * m + 2) = (i + 1) * (2 * m + 2) + (2 * m + 2) := by
      have : i + 2 = (i + 1) + 1 := rfl
      rw [this, Nat.add_mul, one_mul]
    refine ⟨by omega, fun t ht ↦ ?_⟩
    rw [List.getElem?_dropLast, length_lowerBoundMUS a b (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true ht), getElem?_lowerBoundMUS a b (by omega) (by omega)]
    have hblk := getElem?_lowerBoundString_block a b hm (q := i + 1) (r := t + 1)
      (by omega) (by omega)
    have hidx : k₂ + t = (i + 1) * (2 * m + 2) + (t + 1) := by omega
    rw [hidx, hblk]
    congr 1
    exact if_congr (by omega) rfl rfl

/-- `(lowerBoundMUS a b m i).tail` is a repeat in `lowerBoundString a b m` (`main.tex:431`). -/
private lemma isRepeat_tail_lowerBoundMUS {a b : α} {m i : ℕ}
    (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    IsRepeat (lowerBoundString a b m) (lowerBoundMUS a b m i).tail := by
  have hm : 1 ≤ m := by omega
  rw [isRepeat_iff, two_le_occ_iff]
  set k₁ := 2 * m + 2 - i
  set k₂ := i * (2 * m + 2) + 1
  have hne : k₁ ≠ k₂ := by
    have hmul : 2 * (2 * m + 2) ≤ i * (2 * m + 2) :=
      Nat.mul_le_mul_right (2 * m + 2) hi2
    omega
  refine ⟨k₁, k₂, ?_, ?_, hne⟩
  · -- First occurrence: suffix of the occurrence at `2m + 1 - i`.
    have hocc := mem_occPositions_lowerBoundMUS (a := a) (b := b) hi2 him
    have hlenW := length_lowerBoundMUS a b (m := m) (i := i) (by omega)
    rw [mem_occPositions_iff_getElem?] at hocc ⊢
    rw [List.length_tail]
    refine ⟨by omega, fun t ht ↦ ?_⟩
    rw [List.getElem?_tail]
    have hidx : k₁ + t = 2 * m + 1 - i + (t + 1) := by omega
    rw [hidx]
    exact hocc.2 (t + 1) (by omega)
  · -- Second occurrence: inside block `S_{m, i - 1}` (chunk `q = i`, starting at `r = 1`).
    rw [mem_occPositions_iff_getElem?, List.length_tail,
      length_lowerBoundMUS a b (by omega), length_lowerBoundString a b hm]
    have hmul : (m + 1) * (2 * m + 2) = 2 * m ^ 2 + 4 * m + 2 := by ring
    have hle_end : (i + 1) * (2 * m + 2) ≤ (m + 1) * (2 * m + 2) :=
      Nat.mul_le_mul_right (2 * m + 2) (by omega)
    have hexp : (i + 1) * (2 * m + 2) = i * (2 * m + 2) + (2 * m + 2) := by
      rw [Nat.add_mul, one_mul]
    refine ⟨by omega, fun t ht ↦ ?_⟩
    rw [List.getElem?_tail, getElem?_lowerBoundMUS a b (by omega) (by omega)]
    have hblk := getElem?_lowerBoundString_block a b hm (q := i) (r := t + 1)
      (by omega) (by omega)
    have hidx : k₂ + t = i * (2 * m + 2) + (t + 1) := by omega
    rw [hidx, hblk]
    congr 1
    exact if_congr (by omega) rfl rfl

/-- Each `lowerBoundMUS a b m i` (`2 ≤ i ≤ m - 1`) belongs to
`musCrossing (lowerBoundString a b m) (lowerBoundPos m)`. -/
theorem lowerBoundMUS_mem_musCrossing {a b : α} (hab : a ≠ b) {m i : ℕ}
    (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    lowerBoundMUS a b m i ∈ musCrossing (lowerBoundString a b m) (lowerBoundPos m) := by
  rw [mem_musCrossing_iff]
  refine ⟨isMUS_iff.mpr ⟨isUnique_lowerBoundMUS hab hi2 him,
    isRepeat_dropLast_lowerBoundMUS hi2 him, isRepeat_tail_lowerBoundMUS hi2 him⟩,
    2 * m + 1 - i, mem_occPositions_lowerBoundMUS hi2 him, ?_⟩
  rw [length_lowerBoundMUS a b (by omega)]
  unfold lowerBoundPos
  omega

/-- Distinct indices `i₁ ≠ i₂` in `[2, m - 1]` yield distinct MUS strings `b^i a b^{2m - i + 1}`. -/
private lemma lowerBoundMUS_injOn {a b : α} (hab : a ≠ b) (m : ℕ) :
    Set.InjOn (lowerBoundMUS a b m) (Finset.Icc 2 (m - 1) : Set ℕ) := by
  intro i₁ hi₁ i₂ hi₂ heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
  by_contra hne
  have hget := congrArg (fun l ↦ l[i₁]?) heq
  rw [getElem?_lowerBoundMUS a b (by omega) (by omega),
    getElem?_lowerBoundMUS a b (by omega) (by omega)] at hget
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
    ite_eq_right_of_eq_false _ _ (eq_false hne)] at hget
  exact hab (Option.some.inj hget)

/-- Exact lower bound on `|MUS(T_m, 2m + 3)|`: for any `a ≠ b` and `m ≥ 2`,
`m - 2 ≤ |MUS(T_m, 2m + 3)|` (`main.tex:435`). -/
theorem card_musCrossing_lowerBoundString_ge {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 2 ≤ m) :
    m - 2 ≤ (musCrossing (lowerBoundString a b m) (lowerBoundPos m)).ncard := by
  have hsub : lowerBoundMUS a b m '' (Finset.Icc 2 (m - 1) : Set ℕ) ⊆
      musCrossing (lowerBoundString a b m) (lowerBoundPos m) := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    exact lowerBoundMUS_mem_musCrossing hab hi.1 hi.2
  calc m - 2
    _ = (Finset.Icc 2 (m - 1)).card := by rw [Nat.card_Icc]; omega
    _ = (Finset.Icc 2 (m - 1) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ = (lowerBoundMUS a b m '' (Finset.Icc 2 (m - 1) : Set ℕ)).ncard :=
      (lowerBoundMUS_injOn hab m).ncard_image.symm
    _ ≤ (musCrossing (lowerBoundString a b m) (lowerBoundPos m)).ncard :=
      Set.ncard_le_ncard hsub (finite_musCrossing _ _)

/-- Asymptotic `Ω(√|T_m|)` lower bound on the explicit family `T_m` (`lem:lowerbound`). -/
theorem lowerBoundString_isOmega {a b : α} (hab : a ≠ b) :
    (fun m : ℕ ↦ Real.sqrt ((lowerBoundString a b m).length : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ ((musCrossing (lowerBoundString a b m) (lowerBoundPos m)).ncard : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨5, fun m hm ↦ ?_⟩⟩
  have hlen : (lowerBoundString a b m).length = 2 * m ^ 2 + 4 * m + 2 :=
    length_lowerBoundString a b (by omega)
  have hcard : m - 2 ≤ (musCrossing (lowerBoundString a b m) (lowerBoundPos m)).ncard :=
    card_musCrossing_lowerBoundString_ge hab (by omega)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hsq : Real.sqrt ((lowerBoundString a b m).length : ℝ) ^ 2 ≤
      (4 * ((musCrossing (lowerBoundString a b m) (lowerBoundPos m)).ncard : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), hlen]
    have hcard_r :
        (m : ℝ) - 2 ≤ ((musCrossing (lowerBoundString a b m) (lowerBoundPos m)).ncard : ℝ) := by
      have : ((m - 2 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hcard
      have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Lemma 3** (`lem:lowerbound`, `main.tex:410-414`):
Over any alphabet with at least two distinct symbols (`[Nontrivial α]`), there exists an infinite
family of strings `T_m` (with unbounded lengths) and positions `p_m < |T_m|` satisfying
`|MUS(T_m, p_m)| = Ω(√|T_m|)`. -/
theorem lem_lowerbound (α : Type u) [Nontrivial α] :
    ∃ (T : ℕ → List α) (p : ℕ → ℕ),
      (∀ m ≥ 1, p m < (T m).length) ∧
      (∀ N, ∃ m, N ≤ (T m).length) ∧
      (fun m : ℕ ↦ Real.sqrt ((T m).length : ℝ)) =O[Filter.atTop]
        (fun m : ℕ ↦ ((musCrossing (T m) (p m)).ncard : ℝ)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨lowerBoundString a b, lowerBoundPos, ?_, ?_, lowerBoundString_isOmega hab⟩
  · intro m hm
    rw [length_lowerBoundString a b hm]
    unfold lowerBoundPos
    nlinarith
  · intro N
    refine ⟨N + 1, ?_⟩
    rw [length_lowerBoundString a b (by omega)]
    nlinarith

/-! ### Padding extension and Theorem 1 (`theo:upper_bound_crossing_MUS`) -/

/-- Prepending `t` copies of `a` preserves all `m - 2` MUSs `b^i a b^{2m - i + 1}` (since each
starts with `b ≠ a`), shifting the crossed position by `t`. -/
private lemma card_musCrossing_padded_ge {a b : α} (hab : a ≠ b) {t m : ℕ} (hm : 2 ≤ m) :
    m - 2 ≤ (musCrossing (List.replicate t a ++ lowerBoundString a b m)
      (t + lowerBoundPos m)).ncard := by
  set T₀ := lowerBoundString a b m
  set T := List.replicate t a ++ T₀
  have hshift_occ : ∀ {w : List α} {k : ℕ}, k ∈ occPositions T₀ w → t + k ∈ occPositions T w := by
    intro w k hk
    rw [mem_occPositions_iff_append] at hk ⊢
    obtain ⟨pre, suf, hT₀, rfl⟩ := hk
    refine ⟨List.replicate t a ++ pre, suf, ?_, by simp only [List.length_append,
      List.length_replicate]⟩
    simp only [T, hT₀, List.append_assoc]
  have hsub : lowerBoundMUS a b m '' (Finset.Icc 2 (m - 1) : Set ℕ) ⊆
      musCrossing T (t + lowerBoundPos m) := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    set w := lowerBoundMUS a b m i
    have hw_T₀ := lowerBoundMUS_mem_musCrossing hab hi.1 hi.2
    have hMUS₀ := isMUS_of_mem_musCrossing hw_T₀
    -- Uniqueness of `w` in `T`: any occurrence `k` must have `t ≤ k` because `w[0] = b ≠ a`.
    have huniq_T : IsUnique T w := by
      rw [isUnique_iff, occ_eq_one_iff]
      refine ⟨t + (2 * m + 1 - i), hshift_occ (mem_occPositions_lowerBoundMUS hi.1 hi.2),
        fun k hk ↦ ?_⟩
      have htk : t ≤ k := by
        by_contra hlt
        have hk_lt : k < t := by omega
        have hpt := (mem_occPositions_iff_getElem?.mp hk).2 0 (by
          rw [length_lowerBoundMUS a b (by omega)]; omega)
        rw [Nat.add_zero] at hpt
        have hleft : T[k]? = some a := by
          rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hk_lt),
            List.getElem?_replicate, ite_eq_left_of_eq_true _ _ (eq_true hk_lt)]
        have hright : w[0]? = some b := by
          rw [getElem?_lowerBoundMUS a b (by omega) (by omega),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact hab (Option.some.inj (hleft.symm.trans (hpt.trans hright)))
      have hk0 : k - t ∈ occPositions T₀ w := by
        dsimp only at hk
        rw [mem_occPositions_iff_getElem?] at hk ⊢
        simp only [T, List.length_append, List.length_replicate] at hk
        refine ⟨by omega, fun s hs ↦ ?_⟩
        have hpt := hk.2 s hs
        have hidx : k + s = t + (k - t + s) := by omega
        rw [hidx, List.getElem?_append_right (by rw [List.length_replicate]; omega),
          List.length_replicate, Nat.add_sub_cancel_left] at hpt
        exact hpt
      have heq1 := eq_uniqueStartPos hMUS₀.isUnique hk0
      have heq2 := eq_uniqueStartPos hMUS₀.isUnique (mem_occPositions_lowerBoundMUS hi.1 hi.2)
      omega
    -- Repeats in `T₀` remain repeats in `T` by shifting positions by `+ t`.
    have hrep_shift : ∀ {v : List α}, IsRepeat T₀ v → IsRepeat T v := by
      intro v hv
      rw [isRepeat_iff, two_le_occ_iff] at hv ⊢
      obtain ⟨k₁, k₂, hk₁, hk₂, hne⟩ := hv
      exact ⟨t + k₁, t + k₂, hshift_occ hk₁, hshift_occ hk₂, by omega⟩
    rw [mem_musCrossing_iff]
    refine ⟨isMUS_iff.mpr ⟨huniq_T, hrep_shift hMUS₀.isRepeat_dropLast,
      hrep_shift hMUS₀.isRepeat_tail⟩,
      t + (2 * m + 1 - i), hshift_occ (mem_occPositions_lowerBoundMUS hi.1 hi.2), ?_⟩
    rw [length_lowerBoundMUS a b (by omega)]
    unfold lowerBoundPos
    omega
  calc m - 2
    _ = (Finset.Icc 2 (m - 1)).card := by rw [Nat.card_Icc]; omega
    _ = (Finset.Icc 2 (m - 1) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ = (lowerBoundMUS a b m '' (Finset.Icc 2 (m - 1) : Set ℕ)).ncard :=
      (lowerBoundMUS_injOn hab m).ncard_image.symm
    _ ≤ (musCrossing T (t + lowerBoundPos m)).ncard :=
      Set.ncard_le_ncard hsub (finite_musCrossing _ _)

/-- Asymptotic lower bound `maxMusCrossing α n = Ω(√n)` for every nontrivial alphabet `α`. -/
theorem maxMusCrossing_isOmega (α : Type u) [Nontrivial α] :
    (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (maxMusCrossing α n : ℝ)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨72, fun n hn ↦ ?_⟩⟩
  set s := Nat.sqrt (n / 2)
  have hs_sq_le : s * s ≤ n / 2 := Nat.sqrt_le (n / 2)
  have hlt_succ : n / 2 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (n / 2)
  have hs6 : 6 ≤ s := by
    have : 6 * 6 ≤ n / 2 := by omega
    exact Nat.le_sqrt.mpr this
  set m := s - 1
  have hm5 : 5 ≤ m := by omega
  have hTm_len : (lowerBoundString a b m).length = 2 * s * s := by
    rw [length_lowerBoundString a b (by omega)]
    have hm_z : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    have : 2 * ((s - 1 : ℕ) : ℤ) ^ 2 + 4 * ((s - 1 : ℕ) : ℤ) + 2 = 2 * (s : ℤ) * (s : ℤ) := by
      rw [hm_z]; ring
    exact_mod_cast this
  set t := n - 2 * s * s
  set T := List.replicate t a ++ lowerBoundString a b m
  have h2ss_le : 2 * s * s ≤ n := by
    have h1 : 2 * (s * s) ≤ n := by omega
    rwa [Nat.mul_assoc]
  have hT_len : T.length = n := by
    simp only [T, List.length_append, List.length_replicate, hTm_len]
    omega
  have hpos_lt : t + lowerBoundPos m < T.length := by
    rw [hT_len]
    unfold lowerBoundPos
    have h6s : 6 * s ≤ s * s := Nat.mul_le_mul_right s hs6
    have h12s : 12 * s ≤ 2 * s * s := by
      calc 12 * s = 2 * (6 * s) := by ring
        _ ≤ 2 * (s * s) := Nat.mul_le_mul_left 2 h6s
        _ = 2 * s * s := by ring
    omega
  have hcard_le : m - 2 ≤ maxMusCrossing α n := by
    have h1 := card_musCrossing_padded_ge hab (t := t) (m := m) (by omega)
    have h2 := card_musCrossing_le_maxMusCrossing (T := T) (i := t + lowerBoundPos m) hpos_lt
    rw [hT_len] at h2
    exact Nat.le_trans h1 h2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (4 * (maxMusCrossing α n : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hn_le : (n : ℝ) ≤ 2 * ((s : ℝ) + 1) ^ 2 := by
      have : n ≤ 2 * ((s + 1) * (s + 1)) := by omega
      have hcast : (n : ℝ) ≤ (2 * ((s + 1) * (s + 1)) : ℕ) := Nat.cast_le.mpr this
      push_cast at hcast
      nlinarith
    have hs_le : (s : ℝ) - 3 ≤ (maxMusCrossing α n : ℝ) := by
      have : s - 3 ≤ maxMusCrossing α n := by omega
      have hcast : ((s - 3 : ℕ) : ℝ) ≤ (maxMusCrossing α n : ℝ) := Nat.cast_le.mpr this
      have hsub : ((s - 3 : ℕ) : ℝ) = (s : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hs6_r : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs6
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Matching `Θ(√n)` tight asymptotic bound for `maxMusCrossing α n` over any nontrivial
alphabet `α`. -/
theorem maxMusCrossing_isTheta (α : Type u) [Nontrivial α] :
    (fun n : ℕ ↦ (maxMusCrossing α n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ)) :=
  ⟨maxMusCrossing_isBigO α, maxMusCrossing_isOmega α⟩

/-- **Theorem 1** (`theo:upper_bound_crossing_MUS`, `main.tex:190-194`):
For any string `T` of length `n` over any alphabet `α` and any position `i`,
`|MUS(T, i)| = O(√n)` (specifically `|MUS(T, i)| ≤ 4 * √n`, and `maxMusCrossing α n = O(√n)`).
Moreover, whenever `α` is nontrivial (`|α| ≥ 2`), this upper bound is tight:
`maxMusCrossing α n = Θ(√n)`. -/
theorem theo_upper_bound_crossing_mus (α : Type u) :
    (∃ C : ℝ, 0 < C ∧ ∀ (T : List α) (i : ℕ),
      ((musCrossing T i).ncard : ℝ) ≤ C * Real.sqrt (T.length : ℝ)) ∧
    ((fun n : ℕ ↦ (maxMusCrossing α n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ))) ∧
    (∀ [Nontrivial α],
      (fun n : ℕ ↦ (maxMusCrossing α n : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt (n : ℝ))) :=
  ⟨⟨4, by norm_num, fun T i ↦ card_musCrossing_le_four_sqrt T i⟩,
    maxMusCrossing_isBigO α,
    fun {_} ↦ maxMusCrossing_isTheta α⟩

/-! ### Non-degenerate concrete witnesses (Figure 8, `m = 5`) -/

/-- Non-degenerate concrete instance on `Bool` corresponding to Figure 8 of `main.tex:442-443`
(`m = 5`): `T_5` has length `72`, position `13` (1-based `14`) is crossed by at least `3` MUSs
(`b²ab⁹`, `b³ab⁸`, `b⁴ab⁷`), witnessing joint satisfiability of the hypotheses of `lem_lowerbound`,
`theo_upper_bound_crossing_mus`, and `lem_u_not_overlapped`. -/
theorem fig8_m5_crossing_mus :
    (lowerBoundString true false 5).length = 72 ∧
      lowerBoundPos 5 = 13 ∧
      3 ≤ (musCrossing (lowerBoundString true false 5) (lowerBoundPos 5)).ncard ∧
      lowerBoundMUS true false 5 2 ∈
        musCrossing (lowerBoundString true false 5) (lowerBoundPos 5) ∧
      lowerBoundMUS true false 5 3 ∈
        musCrossing (lowerBoundString true false 5) (lowerBoundPos 5) ∧
      lowerBoundMUS true false 5 4 ∈
        musCrossing (lowerBoundString true false 5) (lowerBoundPos 5) := by
  have htf : (true : Bool) ≠ false := by decide
  refine ⟨length_lowerBoundString true false (by omega), rfl,
    card_musCrossing_lowerBoundString_ge htf (m := 5) (by omega),
    lowerBoundMUS_mem_musCrossing htf (by omega) (by omega),
    lowerBoundMUS_mem_musCrossing htf (by omega) (by omega),
    lowerBoundMUS_mem_musCrossing htf (by omega) (by omega)⟩

end Papers.arxiv_2508_16092
