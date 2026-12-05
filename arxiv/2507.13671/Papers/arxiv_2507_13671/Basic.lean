module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Combinatorics of
   Palindromes", arXiv:2507.13671, https://arxiv.org/abs/2507.13671. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
public import CslibFrontier.Foundations.Data.List.Palindrome
public import Mathlib.Data.List.Palindrome
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Palindromes, Manacher Arrays, and Palindromic Zimin Words

This module formalizes the foundational definitions and preliminary lemmas of Section 2
(`Preliminaries`) and the basic structural lemmas used in Section 5 of Michael Itzhaki,
*Combinatorics of Palindromes* (`arXiv:2507.13671`).

It builds directly on Mathlib's `List.Palindrome` and CslibFrontier's
`Cslib.Algorithms.Lean.Palindrome.radius`, `Cslib.Algorithms.Lean.Palindrome.manacher`,
and `Cslib.Algorithms.Lean.KMP.IsPeriod`.

## Main definitions

* `Papers.arxiv_2507_13671.manacherArray`: the `(2 * w.length - 1)`-entry Manacher array of a
  string `w : List α` (`main.tex:162-170`), defined via `Cslib.Algorithms.Lean.Palindrome.radius`.
* `Papers.arxiv_2507_13671.SameManacher`: equivalence relation asserting that two strings have
  the same length and the same Manacher array.
* `Papers.arxiv_2507_13671.IsPalindromicallyDependent`: an index `m` is palindromically
  dependent in `w` (`def:pal-dep`, `main.tex:179-181`).
* `Papers.arxiv_2507_13671.IsPalindromicZimin`: the palindromic Zimin pattern `Z^P_k`
  (`main.tex:189-191`) and exact degree `IsExactPalindromicZimin` (`main.tex:193`).

## Main results

* `Papers.arxiv_2507_13671.sameManacher_iff_palindrome_extract`: two strings of equal length
  have the same Manacher array iff they share the exact same palindromic factors.
* `Papers.arxiv_2507_13671.palindromicSuffix_iff_isPeriod`: folklore characterization of
  palindromic suffixes of a palindrome via periods (`p:pal-per`, `main.tex:175-177`).
* `Papers.arxiv_2507_13671.periodic_palindrome_structure`: every periodic palindrome has the
  form `(q₀ ++ q₁)^i ++ q₀` with palindromes `q₀`, `q₁` and `i ≥ 2` (`o:per-pal-struc`,
  `main.tex:954-956`).
* `Papers.arxiv_2507_13671.nagashita_palindrome_eq`: Nagashita et al. (CPM 2023) equality
  transfer for characters preceding palindromic suffixes (`l:tomo-pal`, `main.tex:995-997`).
* `Papers.arxiv_2507_13671.IsPalindromicZimin.length_ge`: any word matching `Z^P_k` has length
  at least `2 ^ k - 1` (`main.tex:187`).
-/

public section

namespace Papers.arxiv_2507_13671

open Cslib.Algorithms.Lean.Palindrome
open Cslib.Algorithms.Lean.KMP

/-! ### Manacher Array and Palindromic Equivalence -/

/-- The Manacher array of a string `w : List α` (`main.tex:162-170`), storing the maximal
palindromic radius at each of the `2 * w.length - 1` internal centers `c = 1, …, 2 * w.length - 1`
in `Cslib.Algorithms.Lean.Palindrome.radius` coordinates. -/
def manacherArray {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  List.ofFn (n := 2 * w.length - 1) fun i => radius w (i.1 + 1)

@[simp]
theorem length_manacherArray {α : Type*} [DecidableEq α] (w : List α) :
    (manacherArray w).length = 2 * w.length - 1 := by
  simp only [manacherArray, List.length_ofFn]

theorem getElem_manacherArray {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : i < (manacherArray w).length) :
    (manacherArray w)[i] = radius w (i + 1) := by
  simp only [manacherArray, List.getElem_ofFn]

/-- Connection between `manacherArray` and CslibFrontier's linear-time `manacher` algorithm:
every entry `i < 2 * w.length - 1` agrees with `(manacher w.toArray)[i + 1]`. -/
theorem getElem_manacherArray_eq_manacher {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : i < (manacherArray w).length) :
    (manacherArray w)[i] = (manacher w.toArray)[i + 1]'(by
      rw [size_manacher, List.size_toArray]
      rw [length_manacherArray] at hi
      omega) := by
  rw [getElem_manacherArray w hi, getElem_manacher, List.toList_toArray]

/-- For an odd 1-indexed center `2 * k + 1` (at letter `w[k]`), `(manacherArray w)[2 * k]` is the
maximal `r` such that `w.extract (k - r) (k + 1 + r)` is a valid palindromic substring. -/
theorem manacherArray_odd_iff {α : Type*} [DecidableEq α] {w : List α} {k r : ℕ}
    (hk : k < w.length) :
    r ≤ (manacherArray w)[2 * k]'(by rw [length_manacherArray]; omega) ↔
      r ≤ k ∧ k + 1 + r ≤ w.length ∧ (w.extract (k - r) (k + 1 + r)).Palindrome := by
  rw [getElem_manacherArray, ← isPalRadius_iff_le_radius (by omega), IsPalRadius]
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, h2]

/-- For an even 1-indexed center `2 * (k + 1)` (between `w[k]` and `w[k + 1]`),
`(manacherArray w)[2 * k + 1]` is the maximal `r` such that `w.extract (k + 1 - r) (k + 1 + r)` is
a valid palindromic substring. -/
theorem manacherArray_even_iff {α : Type*} [DecidableEq α] {w : List α} {k r : ℕ}
    (hk : k + 1 < w.length) :
    r ≤ (manacherArray w)[2 * k + 1]'(by rw [length_manacherArray]; omega) ↔
      r ≤ k + 1 ∧ k + 1 + r ≤ w.length ∧ (w.extract (k + 1 - r) (k + 1 + r)).Palindrome := by
  rw [getElem_manacherArray, ← isPalRadius_iff_le_radius (by omega), IsPalRadius]
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, h2]

/-- Two strings `w : List α` and `u : List β` (possibly over different alphabets) have the same
length and identical Manacher arrays. -/
def SameManacher {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) (u : List β) : Prop :=
  w.length = u.length ∧ manacherArray w = manacherArray u

theorem sameManacher_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} :
    SameManacher w u ↔ w.length = u.length ∧ manacherArray w = manacherArray u := Iff.rfl

theorem SameManacher.length_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (h : SameManacher w u) : w.length = u.length := h.1

theorem SameManacher.manacherArray_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (h : SameManacher w u) : manacherArray w = manacherArray u := h.2

theorem SameManacher.mk {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (hlen : w.length = u.length)
    (hman : manacherArray w = manacherArray u) : SameManacher w u := ⟨hlen, hman⟩

theorem SameManacher.refl {α : Type*} [DecidableEq α] (w : List α) : SameManacher w w :=
  ⟨rfl, rfl⟩

theorem SameManacher.symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (h : SameManacher w u) : SameManacher u w :=
  ⟨h.1.symm, h.2.symm⟩

theorem SameManacher.trans {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {w : List α} {u : List β} {v : List γ}
    (h1 : SameManacher w u) (h2 : SameManacher u v) : SameManacher w v :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem radius_zero_eq_zero {α : Type*} [DecidableEq α] (w : List α) : radius w 0 = 0 := by
  have := radius_le_half w 0
  omega

theorem radius_two_mul_length_eq_zero {α : Type*} [DecidableEq α] (w : List α) :
    radius w (2 * w.length) = 0 := by
  have := add_radius_le_length w (c := 2 * w.length) le_rfl
  omega

/-- Two strings satisfy `SameManacher` iff they have the same length and identical maximal
palindromic radii at all centers `c : ℕ`. -/
theorem sameManacher_iff_radius_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} :
    SameManacher w u ↔ w.length = u.length ∧ ∀ c : ℕ, radius w c = radius u c := by
  constructor
  · rintro ⟨hlen, hman⟩
    refine ⟨hlen, fun c => ?_⟩
    by_cases hc0 : c = 0
    · subst hc0; rw [radius_zero_eq_zero, radius_zero_eq_zero]
    by_cases hc2 : c < 2 * w.length
    · have hi1 : c - 1 < (manacherArray w).length := by rw [length_manacherArray]; omega
      have hi2 : c - 1 < (manacherArray u).length := by rw [length_manacherArray, ← hlen]; omega
      have hget := congrArg (fun l => l[c - 1]?) hman
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
      have hval := Option.some.inj hget
      rw [getElem_manacherArray, getElem_manacherArray] at hval
      rwa [show c - 1 + 1 = c by omega] at hval
    · by_cases hceq : c = 2 * w.length
      · subst hceq
        rw [radius_two_mul_length_eq_zero, hlen, radius_two_mul_length_eq_zero]
      · rw [radius_eq_zero_of_length_lt (by omega),
          radius_eq_zero_of_length_lt (by omega)]
  · rintro ⟨hlen, hrad⟩
    refine ⟨hlen, List.ext_getElem (by simp only [length_manacherArray, hlen]) fun i hi1 hi2 => ?_⟩
    rw [getElem_manacherArray, getElem_manacherArray]
    exact hrad (i + 1)

/-- Two strings have the same Manacher array iff they have equal lengths and CslibFrontier's
computable `manacher` algorithm returns identical arrays on them. -/
theorem sameManacher_iff_manacher_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} :
    SameManacher w u ↔ w.length = u.length ∧ manacher w.toArray = manacher u.toArray := by
  rw [sameManacher_iff_radius_eq]
  refine and_congr_right fun hlen => ⟨fun hrad => ?_, fun hman c => ?_⟩
  · rw [manacher_eq, manacher_eq]
    apply Array.ext
    · simp only [Array.size_ofFn, List.size_toArray, hlen]
    · intro i hi1 hi2
      simp only [Array.getElem_ofFn]
      exact hrad i
  · by_cases hc : c < 2 * w.length + 1
    · have h1 : (manacher w.toArray)[c]'(by rw [size_manacher, List.size_toArray]; exact hc) =
          (manacher u.toArray)[c]'(by rw [size_manacher, List.size_toArray, ← hlen]; exact hc) := by
        simp only [hman]
      rw [getElem_manacher, getElem_manacher, List.toList_toArray, List.toList_toArray] at h1
      exact h1
    · rw [radius_eq_zero_of_length_lt (by omega), radius_eq_zero_of_length_lt (by omega)]

/-- Two strings of the same length have the same Manacher array iff they have the exact same
palindromic factors `extract a b` for all `a ≤ b ≤ length`. -/
theorem sameManacher_iff_palindrome_extract {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} :
    SameManacher w u ↔
      w.length = u.length ∧
        ∀ a b, a ≤ b → b ≤ w.length →
          ((w.extract a b).Palindrome ↔ (u.extract a b).Palindrome) := by
  rw [sameManacher_iff_radius_eq]
  refine and_congr_right fun hlen => ⟨fun hrad a b hab hb => ?_, fun hpal c => ?_⟩
  · rw [palindrome_extract_iff_le_radius hab hb,
      palindrome_extract_iff_le_radius hab (hlen ▸ hb), hrad]
  · by_cases hc : c ≤ 2 * w.length
    · apply le_antisymm
      · have h1 := (isPalRadius_iff_le_radius (w := w) hc).mpr le_rfl
        have h2 : IsPalRadius u c (radius w c) :=
          ⟨h1.1, hlen ▸ h1.2.1, (hpal _ _ (by omega) h1.2.1).mp h1.2.2⟩
        exact (isPalRadius_iff_le_radius (hlen ▸ hc)).mp h2
      · have h1 := (isPalRadius_iff_le_radius (w := u) (hlen ▸ hc)).mpr le_rfl
        have h2 : IsPalRadius w c (radius u c) :=
          ⟨h1.1, hlen.symm ▸ h1.2.1, (hpal _ _ (by omega) (hlen.symm ▸ h1.2.1)).mpr h1.2.2⟩
        exact (isPalRadius_iff_le_radius hc).mp h2
    · rw [radius_eq_zero_of_length_lt (by omega), radius_eq_zero_of_length_lt (by omega)]

/-- Two strings with the same Manacher array preserve `SameManacher` on all equal-length
prefixes. -/
theorem SameManacher.take {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (h : SameManacher w u) (m : ℕ) :
    SameManacher (w.take m) (u.take m) := by
  rw [sameManacher_iff_palindrome_extract] at h ⊢
  refine ⟨by simp only [List.length_take, h.1], fun a b hab hb => ?_⟩
  have hbm : b ≤ m := by simp only [List.length_take] at hb; omega
  have hbw : b ≤ w.length := by simp only [List.length_take] at hb; omega
  have hbu : b ≤ u.length := h.1 ▸ hbw
  have hext_w : (w.take m).extract a b = w.extract a b := by
    simp only [List.extract_eq_take_drop, List.drop_take, List.take_take]
    congr 1; omega
  have hext_u : (u.take m).extract a b = u.extract a b := by
    simp only [List.extract_eq_take_drop, List.drop_take, List.take_take]
    congr 1; omega
  rw [hext_w, hext_u]
  exact h.2 a b hab hbw

/-! ### Lemma `p:pal-per`: Palindromic Suffixes and Periods -/

/-- **Folklore Lemma** (`p:pal-per`, `main.tex:175-177`): Let `P` be a palindrome and `p` be a
suffix of `P`. Then `p` is a palindrome iff `P.length - p.length` is a period of `P`. -/
theorem palindromicSuffix_iff_isPeriod {α : Type*} {P p : List α}
    (hP : P.Palindrome) (hp : p <:+ P) :
    p.Palindrome ↔ IsPeriod P (P.length - p.length) := by
  have hlen : p.length ≤ P.length := hp.length_le
  set d := P.length - p.length with hd_def
  have hp_eq : p = P.drop d := List.suffix_iff_eq_drop.mp hp
  have hP_idx := List.Palindrome.iff_getElem?.mp hP
  have hdrop_len : (P.drop d).length = p.length := by rw [List.length_drop]; omega
  rw [hp_eq, List.Palindrome.iff_getElem?]
  constructor
  · intro hsuf i hi
    have h1 := hP_idx i (by omega)
    have hx : P.length - 1 - i - d < (P.drop d).length := by rw [hdrop_len]; omega
    have h2 := hsuf (P.length - 1 - i - d) hx
    rw [hdrop_len, List.getElem?_drop, List.getElem?_drop] at h2
    have h3 : P[i]? = P[i + d]? := by
      calc P[i]? = P[P.length - 1 - i]? := h1
        _ = P[d + (P.length - 1 - i - d)]? := by congr 1; omega
        _ = P[d + (p.length - 1 - (P.length - 1 - i - d))]? := h2
        _ = P[i + d]? := by congr 1; omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at h3
    exact Option.some.inj h3
  · intro hper j hj
    rw [hdrop_len] at hj ⊢
    rw [List.getElem?_drop, List.getElem?_drop]
    have h1 : P[d + j]? = P[j]? := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      congr 1
      have := hper j (by omega)
      simpa only [Nat.add_comm] using this.symm
    have h2 := hP_idx j (by omega)
    calc P[d + j]? = P[j]? := h1
      _ = P[P.length - 1 - j]? := h2
      _ = P[d + (p.length - 1 - j)]? := by congr 1; omega

/-! ### Observation `o:per-pal-struc`: Structure of Periodic Palindromes -/

/-- Repeating a list `m` times via `List.replicate` and `List.flatten`. -/
def listPow {α : Type*} (w : List α) (m : ℕ) : List α :=
  (List.replicate m w).flatten

@[simp]
theorem listPow_zero {α : Type*} (w : List α) : listPow w 0 = [] := by
  simp only [listPow, List.replicate_zero, List.flatten_nil]

@[simp]
theorem listPow_succ {α : Type*} (w : List α) (m : ℕ) :
    listPow w (m + 1) = w ++ listPow w m := by
  simp only [listPow, List.replicate_succ, List.flatten_cons]

theorem listPow_succ_right {α : Type*} (w : List α) (m : ℕ) :
    listPow w (m + 1) = listPow w m ++ w := by
  induction m with
  | zero => simp only [listPow_succ, listPow_zero, List.append_nil, List.nil_append]
  | succ m ih =>
    conv_lhs => rw [listPow_succ, ih]
    rw [← List.append_assoc, ← listPow_succ]

@[simp]
theorem length_listPow {α : Type*} (w : List α) (m : ℕ) :
    (listPow w m).length = m * w.length := by
  induction m with
  | zero => simp only [listPow_zero, List.length_nil, Nat.zero_mul]
  | succ m ih =>
    simp only [listPow_succ, List.length_append, ih, Nat.succ_mul]
    omega

theorem getElem_listPow {α : Type*} {w : List α} {m i : ℕ}
    (hi : i < (listPow w m).length) :
    (listPow w m)[i] = w[i % w.length]'(by
      have hw : 0 < w.length := by
        rw [length_listPow] at hi
        rcases Nat.eq_zero_or_pos w.length with h0 | hpos
        · simp only [h0, Nat.mul_zero] at hi; omega
        · exact hpos
      exact Nat.mod_lt i hw) := by
  induction m generalizing i with
  | zero => simp only [listPow_zero, List.length_nil] at hi; omega
  | succ m ih =>
    have hw : 0 < w.length := by
      rw [length_listPow] at hi
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · simp only [h0, Nat.mul_zero] at hi; omega
      · exact hpos
    have hi' : i < (w ++ listPow w m).length := by simpa only [listPow_succ] using hi
    have hstep : (listPow w (m + 1))[i]'hi = (w ++ listPow w m)[i]'hi' := by
      simp only [listPow_succ]
    rw [hstep, List.getElem_append]
    split_ifs with hlt
    · congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hsub : i - w.length < (listPow w m).length := by
        rw [List.length_append] at hi'; omega
      rw [ih hsub]
      congr 1
      exact (Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)).symm

theorem reverse_listPow {α : Type*} (w : List α) (m : ℕ) :
    (listPow w m).reverse = listPow w.reverse m := by
  induction m with
  | zero => simp only [listPow_zero, List.reverse_nil]
  | succ m ih =>
    rw [listPow_succ, List.reverse_append, ih, listPow_succ_right]

/-- **Observation `o:per-pal-struc`** (`main.tex:954-956`): Every periodic palindrome `P`
(having a positive period `d` with `2 * d ≤ P.length`) can be written as `(q₀ ++ q₁)^i ++ q₀`
where `q₀` and `q₁` are palindromes and `i ≥ 2`. -/
theorem periodic_palindrome_structure {α : Type*} {P : List α} {d : ℕ}
    (hP : P.Palindrome) (hd : 0 < d) (hper : IsPeriod P d) (h2d : 2 * d ≤ P.length) :
    ∃ (q₀ q₁ : List α) (i : ℕ),
      q₀.Palindrome ∧ q₁.Palindrome ∧ 2 ≤ i ∧
        (q₀ ++ q₁).length = d ∧ P = listPow (q₀ ++ q₁) i ++ q₀ := by
  set i := P.length / d
  set r := P.length % d
  have hi2 : 2 ≤ i := by
    have := Nat.div_le_div_right (c := d) h2d
    simpa only [Nat.mul_div_cancel _ hd] using this
  have hr : r < d := Nat.mod_lt P.length hd
  have hlen_eq : i * d + r = P.length := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod P.length d
  have hd_le : d ≤ P.length := by omega
  set q₀ := P.take r
  set q₁ := P.extract r d
  have hq₀_len : q₀.length = r := List.length_take_of_le (by omega)
  have hq₁_len : q₁.length = d - r := by
    simp only [q₁, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hq01_eq : q₀ ++ q₁ = P.take d := by
    apply List.ext_getElem (by simp only [List.length_append, hq₀_len, hq₁_len,
      List.length_take_of_le hd_le]; omega)
    intro k hk1 hk2
    rw [List.getElem_append]
    split_ifs with hkr
    · simp only [q₀, List.getElem_take]
    · simp only [q₁, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
      congr 1; omega
  have hq01_len : (q₀ ++ q₁).length = d := by rw [hq01_eq, List.length_take_of_le hd_le]
  have hper_mod : ∀ k (hk : k < P.length), P[k]'hk = P[k % d]'(by
      have := Nat.mod_lt k hd; omega) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hkd : k < d
      · congr 1; exact (Nat.mod_eq_of_lt hkd).symm
      · have hstep := hper (k - d) (by omega)
        have hsub : k - d < k := by omega
        have hrec := ih (k - d) hsub (by omega)
        have hmod : (k - d) % d = k % d := (Nat.mod_eq_sub_mod (by omega)).symm
        calc P[k]'hk = P[k - d + d]'(by omega) := by congr 1; omega
          _ = P[k - d]'(by omega) := hstep.symm
          _ = P[(k - d) % d]'(by have := Nat.mod_lt (k - d) hd; omega) := hrec
          _ = P[k % d]'(by have := Nat.mod_lt k hd; omega) := by congr 1
  have hP_eq : P = listPow (q₀ ++ q₁) i ++ q₀ := by
    apply List.ext_getElem
    · simp only [List.length_append, length_listPow, hq01_len, hq₀_len]; omega
    · intro k hk1 hk2
      rw [List.getElem_append]
      split_ifs with hlt
      · rw [getElem_listPow hlt]
        simp only [hq01_eq, List.length_take_of_le hd_le, List.getElem_take]
        exact hper_mod k hk1
      · simp only [q₀, List.getElem_take]
        have hk_ge : i * d ≤ k := by rw [length_listPow, hq01_len] at hlt; omega
        have hmod : k % d = k - i * d := by
          have hk_split : k = d * i + (k - i * d) := by rw [Nat.mul_comm]; omega
          conv_lhs => rw [hk_split]
          rw [Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hper_mod k hk1]
        congr 1
        rw [length_listPow, hq01_len]
        exact hmod
  have hq₀_pal : q₀.Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]
    have hrevP : P.reverse = P := List.Palindrome.iff_reverse_eq.mp hP
    have htake : P.reverse.take r = q₀ := by rw [hrevP]
    have hdrop : (P.drop (i * d)).reverse = P.reverse.take r := by
      rw [List.reverse_drop]
      congr 1; omega
    have hPdrop : P.drop (i * d) = q₀ := by
      conv_lhs => rw [hP_eq]
      rw [List.drop_left' (by rw [length_listPow, hq01_len])]
    conv_lhs => rw [← hPdrop]
    rw [hdrop, htake]
  have hq₁_pal : q₁.Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]
    have hrevP : P.reverse = P := List.Palindrome.iff_reverse_eq.mp hP
    have hrev_eq : (listPow (q₀ ++ q₁) i ++ q₀).reverse = listPow (q₀ ++ q₁) i ++ q₀ := by
      rw [← hP_eq, hrevP]
    rw [List.reverse_append, List.Palindrome.iff_reverse_eq.mp hq₀_pal, reverse_listPow,
      List.reverse_append, List.Palindrome.iff_reverse_eq.mp hq₀_pal] at hrev_eq
    have hi1 : i = (i - 1) + 1 := by omega
    rw [hi1, listPow_succ, listPow_succ] at hrev_eq
    simp only [List.append_assoc] at hrev_eq
    have hcancel := List.append_cancel_left hrev_eq
    have htake := congrArg (List.take q₁.length) hcancel
    rw [List.take_left' (List.length_reverse), List.take_left] at htake
    exact htake
  exact ⟨q₀, q₁, i, hq₀_pal, hq₁_pal, hi2, hq01_len, hP_eq⟩

/-! ### Definition `def:pal-dep`: Palindromic Dependence -/

/-- **Definition `def:pal-dep`** (`main.tex:179-181`): An index `m < w.length` is *palindromically
dependent* in `w` if there exists a palindromic substring `w.extract a b` (`a ≤ b ≤ w.length`)
whose center `(a + b - 1) / 2` lies strictly to the left of `m` while `m < b` (i.e., `a + b ≤ 2 * m`
and `m < b`, meaning `m` lies in the strict right half of `w.extract a b`). -/
def IsPalindromicallyDependent {α : Type*} (w : List α) (m : ℕ) : Prop :=
  ∃ a b, a ≤ m ∧ m < b ∧ b ≤ w.length ∧ a + b ≤ 2 * m ∧ (w.extract a b).Palindrome

/-- An index `m < w.length` is palindromically dependent iff there exists an earlier index `i < m`
such that `w.extract i (m + 1)` is a palindrome (and in particular `w[i] = w[m]`). -/
theorem isPalindromicallyDependent_iff_exists_ending {α : Type*} {w : List α} {m : ℕ}
    (hm : m < w.length) :
    IsPalindromicallyDependent w m ↔ ∃ i < m, (w.extract i (m + 1)).Palindrome := by
  constructor
  · rintro ⟨a, b, ham, hmb, hbw, hcent, hpal⟩
    refine ⟨a + b - 1 - m, by omega, ?_⟩
    exact hpal.extract_of_le hbw (by omega) (by omega) (by omega)
  · rintro ⟨i, him, hpal⟩
    exact ⟨i, m + 1, by omega, by omega, by omega, by omega, hpal⟩

/-- Palindromic dependence is preserved by `SameManacher`. -/
theorem SameManacher.isPalindromicallyDependent_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (h : SameManacher w u) {m : ℕ} (hm : m < w.length) :
    IsPalindromicallyDependent w m ↔ IsPalindromicallyDependent u m := by
  have hm' : m < u.length := h.1 ▸ hm
  rw [isPalindromicallyDependent_iff_exists_ending hm,
    isPalindromicallyDependent_iff_exists_ending hm']
  have hpal := (sameManacher_iff_palindrome_extract.mp h).2
  exact exists_congr fun i => and_congr_right fun hi => hpal i (m + 1) (by omega) (by omega)

/-! ### Lemma `l:tomo-pal`: Nagashita et al. (CPM 2023) -/

/-- **Lemma `l:tomo-pal`** (Nagashita et al., CPM 2023; `main.tex:995-997`):
Let `w` and `u` have the same Manacher array. For `0 ≤ i < j ≤ n < w.length` (matching 1-indexed
`1 ≤ i' < j' ≤ n' + 1 = |w|`), if `w.extract (i + 1) n` and `w.extract (j + 1) n` are palindromes
and `w[i] = w[j]`, then `u.extract (i + 1) n` and `u.extract (j + 1) n` are palindromes and
`u[i] = u[j]`. -/
theorem nagashita_palindrome_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (h : SameManacher w u)
    {n i j : ℕ} (hij : i < j) (hjn : j ≤ n) (hn : n < w.length)
    (hp1 : (w.extract (i + 1) n).Palindrome)
    (hp2 : (w.extract (j + 1) n).Palindrome)
    (heq : w[i]'(by omega) = w[j]'(by omega)) :
    (u.extract (i + 1) n).Palindrome ∧
      (u.extract (j + 1) n).Palindrome ∧
      u[i]'(by rw [← h.1]; omega) = u[j]'(by rw [← h.1]; omega) := by
  have hpal := (sameManacher_iff_palindrome_extract.mp h).2
  have hu1 : (u.extract (i + 1) n).Palindrome := (hpal (i + 1) n (by omega) (by omega)).mp hp1
  have hu2 : (u.extract (j + 1) n).Palindrome := by
    by_cases hjn' : j + 1 ≤ n
    · exact (hpal (j + 1) n hjn' (by omega)).mp hp2
    · have : u.extract (j + 1) n = [] := by
        simp only [List.extract_eq_take_drop, show n - (j + 1) = 0 by omega, List.take_zero]
      rw [this]; exact List.Palindrome.nil
  refine ⟨hu1, hu2, ?_⟩
  rcases eq_or_lt_of_le hjn with hjeq | hlt
  · -- Case `j = n`: `w[i .. j]` is a palindrome, hence `u[i .. j]` is a palindrome.
    subst hjeq
    have hwin : (w.extract i (j + 1)).Palindrome := by
      have := (List.palindrome_extract_sub_one_add_one_iff (l := w) (a := i + 1) (b := j)
        (by omega) (by omega) hn).mpr ⟨hp1, by
          rw [show i + 1 - 1 = i by omega, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem hn, heq]⟩
      simpa only [show i + 1 - 1 = i by omega] using this
    have huin : (u.extract i (j + 1)).Palindrome :=
      (hpal i (j + 1) (by omega) (by omega)).mp hwin
    have hidx := (List.palindrome_extract_iff (by rw [← h.1]; omega)).mp huin i le_rfl (by omega)
    rw [show i + (j + 1) - 1 - i = j by omega,
      List.getElem?_eq_getElem (by rw [← h.1]; omega),
      List.getElem?_eq_getElem (by rw [← h.1]; omega)] at hidx
    exact Option.some.inj hidx
  · -- Case `j < n`: reflect `w.extract (j + 1) n` inside `w.extract (i + 1) n`.
    set j' := i + n - j
    have hj'_bounds : i + 1 ≤ j' ∧ j' < n := by omega
    have hrefl_w : (w.extract (i + 1) j').Palindrome := by
      have hrf := hp1.extract_reflect hp2 (by omega) (by omega) (by omega) le_rfl
      simpa only [show i + 1 + n - n = i + 1 by omega,
        show i + 1 + n - (j + 1) = j' by omega] using hrf
    have hw_jj' : w[j]'(by omega) = w[j']'(by omega) := by
      have hidx := (List.palindrome_extract_iff (by omega)).mp hp1 j (by omega) hlt
      rw [show i + 1 + n - 1 - j = j' by omega, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)] at hidx
      exact Option.some.inj hidx
    have hw_ij' : (w.extract i (j' + 1)).Palindrome := by
      have := (List.palindrome_extract_sub_one_add_one_iff (l := w) (a := i + 1) (b := j')
        (by omega) (by omega) (by omega)).mpr ⟨hrefl_w, by
          rw [show i + 1 - 1 = i by omega, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega), heq, hw_jj']⟩
      simpa only [show i + 1 - 1 = i by omega] using this
    have hu_ij' : (u.extract i (j' + 1)).Palindrome :=
      (hpal i (j' + 1) (by omega) (by omega)).mp hw_ij'
    have hu_eq1 : u[i]'(by rw [← h.1]; omega) = u[j']'(by rw [← h.1]; omega) := by
      have hidx := (List.palindrome_extract_iff (by rw [← h.1]; omega)).mp hu_ij' i
        le_rfl (by omega)
      rw [show i + (j' + 1) - 1 - i = j' by omega,
        List.getElem?_eq_getElem (by rw [← h.1]; omega),
        List.getElem?_eq_getElem (by rw [← h.1]; omega)] at hidx
      exact Option.some.inj hidx
    have hu_eq2 : u[j']'(by rw [← h.1]; omega) = u[j]'(by rw [← h.1]; omega) := by
      have hidx := (List.palindrome_extract_iff (by rw [← h.1]; omega)).mp hu1 j'
        hj'_bounds.1 hj'_bounds.2
      rw [show i + 1 + n - 1 - j' = j by omega,
        List.getElem?_eq_getElem (by rw [← h.1]; omega),
        List.getElem?_eq_getElem (by rw [← h.1]; omega)] at hidx
      exact Option.some.inj hidx
    exact hu_eq1.trans hu_eq2

/-! ### Palindromic Zimin Words `Z^P_k` -/

/-- Recursive builder of the palindromic Zimin word determined by an outermost-first list of
center palindromes `[Pₖ, …, P₁]`. -/
def ziminEval {α : Type*} : List (List α) → List α
  | [] => []
  | [p] => p
  | p :: ps => ziminEval ps ++ p ++ ziminEval ps

@[simp]
theorem ziminEval_nil {α : Type*} : ziminEval ([] : List (List α)) = [] := by rfl

@[simp]
theorem ziminEval_singleton {α : Type*} (p : List α) : ziminEval [p] = p := by rfl

@[simp]
theorem ziminEval_cons_cons {α : Type*} (p q : List α) (qs : List (List α)) :
    ziminEval (p :: q :: qs) = ziminEval (q :: qs) ++ p ++ ziminEval (q :: qs) := by rfl

theorem ziminEval_palindrome {α : Type*} {ps : List (List α)}
    (hpal : ∀ p ∈ ps, p.Palindrome) : (ziminEval ps).Palindrome := by
  induction ps with
  | nil => exact List.Palindrome.nil
  | cons p ps ih =>
    cases ps with
    | nil => exact hpal p (by simp only [List.mem_singleton])
    | cons q qs =>
      simp only [ziminEval]
      have hsub := ih (fun x hx => hpal x (List.mem_cons_of_mem p hx))
      have hp := hpal p (List.mem_cons_self)
      rw [List.Palindrome.iff_reverse_eq] at hsub hp ⊢
      simp only [List.reverse_append, hsub, hp, List.append_assoc]

theorem ziminEval_length_ge {α : Type*} {ps : List (List α)}
    (hne : ∀ p ∈ ps, p ≠ []) : 2 ^ ps.length - 1 ≤ (ziminEval ps).length := by
  induction ps with
  | nil => simp only [List.length_nil, Nat.pow_zero, Nat.sub_self, ziminEval, List.length_nil,
      le_refl]
  | cons p ps ih =>
    have hp : 1 ≤ p.length := List.length_pos_iff.mpr (hne p List.mem_cons_self)
    cases ps with
    | nil =>
      simp only [List.length_singleton, Nat.pow_one, ziminEval]
      omega
    | cons q qs =>
      have hih := ih (fun x hx => hne x (List.mem_cons_of_mem p hx))
      simp only [ziminEval, List.length_append, List.length_cons] at hih ⊢
      have hpow : 2 ^ (qs.length + 1 + 1) = 2 * 2 ^ (qs.length + 1) := by ring
      have hpos : 1 ≤ 2 ^ (qs.length + 1) := Nat.one_le_pow _ _ (by omega)
      omega

/-- **Definition (Palindromic Zimin Word)** (`main.tex:189-191`): A word `w` matches the
palindromic Zimin pattern `Z^P_k` (`k ≥ 1`) if there exist `k` pairwise distinct non-empty
palindromes `P₁, …, Pₖ` such that `w = ziminEval [Pₖ, …, P₁]` (so `Z^P_1` is any non-empty
palindrome `P₁`, and `Z^P_k = Z^P_{k-1} Pₖ Z^P_{k-1}` with `Pₖ ≠ Pᵢ` for `i < k`). -/
def IsPalindromicZimin {α : Type*} (k : ℕ) (w : List α) : Prop :=
  ∃ ps : List (List α),
    ps.length = k ∧ ps.Nodup ∧ (∀ p ∈ ps, p.Palindrome ∧ p ≠ []) ∧ w = ziminEval ps

theorem isPalindromicZimin_iff {α : Type*} {k : ℕ} {w : List α} :
    IsPalindromicZimin k w ↔
      ∃ ps : List (List α),
        ps.length = k ∧ ps.Nodup ∧ (∀ p ∈ ps, p.Palindrome ∧ p ≠ []) ∧ w = ziminEval ps := by rfl

theorem IsPalindromicZimin.palindrome {α : Type*} {k : ℕ} {w : List α}
    (h : IsPalindromicZimin k w) : w.Palindrome := by
  obtain ⟨ps, _, _, hpal, rfl⟩ := h
  exact ziminEval_palindrome fun p hp => (hpal p hp).1

theorem IsPalindromicZimin.length_ge {α : Type*} {k : ℕ} {w : List α}
    (h : IsPalindromicZimin k w) : 2 ^ k - 1 ≤ w.length := by
  obtain ⟨ps, rfl, _, hne, rfl⟩ := h
  exact ziminEval_length_ge fun p hp => (hne p hp).2

/-- Every word matching `Z^P_k` with `k ≥ 1` also matches `Z^P_1` (is a non-empty palindrome). -/
theorem IsPalindromicZimin.one_of_pos {α : Type*} {k : ℕ} {w : List α}
    (hk : 1 ≤ k) (h : IsPalindromicZimin k w) : IsPalindromicZimin 1 w := by
  refine ⟨[w], rfl, List.nodup_singleton w, fun p hp => ?_, rfl⟩
  rw [List.mem_singleton.mp hp]
  refine ⟨h.palindrome, fun hnil => ?_⟩
  have hlen := h.length_ge
  rw [hnil, List.length_nil] at hlen
  have : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Exact palindromic Zimin degree (`main.tex:193`): `w` matches `Z^P_k` and does not match
`Z^P_{k + 1}`. -/
def IsExactPalindromicZimin {α : Type*} (k : ℕ) (w : List α) : Prop :=
  IsPalindromicZimin k w ∧ ¬ IsPalindromicZimin (k + 1) w

end Papers.arxiv_2507_13671
