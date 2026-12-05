module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08225.Defs
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Theory of Suffixient Sets (`arXiv:2506.08225`)

This module proves the foundational combinatorial theorems for *"Testing Suffixient Sets"*
(`arXiv:2506.08225`, Sections 2–4.1):

* `bwtRev_eq_bwtLast_reverse`: for any valid text `T`, `bwtRev T` coincides with
  `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast T.reverse`.
* `le_lcpLen_drop_saRev_iff` and `lcsLen_take_textPos_eq_lcpLen`: range-minimum LCP
  characterization and its bridge to longest common suffixes of prefixes of `T`.
* **Observation 1** (`obs_run_break_right_ext`,
  `main.tex:183–185`), its converse (`run_break_slice_isCRightExtension`), and the sentinel case
  (`obs_run_break_sentinel`).
* Optimality of **Definition 3** (`smallestSuffixientSet_isMinSuffixient`,
  `isMinSuffixient_iff_card_eq_supermaximal`, `main.tex:172–176`).
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*}

/-! ## Valid Text Lemmas and Bridge to `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` -/

section ValidText

variable [LinearOrder α]

theorem IsValidText.length_pos {T : List α} (hT : IsValidText T) : 0 < T.length := by
  have := hT.two_le_length; omega

theorem IsValidText.ne_nil {T : List α} (hT : IsValidText T) : T ≠ [] :=
  List.length_pos_iff.mp hT.length_pos

theorem IsValidText.getElem_eq_head_iff {T : List α} (hT : IsValidText T) {i : ℕ}
    (hi : i < T.length) :
    T[i] = T[0]'hT.length_pos ↔ i = 0 := by
  constructor
  · intro heq
    by_contra hne
    exact absurd heq (ne_of_gt (hT.head_lt i hi hne))
  · rintro rfl; rfl

theorem IsValidText.bwtRev_eq_head_iff {T : List α} (hT : IsValidText T) (i : Fin T.length) :
    (bwtRev T)[i.val]'(by rw [length_bwtRev]; exact i.isLt) = T[0]'hT.length_pos ↔
      (textPos T i).val = 0 := by
  rw [← getElem_textPos_eq_bwtRev T i, hT.getElem_eq_head_iff]

/-- In a valid text `T`, there is at least one run break in `bwtRev T`, because `T[0] < T[1]`. -/
theorem IsValidText.exists_bwtRev_ne {T : List α} (hT : IsValidText T) (i : Fin T.length) :
    ∃ j : Fin T.length,
      (bwtRev T)[j.val]'(by rw [length_bwtRev]; exact j.isLt) ≠
        (bwtRev T)[i.val]'(by rw [length_bwtRev]; exact i.isLt) := by
  have h0lt1 : T[0]'hT.length_pos < T[1]'(by have := hT.two_le_length; omega) :=
    hT.head_lt 1 (by have := hT.two_le_length; omega) (by omega)
  by_cases h0 : (bwtRev T)[i.val]'(by rw [length_bwtRev]; exact i.isLt) = T[0]'hT.length_pos
  · refine ⟨bwtPos T ⟨1, by have := hT.two_le_length; omega⟩, ?_⟩
    rw [getElem_bwtRev_bwtPos, h0]
    exact ne_of_gt h0lt1
  · refine ⟨bwtPos T ⟨0, hT.length_pos⟩, ?_⟩
    rw [getElem_bwtRev_bwtPos]
    exact Ne.symm h0

private theorem lex_cons_lt_iff_of_ne {a b : α} (hne : a ≠ b) (p q : List α) :
    a :: p < b :: q ↔ a < b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact iff_of_true (List.Lex.rel hab) hab
  · exact absurd rfl hne
  · exact iff_of_false (lt_asymm (List.Lex.rel hba)) (lt_asymm hba)

private theorem lex_cons_lt_iff_same (a : α) (p q : List α) :
    a :: p < a :: q ↔ p < q :=
  List.lex_cons_iff

private theorem lex_append_iff_of_diff {u v x y : List α}
    (hdiff : ∃ (k : ℕ) (hku : k < u.length) (hkv : k < v.length), u[k] ≠ v[k]) :
    u ++ x < v ++ y ↔ u < v := by
  obtain ⟨k, hku, hkv, hne⟩ := hdiff
  induction k generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hku
    | cons a u =>
      cases v with
      | nil => simp at hkv
      | cons b v =>
        simp only [List.getElem_cons_zero] at hne
        simp only [List.cons_append, lex_cons_lt_iff_of_ne hne]
  | succ k ih =>
    cases u with
    | nil => simp at hku
    | cons a u =>
      cases v with
      | nil => simp at hkv
      | cons b v =>
        simp only [List.length_cons, List.getElem_cons_succ] at hku hkv hne
        rcases eq_or_ne a b with rfl | hab
        · simp only [List.cons_append, lex_cons_lt_iff_same]
          exact ih (by omega) (by omega) hne
        · simp only [List.cons_append, lex_cons_lt_iff_of_ne hab]

/-- In a valid text `T`, cyclic rotations of `T.reverse` have the exact same lexicographic order as
the suffixes of `T.reverse`, because the final sentinel `T[0]` of `T.reverse` is strictly smaller
than every preceding character. -/
private theorem rotate_lt_rotate_iff_drop_lt {T : List α} (hT : IsValidText T)
    {p q : ℕ} (hp : p < T.length) (hq : q < T.length) :
    T.reverse.rotate p < T.reverse.rotate q ↔ T.reverse.drop p < T.reverse.drop q := by
  set w := T.reverse
  have hwlen : w.length = T.length := List.length_reverse
  have hlast_lt : ∀ (k : ℕ) (hk : k < w.length - 1),
      w[w.length - 1]'(by omega) < w[k]'(by omega) := by
    intro k hk
    simp only [w, List.getElem_reverse, List.length_reverse]
    have hidx1 : T.length - 1 - (T.length - 1) = 0 := by omega
    have hidx2 : T.length - 1 - k ≠ 0 := by omega
    simpa only [hidx1] using hT.head_lt (T.length - 1 - k) (by omega) hidx2
  have hrot : ∀ r < T.length, w.rotate r = w.drop r ++ w.take r := fun r hr ↦
    List.rotate_eq_drop_append_take (by omega)
  rw [hrot p hp, hrot q hq]
  have hnot_pref : ∀ a b : ℕ, a < T.length → b < T.length → a ≠ b →
      ¬ (w.drop a <+: w.drop b) := by
    intro a b ha hb hab hpref
    have hlen_le := hpref.length_le
    simp only [List.length_drop, hwlen] at hlen_le
    have hget := List.IsPrefix.getElem hpref (i := w.length - 1 - a)
      (by simp only [List.length_drop]; omega)
    simp only [List.getElem_drop] at hget
    have h1 : a + (w.length - 1 - a) = w.length - 1 := by omega
    have h2 : b + (w.length - 1 - a) < w.length - 1 := by omega
    have hlt' := hlast_lt (b + (w.length - 1 - a)) h2
    have hget' : w[w.length - 1]'(by omega) = w[b + (w.length - 1 - a)]'(by omega) := by
      simpa only [h1] using hget
    exact absurd hget' (ne_of_lt hlt')
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  have hdiff : ∃ (k : ℕ) (hkp : k < (w.drop p).length) (hkq : k < (w.drop q).length),
      (w.drop p)[k] ≠ (w.drop q)[k] := by
    by_contra hall
    push Not at hall
    rcases le_or_gt (w.drop p).length (w.drop q).length with hle | hgt
    · apply hnot_pref p q hp hq hpq
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by rw [List.length_take_of_le hle]) fun k hk1 _ ↦ ?_
      rw [List.getElem_take]
      exact hall k hk1 (by omega)
    · apply hnot_pref q p hq hp hpq.symm
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by rw [List.length_take_of_le hgt.le]) fun k hk1 _ ↦ ?_
      rw [List.getElem_take]
      exact (hall k (by omega) hk1).symm
  exact lex_append_iff_of_diff hdiff

/-- **Bridge to `Cslib.Algorithms.Lean.BurrowsWheeler`**: for every valid text `T`, `bwtRev T`
(defined via `saRev T`) equals `bwtLast T.reverse` (the last column of the sorted rotation matrix
`bwtMatrix T.reverse`). -/
theorem bwtRev_eq_bwtLast_reverse {T : List α} (hT : IsValidText T) :
    bwtRev T = bwtLast T.reverse := by
  set w := T.reverse
  have hwlen : w.length = T.length := List.length_reverse
  have hwne : w ≠ [] := List.length_pos_iff.mp (by rw [hwlen]; exact hT.length_pos)
  have hsa := isSuffixArray_saRev T
  have hmat : (saRev T).map (w.rotate ·) = bwtMatrix w := by
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · rw [List.pairwise_map]
      refine (List.Pairwise.and_mem.mp hsa.sorted).imp ?_
      rintro p q ⟨hp, hq, hlt⟩
      rw [hsa.mem_iff, hwlen] at hp hq
      exact le_of_lt ((rotate_lt_rotate_iff_drop_lt hT hp hq).mpr hlt)
    · exact pairwise_bwtMatrix w
    · have hcyc : w.cyclicPermutations = (List.range w.length).map (w.rotate ·) := by
        refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
        · rw [List.length_cyclicPermutations_of_ne_nil w hwne, List.length_map, List.length_range]
        · simp [List.getElem_cyclicPermutations]
      exact ((hsa.perm.map (w.rotate ·)).trans (hcyc ▸ List.Perm.refl _)).trans
        (bwtMatrix_perm w).symm
  refine List.ext_getElem (by rw [length_bwtRev, length_bwtLast, hwlen]) fun i hi1 hi2 ↦ ?_
  have hi : i < T.length := by simpa only [length_bwtRev] using hi1
  have hget : (bwtLast w)[i]? = some (bwtLast w)[i] := List.getElem?_eq_getElem hi2
  rw [getElem?_bwtLast, ← hmat, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [length_saRev]; exact hi), Option.map_some, Option.bind_some,
    List.getLast?_eq_getElem?, List.length_rotate,
    List.getElem?_rotate (by rw [hwlen]; have := hT.length_pos; omega)] at hget
  have hp := getElem_saRev_lt T hi
  have hmod : (w.length - 1 + (saRev T)[i]'(by rw [length_saRev]; exact hi)) % w.length =
      if (saRev T)[i]'(by rw [length_saRev]; exact hi) = 0 then T.length - 1
      else (saRev T)[i]'(by rw [length_saRev]; exact hi) - 1 := by
    rw [hwlen]
    have hpos := hT.length_pos
    split_ifs with h0
    · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    · have heq : T.length - 1 + (saRev T)[i]'(by rw [length_saRev]; exact hi) =
          ((saRev T)[i]'(by rw [length_saRev]; exact hi) - 1) + T.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, List.getElem?_eq_getElem (by rw [hwlen]; have := hT.length_pos; split_ifs <;> omega)]
    at hget
  have hval := Option.some.inj hget
  rw [getElem_bwtRev T hi]
  exact hval

end ValidText

/-! ## Range-Minimum LCP and Longest Common Suffixes -/

section RangeMinLCP

variable [LinearOrder α]

/-- Range-minimum characterization of `List.lcpLen` between two suffixes of `T.reverse`:
`m ≤ lcpLen (rev.drop saRev[i]) (rev.drop saRev[j])` iff `m ≤ lcpRev[k]` for every `i < k ≤ j`. -/
theorem le_lcpLen_drop_saRev_iff (T : List α) {i j : ℕ} (hij : i < j) (hj : j < T.length)
    (m : ℕ) :
    m ≤ List.lcpLen
        (T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; omega)))
        (T.reverse.drop ((saRev T)[j]'(by rw [length_saRev]; exact hj))) ↔
      ∀ k (hk : k < T.length), i < k → k ≤ j →
        m ≤ (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk) := by
  have hsa := isSuffixArray_saRev T
  constructor
  · intro hm k hk hik hkj
    rw [getElem_lcpRev_of_pos T hk (by omega)]
    have h1 : T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; omega)) ≤
        T.reverse.drop ((saRev T)[k - 1]'(by rw [length_saRev]; omega)) := by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hik) with hlt | heq
      · exact le_of_lt (hsa.drop_lt_drop hlt (by rw [length_saRev]; omega))
      · simp [heq]
    have h2 : T.reverse.drop ((saRev T)[k - 1]'(by rw [length_saRev]; omega)) ≤
        T.reverse.drop ((saRev T)[k]'(by rw [length_saRev]; exact hk)) :=
      le_of_lt (hsa.drop_lt_drop (by omega) (by rw [length_saRev]; exact hk))
    have h3 : T.reverse.drop ((saRev T)[k]'(by rw [length_saRev]; exact hk)) ≤
        T.reverse.drop ((saRev T)[j]'(by rw [length_saRev]; exact hj)) := by
      rcases lt_or_eq_of_le hkj with hlt | heq
      · exact le_of_lt (hsa.drop_lt_drop hlt (by rw [length_saRev]; exact hj))
      · simp [heq]
    have hle2 := List.lcpLen_le_lcpLen_of_le_of_le_right h1 (le_trans h2 h3)
    have hle3 := List.lcpLen_le_lcpLen_of_le_of_le_left h2 h3
    exact le_trans hm (le_trans hle2 hle3)
  · intro hall
    obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    subst hd
    induction d with
    | zero =>
      have hk := hall (i + 1) hj (by omega) (le_refl _)
      rw [getElem_lcpRev_of_pos T hj (by omega)] at hk
      simpa only [Nat.add_zero, Nat.add_sub_cancel] using hk
    | succ d ih =>
      have hprev := ih (by omega) (by omega) (fun k hk h1 h2 ↦ hall k hk h1 (by omega))
      have hlast := hall (i + (d + 1) + 1) hj (by omega) (le_refl _)
      rw [getElem_lcpRev_of_pos T hj (by omega)] at hlast
      have hsub : i + (d + 1) + 1 - 1 = i + d + 1 := by omega
      simp only [hsub] at hlast
      rw [List.le_lcpLen_iff] at hprev hlast ⊢
      exact ⟨hprev.1, hlast.2.1, hprev.2.2.trans hlast.2.2⟩

/-- There exists `k ∈ (i, j]` achieving the LCP between ranks `i` and `j`. -/
theorem exists_lcpRev_eq_lcpLen_drop_saRev (T : List α) {i j : ℕ} (hij : i < j)
    (hj : j < T.length) :
    ∃ (k : ℕ) (hk : k < T.length), i < k ∧ k ≤ j ∧
      (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk) =
        List.lcpLen
          (T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; omega)))
          (T.reverse.drop ((saRev T)[j]'(by rw [length_saRev]; exact hj))) := by
  set L := List.lcpLen
    (T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; omega)))
    (T.reverse.drop ((saRev T)[j]'(by rw [length_saRev]; exact hj)))
  have hge := (le_lcpLen_drop_saRev_iff T hij hj L).mp (le_refl L)
  by_contra hnone
  push Not at hnone
  have hgt : ∀ k (hk : k < T.length), i < k → k ≤ j →
      L + 1 ≤ (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk) := by
    intro k hk h1 h2
    have h1' := hge k hk h1 h2
    have h2' := hnone k hk h1 h2
    omega
  have := (le_lcpLen_drop_saRev_iff T hij hj (L + 1)).mpr hgt
  omega

/-- For any rank `k` with `textPos T k ≠ 0`, `lcpRev[k] ≤ textPos T k`. -/
theorem lcpRev_le_textPos (T : List α) {k : Fin T.length} (hk : (textPos T k).val ≠ 0) :
    (lcpRev T)[k.val]'(by rw [length_lcpRev]; exact k.isLt) ≤ (textPos T k).val := by
  rcases Nat.eq_zero_or_pos k.val with h0 | hpos
  · simp only [h0, getElem_lcpRev_zero T (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)]
    exact Nat.zero_le _
  · rw [getElem_lcpRev_of_pos T k.isLt hpos, reverse_drop_saRev_eq_reverse_take T hk]
    have hle := List.lcpLen_le_length_right
      (T.reverse.drop ((saRev T)[k.val - 1]'(by rw [length_saRev]; omega)))
      (T.take (textPos T k).val).reverse
    rw [List.length_reverse, List.length_take_of_le (le_of_lt (textPos T k).isLt)] at hle
    exact hle

/-- For any rank `k ≥ 1` with `textPos T (k - 1) ≠ 0`, `lcpRev[k] ≤ textPos T (k - 1)`. -/
theorem lcpRev_le_textPos_pred (T : List α) {k : Fin T.length} (hkpos : 0 < k.val)
    (hpred : (textPos T ⟨k.val - 1, by omega⟩).val ≠ 0) :
    (lcpRev T)[k.val]'(by rw [length_lcpRev]; exact k.isLt) ≤
      (textPos T ⟨k.val - 1, by omega⟩).val := by
  rw [getElem_lcpRev_of_pos T k.isLt hkpos]
  have hrev := reverse_drop_saRev_eq_reverse_take T (i := ⟨k.val - 1, by omega⟩) hpred
  dsimp only at hrev
  rw [hrev]
  have hle := List.lcpLen_le_length_left
    (T.take (textPos T ⟨k.val - 1, by omega⟩).val).reverse
    (T.reverse.drop ((saRev T)[k.val]'(by rw [length_saRev]; exact k.isLt)))
  rw [List.length_reverse,
    List.length_take_of_le (le_of_lt (textPos T ⟨k.val - 1, by omega⟩).isLt)] at hle
  exact hle

/-- For two non-sentinel ranks `i, j`, `lcsLen (T.take (textPos i)) (T.take (textPos j))` equals
`List.lcpLen` of the corresponding suffixes of `T.reverse`. -/
theorem lcsLen_take_textPos_eq_lcpLen (T : List α) {i j : Fin T.length}
    (hi : (textPos T i).val ≠ 0) (hj : (textPos T j).val ≠ 0) :
    lcsLen (T.take (textPos T i).val) (T.take (textPos T j).val) =
      List.lcpLen
        (T.reverse.drop ((saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt)))
        (T.reverse.drop ((saRev T)[j.val]'(by rw [length_saRev]; exact j.isLt))) := by
  rw [lcsLen_eq_lcpLen_reverse, reverse_drop_saRev_eq_reverse_take T hi,
    reverse_drop_saRev_eq_reverse_take T hj]

/-- `lcsLen` between prefixes `T.take (x + 1)` and `T.take (y + 1)` when `T[x] = T[y]` and
`x, y > 0`. -/
theorem lcsLen_take_succ_eq_succ_lcpLen (T : List α) {x y : Fin T.length}
    (hx : x.val ≠ 0) (hy : y.val ≠ 0) (hchar : T[x.val] = T[y.val]) :
    lcsLen (T.take (x.val + 1)) (T.take (y.val + 1)) =
      List.lcpLen
        (T.reverse.drop
          ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact (bwtPos T x).isLt)))
        (T.reverse.drop
          ((saRev T)[(bwtPos T y).val]'(by rw [length_saRev]; exact (bwtPos T y).isLt)))
        + 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem x.isLt, Option.toList_some,
    List.take_add_one, List.getElem?_eq_getElem y.isLt, Option.toList_some,
    lcsLen_append_singleton, ite_eq_left hchar, lcsLen_eq_lcpLen_reverse,
    reverse_drop_saRev_bwtPos T hx, reverse_drop_saRev_bwtPos T hy]

end RangeMinLCP

/-! ## Suffix-Array Intervals, Right-Maximality, and Observation 1 -/

section Observation1

variable [LinearOrder α]

/-- `u.reverse` is a prefix of the `i`-th suffix of `T.reverse` iff either `textPos T i = 0` and
`u <:+ T`, or `textPos T i ≠ 0` and `u <:+ T.take (textPos T i)`. -/
theorem reverse_prefix_drop_saRev_iff (T u : List α) (i : Fin T.length) :
    u.reverse <+: T.reverse.drop ((saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt)) ↔
      ((textPos T i).val = 0 ∧ u <:+ T) ∨
        ((textPos T i).val ≠ 0 ∧ u <:+ T.take (textPos T i).val) := by
  by_cases h0 : (textPos T i).val = 0
  · have hsa0 : (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt) = 0 :=
      (textPos_eq_zero_iff T i).mp h0
    simp only [h0, hsa0, List.drop_zero, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact List.reverse_prefix
  · simp only [h0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [reverse_drop_saRev_eq_reverse_take T h0]
    exact List.reverse_prefix

/-- `(u ++ [c]) <:+: T` with `c ≠ T[0]` iff there is a rank `i` with `(bwtRev T)[i] = c` whose
suffix of `T.reverse` starts with `u.reverse`. -/
theorem append_singleton_isInfix_iff_exists_rank {T : List α} (hT : IsValidText T)
    (u : List α) {c : α} (hc : c ≠ T[0]'hT.length_pos) :
    (u ++ [c]) <:+: T ↔
      ∃ i : Fin T.length,
        (bwtRev T)[i.val]'(by rw [length_bwtRev]; exact i.isLt) = c ∧
        u.reverse <+: T.reverse.drop ((saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt)) := by
  constructor
  · intro hinf
    obtain ⟨l, r, -, hr, hslice⟩ := isInfix_iff_exists_slice.mp hinf
    have hrpos : 0 < r := by
      have hne : slice T l r ≠ [] := by rw [hslice]; simp
      rcases Nat.eq_zero_or_pos r with rfl | hp
      · exact absurd (slice_eq_nil_of_le T (Nat.zero_le l)) hne
      · exact hp
    let x : Fin T.length := ⟨r - 1, by omega⟩
    have htake : u ++ [c] <:+ T.take (x.val + 1) := by
      have : x.val + 1 = r := by dsimp only [x]; omega
      rw [this, ← hslice]
      exact slice_isSuffix_take T l r
    have htake' : T.take (x.val + 1) = T.take x.val ++ [T[x.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem x.isLt, Option.toList_some]
    rw [htake'] at htake
    obtain ⟨p, hp⟩ := htake
    have hlast : c = T[x.val] := by
      have h1 := congrArg List.getLast? hp
      rw [← List.append_assoc, List.getLast?_concat, List.getLast?_concat] at h1
      exact Option.some.inj h1
    have hu_suf : u <:+ T.take x.val := by
      rw [← List.append_assoc, hlast] at hp
      exact ⟨p, List.append_inj_left' hp rfl⟩
    have hxne : x.val ≠ 0 := by
      intro hx0
      have hlast0 : c = T[0]'hT.length_pos := by simpa only [hx0] using hlast
      exact hc hlast0
    refine ⟨bwtPos T x, ?_, ?_⟩
    · rw [getElem_bwtRev_bwtPos, ← hlast]
    · rw [reverse_prefix_drop_saRev_iff]
      exact Or.inr ⟨by simpa only [textPos_bwtPos] using hxne,
        by simpa only [textPos_bwtPos] using hu_suf⟩
  · rintro ⟨i, hci, hpref⟩
    have htne : (textPos T i).val ≠ 0 := by
      intro h0
      exact hc (hci.symm.trans ((hT.bwtRev_eq_head_iff i).mpr h0))
    have hu_suf : u <:+ T.take (textPos T i).val := by
      rcases (reverse_prefix_drop_saRev_iff T u i).mp hpref with ⟨h0, _⟩ | ⟨_, hs⟩
      · exact absurd h0 htne
      · exact hs
    have hchar : T[(textPos T i).val] = c := by
      rw [getElem_textPos_eq_bwtRev, hci]
    have hsuf : u ++ [c] <:+ T.take ((textPos T i).val + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (textPos T i).isLt, Option.toList_some, hchar]
      obtain ⟨p, hp⟩ := hu_suf
      exact ⟨p, by rw [← List.append_assoc, hp]⟩
    exact hsuf.isInfix.trans (List.take_prefix _ T).isInfix

/-- Walking between two indices `a, b` with different `bwtRev` values crosses a run break
`k ∈ (min a b, max a b]` where one side has `(bwtRev T)[k'] = (bwtRev T)[a]`. -/
private theorem exists_run_break_between {T : List α} {a b : ℕ}
    (ha : a < T.length) (hb : b < T.length)
    (hne : (bwtRev T)[a]'(by rw [length_bwtRev]; exact ha) ≠
      (bwtRev T)[b]'(by rw [length_bwtRev]; exact hb)) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < T.length),
      min a b < k ∧ k ≤ max a b ∧
      (bwtRev T)[k - 1]'(by rw [length_bwtRev]; omega) ≠
        (bwtRev T)[k]'(by rw [length_bwtRev]; exact hk2) ∧
      ((bwtRev T)[k - 1]'(by rw [length_bwtRev]; omega) =
          (bwtRev T)[a]'(by rw [length_bwtRev]; exact ha) ∨
        (bwtRev T)[k]'(by rw [length_bwtRev]; exact hk2) =
          (bwtRev T)[a]'(by rw [length_bwtRev]; exact ha)) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    induction d with
    | zero =>
      refine ⟨a + 1, by omega, hb, by omega, by omega, ?_, Or.inl (by simp)⟩
      simpa using hne
    | succ d ih =>
      by_cases heq : (bwtRev T)[a]'(by rw [length_bwtRev]; exact ha) =
          (bwtRev T)[a + d + 1]'(by rw [length_bwtRev]; omega)
      · refine ⟨a + (d + 1) + 1, by omega, hb, by omega, by omega, ?_, Or.inl ?_⟩
        · have hsub : a + (d + 1) + 1 - 1 = a + d + 1 := by omega
          simpa only [hsub, ← heq] using hne
        · have hsub : a + (d + 1) + 1 - 1 = a + d + 1 := by omega
          simpa only [hsub] using heq.symm
      · obtain ⟨k, hk1, hk2, hlo, hhi, hbr, hside⟩ := ih (by omega) heq (by omega)
        exact ⟨k, hk1, hk2, by omega, by omega, hbr, hside⟩
  · exact absurd rfl hne
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
    induction d with
    | zero =>
      refine ⟨b + 1, by omega, ha, by omega, by omega, ?_, Or.inr rfl⟩
      simpa using hne.symm
    | succ d ih =>
      by_cases heq : (bwtRev T)[b + (d + 1) + 1]'(by rw [length_bwtRev]; exact ha) =
          (bwtRev T)[b + d + 1]'(by rw [length_bwtRev]; omega)
      · obtain ⟨k, hk1, hk2, hlo, hhi, hbr, hside⟩ :=
          ih (by omega) (by simpa only [← heq] using hne) (by omega)
        exact ⟨k, hk1, hk2, by omega, by omega, hbr, by simpa only [← heq] using hside⟩
      · refine ⟨b + (d + 1) + 1, by omega, ha, by omega, by omega, ?_, Or.inr rfl⟩
        have hsub : b + (d + 1) + 1 - 1 = b + d + 1 := by omega
        simpa only [hsub] using Ne.symm heq

/-- **Converse of Observation 1**: for any `c`-run break `i` and side `i' ∈ {i - 1, i}` with
`(bwtRev T)[i'] = c ≠ T[0]`, the substring `slice T (textPos i' - lcpRev[i]) (textPos i' + 1)`
is a `c`-right-extension of the right-maximal string `slice T (textPos i' - lcpRev[i]) (textPos i')`
(and has exact length `lcpRev[i] + 1`, with zero index underflow). -/
theorem run_break_slice_isCRightExtension {T : List α} (hT : IsValidText T)
    {i : ℕ} (hbr : IsRunBreak T i) {i' : Fin T.length}
    (hside : i'.val = i - 1 ∨ i'.val = i)
    (hcne : (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt) ≠ T[0]'hT.length_pos) :
    let l := (lcpRev T)[i]'(by rw [length_lcpRev]; exact hbr.lt_length)
    l ≤ (textPos T i').val ∧
      IsCRightExtension T
        (slice T ((textPos T i').val - l) ((textPos T i').val + 1))
        ((bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt)) := by
  have hi1 := hbr.one_le
  have hi2 := hbr.lt_length
  have hne := hbr.ne
  set l := (lcpRev T)[i]'(by rw [length_lcpRev]; exact hi2)
  set c := (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt)
  have htne : (textPos T i').val ≠ 0 := by
    intro h0; exact hcne ((hT.bwtRev_eq_head_iff i').mpr h0)
  have hle : l ≤ (textPos T i').val := by
    rcases hside with h1 | h2
    · have hi'eq : i' = ⟨i - 1, by omega⟩ := Fin.ext h1
      rw [hi'eq]
      exact lcpRev_le_textPos_pred T (k := ⟨i, hi2⟩) (show 0 < i by omega)
        (by simpa only [← hi'eq] using htne)
    · have hi'eq : i' = ⟨i, hi2⟩ := Fin.ext h2
      simpa only [l, hi'eq] using lcpRev_le_textPos T htne
  refine ⟨hle, ?_⟩
  set u := slice T ((textPos T i').val - l) (textPos T i').val
  have hulen : u.length = l := by
    rw [length_slice T (le_of_lt (textPos T i').isLt)]; omega
  have hchar : T[(textPos T i').val] = c := getElem_textPos_eq_bwtRev T i'
  have hw_eq : slice T ((textPos T i').val - l) ((textPos T i').val + 1) = u ++ [c] := by
    rw [← hchar, slice_append_singleton T (by omega) (textPos T i').isLt]
  rw [isCRightExtension_iff]
  refine ⟨u, ?_, hw_eq, slice_isInfix T _ _⟩
  have hlcp : l = List.lcpLen
      (T.reverse.drop ((saRev T)[i - 1]'(by rw [length_saRev]; omega)))
      (T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; exact hi2))) :=
    getElem_lcpRev_of_pos T hi2 (by omega)
  have htake_eq := (List.le_lcpLen_iff.mp (le_of_eq hlcp)).2.2
  have hu_pref_i' : u.reverse <+:
      T.reverse.drop ((saRev T)[i'.val]'(by rw [length_saRev]; exact i'.isLt)) := by
    rw [reverse_prefix_drop_saRev_iff]
    exact Or.inr ⟨htne, slice_isSuffix_take T _ _⟩
  have hu_pref_both :
      u.reverse <+: T.reverse.drop ((saRev T)[i - 1]'(by rw [length_saRev]; omega)) ∧
      u.reverse <+: T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; exact hi2)) := by
    rcases hside with h1 | h2
    · have hp1 : u.reverse <+: T.reverse.drop ((saRev T)[i - 1]'(by rw [length_saRev]; omega)) := by
        simpa only [h1] using hu_pref_i'
      refine ⟨hp1, ?_⟩
      rw [List.prefix_iff_eq_take, List.length_reverse, hulen] at hp1 ⊢
      exact hp1.trans htake_eq
    · have hp2 : u.reverse <+: T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; exact hi2)) := by
        simpa only [h2] using hu_pref_i'
      refine ⟨?_, hp2⟩
      rw [List.prefix_iff_eq_take, List.length_reverse, hulen] at hp2 ⊢
      exact hp2.trans htake_eq.symm
  let j' : Fin T.length := if i'.val = i - 1 then ⟨i, hi2⟩ else ⟨i - 1, by omega⟩
  have hj'_pref : u.reverse <+:
      T.reverse.drop ((saRev T)[j'.val]'(by rw [length_saRev]; exact j'.isLt)) := by
    dsimp only [j']
    split_ifs
    · exact hu_pref_both.2
    · exact hu_pref_both.1
  have hj'_ne : (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) ≠ c := by
    dsimp only [j', c]
    rcases hside with h1 | h2
    · simp only [h1, ↓reduceIte]; exact hne.symm
    · have hne' : i ≠ i - 1 := by omega
      simp only [h2, hne', ↓reduceIte]; exact hne
  rw [isRightMaximal_iff]
  refine ⟨slice_isInfix T _ _, ?_⟩
  by_cases hj0 : (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) = T[0]'hT.length_pos
  · left
    have ht0 : (textPos T j').val = 0 := (hT.bwtRev_eq_head_iff j').mp hj0
    rcases (reverse_prefix_drop_saRev_iff T u j').mp hj'_pref with ⟨_, hsuf⟩ | ⟨h', _⟩
    · exact hsuf
    · exact absurd ht0 h'
  · right
    refine ⟨c, (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt), hj'_ne.symm, ?_, ?_⟩
    · rw [← hw_eq]; exact slice_isInfix T _ _
    · exact (append_singleton_isInfix_iff_exists_rank hT u hj0).mpr ⟨j', rfl, hj'_pref⟩

private theorem eq_nil_of_append_head_isInfix {T : List α} (hT : IsValidText T)
    {u : List α} (hinf : (u ++ [T[0]'hT.length_pos]) <:+: T) : u = [] := by
  obtain ⟨l, r, -, hr, hsl⟩ := isInfix_iff_exists_slice.mp hinf
  have hlen : (slice T l r).length = u.length + 1 := by
    rw [hsl, List.length_append, List.length_singleton]
  have h1 := getElem_slice T (l := l) (r := r) (k := u.length) (by omega)
  have h2 : (slice T l r)[u.length]'(by omega) = T[0]'hT.length_pos := by simp [hsl]
  rw [h2] at h1
  have hl0 : l + u.length = 0 :=
    (hT.getElem_eq_head_iff (by rw [length_slice T hr] at hlen; omega)).mp h1.symm
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **Observation 1** (`\label{obs:run-break-right-ext}`, `main.tex:183–185`) for every non-sentinel
`c`-right-extension `w` (`c ≠ T[0]`): there exists a `c`-run break `i` with `i' ∈ {i - 1, i}` and
`(bwtRev T)[i'] = c` such that `lcpRev[i] ≤ textPos T i'` and `w` is a suffix of
`slice T (textPos T i' - lcpRev[i]) (textPos T i' + 1)`. -/
theorem obs_run_break_right_ext {T : List α} (hT : IsValidText T)
    {w : List α} {c : α} (hc : c ≠ T[0]'hT.length_pos) (hre : IsCRightExtension T w c) :
    ∃ (i : ℕ) (hbr : IsCRunBreak T c i) (i' : Fin T.length),
      (i'.val = i - 1 ∨ i'.val = i) ∧
      (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt) = c ∧
      (lcpRev T)[i]'(by rw [length_lcpRev]; exact hbr.isRunBreak.lt_length) ≤ (textPos T i').val ∧
      w <:+ slice T
        ((textPos T i').val - (lcpRev T)[i]'(by rw [length_lcpRev]; exact hbr.isRunBreak.lt_length))
        ((textPos T i').val + 1) := by
  obtain ⟨u, hrm_full, rfl, hinf⟩ := (isCRightExtension_iff T w c).mp hre
  obtain ⟨-, hrm⟩ := (isRightMaximal_iff T u).mp hrm_full
  obtain ⟨a, hac, hapref⟩ := (append_singleton_isInfix_iff_exists_rank hT u hc).mp hinf
  have hex_b : ∃ b : Fin T.length,
      (bwtRev T)[b.val]'(by rw [length_bwtRev]; exact b.isLt) ≠ c ∧
      u.reverse <+: T.reverse.drop ((saRev T)[b.val]'(by rw [length_saRev]; exact b.isLt)) := by
    rcases hrm with hsuf | ⟨x, y, hxy, hxinf, hyinf⟩
    · refine ⟨bwtPos T ⟨0, hT.length_pos⟩, ?_, ?_⟩
      · rw [getElem_bwtRev_bwtPos]; exact hc.symm
      · rw [reverse_prefix_drop_saRev_iff]
        exact Or.inl ⟨by simp [textPos_bwtPos], hsuf⟩
    · have from_ext : ∀ z : α, z ≠ c → (u ++ [z]) <:+: T →
          ∃ b : Fin T.length,
            (bwtRev T)[b.val]'(by rw [length_bwtRev]; exact b.isLt) ≠ c ∧
            u.reverse <+:
              T.reverse.drop ((saRev T)[b.val]'(by rw [length_saRev]; exact b.isLt)) := by
        intro z hzc hzinf
        by_cases hz0 : z = T[0]'hT.length_pos
        · subst hz0
          have hu_nil := eq_nil_of_append_head_isInfix hT hzinf
          refine ⟨bwtPos T ⟨0, hT.length_pos⟩, ?_, ?_⟩
          · rw [getElem_bwtRev_bwtPos]; exact hc.symm
          · simp [hu_nil]
        · obtain ⟨b, hbz, hbpref⟩ := (append_singleton_isInfix_iff_exists_rank hT u hz0).mp hzinf
          exact ⟨b, by rw [hbz]; exact hzc, hbpref⟩
      by_cases hxc : x = c
      · exact from_ext y (hxc ▸ hxy.symm) hyinf
      · exact from_ext x hxc hxinf
  obtain ⟨b, hbc, hbpref⟩ := hex_b
  obtain ⟨k, hk1, hk2, hlo, hhi, hbr, hside⟩ :=
    exists_run_break_between a.isLt b.isLt (by rw [hac]; exact hbc.symm)
  rw [hac] at hside
  have hcrb : IsCRunBreak T c k := ⟨⟨hk1, hk2, hbr⟩, hside⟩
  have hsa := isSuffixArray_saRev T
  have hpref_between : ∀ r (hr : r < T.length), min a.val b.val ≤ r → r ≤ max a.val b.val →
      u.reverse <+: T.reverse.drop ((saRev T)[r]'(by rw [length_saRev]; exact hr)) := by
    intro r hr hr1 hr2
    have hlo_pref : u.reverse <+:
        T.reverse.drop ((saRev T)[min a.val b.val]'(by rw [length_saRev]; omega)) := by
      rcases le_total a.val b.val with h | h
      · simp [h, hapref]
      · simp [h, hbpref]
    have hhi_pref : u.reverse <+:
        T.reverse.drop ((saRev T)[max a.val b.val]'(by rw [length_saRev]; omega)) := by
      rcases le_total a.val b.val with h | h
      · simp [h, hbpref]
      · simp [h, hapref]
    have hle1 : T.reverse.drop ((saRev T)[min a.val b.val]'(by rw [length_saRev]; omega)) ≤
        T.reverse.drop ((saRev T)[r]'(by rw [length_saRev]; exact hr)) := by
      rcases lt_or_eq_of_le hr1 with hlt | heq
      · exact le_of_lt (hsa.drop_lt_drop hlt (by rw [length_saRev]; exact hr))
      · simp [heq]
    have hle2 : T.reverse.drop ((saRev T)[r]'(by rw [length_saRev]; exact hr)) ≤
        T.reverse.drop ((saRev T)[max a.val b.val]'(by rw [length_saRev]; omega)) := by
      rcases lt_or_eq_of_le hr2 with hlt | heq
      · exact le_of_lt (hsa.drop_lt_drop hlt (by rw [length_saRev]; omega))
      · simp [heq]
    exact List.IsPrefix.of_prefix_of_le_of_le hlo_pref hhi_pref hle1 hle2
  have hp_k1 := hpref_between (k - 1) (by omega) (by omega) (by omega)
  have hp_k := hpref_between k hk2 (by omega) (by omega)
  have hu_le_lcp : u.length ≤ (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk2) := by
    rw [getElem_lcpRev_of_pos T hk2 (by omega), List.le_lcpLen_iff]
    have h1 := hp_k1.length_le
    have h2 := hp_k.length_le
    rw [List.length_reverse] at h1 h2
    refine ⟨h1, h2, ?_⟩
    rw [List.prefix_iff_eq_take] at hp_k1 hp_k
    rw [← List.length_reverse (as := u), ← hp_k1, ← hp_k]
  have finish : ∀ (i' : Fin T.length),
      (i'.val = k - 1 ∨ i'.val = k) →
      (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt) = c →
      u.reverse <+: T.reverse.drop ((saRev T)[i'.val]'(by rw [length_saRev]; exact i'.isLt)) →
      (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk2) ≤ (textPos T i').val →
      (u ++ [c]) <:+ slice T
        ((textPos T i').val - (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk2))
        ((textPos T i').val + 1) := by
    intro i' _ hi'c hpref hle_t
    have htne : (textPos T i').val ≠ 0 := by
      intro h0; exact hc (hi'c.symm.trans ((hT.bwtRev_eq_head_iff i').mpr h0))
    have hu_suf : u <:+ T.take (textPos T i').val := by
      rcases (reverse_prefix_drop_saRev_iff T u i').mp hpref with ⟨h0, _⟩ | ⟨_, hs⟩
      · exact absurd h0 htne
      · exact hs
    have hchar : T[(textPos T i').val] = c := by rw [getElem_textPos_eq_bwtRev, hi'c]
    have hsl_eq : slice T ((textPos T i').val - (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk2))
        ((textPos T i').val + 1) =
        slice T ((textPos T i').val - (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk2))
          (textPos T i').val ++ [c] := by
      rw [← hchar, slice_append_singleton T (by omega) (textPos T i').isLt]
    rw [hsl_eq]
    obtain ⟨hulen, hu_sl⟩ := (isSuffix_take_iff_eq_slice (le_of_lt (textPos T i').isLt)).mp hu_suf
    have hu_sub : u <:+
        slice T ((textPos T i').val - (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk2))
          (textPos T i').val := by
      rw [← hu_sl]
      exact slice_isSuffix_slice T (by omega) (by omega) (le_of_lt (textPos T i').isLt)
    obtain ⟨p, hp⟩ := hu_sub
    exact ⟨p, by rw [← List.append_assoc, hp]⟩
  rcases hside with hleft | hright
  · let i' : Fin T.length := ⟨k - 1, by omega⟩
    have htne : (textPos T i').val ≠ 0 := by
      intro h0; exact hc (hleft.symm.trans ((hT.bwtRev_eq_head_iff i').mpr h0))
    have hle_t := lcpRev_le_textPos_pred T (k := ⟨k, hk2⟩) (show 0 < k by omega) htne
    exact ⟨k, hcrb, i', Or.inl rfl, hleft, hle_t, finish i' (Or.inl rfl) hleft hp_k1 hle_t⟩
  · let i' : Fin T.length := ⟨k, hk2⟩
    have htne : (textPos T i').val ≠ 0 := by
      intro h0; exact hc (hright.symm.trans ((hT.bwtRev_eq_head_iff i').mpr h0))
    have hle_t := lcpRev_le_textPos T htne
    exact ⟨k, hcrb, i', Or.inr rfl, hright, hle_t, finish i' (Or.inr rfl) hright hp_k hle_t⟩

/-- Sentinel boundary case of **Observation 1**: `[T[0]]` is the unique `T[0]`-right-extension,
every suffixient set must contain `0`, and there is always at least one `T[0]`-run break. -/
theorem obs_run_break_sentinel {T : List α} (hT : IsValidText T) :
    IsCRightExtension T [T[0]'hT.length_pos] (T[0]'hT.length_pos) ∧
      (∀ w, IsCRightExtension T w (T[0]'hT.length_pos) → w = [T[0]'hT.length_pos]) ∧
      (∀ S, IsSuffixient T S → (⟨0, hT.length_pos⟩ : Fin T.length) ∈ S) ∧
      ∃ i, IsCRunBreak T (T[0]'hT.length_pos) i := by
  have h1 : IsCRightExtension T [T[0]'hT.length_pos] (T[0]'hT.length_pos) := by
    rw [isCRightExtension_iff]
    refine ⟨[], isRightMaximal_nil T, rfl, ?_⟩
    have hsl : slice T 0 1 = [T[0]'hT.length_pos] := by
      refine List.ext_getElem (by rw [length_slice T hT.length_pos]; simp) fun k hk _ ↦ ?_
      have hk0 : k = 0 := by rw [length_slice T hT.length_pos] at hk; omega
      subst hk0
      simp [getElem_slice]
    rw [← hsl]
    exact slice_isInfix T 0 1
  have h2 : ∀ w, IsCRightExtension T w (T[0]'hT.length_pos) → w = [T[0]'hT.length_pos] := by
    intro w hw
    obtain ⟨u, -, rfl, hinf⟩ := (isCRightExtension_iff T w _).mp hw
    simp [eq_nil_of_append_head_isInfix hT hinf]
  have h3 : ∀ S, IsSuffixient T S → (⟨0, hT.length_pos⟩ : Fin T.length) ∈ S := by
    intro S hS
    obtain ⟨x, hxS, hsuf⟩ := (isSuffixient_iff T S).mp hS [T[0]'hT.length_pos]
      ((isRightExtension_iff T _).mpr ⟨T[0]'hT.length_pos, h1⟩)
    obtain ⟨p, hp⟩ := hsuf
    have hlast := congrArg List.getLast? hp
    rw [List.getLast?_concat, List.take_add_one, List.getElem?_eq_getElem x.isLt,
      Option.toList_some, List.getLast?_concat] at hlast
    have hx0 : x.val = 0 := (hT.getElem_eq_head_iff x.isLt).mp (Option.some.inj hlast).symm
    have hx_eq : x = ⟨0, hT.length_pos⟩ := Fin.ext hx0
    rwa [← hx_eq]
  have h4 : ∃ i, IsCRunBreak T (T[0]'hT.length_pos) i := by
    let r0 := bwtPos T ⟨0, hT.length_pos⟩
    have hr0c : (bwtRev T)[r0.val]'(by rw [length_bwtRev]; exact r0.isLt) = T[0]'hT.length_pos :=
      getElem_bwtRev_bwtPos T ⟨0, hT.length_pos⟩
    obtain ⟨j, hjne⟩ := hT.exists_bwtRev_ne r0
    obtain ⟨k, hk1, hk2, -, -, hbr, hside⟩ :=
      exists_run_break_between r0.isLt j.isLt hjne.symm
    rw [hr0c] at hside
    exact ⟨k, ⟨⟨hk1, hk2, hbr⟩, hside⟩⟩
  exact ⟨h1, h2, h3, h4⟩

/-- Operative characterization of suffixient sets from **Observation 1** (`main.tex:186`):
`S` is suffixient for a valid text `T` iff `0 ∈ S` and for every non-sentinel `c`-run break `i`
and side `i' ∈ {i - 1, i}` with `(bwtRev T)[i'] = c ≠ T[0]`, the run-break string
`slice T (textPos T i' - lcpRev[i]) (textPos T i' + 1)` suffixes `T.take (x + 1)` for some
`x ∈ S`. -/
theorem isSuffixient_iff_run_breaks {T : List α} (hT : IsValidText T)
    (S : Finset (Fin T.length)) :
    IsSuffixient T S ↔
      (⟨0, hT.length_pos⟩ : Fin T.length) ∈ S ∧
      ∀ (i : ℕ) (hbr : IsRunBreak T i) (i' : Fin T.length),
        (i'.val = i - 1 ∨ i'.val = i) →
        (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt) ≠ T[0]'hT.length_pos →
        ∃ x ∈ S,
          slice T ((textPos T i').val - (lcpRev T)[i]'(by rw [length_lcpRev]; exact hbr.lt_length))
            ((textPos T i').val + 1) <:+ T.take (x.val + 1) := by
  constructor
  · intro hS
    refine ⟨(obs_run_break_sentinel hT).2.2.1 S hS, fun i hbr i' hside hcne ↦ ?_⟩
    have hre := (run_break_slice_isCRightExtension hT hbr hside hcne).2
    exact (isSuffixient_iff T S).mp hS _ ((isRightExtension_iff T _).mpr ⟨_, hre⟩)
  · rintro ⟨h0S, hall⟩
    rw [isSuffixient_iff]
    intro w hw
    obtain ⟨c, hcre⟩ := (isRightExtension_iff T w).mp hw
    by_cases hc : c = T[0]'hT.length_pos
    · subst hc
      have hw' := (obs_run_break_sentinel hT).2.1 w hcre
      subst hw'
      refine ⟨⟨0, hT.length_pos⟩, h0S, ?_⟩
      simp [List.take_one, List.head?_eq_some_head hT.ne_nil, List.head_eq_getElem_zero]
    · obtain ⟨i, hcrb, i', hside, hi'c, -, hwsuf⟩ := obs_run_break_right_ext hT hc hcre
      obtain ⟨x, hxS, hxsuf⟩ := hall i hcrb.isRunBreak i' hside (by rw [hi'c]; exact hc)
      exact ⟨x, hxS, hwsuf.trans hxsuf⟩

end Observation1

/-! ## Optimality of Definition 3 (Supermaximal Extensions & Smallest Suffixient Sets) -/

section Definition3

/-- Finite set of all substrings (infixes) of `T`. -/
noncomputable def allSubstrings (T : List α) : Finset (List α) := by
  classical
  exact (Finset.range (T.length + 1) ×ˢ Finset.range (T.length + 1)).image fun p ↦ slice T p.1 p.2

theorem mem_allSubstrings_iff (T w : List α) : w ∈ allSubstrings T ↔ w <:+: T := by
  classical
  simp only [allSubstrings, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨l, r, -, -, rfl⟩
    exact slice_isInfix T l r
  · intro hinf
    obtain ⟨l, r, hlr, hr, rfl⟩ := isInfix_iff_exists_slice.mp hinf
    exact ⟨l, r, ⟨by omega, by omega⟩, rfl⟩

/-- Finite set of all supermaximal extensions of `T` (Definition 2). -/
noncomputable def supermaximalExtensions (T : List α) : Finset (List α) := by
  classical
  exact (allSubstrings T).filter (IsSupermaximalExtension T)

theorem mem_supermaximalExtensions_iff (T w : List α) :
    w ∈ supermaximalExtensions T ↔ IsSupermaximalExtension T w := by
  classical
  simp only [supermaximalExtensions, Finset.mem_filter, mem_allSubstrings_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨hre, _⟩ := (isSupermaximalExtension_iff T w).mp h
  obtain ⟨c, hcre⟩ := (isRightExtension_iff T w).mp hre
  obtain ⟨_, _, _, hinf⟩ := (isCRightExtension_iff T w c).mp hcre
  exact hinf

/-- Every right-extension of `T` suffixes some supermaximal extension of `T`. -/
theorem exists_supermaximal_of_isRightExtension {T w : List α} (hre : IsRightExtension T w) :
    ∃ w', IsSupermaximalExtension T w' ∧ w <:+ w' := by
  have hlen_le : ∀ v, IsRightExtension T v → v.length ≤ T.length := by
    intro v hv
    obtain ⟨c, hcv⟩ := (isRightExtension_iff T v).mp hv
    obtain ⟨_, _, _, hinf⟩ := (isCRightExtension_iff T v c).mp hcv
    exact hinf.length_le
  suffices ∀ d w, IsRightExtension T w → T.length - w.length ≤ d →
      ∃ w', IsSupermaximalExtension T w' ∧ w <:+ w' from
    this (T.length - w.length) w hre (le_refl _)
  intro d
  induction d with
  | zero =>
    intro w hw hd
    have hwlen : w.length = T.length := by have := hlen_le w hw; omega
    refine ⟨w, (isSupermaximalExtension_iff T w).mpr ⟨hw, fun w' hw' hne hsuf ↦ ?_⟩,
      List.suffix_refl w⟩
    have h1 := hsuf.length_le
    have h2 := hlen_le w' hw'
    obtain ⟨p, hp⟩ := hsuf
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hp; rw [List.length_append] at this; omega)
    rw [hp0, List.nil_append] at hp
    exact hne hp.symm
  | succ d ih =>
    intro w hw hd
    by_cases hsm : IsSupermaximalExtension T w
    · exact ⟨w, hsm, List.suffix_refl w⟩
    · rw [isSupermaximalExtension_iff] at hsm
      simp only [hw, true_and, not_forall, Classical.not_not] at hsm
      obtain ⟨w1, hw1, hne, hsuf⟩ := hsm
      have hlt : w.length < w1.length := by
        have hle := hsuf.length_le
        rcases lt_or_eq_of_le hle with h | heq
        · exact h
        · obtain ⟨p, hp⟩ := hsuf
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length hp; rw [List.length_append] at this; omega)
          rw [hp0, List.nil_append] at hp
          exact absurd hp.symm hne
      obtain ⟨w', hw'sm, hw1suf⟩ := ih w1 hw1 (by have := hlen_le w1 hw1; omega)
      exact ⟨w', hw'sm, hsuf.trans hw1suf⟩

/-- `S` is suffixient iff every supermaximal extension suffixes `T.take (x + 1)` for some
`x ∈ S`. -/
theorem isSuffixient_iff_supermaximal (T : List α) (S : Finset (Fin T.length)) :
    IsSuffixient T S ↔
      ∀ w, IsSupermaximalExtension T w → ∃ x ∈ S, w <:+ T.take (x.val + 1) := by
  constructor
  · intro hS w hw
    exact (isSuffixient_iff T S).mp hS w ((isSupermaximalExtension_iff T w).mp hw).1
  · intro hS
    rw [isSuffixient_iff]
    intro w hw
    obtain ⟨w', hw'sm, hww'⟩ := exists_supermaximal_of_isRightExtension hw
    obtain ⟨x, hxS, hw'x⟩ := hS w' hw'sm
    exact ⟨x, hxS, hww'.trans hw'x⟩

/-- Two distinct supermaximal extensions cannot both suffix the same prefix `T.take (x + 1)`. -/
theorem supermaximal_eq_of_isSuffix_same {T w₁ w₂ : List α} {x : Fin T.length}
    (h1 : IsSupermaximalExtension T w₁) (h2 : IsSupermaximalExtension T w₂)
    (hs1 : w₁ <:+ T.take (x.val + 1)) (hs2 : w₂ <:+ T.take (x.val + 1)) :
    w₁ = w₂ := by
  by_contra hne
  obtain ⟨hl1, heq1⟩ := (isSuffix_take_iff_eq_slice (by omega)).mp hs1
  obtain ⟨hl2, heq2⟩ := (isSuffix_take_iff_eq_slice (by omega)).mp hs2
  obtain ⟨hre1, hmax1⟩ := (isSupermaximalExtension_iff T w₁).mp h1
  obtain ⟨hre2, hmax2⟩ := (isSupermaximalExtension_iff T w₂).mp h2
  rcases le_total w₁.length w₂.length with hle | hle
  · have hs : w₁ <:+ w₂ := by
      rw [← heq1, ← heq2]
      exact slice_isSuffix_slice T (by omega) (by omega) (by omega)
    exact hmax1 w₂ hre2 (Ne.symm hne) hs
  · have hs : w₂ <:+ w₁ := by
      rw [← heq1, ← heq2]
      exact slice_isSuffix_slice T (by omega) (by omega) (by omega)
    exact hmax2 w₁ hre1 hne hs

/-- Every suffixient set has cardinality at least `(supermaximalExtensions T).card`. -/
theorem card_supermaximalExtensions_le_of_isSuffixient {T : List α}
    {S : Finset (Fin T.length)} (hS : IsSuffixient T S) :
    (supermaximalExtensions T).card ≤ S.card := by
  classical
  rcases Nat.eq_zero_or_pos T.length with h0 | hpos
  · have hemp : supermaximalExtensions T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hre := ((isSupermaximalExtension_iff T w).mp
        ((mem_supermaximalExtensions_iff T w).mp hw)).1
      obtain ⟨c, hcre⟩ := (isRightExtension_iff T w).mp hre
      obtain ⟨_, _, heq, hinf⟩ := (isCRightExtension_iff T w c).mp hcre
      have h1 := hinf.length_le
      rw [heq, List.length_append, List.length_singleton] at h1
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hcov : ∀ w ∈ supermaximalExtensions T, ∃ x ∈ S, w <:+ T.take (x.val + 1) :=
      fun w hw ↦ (isSuffixient_iff T S).mp hS w
        ((isSupermaximalExtension_iff T w).mp ((mem_supermaximalExtensions_iff T w).mp hw)).1
    refine Finset.card_le_card_of_injOn
      (f := fun w ↦ if hw : w ∈ supermaximalExtensions T then (hcov w hw).choose else ⟨0, hpos⟩)
      ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe] at hw ⊢
      simp only [hw, ↓reduceDIte]
      exact (hcov w hw).choose_spec.1
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_coe] at hw₁ hw₂
      simp only [hw₁, hw₂, ↓reduceDIte] at heq
      have hs1 := (hcov w₁ hw₁).choose_spec.2
      have hs2 := (hcov w₂ hw₂).choose_spec.2
      rw [heq] at hs1
      exact supermaximal_eq_of_isSuffix_same
        ((mem_supermaximalExtensions_iff T w₁).mp hw₁)
        ((mem_supermaximalExtensions_iff T w₂).mp hw₂) hs1 hs2

private theorem exists_max_of_strictTotalOrder {β : Type*}
    {lt : β → β → Prop} (hsto : IsStrictTotalOrder β lt)
    {A : Finset β} (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ y ∈ A, y ≠ m → lt y m := by
  classical
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Finset.mem_insert_self a ∅, fun y hy hne ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hy
      exact absurd hy hne
    · obtain ⟨m, hm, hmax⟩ := ih hs
      have ham : a ≠ m := fun h ↦ has (h ▸ hm)
      rcases trichotomous_of lt a m with hlt | heq | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hlt
        · exact hmax y hys hne
      · exact absurd heq ham
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact absurd rfl hne
        · rcases eq_or_ne y m with rfl | hym
          · exact hgt
          · exact hsto.trans y m a (hmax y hys hym) hgt

/-- For any strict total order `lt` on `Fin T.length`, `smallestSuffixientSet T lt` is suffixient
and has cardinality equal to `(supermaximalExtensions T).card`. -/
theorem isSuffixient_and_card_smallestSuffixientSet (T : List α)
    {lt : Fin T.length → Fin T.length → Prop}
    (hsto : IsStrictTotalOrder (Fin T.length) lt) :
    IsSuffixient T (smallestSuffixientSet T lt) ∧
      (smallestSuffixientSet T lt).card = (supermaximalExtensions T).card := by
  classical
  have hex_max : ∀ w ∈ supermaximalExtensions T,
      ∃ x : Fin T.length, w <:+ T.take (x.val + 1) ∧
        ∀ y : Fin T.length, w <:+ T.take (y.val + 1) → y ≠ x → lt y x := by
    intro w hw
    have hwsm := (mem_supermaximalExtensions_iff T w).mp hw
    obtain ⟨x₀, -, hx₀⟩ :=
      (isSuffixient_iff T Finset.univ).mp (isSuffixient_univ T) w
        ((isSupermaximalExtension_iff T w).mp hwsm).1
    let A : Finset (Fin T.length) := Finset.univ.filter fun x ↦ w <:+ T.take (x.val + 1)
    have hA : A.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_of_strictTotalOrder hsto hA
    refine ⟨m, (Finset.mem_filter.mp hm).2, fun y hy hne ↦ ?_⟩
    exact hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) hne
  have hsuf : IsSuffixient T (smallestSuffixientSet T lt) := by
    rw [isSuffixient_iff_supermaximal]
    intro w hw
    obtain ⟨x, hx, hmax⟩ := hex_max w ((mem_supermaximalExtensions_iff T w).mpr hw)
    refine ⟨x, (mem_smallestSuffixientSet_iff T lt x).mpr ⟨w, hw, hx, hmax⟩, hx⟩
  have hcard : (smallestSuffixientSet T lt).card = (supermaximalExtensions T).card := by
    symm
    refine Finset.card_bij
      (fun w hw ↦ (hex_max w hw).choose) ?_ ?_ ?_
    · intro w hw
      have hspec := (hex_max w hw).choose_spec
      exact (mem_smallestSuffixientSet_iff T lt _).mpr
        ⟨w, (mem_supermaximalExtensions_iff T w).mp hw, hspec.1, hspec.2⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (hex_max w₁ hw₁).choose_spec.1
      have h2 := (hex_max w₂ hw₂).choose_spec.1
      rw [heq] at h1
      exact supermaximal_eq_of_isSuffix_same
        ((mem_supermaximalExtensions_iff T w₁).mp hw₁)
        ((mem_supermaximalExtensions_iff T w₂).mp hw₂) h1 h2
    · intro x hx
      obtain ⟨w, hwsm, hwx, hmax_x⟩ := (mem_smallestSuffixientSet_iff T lt x).mp hx
      have hwmem : w ∈ supermaximalExtensions T := (mem_supermaximalExtensions_iff T w).mpr hwsm
      refine ⟨w, hwmem, ?_⟩
      set m := (hex_max w hwmem).choose
      have hm_spec := (hex_max w hwmem).choose_spec
      by_contra hne
      have h1 : lt m x := hmax_x m hm_spec.1 hne
      have h2 : lt x m := hm_spec.2 x hwx (Ne.symm hne)
      exact hsto.irrefl m (hsto.trans m x m h1 h2)
  exact ⟨hsuf, hcard⟩

/-- **Optimality of Definition 3** (`main.tex:172–176`): for any strict total order `lt` on
`Fin T.length`, `smallestSuffixientSet T lt` is a suffixient set of minimum cardinality. -/
theorem smallestSuffixientSet_isMinSuffixient (T : List α)
    {lt : Fin T.length → Fin T.length → Prop}
    (hsto : IsStrictTotalOrder (Fin T.length) lt) :
    IsMinSuffixient T (smallestSuffixientSet T lt) := by
  obtain ⟨hsuf, hcard⟩ := isSuffixient_and_card_smallestSuffixientSet T hsto
  exact (isMinSuffixient_iff T _).mpr
    ⟨hsuf, fun S' hS' ↦ hcard.symm ▸ card_supermaximalExtensions_le_of_isSuffixient hS'⟩

/-- A set `S` is a suffixient set of minimum cardinality iff it is suffixient and its cardinality
equals the number of supermaximal extensions of `T`. -/
theorem isMinSuffixient_iff_card_eq_supermaximal (T : List α) (S : Finset (Fin T.length)) :
    IsMinSuffixient T S ↔
      IsSuffixient T S ∧ S.card = (supermaximalExtensions T).card := by
  have hsto : IsStrictTotalOrder (Fin T.length) (· < ·) := inferInstance
  obtain ⟨hsuf_min, hcard_min⟩ := isSuffixient_and_card_smallestSuffixientSet T hsto
  rw [isMinSuffixient_iff]
  constructor
  · rintro ⟨hS, hmin⟩
    have hle1 := hmin _ hsuf_min
    have hle2 := card_supermaximalExtensions_le_of_isSuffixient hS
    exact ⟨hS, by omega⟩
  · rintro ⟨hS, hcard⟩
    exact ⟨hS, fun S' hS' ↦ hcard.symm ▸ card_supermaximalExtensions_le_of_isSuffixient hS'⟩

end Definition3

end Papers.arxiv_2506_08225
