module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Z. Q. Chen, S. Kitaev, X. Lang, A.
   Pyatkin, R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn
   Graphs and BWT", arXiv:2510.22404, https://arxiv.org/abs/2510.22404v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.DeBruijn
public import Mathlib.Data.Multiset.Basic

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $k$-mer Multisets, Compressed Text Representations, and Weight Bounds

This module formalizes Sections 2.1, 2.4 (`k`-mers and `puff`), 2.5 (weights, compression ratios,
and Theorem 2), and 3.5 (list vs. frequency multiset representations) on top of
`PaperLib.Combinatorics.Words.DeBruijn`'s `DeBruijnVertex`:

1. **$k$-mers, `i`-prefixes/suffixes, and `puff`**: canonical `DeBruijnVertex α k` carriers,
   `kmerPrefixI`, `kmerSuffixI`, `kmerPrefix`, `kmerSuffix`, `puffWord`, and `puffMultiset`
   (`\puff(\W)`), matching `List.wordToDeBruijnVertices`.
2. **Weights, compression ratio, and Theorem 2 (`thm:MN`)**: `wordSetWeight`, `kmerMultisetWeight`,
   `compressionRatio`, `IsCompressedTextRep`, the exact weight formula `|M| + k * |W| - 1`, the
   strict upper bound `cr_M(W) < k + 1`, the equivalence between minimizing `weight(W)` and
   minimizing word count `|W|`, and the unified `theorem2_MN`.
3. **List and frequency multiset representations**: `freqRep`/`ofFreqRep` and parallel-list
   `freqRepLists`/`ofFreqRepLists` exact round-trip bijections, the paper's `AA, AT, GC`
   examples, and the Section 3.5 storage comparison (`c = 1` vs. `2 ≤ c ≤ 9`).

## Main declarations

- `Papers.arxiv_2510_22404.kmerPrefixI`, `Papers.arxiv_2510_22404.kmerSuffixI`,
  `Papers.arxiv_2510_22404.kmerPrefix`, `Papers.arxiv_2510_22404.kmerSuffix`,
  `Papers.arxiv_2510_22404.puffWord`, `Papers.arxiv_2510_22404.puffMultiset`
- `Papers.arxiv_2510_22404.wordSetWeight`, `Papers.arxiv_2510_22404.kmerMultisetWeight`,
  `Papers.arxiv_2510_22404.compressionRatio`, `Papers.arxiv_2510_22404.IsCompressedTextRep`
- `Papers.arxiv_2510_22404.wordSetWeight_eq_card_add_mul_sub_one`,
  `Papers.arxiv_2510_22404.compressionRatio_lt_succ`,
  `Papers.arxiv_2510_22404.compressionRatio_upper_eq`,
  `Papers.arxiv_2510_22404.IsCompressedTextRep.compressionRatio_lt_succ`,
  `Papers.arxiv_2510_22404.isMinWeight_iff_isMinCard`,
  `Papers.arxiv_2510_22404.argmin_wordSetWeight_eq_argmin_card`,
  `Papers.arxiv_2510_22404.theorem2_MN`,
  `Papers.arxiv_2510_22404.compressionRatio_eq_of_card_eq_one`,
  `Papers.arxiv_2510_22404.theorem2_witness`
- `Papers.arxiv_2510_22404.freqRep`, `Papers.arxiv_2510_22404.ofFreqRep`,
  `Papers.arxiv_2510_22404.ofFreqRep_freqRep`,
  `Papers.arxiv_2510_22404.freqRepLists`, `Papers.arxiv_2510_22404.ofFreqRepLists`,
  `Papers.arxiv_2510_22404.length_freqRepLists`,
  `Papers.arxiv_2510_22404.nodup_freqRepLists_fst`,
  `Papers.arxiv_2510_22404.ofFreqRepLists_freqRepLists`,
  `Papers.arxiv_2510_22404.freqStorage_lt_listStorage`,
  `Papers.arxiv_2510_22404.wordSetWeight_replicate`,
  `Papers.arxiv_2510_22404.freqStorage_le_wordSetWeight_replicate`,
  `Papers.arxiv_2510_22404.listStorage_lt_freqStorage_of_eq_one`

## Source correspondence

- `compression-final.tex` (`arXiv:2510.22404`):
  - Section 2.1: `freqRep`, `ofFreqRep`, `ofFreqRep_freqRep`,
    `example_mset_freqRep`, `freqRepLists`, `ofFreqRepLists`, `length_freqRepLists`,
    `nodup_freqRepLists_fst`, `ofFreqRepLists_freqRepLists`, `example_mset_freqRepLists`.
  - Section 2.4 (`k`-mers and `puff`): `kmerPrefixI`, `kmerSuffixI`, `kmerPrefix`, `kmerSuffix`,
    `kmerPrefix_eq_kmerPrefixI`, `kmerSuffix_eq_kmerSuffixI`, `puffWord`, `puffMultiset`.
  - Section 2.5 (, Eqs. `\ref{eq:crm}`–`\ref{eq:wNM}`): `wordSetWeight`,
    `kmerMultisetWeight`, `compressionRatio`, `IsCompressedTextRep`,
    `wordSetWeight_eq_card_add_mul_sub_one`, `compressionRatio_lt_succ`,
    `compressionRatio_upper_eq`, `IsCompressedTextRep.compressionRatio_lt_succ`,
    `isMinWeight_iff_isMinCard`, `argmin_wordSetWeight_eq_argmin_card`, `theorem2_MN`,
    `wordSetWeight_eq_of_card_eq_one`, `compressionRatio_eq_of_card_eq_one`,
    `theorem2_witness`.
  - Section 3.5 (List vs Frequency comparison): `freqStorage_lt_listStorage`,
    `wordSetWeight_replicate`, `freqStorage_le_wordSetWeight_replicate`,
    `freqStorage_le_add_of_two_le`, `listStorage_lt_freqStorage_of_eq_one`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_22404

section KmersAndPuff

variable {α : Type*}

/-- The `i`-prefix `\mathrm{pre}_i(w) = w_1 \dots w_i` of a `k`-mer `w` (`i ≤ k`). -/
def kmerPrefixI {k i : ℕ} (hi : i ≤ k) (w : DeBruijnVertex α k) : DeBruijnVertex α i :=
  DeBruijnVertex.mk (w.val.take i) (List.length_take_of_le (by rw [w.length_val]; exact hi))

@[simp, grind =] lemma kmerPrefixI_val {k i : ℕ} (hi : i ≤ k) (w : DeBruijnVertex α k) :
    (kmerPrefixI hi w).val = w.val.take i := rfl

/-- The `i`-suffix `\mathrm{suf}_i(w) = w_{k - i + 1} \dots w_k` of a `k`-mer `w` (`i ≤ k`). -/
def kmerSuffixI {k i : ℕ} (hi : i ≤ k) (w : DeBruijnVertex α k) : DeBruijnVertex α i :=
  DeBruijnVertex.mk (w.val.drop (k - i)) (by simp [w.length_val]; omega)

@[simp, grind =] lemma kmerSuffixI_val {k i : ℕ} (hi : i ≤ k) (w : DeBruijnVertex α k) :
    (kmerSuffixI hi w).val = w.val.drop (k - i) := rfl

/-- The `(k - 1)`-prefix of a `k`-mer `w : DeBruijnVertex α k`. -/
def kmerPrefix {k : ℕ} (w : DeBruijnVertex α k) : DeBruijnVertex α (k - 1) :=
  DeBruijnVertex.mk (w.val.take (k - 1))
    (List.length_take_of_le (by rw [w.length_val]; omega))

@[simp, grind =] lemma kmerPrefix_val {k : ℕ} (w : DeBruijnVertex α k) :
    (kmerPrefix w).val = w.val.take (k - 1) := rfl

/-- The `(k - 1)`-suffix of a `k`-mer `w : DeBruijnVertex α k`. -/
def kmerSuffix {k : ℕ} (w : DeBruijnVertex α k) : DeBruijnVertex α (k - 1) :=
  DeBruijnVertex.mk (w.val.drop 1) (by simp [w.length_val])

@[simp, grind =] lemma kmerSuffix_val {k : ℕ} (w : DeBruijnVertex α k) :
    (kmerSuffix w).val = w.val.drop 1 := rfl

/-- The `(k - 1)`-prefix `kmerPrefix w` agrees definitionally with `kmerPrefixI` at `i = k - 1`. -/
lemma kmerPrefix_eq_kmerPrefixI {k : ℕ} (w : DeBruijnVertex α k) :
    kmerPrefix w = kmerPrefixI (Nat.sub_le k 1) w := rfl

/-- For `1 ≤ k`, the `(k - 1)`-suffix `kmerSuffix w` equals `kmerSuffixI` at `i = k - 1`. -/
lemma kmerSuffix_eq_kmerSuffixI {k : ℕ} (hk : 1 ≤ k) (w : DeBruijnVertex α k) :
    kmerSuffix w = kmerSuffixI (Nat.sub_le k 1) w := by
  ext1; simp [show k - (k - 1) = 1 by omega]

/-- A `k`-mer (`1 ≤ k`) is determined by its `(k - 1)`-prefix and its final letter. -/
lemma kmer_eq_prefix_append_drop {k : ℕ} (_hk : 1 ≤ k) (w : DeBruijnVertex α k) :
    w.val = (kmerPrefix w).val ++ w.val.drop (k - 1) := by
  simp [List.take_append_drop]

/-- The final letter of `w.val` has length `1` (`1 ≤ k`). -/
lemma length_drop_sub_one {k : ℕ} (_hk : 1 ≤ k) (w : DeBruijnVertex α k) :
    (w.val.drop (k - 1)).length = 1 := by
  simp [w.length_val]; omega

/-- The multiset `puff(w)` of all contiguous `k`-mers in a word `w : List α` (empty if
`w.length < k`). -/
def puffWord (k : ℕ) (w : List α) : Multiset (DeBruijnVertex α k) :=
  if hk : k ≤ w.length then
    Multiset.ofList <|
      (List.range (w.length - k + 1)).attach.map fun ⟨i, hi⟩ ↦
        DeBruijnVertex.mk ((w.drop i).take k)
          (List.length_take_of_le (by
            have hi' := List.mem_range.mp hi
            rw [List.length_drop]; omega))
  else 0

lemma puffWord_def (k : ℕ) (w : List α) :
    puffWord k w =
      if hk : k ≤ w.length then
        Multiset.ofList <|
          (List.range (w.length - k + 1)).attach.map fun ⟨i, hi⟩ ↦
            DeBruijnVertex.mk ((w.drop i).take k)
              (List.length_take_of_le (by
                have hi' := List.mem_range.mp hi
                rw [List.length_drop]; omega))
      else 0 := rfl

/-- When `w.length < k`, `puffWord k w = 0`. -/
@[simp] lemma puffWord_of_lt {k : ℕ} {w : List α} (hw : w.length < k) :
    puffWord k w = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd hw (Nat.not_lt_of_ge h)

/-- When `w.length = k + m`, `puffWord k w` equals
`Multiset.ofList (List.wordToDeBruijnVertices w hw)`. -/
lemma puffWord_eq_wordToDeBruijnVertices {k m : ℕ} {w : List α} (hw : w.length = k + m) :
    puffWord k w = Multiset.ofList (List.wordToDeBruijnVertices w hw) := by
  have hk : k ≤ w.length := by omega
  have hlen : w.length - k + 1 = m + 1 := by omega
  rw [puffWord, dite_eq_left hk]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro j hj1 hj2
  ext1
  simp

/-- Cardinality of `puffWord k w` when `k ≤ w.length` equals `w.length - k + 1`. -/
@[simp] lemma card_puffWord_of_le {k : ℕ} {w : List α} (hw : k ≤ w.length) :
    (puffWord k w).card = w.length - k + 1 := by
  rw [puffWord, dite_eq_left hw, Multiset.coe_card, List.length_map,
    List.length_attach, List.length_range]

/-- The `k`-mer multiset represented by a multiset of words `W`, `puff(W) = ∑ w ∈ W, puff(w)`. -/
def puffMultiset (k : ℕ) (W : Multiset (List α)) : Multiset (DeBruijnVertex α k) :=
  (W.map (puffWord k)).sum

lemma puffMultiset_def (k : ℕ) (W : Multiset (List α)) :
    puffMultiset k W = (W.map (puffWord k)).sum := rfl

@[simp] lemma puffMultiset_zero (k : ℕ) : puffMultiset k (0 : Multiset (List α)) = 0 := by
  simp [puffMultiset]

@[simp] lemma puffMultiset_singleton (k : ℕ) (w : List α) :
    puffMultiset k ({w} : Multiset (List α)) = puffWord k w := by
  simp [puffMultiset]

@[simp] lemma puffMultiset_add (k : ℕ) (W₁ W₂ : Multiset (List α)) :
    puffMultiset k (W₁ + W₂) = puffMultiset k W₁ + puffMultiset k W₂ := by
  simp [puffMultiset]

/-- Filtering out words shorter than `k` leaves `puffMultiset k W` unchanged. -/
@[simp] lemma puffMultiset_filter_ge (k : ℕ) (W : Multiset (List α)) :
    puffMultiset k (W.filter (k ≤ ·.length)) = puffMultiset k W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    by_cases hw : k ≤ w.length
    · rw [Multiset.filter_cons_of_pos W hw, ← Multiset.singleton_add w (W.filter _),
        ← Multiset.singleton_add w W]
      simp only [puffMultiset_add, puffMultiset_singleton]
      exact congrArg (puffWord k w + ·) ih
    · have hlt : w.length < k := Nat.lt_of_not_le hw
      rw [Multiset.filter_cons_of_neg W hw, ← Multiset.singleton_add w W]
      simp only [puffMultiset_add, puffMultiset_singleton, puffWord_of_lt hlt, zero_add]
      exact ih

/-- Cardinality of `puffMultiset k W` when `1 ≤ k` and every word in `W` has length `≥ k`. -/
lemma card_puffMultiset_of_ge {k : ℕ} (hk : 1 ≤ k) {W : Multiset (List α)}
    (hge : ∀ w ∈ W, k ≤ w.length) :
    (puffMultiset k W).card + (k - 1) * W.card = (W.map List.length).sum := by
  induction W using Multiset.induction_on with
  | empty => simp [puffMultiset]
  | cons w W ih =>
    have hw : k ≤ w.length := hge w (Multiset.mem_cons_self w W)
    have hW : ∀ u ∈ W, k ≤ u.length := fun u hu ↦ hge u (Multiset.mem_cons_of_mem hu)
    have ih' := ih hW
    rw [← Multiset.singleton_add w W]
    simp only [puffMultiset_add, puffMultiset_singleton, Multiset.card_add,
      Multiset.card_singleton, card_puffWord_of_le hw, Multiset.map_add, Multiset.map_singleton,
      Multiset.sum_add, Multiset.sum_singleton]
    rcases k with _ | k'
    · omega
    · simp only [Nat.add_sub_cancel] at ih' ⊢
      have hmul : k' * (1 + W.card) = k' + k' * W.card := by ring
      omega

end KmersAndPuff

section WeightAndTheorem2

variable {α : Type*}

/-- Total length of a word multiset `W` including `|W| - 1` separators:
`∑ w ∈ W, |w| + (|W| - 1)` (returning `0` when `W = 0`). -/
def wordSetWeight (W : Multiset (List α)) : ℕ :=
  (W.map List.length).sum + (W.card - 1)

lemma wordSetWeight_def (W : Multiset (List α)) :
    wordSetWeight W = (W.map List.length).sum + (W.card - 1) := rfl

@[simp] lemma wordSetWeight_zero : wordSetWeight (0 : Multiset (List α)) = 0 := rfl

/-- Total length of a `k`-mer multiset `M` including `|M| - 1` separators. -/
def kmerMultisetWeight {k : ℕ} (M : Multiset (DeBruijnVertex α k)) : ℕ :=
  wordSetWeight (M.map DeBruijnVertex.val)

lemma kmerMultisetWeight_def {k : ℕ} (M : Multiset (DeBruijnVertex α k)) :
    kmerMultisetWeight M = wordSetWeight (M.map DeBruijnVertex.val) := rfl

/-- Exact weight formula for a `k`-mer multiset `M`: `(k + 1) * |M| - 1` when `M ≠ 0`. -/
theorem kmerMultisetWeight_eq {k : ℕ} {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) :
    kmerMultisetWeight M = (k + 1) * M.card - 1 := by
  have hsum : ((M.map DeBruijnVertex.val).map List.length).sum = k * M.card := by
    rw [Multiset.map_map]
    have hconst : (M.map (List.length ∘ DeBruijnVertex.val)) = Multiset.replicate M.card k := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp, fun x hx ↦ ?_⟩
      obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
      exact w.length_val
    rw [hconst]
    simp [mul_comm]
  have hpos : 1 ≤ M.card := Multiset.card_pos.mpr hM
  rw [kmerMultisetWeight_def, wordSetWeight_def, hsum, Multiset.card_map, Nat.add_one_mul]
  omega

/-- **Equation `\ref{eq:wNM}`**: For `1 ≤ k` and a word multiset `W` whose words all have length
`≥ k` with `puff(W) = M`, `weight(W) = |M| + k * |W| - 1` whenever `W ≠ 0`. -/
theorem wordSetWeight_eq_card_add_mul_sub_one {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} {W : Multiset (List α)} (hW : W ≠ 0)
    (hpuff : puffMultiset k W = M) (hge : ∀ w ∈ W, k ≤ w.length) :
    wordSetWeight W = M.card + k * W.card - 1 := by
  have hcard := card_puffMultiset_of_ge hk hge
  rw [hpuff] at hcard
  have hpos : 1 ≤ W.card := Multiset.card_pos.mpr hW
  rw [wordSetWeight_def, ← hcard]
  rcases k with _ | k'
  · omega
  · simp only [Nat.add_sub_cancel] at hcard ⊢
    have hmul : (k' + 1) * W.card = k' * W.card + W.card := Nat.add_one_mul k' W.card
    omega

/-- Compression ratio `cr_M(W) = weight(M) / weight(W)` as a rational number
(Eq. `\ref{eq:crm}`). -/
def compressionRatio {k : ℕ} (M : Multiset (DeBruijnVertex α k))
    (W : Multiset (List α)) : ℚ :=
  (kmerMultisetWeight M : ℚ) / (wordSetWeight W : ℚ)

lemma compressionRatio_def {k : ℕ} (M : Multiset (DeBruijnVertex α k))
    (W : Multiset (List α)) :
    compressionRatio M W = (kmerMultisetWeight M : ℚ) / (wordSetWeight W : ℚ) := rfl

/-- Predicate: `W` is a compressed text representation of `M` (`puff(W) = M` and
`weight(W) < weight(M)`). -/
def IsCompressedTextRep {k : ℕ} (M : Multiset (DeBruijnVertex α k))
    (W : Multiset (List α)) : Prop :=
  puffMultiset k W = M ∧ wordSetWeight W < kmerMultisetWeight M

lemma isCompressedTextRep_def {k : ℕ} (M : Multiset (DeBruijnVertex α k))
    (W : Multiset (List α)) :
    IsCompressedTextRep M W =
      (puffMultiset k W = M ∧ wordSetWeight W < kmerMultisetWeight M) := rfl

/-- Filtering `W` to words of length `≥ k` can only decrease `wordSetWeight`. -/
lemma wordSetWeight_filter_ge_le (k : ℕ) (W : Multiset (List α)) :
    wordSetWeight (W.filter (k ≤ ·.length)) ≤ wordSetWeight W := by
  let W' := W.filter (k ≤ ·.length)
  have hle : W' ≤ W := Multiset.filter_le _ W
  have hsum : (W'.map List.length).sum ≤ (W.map List.length).sum := by
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
    conv_rhs => rw [hR]
    simp only [Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hcard : W'.card ≤ W.card := Multiset.card_le_card hle
  dsimp only [W'] at hsum hcard
  simp only [wordSetWeight_def]
  omega

/-- Filtering out a word of length `< k` strictly decreases `wordSetWeight` when `W` also contains
a word of length `≥ k`. -/
lemma wordSetWeight_filter_ge_lt_of_exists_lt {k : ℕ} (_hk : 1 ≤ k) {W : Multiset (List α)}
    (hshort : ∃ w ∈ W, w.length < k) (hnonempty_ge : ∃ w ∈ W, k ≤ w.length) :
    wordSetWeight (W.filter (k ≤ ·.length)) < wordSetWeight W := by
  let W' := W.filter (k ≤ ·.length)
  let R := W.filter (fun w ↦ ¬ (k ≤ w.length))
  have hsplit : W = W' + R := (Multiset.filter_add_not (k ≤ ·.length) W).symm
  obtain ⟨w₁, hw₁, hw₁_lt⟩ := hshort
  obtain ⟨w₂, hw₂, hw₂_ge⟩ := hnonempty_ge
  have hW'_pos : 1 ≤ W'.card := Multiset.card_pos.mpr
    (Multiset.card_pos.mp (Multiset.card_pos_iff_exists_mem.mpr
      ⟨w₂, Multiset.mem_filter.mpr ⟨hw₂, hw₂_ge⟩⟩))
  have hR_pos : 1 ≤ R.card := Multiset.card_pos.mpr
    (Multiset.card_pos.mp (Multiset.card_pos_iff_exists_mem.mpr
      ⟨w₁, Multiset.mem_filter.mpr ⟨hw₁, Nat.not_le_of_gt hw₁_lt⟩⟩))
  change wordSetWeight W' < wordSetWeight W
  rw [wordSetWeight_def, wordSetWeight_def]
  conv_rhs => rw [hsplit, Multiset.map_add, Multiset.sum_add, Multiset.card_add]
  omega

/-- If `1 ≤ k`, `M ≠ 0`, and `puff(W) = M`, then `|M| + k - 1 ≤ weight(W)`. -/
theorem card_add_sub_one_le_wordSetWeight {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) {W : Multiset (List α)}
    (hpuff : puffMultiset k W = M) :
    M.card + k - 1 ≤ wordSetWeight W := by
  let W' := W.filter (k ≤ ·.length)
  have hpuff' : puffMultiset k W' = M := by simpa [W'] using hpuff
  have hW'_ne : W' ≠ 0 := by
    intro h0
    rw [h0, puffMultiset_zero] at hpuff'
    exact hM hpuff'.symm
  have hge' : ∀ w ∈ W', k ≤ w.length := fun w hw ↦ (Multiset.mem_filter.mp hw).2
  have hw' := wordSetWeight_eq_card_add_mul_sub_one hk hW'_ne hpuff' hge'
  have hcard' : 1 ≤ W'.card := Multiset.card_pos.mpr hW'_ne
  have hle_wt : wordSetWeight W' ≤ wordSetWeight W := wordSetWeight_filter_ge_le k W
  rw [hw'] at hle_wt
  have hmul : k ≤ k * W'.card := Nat.le_mul_of_pos_right k hcard'
  omega

/-- **Theorem 2 (`thm:MN`), Part 1**: For `1 ≤ k`, `M ≠ 0`, and any `W` with `puff(W) = M`,
`cr_M(W) ≤ ((k + 1)|M| - 1) / (|M| + k - 1) = k + 1 - k^2 / (|M| + k - 1) < k + 1`. -/
theorem compressionRatio_lt_succ {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) {W : Multiset (List α)}
    (hpuff : puffMultiset k W = M) :
    compressionRatio M W ≤
      (((k + 1) * M.card - 1 : ℕ) : ℚ) / ((M.card + k - 1 : ℕ) : ℚ) ∧
      compressionRatio M W < (k + 1 : ℚ) := by
  have hM_pos : 1 ≤ M.card := Multiset.card_pos.mpr hM
  have hden_pos : 0 < M.card + k - 1 := by omega
  have hwt_lb : M.card + k - 1 ≤ wordSetWeight W :=
    card_add_sub_one_le_wordSetWeight hk hM hpuff
  have hkwt : kmerMultisetWeight M = (k + 1) * M.card - 1 := kmerMultisetWeight_eq hM
  have hbound : compressionRatio M W ≤
      (((k + 1) * M.card - 1 : ℕ) : ℚ) / ((M.card + k - 1 : ℕ) : ℚ) := by
    rw [compressionRatio_def, hkwt]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hden_pos) ?_
    exact_mod_cast hwt_lb
  refine ⟨hbound, lt_of_le_of_lt hbound ?_⟩
  have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hm_q : (1 : ℚ) ≤ (M.card : ℚ) := by exact_mod_cast hM_pos
  have hden_q : (0 : ℚ) < (M.card : ℚ) + (k : ℚ) - 1 := by linarith
  have hcast_num : (((k + 1) * M.card - 1 : ℕ) : ℚ) = ((k : ℚ) + 1) * (M.card : ℚ) - 1 := by
    have h1 : 1 ≤ (k + 1) * M.card := by nlinarith
    rw [Nat.cast_sub h1]; push_cast; ring
  have hcast_den : ((M.card + k - 1 : ℕ) : ℚ) = (M.card : ℚ) + (k : ℚ) - 1 := by
    have h1 : 1 ≤ M.card + k := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hcast_num, hcast_den, div_lt_iff₀ hden_q]
  nlinarith

/-- Exact algebraic identity in Equation `\ref{eq:crm}`–`\ref{thm:MN}`: for `1 ≤ k` and `M ≠ 0`,
`((k + 1)|M| - 1) / (|M| + k - 1) = k + 1 - k^2 / (|M| + k - 1)`. -/
theorem compressionRatio_upper_eq {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) :
    (((k + 1) * M.card - 1 : ℕ) : ℚ) / ((M.card + k - 1 : ℕ) : ℚ) =
      (k + 1 : ℚ) - (k : ℚ) ^ 2 / ((M.card + k - 1 : ℕ) : ℚ) := by
  have hM_pos : 1 ≤ M.card := Multiset.card_pos.mpr hM
  have h1 : 1 ≤ (k + 1) * M.card := by nlinarith
  have h2 : 1 ≤ M.card + k := by omega
  have hden : ((M.card : ℚ) + (k : ℚ) - 1) ≠ 0 := by
    have hm_q : (1 : ℚ) ≤ (M.card : ℚ) := by exact_mod_cast hM_pos
    have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  field_simp
  ring

/-- **Theorem 2 (`thm:MN`), Part 1 (compressed representation form)**: Every compressed text
representation `W` of `M` (`1 ≤ k`) satisfies `cr_M(W) < k + 1`. -/
theorem IsCompressedTextRep.compressionRatio_lt_succ {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} {W : Multiset (List α)}
    (hW : IsCompressedTextRep M W) : compressionRatio M W < (k + 1 : ℚ) := by
  have hM : M ≠ 0 := by
    rintro rfl
    exact Nat.not_lt_zero _ hW.2
  exact (Papers.arxiv_2510_22404.compressionRatio_lt_succ hk hM hW.1).2

/-- **Theorem 2 (`thm:MN`), Part 2**: Among all text representations `W` with `puff(W) = M`
(`1 ≤ k`, `M ≠ 0`), minimizing `weight(W)` is equivalent to minimizing word count `|W|`. -/
theorem isMinWeight_iff_isMinCard {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) {W : Multiset (List α)}
    (hpuff : puffMultiset k W = M) :
    (∀ W', puffMultiset k W' = M → wordSetWeight W ≤ wordSetWeight W') ↔
      (∀ W', puffMultiset k W' = M → W.card ≤ W'.card) := by
  have hge_of_min_wt :
      (∀ W', puffMultiset k W' = M → wordSetWeight W ≤ wordSetWeight W') →
        ∀ w ∈ W, k ≤ w.length := by
    intro hmin w hw
    by_contra hlt
    push Not at hlt
    let W' := W.filter (k ≤ ·.length)
    have hpuff' : puffMultiset k W' = M := by simpa [W'] using hpuff
    have hW'_ne : W' ≠ 0 := by
      intro h0; rw [h0, puffMultiset_zero] at hpuff'; exact hM hpuff'.symm
    obtain ⟨w₂, hw₂⟩ := Multiset.exists_mem_of_ne_zero hW'_ne
    have hlt_wt := wordSetWeight_filter_ge_lt_of_exists_lt hk ⟨w, hw, hlt⟩
      ⟨w₂, (Multiset.mem_filter.mp hw₂).1, (Multiset.mem_filter.mp hw₂).2⟩
    exact (lt_irrefl _ (lt_of_le_of_lt (hmin W' hpuff') hlt_wt))
  have hge_of_min_card :
      (∀ W', puffMultiset k W' = M → W.card ≤ W'.card) →
        ∀ w ∈ W, k ≤ w.length := by
    intro hmin w hw
    by_contra hlt
    push Not at hlt
    let W' := W.filter (k ≤ ·.length)
    have hpuff' : puffMultiset k W' = M := by simpa [W'] using hpuff
    have hsplit : W = W' + W.filter (fun u ↦ ¬ (k ≤ u.length)) :=
      (Multiset.filter_add_not (k ≤ ·.length) W).symm
    have hR_pos : 0 < (W.filter (fun u ↦ ¬ (k ≤ u.length))).card :=
      Multiset.card_pos_iff_exists_mem.mpr
        ⟨w, Multiset.mem_filter.mpr ⟨hw, Nat.not_le_of_gt hlt⟩⟩
    have hcard_lt : W'.card < W.card := by
      conv_rhs => rw [hsplit, Multiset.card_add]
      omega
    exact absurd (hmin W' hpuff') (Nat.not_le_of_gt hcard_lt)
  constructor
  · intro hmin W' hpuff'
    have hgeW := hge_of_min_wt hmin
    have hW_ne : W ≠ 0 := by
      intro h0; rw [h0, puffMultiset_zero] at hpuff; exact hM hpuff.symm
    let W'' := W'.filter (k ≤ ·.length)
    have hpuff'' : puffMultiset k W'' = M := by simpa [W''] using hpuff'
    have hW''_ne : W'' ≠ 0 := by
      intro h0; rw [h0, puffMultiset_zero] at hpuff''; exact hM hpuff''.symm
    have hge'' : ∀ u ∈ W'', k ≤ u.length := fun u hu ↦ (Multiset.mem_filter.mp hu).2
    have hwtW := wordSetWeight_eq_card_add_mul_sub_one hk hW_ne hpuff hgeW
    have hwt'' := wordSetWeight_eq_card_add_mul_sub_one hk hW''_ne hpuff'' hge''
    have hle_wt := hmin W'' hpuff''
    rw [hwtW, hwt''] at hle_wt
    have hcard'' : W''.card ≤ W'.card := Multiset.card_le_card (Multiset.filter_le _ W')
    have h1 : 1 ≤ M.card + k * W.card := by
      have := Multiset.card_pos.mpr hM; omega
    have h2 : 1 ≤ M.card + k * W''.card := by
      have := Multiset.card_pos.mpr hM; omega
    have hmul_le : k * W.card ≤ k * W''.card := by omega
    have hWW'' : W.card ≤ W''.card := Nat.le_of_mul_le_mul_left hmul_le hk
    exact hWW''.trans hcard''
  · intro hmin W' hpuff'
    have hgeW := hge_of_min_card hmin
    have hW_ne : W ≠ 0 := by
      intro h0; rw [h0, puffMultiset_zero] at hpuff; exact hM hpuff.symm
    let W'' := W'.filter (k ≤ ·.length)
    have hpuff'' : puffMultiset k W'' = M := by simpa [W''] using hpuff'
    have hW''_ne : W'' ≠ 0 := by
      intro h0; rw [h0, puffMultiset_zero] at hpuff''; exact hM hpuff''.symm
    have hge'' : ∀ u ∈ W'', k ≤ u.length := fun u hu ↦ (Multiset.mem_filter.mp hu).2
    have hwtW := wordSetWeight_eq_card_add_mul_sub_one hk hW_ne hpuff hgeW
    have hwt'' := wordSetWeight_eq_card_add_mul_sub_one hk hW''_ne hpuff'' hge''
    have hle_card := hmin W'' hpuff''
    have hle_wt : wordSetWeight W'' ≤ wordSetWeight W' := wordSetWeight_filter_ge_le k W'
    have hmul_le : k * W.card ≤ k * W''.card := Nat.mul_le_mul_left k hle_card
    have hwt_le : wordSetWeight W ≤ wordSetWeight W'' := by
      rw [hwtW, hwt'']
      omega
    exact hwt_le.trans hle_wt

/-- **Equation `\ref{eq:minW}`**: The set of weight-minimizing representations `W` with
`puff(W) = M` equals the set of cardinality-minimizing representations `W` with `puff(W) = M`. -/
theorem argmin_wordSetWeight_eq_argmin_card {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) :
    { W : Multiset (List α) | puffMultiset k W = M ∧
        ∀ W', puffMultiset k W' = M → wordSetWeight W ≤ wordSetWeight W' } =
      { W : Multiset (List α) | puffMultiset k W = M ∧
        ∀ W', puffMultiset k W' = M → W.card ≤ W'.card } := by
  ext W
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  exact fun hpuff ↦ isMinWeight_iff_isMinCard hk hM hpuff

/-- **Theorem 2 (`thm:MN`)**: For `1 ≤ k` and a nonempty `k`-mer multiset `M`, every
compressed text representation `W` of `M` satisfies `cr_M(W) < k + 1`, and the set of
weight-minimizing representations `W` with `puff(W) = M` equals the set of
cardinality-minimizing representations `W` with `puff(W) = M`. -/
theorem theorem2_MN {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) :
    (∀ W : Multiset (List α), IsCompressedTextRep M W →
      compressionRatio M W < (k + 1 : ℚ)) ∧
      { W : Multiset (List α) | puffMultiset k W = M ∧
          ∀ W', puffMultiset k W' = M → wordSetWeight W ≤ wordSetWeight W' } =
        { W : Multiset (List α) | puffMultiset k W = M ∧
          ∀ W', puffMultiset k W' = M → W.card ≤ W'.card } :=
  ⟨fun _ hW ↦ hW.compressionRatio_lt_succ hk, argmin_wordSetWeight_eq_argmin_card hk hM⟩

/-- When `|W| = 1`, `puff(W) = M`, and every word in `W` has length `≥ k` (`1 ≤ k`),
`weight(W) = |M| + k - 1`. -/
theorem wordSetWeight_eq_of_card_eq_one {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} {W : Multiset (List α)}
    (hcard : W.card = 1) (hpuff : puffMultiset k W = M)
    (hge : ∀ w ∈ W, k ≤ w.length) :
    wordSetWeight W = M.card + k - 1 := by
  have hW : W ≠ 0 := Multiset.card_pos.mp (by omega)
  rw [wordSetWeight_eq_card_add_mul_sub_one hk hW hpuff hge, hcard, mul_one]

/-- Exact compression ratio identity when `|W| = 1` (`1 ≤ k`, `∀ w ∈ W, k ≤ w.length`,
`puff(W) = M`): `cr_M(W) = k + 1 - k^2 / (|M| + k - 1)`. -/
theorem compressionRatio_eq_of_card_eq_one {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} {W : Multiset (List α)}
    (hcard : W.card = 1) (hpuff : puffMultiset k W = M)
    (hge : ∀ w ∈ W, k ≤ w.length) :
    compressionRatio M W =
      (k + 1 : ℚ) - (k : ℚ) ^ 2 / ((M.card + k - 1 : ℕ) : ℚ) := by
  obtain ⟨w, rfl⟩ := Multiset.card_eq_one.mp hcard
  have hw : k ≤ w.length := hge w (Multiset.mem_singleton_self w)
  have hM_card : M.card = w.length - k + 1 := by
    rw [← hpuff, puffMultiset_singleton, card_puffWord_of_le hw]
  have hM : M ≠ 0 := Multiset.card_pos.mp (by omega)
  have hwt : wordSetWeight ({w} : Multiset (List α)) = M.card + k - 1 :=
    wordSetWeight_eq_of_card_eq_one hk hcard hpuff hge
  have hkwt : kmerMultisetWeight M = (k + 1) * M.card - 1 := kmerMultisetWeight_eq hM
  have h1 : 1 ≤ (k + 1) * M.card := by nlinarith
  have h2 : 1 ≤ M.card + k := by omega
  have hden : ((M.card : ℚ) + (k : ℚ) - 1) ≠ 0 := by
    have hm_q : (1 : ℚ) ≤ (M.card : ℚ) := by exact_mod_cast (by omega : 1 ≤ M.card)
    have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  rw [compressionRatio_def, hkwt, hwt, Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  field_simp
  ring

/-- Concrete Theorem 2 (`thm:MN`) witness on the Figure 1 `4`-mer multiset
`M = ⟦ATAC, ATCA, ATGA, ATGC, CATC, TCAT, TGCT⟧` (`|M| = 7`) and compressed text representation
`W = ⟦ATAC, CATCAT, ATGA, ATGCT⟧` (`|W| = 4`), together with the Section 2.5 worked example
`W_ex = ⟦ATGC, ACGA, ACGTA⟧` of weight `15`. -/
theorem theorem2_witness :
    let mk4 : Char → Char → Char → Char → DeBruijnVertex Char 4 :=
      fun a b c d ↦ DeBruijnVertex.mk [a, b, c, d] rfl
    let M : Multiset (DeBruijnVertex Char 4) :=
      {mk4 'A' 'T' 'A' 'C', mk4 'A' 'T' 'C' 'A', mk4 'A' 'T' 'G' 'A',
       mk4 'A' 'T' 'G' 'C', mk4 'C' 'A' 'T' 'C', mk4 'T' 'C' 'A' 'T',
       mk4 'T' 'G' 'C' 'T'}
    let W : Multiset (List Char) :=
      {"ATAC".toList, "CATCAT".toList, "ATGA".toList, "ATGCT".toList}
    let W_ex : Multiset (List Char) :=
      {"ATGC".toList, "ACGA".toList, "ACGTA".toList}
    IsCompressedTextRep M W ∧
      wordSetWeight W = M.card + 4 * W.card - 1 ∧
      compressionRatio M W < (4 + 1 : ℚ) ∧
      wordSetWeight W_ex = 15 := by
  intro mk4 M W W_ex
  have hpuff_eval : puffMultiset 4 W =
      Multiset.ofList
        [mk4 'A' 'T' 'A' 'C', mk4 'C' 'A' 'T' 'C', mk4 'A' 'T' 'C' 'A',
         mk4 'T' 'C' 'A' 'T', mk4 'A' 'T' 'G' 'A', mk4 'A' 'T' 'G' 'C',
         mk4 'T' 'G' 'C' 'T'] := rfl
  have hpuff : puffMultiset 4 W = M :=
    hpuff_eval.trans (Multiset.coe_eq_coe.mpr (by decide))
  have hwtW : wordSetWeight W = 22 := rfl
  have hwtM : kmerMultisetWeight M = 34 := rfl
  have hcardM : M.card = 7 := rfl
  have hcardW : W.card = 4 := rfl
  have hwtEx : wordSetWeight W_ex = 15 := rfl
  refine ⟨⟨hpuff, by omega⟩, by omega, ?_, hwtEx⟩
  rw [compressionRatio_def, hwtM, hwtW]
  norm_num

end WeightAndTheorem2

section ListVsFrequency

variable {α : Type*} [DecidableEq α]

/-- Canonical frequency representation of a multiset `M`: a `Finset` of pairs `(x, c)` recording
each distinct element `x ∈ M` with its positive multiplicity `c = M.count x`. -/
def freqRep (M : Multiset α) : Finset (α × ℕ) :=
  M.toFinset.map ⟨fun x ↦ (x, M.count x), fun _ _ h ↦ (Prod.mk.inj h).1⟩

lemma freqRep_def (M : Multiset α) :
    freqRep M =
      M.toFinset.map ⟨fun x ↦ (x, M.count x), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := rfl

/-- Reconstruct a multiset from a finite set of `(element, multiplicity)` pairs. -/
def ofFreqRep (F : Finset (α × ℕ)) : Multiset α :=
  (F.val.map fun p ↦ Multiset.replicate p.2 p.1).sum

omit [DecidableEq α] in
lemma ofFreqRep_def (F : Finset (α × ℕ)) :
    ofFreqRep F = (F.val.map fun p ↦ Multiset.replicate p.2 p.1).sum := rfl

/-- Every `x ∈ M` appears in `freqRep M` with exact positive multiplicity `M.count x`. -/
theorem mem_freqRep_iff (M : Multiset α) (p : α × ℕ) :
    p ∈ freqRep M ↔ p.1 ∈ M ∧ p.2 = M.count p.1 := by
  simp only [freqRep, Finset.mem_map, Multiset.mem_toFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx1, hx2⟩; exact ⟨p.1, hx1, Prod.ext rfl hx2.symm⟩

private lemma count_sum_replicate_map {s : Multiset α} (hs : s.Nodup) (f : α → ℕ) (x : α) :
    Multiset.count x (s.map fun y ↦ Multiset.replicate (f y) y).sum =
      if x ∈ s then f x else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.nodup_cons] at hs
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_add, Multiset.count_replicate,
      ih hs.2, Multiset.mem_cons]
    by_cases hxy : x = y
    · subst hxy
      simp [hs.1]
    · simp [hxy, Ne.symm hxy]

/-- Exact lossless reconstruction of a multiset from its frequency representation. -/
@[simp] theorem ofFreqRep_freqRep (M : Multiset α) : ofFreqRep (freqRep M) = M := by
  ext x
  rw [ofFreqRep, freqRep, Finset.map_val, Multiset.map_map]
  have hfn :
      ((fun p : α × ℕ ↦ Multiset.replicate p.2 p.1) ∘
        (⟨fun y ↦ (y, M.count y), fun _ _ h ↦ (Prod.mk.inj h).1⟩ : α ↪ α × ℕ)) =
      fun y ↦ Multiset.replicate (M.count y) y := rfl
  rw [hfn, count_sum_replicate_map M.toFinset.nodup (fun y ↦ M.count y) x]
  simp only [Finset.mem_val, Multiset.mem_toFinset]
  by_cases hx : x ∈ M
  · simp [hx]
  · simp [hx]

/-- Example from Section 2.1:
`⟦"AA", "AT", "GC", "AA", "AA", "GC"⟧` has counts `AA:3, AT:1, GC:2`. -/
theorem example_mset_freqRep :
    let M : Multiset String := {"AA", "AT", "GC", "AA", "AA", "GC"}
    ("AA", 3) ∈ freqRep M ∧ ("AT", 1) ∈ freqRep M ∧ ("GC", 2) ∈ freqRep M ∧
      ofFreqRep (freqRep M) = M := by
  refine ⟨?_, ?_, ?_, ofFreqRep_freqRep _⟩ <;> decide

/-- Parallel-list frequency representation of a multiset `M`: `(elems, counts)` where `elems`
lists the distinct elements of `M` and `counts` lists their corresponding multiplicities. -/
noncomputable def freqRepLists (M : Multiset α) : List α × List ℕ :=
  let elems := M.toFinset.toList
  (elems, elems.map (M.count ·))

lemma freqRepLists_def (M : Multiset α) :
    freqRepLists M =
      let elems := M.toFinset.toList
      (elems, elems.map (M.count ·)) := rfl

/-- Reconstruct a multiset from parallel lists `elems` of elements and `counts` of
multiplicities. -/
def ofFreqRepLists (elems : List α) (counts : List ℕ) : Multiset α :=
  ((elems.zip counts).map fun p ↦ Multiset.replicate p.2 p.1).sum

omit [DecidableEq α] in
lemma ofFreqRepLists_def (elems : List α) (counts : List ℕ) :
    ofFreqRepLists elems counts =
      ((elems.zip counts).map fun p ↦ Multiset.replicate p.2 p.1).sum := rfl

/-- The element list and multiplicity list in `freqRepLists M` have equal length. -/
lemma length_freqRepLists (M : Multiset α) :
    (freqRepLists M).1.length = (freqRepLists M).2.length := by
  simp [freqRepLists]

/-- The element list `(freqRepLists M).1` has no duplicate entries. -/
lemma nodup_freqRepLists_fst (M : Multiset α) : (freqRepLists M).1.Nodup :=
  M.toFinset.nodup_toList

/-- Exact lossless reconstruction of a multiset from its parallel-list frequency
representation. -/
@[simp] theorem ofFreqRepLists_freqRepLists (M : Multiset α) :
    ofFreqRepLists (freqRepLists M).1 (freqRepLists M).2 = M := by
  have hzip : ∀ l : List α,
      ((l.zip (l.map (M.count ·))).map fun p ↦ Multiset.replicate p.2 p.1) =
        l.map fun x ↦ Multiset.replicate (M.count x) x := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.zip_cons_cons, ih]
  dsimp only [ofFreqRepLists, freqRepLists]
  rw [hzip]
  ext x
  rw [← Multiset.sum_coe, ← Multiset.map_coe]
  rw [count_sum_replicate_map (Multiset.coe_nodup.mpr M.toFinset.nodup_toList)
    (fun y ↦ M.count y) x]
  simp only [Multiset.mem_coe, Finset.mem_toList, Multiset.mem_toFinset]
  by_cases hx : x ∈ M
  · simp [hx]
  · simp [hx]

/-- Parallel-list frequency representation example from Section 2.1:
`["AA", "AT", "GC"]` with counts `[3, 1, 2]` reconstructs
`⟦"AA", "AT", "GC", "AA", "AA", "GC"⟧`. -/
theorem example_mset_freqRepLists :
    ofFreqRepLists ["AA", "AT", "GC"] [3, 1, 2] =
      ({"AA", "AT", "GC", "AA", "AA", "GC"} : Multiset String) := by
  decide

/-- Section 3.5 storage comparison (`c(w) ≤ 9`): for a `k`-mer (`k ≥ 1`) with multiplicity
`c ≥ 2`, storing one copy plus 2 overhead characters (`k + 2`) uses strictly fewer characters
than explicit list storage `(k + 1) * c`. -/
theorem freqStorage_lt_listStorage {k c : ℕ} (hk : 1 ≤ k) (hc : 2 ≤ c) :
    k + 2 < (k + 1) * c := by
  nlinarith

omit [DecidableEq α] in
/-- Exact `wordSetWeight` of `c ≥ 1` copies of a `k`-mer `w`: `(k + 1) * c - 1`. -/
theorem wordSetWeight_replicate {k c : ℕ} (hc : 1 ≤ c) (w : DeBruijnVertex α k) :
    wordSetWeight (Multiset.replicate c w.val) = (k + 1) * c - 1 := by
  have hlen : ((Multiset.replicate c w.val).map List.length).sum = k * c := by
    simp [w.length_val, mul_comm]
  rw [wordSetWeight_def, hlen, Multiset.card_replicate, Nat.add_one_mul]
  omega

omit [DecidableEq α] in
/-- Section 3.5 storage comparison on `wordSetWeight`: for any `k`-mer `w : DeBruijnVertex α k`
(`1 ≤ k`) repeated `c ≥ 2` times, frequency storage `k + 2` never exceeds the list representation
weight `wordSetWeight (Multiset.replicate c w.val) = (k + 1) * c - 1`. -/
theorem freqStorage_le_wordSetWeight_replicate {k c : ℕ} (hk : 1 ≤ k) (hc : 2 ≤ c)
    (w : DeBruijnVertex α k) :
    k + 2 ≤ wordSetWeight (Multiset.replicate c w.val) := by
  rw [wordSetWeight_replicate (by omega : 1 ≤ c) w, Nat.add_one_mul]
  have hkc : k * 2 ≤ k * c := Nat.mul_le_mul_left k hc
  omega

omit [DecidableEq α] in
/-- Section 3.5 storage comparison (`c(w) ≤ 9`): storing a `k`-mer with `2` overhead
characters (one separator plus one decimal digit) uses at most `k + c` characters whenever
`c ≥ 2`. -/
theorem freqStorage_le_add_of_two_le {k c : ℕ} (hc : 2 ≤ c) :
    k + 2 ≤ k + c := by
  omega

omit [DecidableEq α] in
/-- Section 3.5 boundary case (`c = 1`): when a `k`-mer occurs once (`c = 1`), explicit list
storage `k + 1` is strictly smaller than frequency storage `k + 2`. -/
theorem listStorage_lt_freqStorage_of_eq_one {k : ℕ} (w : DeBruijnVertex α k) :
    wordSetWeight (Multiset.replicate 1 w.val) < k + 2 ∧ k + 1 < k + 2 := by
  rw [wordSetWeight_replicate (le_refl 1) w]
  omega

end ListVsFrequency

end Papers.arxiv_2510_22404
