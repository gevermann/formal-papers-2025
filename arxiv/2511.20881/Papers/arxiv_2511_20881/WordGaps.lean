module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Ernest Bognini, Hamdi Ammar, "A new
   factorization of the generalized period-doubling sequences through kernel words and gaps
   sequences", arXiv:2511.20881 (v1), https://arxiv.org/abs/2511.20881. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Data.List.Intervals
public import Mathlib.Data.Nat.Nth
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Data.List.CommonPrefix

/-!
# Finite Subwords, Word Products, Factor Occurrences, and Factor Gaps

Combinatorial word-indexing operations and the general factor-occurrence and signed factor-gap
framework for K. Ernest Bognini and Hamdi Ammar, *A new factorization of the generalized
period-doubling sequences through kernel words and gaps sequences* (`arXiv:2511.20881v1`),
covering Section 2 (`\label{sec2}`, lines 189–198) and the general gap-sequence definitions of
Section 4.2.2 (`\label{subsubsec4.2.2}`, lines 490–510).

## Main declarations

- `wordFactor1`: `1`-indexed contiguous subwords `u[i, j]` of finite words.
- `commonPrefix`: longest common prefix word of two finite words, built on
  `List.commonPrefixLength`.
- `descWordProd`, `ascWordProd`, `infWordProd`, `length_range_flatMap_ge`,
  `getElem_range_flatMap_of_lt`: descending and ascending finite word concatenations over integer
  intervals and computable infinite word concatenation.
- `occSet`, `nthOccurrence`: `0`-based occurrence sets and `1`-indexed `p`-th occurrence positions
  of factors in infinite words.
- `WordGap`, `WordGap.toFreeGroup`, `factorGap`, `initialFactorGap`, `factorGapSet`,
  `toFreeGroup_factorGap_cancellation`: adjacent, separated, and overlapping factor gaps between
  consecutive factor occurrences, together with free-group cancellation.

## Source correspondence

- `\label{sec2}` (Section 2, lines 189–198): `wordFactor1`, `commonPrefix`, `descWordProd`,
  `ascWordProd`, `infWordProd`.
- `\label{subsubsec4.2.2}` (Section 4.2.2, Definitions 4–6, lines 490–510): `occSet`,
  `nthOccurrence`, `WordGap`, `WordGap.toFreeGroup`, `factorGap`,
  `toFreeGroup_factorGap_cancellation`, `initialFactorGap`, `factorGapSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_20881

open List InfiniteWord

/-! ### 1. 1-Indexed Subwords, Longest Common Prefixes, and Finite Word Products -/

section WordFactor1
variable {α : Type*}

/-- The `1`-indexed contiguous subword `u[i, j] = a_i ... a_j` of a finite word `u : List α`,
defined as `(u.take j).drop (i - 1)`. Evaluates to `[]` whenever `1 ≤ i` and `j < i`. -/
def wordFactor1 (u : List α) (i j : ℕ) : List α := (u.take j).drop (i - 1)

lemma wordFactor1_def (u : List α) (i j : ℕ) :
    wordFactor1 u i j = (u.take j).drop (i - 1) := by rfl

@[simp, grind =] lemma wordFactor1_one_left (u : List α) (j : ℕ) :
    wordFactor1 u 1 j = u.take j := by simp [wordFactor1_def]

@[simp] lemma wordFactor1_nil (i j : ℕ) : wordFactor1 ([] : List α) i j = [] := by
  simp [wordFactor1_def]

lemma wordFactor1_eq_nil_of_lt {u : List α} {i j : ℕ} (h1 : 1 ≤ i) (hlt : j < i) :
    wordFactor1 u i j = [] := by
  rw [wordFactor1_def, drop_eq_nil_of_le]
  rw [length_take]; omega

@[simp, grind =] lemma length_wordFactor1 {u : List α} {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j)
    (hju : j ≤ u.length) : (wordFactor1 u i j).length = j - i + 1 := by
  rw [wordFactor1_def, length_drop, length_take_of_le hju]; omega

lemma length_wordFactor1_one_left {u : List α} {j : ℕ} (hju : j ≤ u.length) :
    (wordFactor1 u 1 j).length = j := by
  rw [wordFactor1_one_left, length_take_of_le hju]

lemma wordFactor1_one_length (u : List α) : wordFactor1 u 1 u.length = u := by
  rw [wordFactor1_one_left, take_length]

lemma take_eq_wordFactor1_append_wordFactor1 {u : List α} {m j : ℕ} (hm : m ≤ j) :
    u.take j = wordFactor1 u 1 m ++ wordFactor1 u (m + 1) j := by
  rw [wordFactor1_one_left, wordFactor1_def, Nat.add_sub_cancel]
  have htake : u.take m = (u.take j).take m := by rw [take_take, Nat.min_eq_left hm]
  rw [htake, take_append_drop]

lemma eq_wordFactor1_append_wordFactor1 {u : List α} {m : ℕ} (hm : m ≤ u.length) :
    u = wordFactor1 u 1 m ++ wordFactor1 u (m + 1) u.length := by
  simpa using take_eq_wordFactor1_append_wordFactor1 (u := u) hm

lemma drop_eq_wordFactor1 {u : List α} {m : ℕ} (hm : m ≤ u.length) :
    u.drop m = wordFactor1 u (m + 1) u.length := by
  apply List.append_cancel_left (as := u.take m)
  rw [take_append_drop, ← wordFactor1_one_left]
  exact eq_wordFactor1_append_wordFactor1 hm

lemma wordFactor1_append_left {u v : List α} {i j : ℕ} (hj : j ≤ u.length) :
    wordFactor1 (u ++ v) i j = wordFactor1 u i j := by
  rw [wordFactor1_def, wordFactor1_def, take_append_of_le_length hj]

@[simp, grind =] lemma getElem_wordFactor1 (u : List α) (i j k : ℕ)
    (hk : k < (wordFactor1 u i j).length) :
    (wordFactor1 u i j)[k] =
      u[i - 1 + k]'(by rw [wordFactor1_def, length_drop, length_take] at hk; omega) := by
  simp [wordFactor1_def]

end WordFactor1

section CommonPrefix
variable {α : Type*} [DecidableEq α]

/-- The longest common prefix word of two finite words `u, v : List α`. -/
def commonPrefix (u v : List α) : List α := u.take (u.commonPrefixLength v)

lemma commonPrefix_def (u v : List α) :
    commonPrefix u v = u.take (u.commonPrefixLength v) := by rfl

@[simp, grind =] lemma length_commonPrefix (u v : List α) :
    (commonPrefix u v).length = u.commonPrefixLength v := by
  rw [commonPrefix_def, length_take_of_le (commonPrefixLength_le_length_left u v)]

@[simp, grind =] lemma commonPrefix_nil_left (v : List α) : commonPrefix [] v = [] := by
  simp [commonPrefix_def]

@[simp, grind =] lemma commonPrefix_nil_right (u : List α) : commonPrefix u [] = [] := by
  simp [commonPrefix_def]

@[simp, grind =] lemma commonPrefix_self (u : List α) : commonPrefix u u = u := by
  simp [commonPrefix_def]

@[simp, grind =] lemma commonPrefix_cons_cons (a b : α) (u v : List α) :
    commonPrefix (a :: u) (b :: v) = if a = b then a :: commonPrefix u v else [] := by
  rw [commonPrefix_def, commonPrefixLength_cons_cons]
  split_ifs with hab
  · subst hab; simp [commonPrefix_def]
  · rfl

lemma commonPrefix_comm (u v : List α) : commonPrefix u v = commonPrefix v u := by
  rw [commonPrefix_def, commonPrefix_def, take_commonPrefixLength_eq, commonPrefixLength_comm]

lemma commonPrefix_isPrefix_left (u v : List α) : commonPrefix u v <+: u := by
  rw [commonPrefix_def]; exact take_prefix _ _

lemma commonPrefix_isPrefix_right (u v : List α) : commonPrefix u v <+: v := by
  rw [commonPrefix_comm]; exact commonPrefix_isPrefix_left v u

/-- Universal property of `commonPrefix`: `p` is a prefix of `commonPrefix u v` iff `p` is a prefix
of both `u` and `v`. -/
theorem isPrefix_commonPrefix_iff {p u v : List α} :
    p <+: commonPrefix u v ↔ p <+: u ∧ p <+: v := by
  refine ⟨fun hp ↦ ⟨hp.trans (commonPrefix_isPrefix_left u v),
    hp.trans (commonPrefix_isPrefix_right u v)⟩, ?_⟩
  rintro ⟨⟨r₁, rfl⟩, ⟨r₂, hv⟩⟩
  have hle : p.length ≤ (p ++ r₁).commonPrefixLength v := by
    refine le_commonPrefixLength_iff.mpr ⟨by simp, ?_, ?_⟩
    · rw [← hv]; simp
    · rw [← hv, take_left, take_left]
  have htake : (commonPrefix (p ++ r₁) v).take p.length = p := by
    rw [commonPrefix_def, take_take, Nat.min_eq_left hle, take_left]
  conv_lhs => rw [← htake]
  exact take_prefix p.length (commonPrefix (p ++ r₁) v)

@[simp] lemma commonPrefix_append_left (p u v : List α) :
    commonPrefix (p ++ u) (p ++ v) = p ++ commonPrefix u v := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih]

lemma commonPrefix_append_cons_ne {a b : α} (hab : a ≠ b) (p u v : List α) :
    commonPrefix (p ++ a :: u) (p ++ b :: v) = p := by
  simp [commonPrefix_append_left, commonPrefix_cons_cons, hab]

end CommonPrefix

section WordProducts
variable {α β : Type*}

/-- Descending concatenation product `f hi ++ f (hi - 1) ++ ... ++ f lo` over `lo ≤ j ≤ hi`,
evaluating to `[]` whenever `hi < lo`. -/
def descWordProd (f : ℕ → List α) (hi lo : ℕ) : List α :=
  ((List.Ico lo (hi + 1)).reverse).flatMap f

lemma descWordProd_def (f : ℕ → List α) (hi lo : ℕ) :
    descWordProd f hi lo = ((List.Ico lo (hi + 1)).reverse).flatMap f := by rfl

@[simp] lemma descWordProd_of_lt (f : ℕ → List α) {hi lo : ℕ} (h : hi < lo) :
    descWordProd f hi lo = [] := by rw [descWordProd_def, Ico.eq_nil_of_le h]; rfl

@[simp] lemma descWordProd_self (f : ℕ → List α) (n : ℕ) : descWordProd f n n = f n := by
  simp [descWordProd_def]

lemma descWordProd_succ_left (f : ℕ → List α) {hi lo : ℕ} (h : lo ≤ hi + 1) :
    descWordProd f (hi + 1) lo = f (hi + 1) ++ descWordProd f hi lo := by
  rw [descWordProd_def, Ico.succ_top h, reverse_append, reverse_singleton, singleton_append,
    flatMap_cons]; rfl

lemma descWordProd_append_right (f : ℕ → List α) {hi lo : ℕ} (h : lo ≤ hi) :
    descWordProd f hi lo = descWordProd f hi (lo + 1) ++ f lo := by
  rw [descWordProd_def, Ico.eq_cons (Nat.lt_succ_of_le h), reverse_cons, flatMap_append,
    flatMap_singleton]; rfl

lemma descWordProd_append_consecutive (f : ℕ → List α) {hi mid lo : ℕ}
    (hlo : lo ≤ mid + 1) (hhi : mid ≤ hi) :
    descWordProd f hi (mid + 1) ++ descWordProd f mid lo = descWordProd f hi lo := by
  rw [descWordProd_def, descWordProd_def, descWordProd_def,
    ← Ico.append_consecutive hlo (Nat.succ_le_succ hhi), reverse_append, flatMap_append]

lemma flatMap_descWordProd (f : ℕ → List α) (g : α → List β) (hi lo : ℕ) :
    (descWordProd f hi lo).flatMap g = descWordProd (fun j ↦ (f j).flatMap g) hi lo := by
  simp [descWordProd_def, flatMap_assoc]

lemma length_descWordProd (f : ℕ → List α) (hi lo : ℕ) :
    (descWordProd f hi lo).length = ∑ j ∈ Finset.Ico lo (hi + 1), (f j).length := by
  induction hi with
  | zero =>
    rcases eq_or_ne lo 0 with rfl | hlo
    · simp
    · rw [descWordProd_of_lt f (by omega), Finset.Ico_eq_empty (by omega)]; rfl
  | succ hi ih =>
    by_cases h : lo ≤ hi + 1
    · rw [descWordProd_succ_left f h, length_append, ih, Finset.sum_Ico_succ_top h, Nat.add_comm]
    · rw [descWordProd_of_lt f (by omega), Finset.Ico_eq_empty (by omega)]; rfl

/-- Ascending concatenation product `f lo ++ f (lo + 1) ++ ... ++ f hi` over `lo ≤ j ≤ hi`,
evaluating to `[]` whenever `hi < lo`. -/
def ascWordProd (f : ℕ → List α) (lo hi : ℕ) : List α :=
  (List.Ico lo (hi + 1)).flatMap f

lemma ascWordProd_def (f : ℕ → List α) (lo hi : ℕ) :
    ascWordProd f lo hi = (List.Ico lo (hi + 1)).flatMap f := by rfl

@[simp] lemma ascWordProd_of_lt (f : ℕ → List α) {lo hi : ℕ} (h : hi < lo) :
    ascWordProd f lo hi = [] := by rw [ascWordProd_def, Ico.eq_nil_of_le h]; rfl

@[simp] lemma ascWordProd_self (f : ℕ → List α) (n : ℕ) : ascWordProd f n n = f n := by
  simp [ascWordProd_def]

lemma ascWordProd_succ_right (f : ℕ → List α) {lo hi : ℕ} (h : lo ≤ hi + 1) :
    ascWordProd f lo (hi + 1) = ascWordProd f lo hi ++ f (hi + 1) := by
  rw [ascWordProd_def, Ico.succ_top h, flatMap_append, flatMap_singleton]; rfl

lemma ascWordProd_cons_left (f : ℕ → List α) {lo hi : ℕ} (h : lo ≤ hi) :
    ascWordProd f lo hi = f lo ++ ascWordProd f (lo + 1) hi := by
  rw [ascWordProd_def, Ico.eq_cons (Nat.lt_succ_of_le h), flatMap_cons]; rfl

lemma ascWordProd_append_consecutive (f : ℕ → List α) {lo mid hi : ℕ}
    (hlo : lo ≤ mid + 1) (hhi : mid ≤ hi) :
    ascWordProd f lo mid ++ ascWordProd f (mid + 1) hi = ascWordProd f lo hi := by
  rw [ascWordProd_def, ascWordProd_def, ascWordProd_def,
    ← flatMap_append, Ico.append_consecutive hlo (Nat.succ_le_succ hhi)]

lemma ascWordProd_eq_descWordProd (f : ℕ → List α) {a b : ℕ} (hab : a ≤ b) :
    ascWordProd (fun j ↦ f (a + b - j)) a b = descWordProd f b a := by
  rw [ascWordProd_def, descWordProd_def, ← List.flatMap_map]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.Ico, List.length_map, List.getElem_map, List.getElem_range', List.getElem_reverse,
    List.length_range'] at hi₁ ⊢
  omega

lemma length_ascWordProd (f : ℕ → List α) (lo hi : ℕ) :
    (ascWordProd f lo hi).length = ∑ j ∈ Finset.Ico lo (hi + 1), (f j).length := by
  induction hi with
  | zero =>
    rcases eq_or_ne lo 0 with rfl | hlo
    · simp
    · rw [ascWordProd_of_lt f (by omega), Finset.Ico_eq_empty (by omega)]; rfl
  | succ hi ih =>
    by_cases h : lo ≤ hi + 1
    · rw [ascWordProd_succ_right f h, length_append, ih, Finset.sum_Ico_succ_top h]
    · rw [ascWordProd_of_lt f (by omega), Finset.Ico_eq_empty (by omega)]; rfl

lemma length_range_flatMap_ge {f : ℕ → List α} (hf : ∀ i, f i ≠ []) (n : ℕ) :
    n ≤ ((List.range n).flatMap f).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have hpos : 1 ≤ (f n).length := List.length_pos_iff.mpr (hf n)
    omega

private lemma range_flatMap_isPrefix (f : ℕ → List α) {m n : ℕ} (hmn : m ≤ n) :
    (List.range m).flatMap f <+: (List.range n).flatMap f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [List.range_add, List.flatMap_append]
  exact List.prefix_append _ _

lemma getElem_range_flatMap_of_lt {f : ℕ → List α} {m n t : ℕ} (hmn : m ≤ n)
    (ht : t < ((List.range m).flatMap f).length) :
    ((List.range n).flatMap f)[t]'(by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [List.range_add, List.flatMap_append, List.length_append]; omega) =
      ((List.range m).flatMap f)[t]'ht := by
  exact ((range_flatMap_isPrefix f hmn).getElem ht).symm

/-- Computable infinite word concatenation `f 0 ++ f 1 ++ f 2 ++ ...` of a family `f : ℕ → List α`
of nonempty finite words. -/
def infWordProd (f : ℕ → List α) (hf : ∀ i, f i ≠ []) : ℕ → α :=
  fun t ↦ ((List.range (t + 1)).flatMap f)[t]'(length_range_flatMap_ge hf (t + 1))

lemma infWordProd_def (f : ℕ → List α) (hf : ∀ i, f i ≠ []) :
    infWordProd f hf =
      fun t ↦ ((List.range (t + 1)).flatMap f)[t]'(length_range_flatMap_ge hf (t + 1)) := by rfl

theorem infWordProd_apply_of_lt {f : ℕ → List α} (hf : ∀ i, f i ≠ []) {n t : ℕ}
    (ht : t < ((List.range n).flatMap f).length) :
    infWordProd f hf t = ((List.range n).flatMap f)[t]'ht := by
  have ht1 : t < ((List.range (t + 1)).flatMap f).length := length_range_flatMap_ge hf (t + 1)
  rw [infWordProd_def]
  rcases le_total (t + 1) n with hle | hge
  · exact (getElem_range_flatMap_of_lt hle ht1).symm
  · exact getElem_range_flatMap_of_lt hge ht

theorem infPrefix_infWordProd (f : ℕ → List α) (hf : ∀ i, f i ≠ []) (n : ℕ) :
    List.infPrefix (infWordProd f hf) (((List.range n).flatMap f).length) =
      (List.range n).flatMap f := by
  refine List.ext_getElem (List.length_infPrefix _ _) fun t ht₁ ht₂ ↦ ?_
  rw [List.getElem_infPrefix]
  exact infWordProd_apply_of_lt hf ht₂

@[simp] theorem infPrefix_infWordProd_sum_map_length (f : ℕ → List α) (hf : ∀ i, f i ≠ [])
    (n : ℕ) :
    List.infPrefix (infWordProd f hf) (((List.range n).map (fun a ↦ (f a).length)).sum) =
      (List.range n).flatMap f := by
  rw [← List.length_flatMap]
  exact infPrefix_infWordProd f hf n

theorem infWordProd_eq_iff {f : ℕ → List α} {hf : ∀ i, f i ≠ []} {w : ℕ → α} :
    infWordProd f hf = w ↔
      ∀ n : ℕ, (List.range n).flatMap f =
        List.infPrefix w (((List.range n).flatMap f).length) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl n
    exact (infPrefix_infWordProd f hf n).symm
  · funext t
    have ht : t < ((List.range (t + 1)).flatMap f).length := length_range_flatMap_ge hf (t + 1)
    rw [infWordProd_apply_of_lt hf ht]
    have hget := congrArg (·[t]?) (h (t + 1))
    have ht' : t < (List.infPrefix w (((List.range (t + 1)).flatMap f).length)).length := by
      simpa using ht
    rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht', Option.some.injEq,
      List.getElem_infPrefix] at hget
    exact hget

end WordProducts

/-! ### 2. Factor Occurrences and Signed Factor Gaps -/

section FactorGaps
variable {α : Type*}

lemma infSlice_eq_listInfSlice (w : ℕ → α) (i n : ℕ) :
    InfiniteWord.infSlice w i n = List.infSlice w i n := by
  rw [InfiniteWord.infSlice_def, List.infSlice_eq_ofFn]

lemma mem_oneSidedWordFactors_iff_isFactorOfInf {w : ℕ → α} {u : List α} :
    u ∈ oneSidedWordFactors w ↔ List.IsFactorOfInf u w := by
  simp only [mem_oneSidedWordFactors_iff, List.isFactorOfInf_iff, infSlice_eq_listInfSlice]

/-- The set of `0`-based starting indices at which `u` occurs in `w : ℕ → α`. -/
def occSet (w : ℕ → α) (u : List α) : Set ℕ := {i : ℕ | List.infSlice w i u.length = u}

lemma occSet_def (w : ℕ → α) (u : List α) :
    occSet w u = {i : ℕ | List.infSlice w i u.length = u} := by rfl

@[simp, grind =] lemma mem_occSet_iff {w : ℕ → α} {u : List α} {i : ℕ} :
    i ∈ occSet w u ↔ List.infSlice w i u.length = u := by rfl

/-- The `p`-th occurrence index (`1`-indexed, `p ≥ 1`) of a finite word `u` in `w : ℕ → α`. -/
noncomputable def nthOccurrence (w : ℕ → α) (u : List α) (p : ℕ) : ℕ :=
  Nat.nth (fun i ↦ List.infSlice w i u.length = u) (p - 1)

lemma nthOccurrence_def (w : ℕ → α) (u : List α) (p : ℕ) :
    nthOccurrence w u p = Nat.nth (fun i ↦ List.infSlice w i u.length = u) (p - 1) := by rfl

lemma occSet_infinite {w : ℕ → α} {u : List α} (hw : IsRecurrentOneSided w)
    (hu : List.IsFactorOfInf u w) : (occSet w u).Infinite := by
  have h := isRecurrentOneSided_iff_infinite.mp hw u
    (mem_oneSidedWordFactors_iff_isFactorOfInf.mpr hu)
  simpa only [occSet_def, infSlice_eq_listInfSlice] using h

/-- At every `1`-based index `p ≥ 1`, the slice of length `u.length` at `nthOccurrence w u p` in a
recurrent word `w` equals `u`. -/
theorem infSlice_nthOccurrence {w : ℕ → α} {u : List α} {p : ℕ} (hw : IsRecurrentOneSided w)
    (hu : List.IsFactorOfInf u w) (hp : 1 ≤ p) :
    List.infSlice w (nthOccurrence w u p) u.length = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [nthOccurrence_def, Nat.add_sub_cancel_left]
  exact Nat.nth_mem_of_infinite (occSet_infinite hw hu) k

/-- Strict monotonicity of `p ↦ nthOccurrence w u p` for `1 ≤ p < q` when `w` is recurrent and `u`
is a factor of `w`. -/
theorem nthOccurrence_strictMono_on {w : ℕ → α} {u : List α} {p q : ℕ}
    (hw : IsRecurrentOneSided w) (hu : List.IsFactorOfInf u w) (hp : 1 ≤ p) (hpq : p < q) :
    nthOccurrence w u p < nthOccurrence w u q := by
  rw [nthOccurrence_def, nthOccurrence_def]
  exact (Nat.nth_lt_nth (occSet_infinite hw hu)).mpr (by omega)

lemma isLeast_nthOccurrence_one {w : ℕ → α} {u : List α} (hu : List.IsFactorOfInf u w) :
    IsLeast (occSet w u) (nthOccurrence w u 1) := by
  have hleast := Nat.isLeast_nth (p := fun j ↦ List.infSlice w j u.length = u) (n := 0)
    fun hf ↦ by rcases hu with ⟨j, hj⟩; exact Finset.card_pos.mpr ⟨j, hf.mem_toFinset.mpr hj⟩
  simpa [nthOccurrence_def, occSet_def] using hleast

lemma nthOccurrence_one_le {w : ℕ → α} {u : List α} (hu : List.IsFactorOfInf u w) {i : ℕ}
    (hi : List.infSlice w i u.length = u) : nthOccurrence w u 1 ≤ i := by
  exact (isLeast_nthOccurrence_one hu).2 hi

/-- Characterization of the first occurrence `nthOccurrence w u 1 = i` when `u` is a factor of `w`.
-/
theorem nthOccurrence_one_eq_iff {w : ℕ → α} {u : List α} (hu : List.IsFactorOfInf u w) {i : ℕ} :
    nthOccurrence w u 1 = i ↔
      List.infSlice w i u.length = u ∧ ∀ j < i, List.infSlice w j u.length ≠ u := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hmin⟩ ↦ ?_⟩
  · subst h
    exact ⟨(isLeast_nthOccurrence_one hu).1,
      fun j hj hocc ↦ hj.not_ge ((isLeast_nthOccurrence_one hu).2 hocc)⟩
  · exact le_antisymm ((isLeast_nthOccurrence_one hu).2 hi)
      (not_lt.mp fun hlt ↦ hmin _ hlt (isLeast_nthOccurrence_one hu).1)

/-- Sufficient condition for the second occurrence `nthOccurrence w u 2 = j` in a recurrent word. -/
theorem nthOccurrence_two_eq_of_minimal {w : ℕ → α} {u : List α} (hw : IsRecurrentOneSided w)
    (hu : List.IsFactorOfInf u w) {i j : ℕ} (hi : nthOccurrence w u 1 = i) (hij : i < j)
    (hj : List.infSlice w j u.length = u)
    (hmin : ∀ t, i < t → t < j → List.infSlice w t u.length ≠ u) :
    nthOccurrence w u 2 = j := by
  classical
  let p : ℕ → Prop := fun t ↦ List.infSlice w t u.length = u
  have hinf : (Set.ofPred p).Infinite := occSet_infinite hw hu
  have h12 : nthOccurrence w u 1 < nthOccurrence w u 2 :=
    nthOccurrence_strictMono_on hw hu le_rfl (by omega)
  have hmem2 : List.infSlice w (nthOccurrence w u 2) u.length = u :=
    infSlice_nthOccurrence hw hu (by omega)
  have hge : j ≤ nthOccurrence w u 2 :=
    not_lt.mp fun hlt ↦ hmin _ (hi ▸ h12) hlt hmem2
  have hle : nthOccurrence w u 2 ≤ j := by
    have hpi : p i := hi ▸ (isLeast_nthOccurrence_one hu).1
    have hcnt_succ : Nat.count p (i + 1) = Nat.count p i + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hpi
    have hcnt_le : Nat.count p (i + 1) ≤ Nat.count p j := Nat.count_monotone p hij
    have hcnt1 : 1 ≤ Nat.count p j := by omega
    rw [nthOccurrence_def]
    exact (Nat.nth_monotone hinf hcnt1).trans_eq (Nat.nth_count hj)
  exact le_antisymm hle hge

/-- Algebraic gap between two consecutive occurrences of a factor in an infinite word: either a
separating word `sep u` (with `sep []` when adjacent) or the formal inverse `overlapInv u` of an
overlapping factor `u`. -/
inductive WordGap (α : Type*) : Type _
  /-- Non-overlapping gap word separating (or `[]` when adjacent to) the next occurrence. -/
  | sep (u : List α) : WordGap α
  /-- Formal inverse word `(u)⁻¹` of the overlap between two overlapping occurrences. -/
  | overlapInv (u : List α) : WordGap α
  deriving DecidableEq, Repr

/-- Canonical evaluation of a `WordGap α` in `FreeGroup α`, sending `sep u` to the positive word of
`u` and `overlapInv u` to its group inverse. -/
def WordGap.toFreeGroup : WordGap α → FreeGroup α
  | .sep u => FreeGroup.mk (u.map (·, true))
  | .overlapInv u => (FreeGroup.mk (u.map (·, true)))⁻¹

lemma WordGap.toFreeGroup_def (g : WordGap α) :
    g.toFreeGroup = match g with
      | .sep u => FreeGroup.mk (u.map (·, true))
      | .overlapInv u => (FreeGroup.mk (u.map (·, true)))⁻¹ := by cases g <;> rfl

@[simp, grind =] lemma WordGap.toFreeGroup_sep (u : List α) :
    (WordGap.sep u).toFreeGroup = FreeGroup.mk (u.map (·, true)) := by rfl

@[simp, grind =] lemma WordGap.toFreeGroup_overlapInv (u : List α) :
    (WordGap.overlapInv u).toFreeGroup = (FreeGroup.mk (u.map (·, true)))⁻¹ := by rfl

/-- The `p`-th factor gap `G_p(u)` between the `p`-th and `(p + 1)`-th occurrences of `u` in `w`,
distinguishing adjacent (`sep []`), separated (`sep ...`), and overlapping (`overlapInv ...`)
occurrences. -/
noncomputable def factorGap (w : ℕ → α) (u : List α) (p : ℕ) : WordGap α :=
  let i := nthOccurrence w u p
  let j := nthOccurrence w u (p + 1)
  if i + u.length = j then WordGap.sep []
  else if i + u.length < j then WordGap.sep (List.infSlice w (i + u.length) (j - (i + u.length)))
  else WordGap.overlapInv (List.infSlice w j (i + u.length - j))

lemma factorGap_def (w : ℕ → α) (u : List α) (p : ℕ) :
    factorGap w u p =
      let i := nthOccurrence w u p; let j := nthOccurrence w u (p + 1)
      if i + u.length = j then WordGap.sep []
      else if i + u.length < j then
        WordGap.sep (List.infSlice w (i + u.length) (j - (i + u.length)))
      else WordGap.overlapInv (List.infSlice w j (i + u.length - j)) := by rfl

lemma factorGap_eq_sep_of_le {w : ℕ → α} {u : List α} {p : ℕ}
    (hle : nthOccurrence w u p + u.length ≤ nthOccurrence w u (p + 1)) :
    factorGap w u p = WordGap.sep (List.infSlice w (nthOccurrence w u p + u.length)
      (nthOccurrence w u (p + 1) - (nthOccurrence w u p + u.length))) := by
  rw [factorGap_def]; dsimp only
  rcases eq_or_lt_of_le hle with heq | hlt
  · simp [heq]
  · simp [hlt.ne, hlt]

lemma factorGap_eq_overlapInv_of_lt {w : ℕ → α} {u : List α} {p : ℕ}
    (hlt : nthOccurrence w u (p + 1) < nthOccurrence w u p + u.length) :
    factorGap w u p = WordGap.overlapInv (List.infSlice w (nthOccurrence w u (p + 1))
      (nthOccurrence w u p + u.length - nthOccurrence w u (p + 1))) := by
  rw [factorGap_def]; dsimp only
  have hne : nthOccurrence w u p + u.length ≠ nthOccurrence w u (p + 1) := by omega
  have hnotlt : ¬ nthOccurrence w u p + u.length < nthOccurrence w u (p + 1) := by omega
  simp [hne, hnotlt]

/-- Free-group cancellation law across consecutive occurrences: in all three regimes (adjacent,
separated, and overlapping), multiplying the prefix up to `w_p`, `u`, `G_p(u)`, and `u` in
`FreeGroup α` yields the prefix of `w` through the end of `w_{p+1}`. -/
theorem toFreeGroup_factorGap_cancellation {w : ℕ → α} {u : List α} {p : ℕ}
    (hw : IsRecurrentOneSided w) (hu : List.IsFactorOfInf u w) (hp : 1 ≤ p) :
    FreeGroup.mk ((List.infPrefix w (nthOccurrence w u p)).map (·, true)) *
        FreeGroup.mk (u.map (·, true)) * (factorGap w u p).toFreeGroup *
        FreeGroup.mk (u.map (·, true)) =
      FreeGroup.mk ((List.infPrefix w (nthOccurrence w u (p + 1) + u.length)).map (·, true)) := by
  let i := nthOccurrence w u p
  let j := nthOccurrence w u (p + 1)
  have hij : i < j := nthOccurrence_strictMono_on hw hu hp (Nat.lt_succ_self p)
  have hi_occ : List.infSlice w i u.length = u := infSlice_nthOccurrence hw hu hp
  have hj_occ : List.infSlice w j u.length = u := infSlice_nthOccurrence hw hu (by omega)
  rcases le_or_gt (i + u.length) j with hle | hgt
  · rw [factorGap_eq_sep_of_le hle, WordGap.toFreeGroup_sep, FreeGroup.mul_mk, FreeGroup.mul_mk,
      FreeGroup.mul_mk, ← List.map_append, ← List.map_append, ← List.map_append]
    congr 2
    calc List.infPrefix w i ++ u ++ List.infSlice w (i + u.length) (j - (i + u.length)) ++ u
        = (List.infPrefix w i ++ List.infSlice w i u.length) ++
            List.infSlice w (i + u.length) (j - (i + u.length)) ++
            List.infSlice w j u.length := by rw [hi_occ, hj_occ]
      _ = List.infPrefix w (j + u.length) := by
          rw [← List.infPrefix_add, ← List.infPrefix_add, Nat.add_sub_cancel' hle,
            ← List.infPrefix_add]
  · rw [factorGap_eq_overlapInv_of_lt hgt, WordGap.toFreeGroup_overlapInv]
    have hsplit : u = List.infSlice w i (j - i) ++ List.infSlice w j (i + u.length - j) := by
      conv_lhs => rw [← hi_occ, show u.length = (j - i) + (i + u.length - j) by omega]
      rw [List.infSlice_add, Nat.add_sub_cancel' hij.le]
    have hmul_u : FreeGroup.mk (u.map (·, true)) =
        FreeGroup.mk ((List.infSlice w i (j - i)).map (·, true)) *
          FreeGroup.mk ((List.infSlice w j (i + u.length - j)).map (·, true)) := by
      conv_lhs => rw [hsplit]
      rw [List.map_append, FreeGroup.mul_mk]
    nth_rw 1 [hmul_u]
    rw [mul_assoc (FreeGroup.mk ((List.infPrefix w i).map (·, true))), mul_inv_cancel_right,
      FreeGroup.mul_mk, FreeGroup.mul_mk, ← List.map_append, ← List.map_append]
    congr 2
    calc List.infPrefix w i ++ List.infSlice w i (j - i) ++ u
        = (List.infPrefix w i ++ List.infSlice w i (j - i)) ++ List.infSlice w j u.length := by
          rw [hj_occ]
      _ = List.infPrefix w (j + u.length) := by
          rw [← List.infPrefix_add, Nat.add_sub_cancel' hij.le, ← List.infPrefix_add]

/-- The initial prefix `G_0(u)` of `w` preceding the first occurrence of `u`. -/
noncomputable def initialFactorGap (w : ℕ → α) (u : List α) : List α :=
  List.infPrefix w (nthOccurrence w u 1)

lemma initialFactorGap_def (w : ℕ → α) (u : List α) :
    initialFactorGap w u = List.infPrefix w (nthOccurrence w u 1) := by rfl

@[simp, grind =] lemma length_initialFactorGap (w : ℕ → α) (u : List α) :
    (initialFactorGap w u).length = nthOccurrence w u 1 := by simp [initialFactorGap_def]

lemma initialFactorGap_append_eq_infPrefix {w : ℕ → α} {u : List α}
    (hu : List.IsFactorOfInf u w) :
    initialFactorGap w u ++ u = List.infPrefix w (nthOccurrence w u 1 + u.length) := by
  rw [List.infPrefix_add, initialFactorGap_def, (isLeast_nthOccurrence_one hu).1]

/-- The set `{G_p(u) | p ≥ 1}` of all gaps between consecutive occurrences of `u` in `w`. -/
def factorGapSet (w : ℕ → α) (u : List α) : Set (WordGap α) := {g | ∃ p ≥ 1, factorGap w u p = g}

lemma factorGapSet_def (w : ℕ → α) (u : List α) :
    factorGapSet w u = {g | ∃ p ≥ 1, factorGap w u p = g} := by rfl

@[simp, grind =] lemma mem_factorGapSet_iff {w : ℕ → α} {u : List α} {g : WordGap α} :
    g ∈ factorGapSet w u ↔ ∃ p ≥ 1, factorGap w u p = g := by rfl

lemma factorGap_mem_factorGapSet (w : ℕ → α) (u : List α) {p : ℕ} (hp : 1 ≤ p) :
    factorGap w u p ∈ factorGapSet w u := by exact ⟨p, hp, rfl⟩

end FactorGaps

end Papers.arxiv_2511_20881
