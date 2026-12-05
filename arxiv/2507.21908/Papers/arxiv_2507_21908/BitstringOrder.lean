module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa A. Huggan, M. E. Messinger, Dylan
   Pearson, "A note on the strength of a hypercube", arXiv:2507.21908,
   https://arxiv.org/abs/2507.21908. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21908.WeightLists
public import PaperLib.Combinatorics.SimpleGraph.Strength

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Canonical Vertex Sequence $S_n$ and Vertex Ordering $f$ of the Hypercube $Q_n$

This module formalizes the canonical vertex ordering $f$ induced by the sequence $S_n$ of Huggan,
Messinger, and Pearson (`arXiv:2507.21908`), built on `SimpleGraph.hypercubeGraph n`,
`SimpleGraph.IsVertexOrdering`, and the fixed-weight sequences $S_n^i$ and $R_n^i$ from
`Papers.arxiv_2507_21908.WeightLists`:

1. **Canonical sequence $S_n$ and bijection $f$**: `paperOddWeights`, `paperEvenWeights`,
   `paperSeq` ($S_n$), `paperBijection` ($f$), `isVertexOrdering_paperBijection`, and the half-cube
   weight-parity split `paperBijection_le_two_pow_sub_one_iff_odd`.
2. **Slice counts and closed-form formulas**: `succAfterRev` ($A(x, R_n^i)$), `precBeforeLex`
   ($B(y, S_n^j)$), `paperBijection_of_odd_weight`, `paperBijection_of_even_weight`, and the
   odd-dimension one's-complement identity `paperBijection_bitCompl_of_odd`.
3. **Exact strength evaluations for small dimensions**:
   `orderingStrength_hypercubeGraph_paperBijection_{three,four,five}` matching Tables 1a--1c.

## Main declarations

- `Papers.arxiv_2507_21908.paperOddWeights`, `Papers.arxiv_2507_21908.paperEvenWeights`,
  `Papers.arxiv_2507_21908.paperSeq`, `Papers.arxiv_2507_21908.paperBijection`,
  `Papers.arxiv_2507_21908.isVertexOrdering_paperBijection`,
  `Papers.arxiv_2507_21908.paperBijection_le_two_pow_sub_one_iff_odd`.
- `Papers.arxiv_2507_21908.succAfterRev`, `Papers.arxiv_2507_21908.precBeforeLex`,
  `Papers.arxiv_2507_21908.paperBijection_of_odd_weight`,
  `Papers.arxiv_2507_21908.paperBijection_of_even_weight`,
  `Papers.arxiv_2507_21908.paperBijection_bitCompl_of_odd`.
- `Papers.arxiv_2507_21908.orderingStrength_hypercubeGraph_paperBijection_three`,
  `Papers.arxiv_2507_21908.orderingStrength_hypercubeGraph_paperBijection_four`,
  `Papers.arxiv_2507_21908.orderingStrength_hypercubeGraph_paperBijection_five`.

## Source correspondence

Corresponds to `Strength_MessingerHuggan.tex` (`arXiv:2507.21908`,
Section 2):
- `\label{sec:defn}` (definitions of $S_n$, bijection $f$, half-cube parity split, and
  Tables 1a--1c): `Papers.arxiv_2507_21908.paperSeq`, `Papers.arxiv_2507_21908.paperBijection`,
  `Papers.arxiv_2507_21908.isVertexOrdering_paperBijection`,
  `Papers.arxiv_2507_21908.paperBijection_le_two_pow_sub_one_iff_odd`,
  `Papers.arxiv_2507_21908.orderingStrength_hypercubeGraph_paperBijection_{three,four,five}`.
- `\label{eqn:oddn}`: `Papers.arxiv_2507_21908.paperBijection_bitCompl_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_21908

open Finset SimpleGraph
open scoped Papers.arxiv_2507_21908

/-! ### 1. The Sequence $S_n$, Bijection $f$, and Slice Counts $A(x, R_n^i)$ and $B(y, S_n^j)$ -/

section PaperBijection

/-- Odd weights up to `n` in ascending order: `[1, 3, 5, ...]`. -/
@[expose]
def paperOddWeights (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun i ↦ decide (Odd i)

/-- Even weights up to `n` in descending order: `[..., 4, 2, 0]`. -/
@[expose]
def paperEvenWeights (n : ℕ) : List ℕ :=
  (List.range (n + 1)).reverse.filter fun j ↦ decide (Even j)

/-- The canonical vertex sequence $S_n$ combining $R_n^i$ for ascending odd $i$ and $S_n^j$ for
descending even $j$. -/
@[expose]
def paperSeq (n : ℕ) : List (Fin n → Bool) :=
  (paperOddWeights n).flatMap (revLexWeightList n) ++
    (paperEvenWeights n).flatMap (lexWeightList n)

/-- Definitional expansion of `paperSeq`. -/
theorem paperSeq_def (n : ℕ) :
    paperSeq n = (paperOddWeights n).flatMap (revLexWeightList n) ++
      (paperEvenWeights n).flatMap (lexWeightList n) := rfl

/-- The canonical vertex ordering $f$ mapping each `n`-bit string to its `1`-based position in
$S_n$. -/
@[expose]
def paperBijection (n : ℕ) (x : Fin n → Bool) : ℕ :=
  (paperSeq n).idxOf x + 1

/-- Definitional expansion of `paperBijection`. -/
theorem paperBijection_def (n : ℕ) (x : Fin n → Bool) :
    paperBijection n x = (paperSeq n).idxOf x + 1 := rfl

private lemma nodup_flatMap_of_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hl.2 (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
      (fun b hb c hc hbc x hxb ↦ hdisj b (List.mem_cons_of_mem a hb) c
        (List.mem_cons_of_mem a hc) hbc x hxb), ?_⟩
    intro x hxa y hyb heq
    subst heq
    rw [List.mem_flatMap] at hyb
    obtain ⟨b, hbt, hxb⟩ := hyb
    have hne : a ≠ b := fun h ↦ hl.1 (h ▸ hbt)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hbt) hne x hxa hxb

/-- `paperSeq n` contains no duplicate bitstrings. -/
theorem paperSeq_nodup (n : ℕ) : (paperSeq n).Nodup := by
  rw [paperSeq, List.nodup_append]
  have hodd_nd : (paperOddWeights n).Nodup := List.nodup_range.filter _
  have heven_nd : (paperEvenWeights n).Nodup := (List.nodup_reverse.mpr List.nodup_range).filter _
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_flatMap_of_disjoint hodd_nd (fun i _ ↦ revLexWeightList_nodup n i) ?_
    intro i _ j _ hij x hxi hxj
    rw [mem_revLexWeightList] at hxi hxj
    exact hij (hxi.symm.trans hxj)
  · refine nodup_flatMap_of_disjoint heven_nd (fun j _ ↦ lexWeightList_nodup n j) ?_
    intro i _ j _ hij x hxi hxj
    rw [mem_lexWeightList] at hxi hxj
    exact hij (hxi.symm.trans hxj)
  · intro x hx₁ y hy₂ heq
    subst heq
    rw [List.mem_flatMap] at hx₁ hy₂
    obtain ⟨i, hi, hxi⟩ := hx₁
    obtain ⟨j, hj, hxj⟩ := hy₂
    simp only [paperOddWeights, paperEvenWeights, List.mem_filter, List.mem_reverse,
      List.mem_range, decide_eq_true_eq] at hi hj
    rw [mem_revLexWeightList] at hxi
    rw [mem_lexWeightList] at hxj
    exact (Nat.not_odd_iff_even.mpr (hxj ▸ hj.2)) (hxi ▸ hi.2)

/-- Every `n`-bit string belongs to `paperSeq n`. -/
theorem mem_paperSeq {n : ℕ} (x : Fin n → Bool) : x ∈ paperSeq n := by
  rw [paperSeq, List.mem_append, List.mem_flatMap, List.mem_flatMap]
  have hwle : bitWeight x < n + 1 := Nat.lt_succ_of_le (bitWeight_le x)
  rcases Nat.even_or_odd (bitWeight x) with heven | hodd
  · refine Or.inr ⟨bitWeight x, ?_, mem_lexWeightList.mpr rfl⟩
    simp [paperEvenWeights, hwle, heven]
  · refine Or.inl ⟨bitWeight x, ?_, mem_revLexWeightList.mpr rfl⟩
    simp [paperOddWeights, hwle, hodd]

/-- Length of `paperSeq n` is `2 ^ n`. -/
@[simp]
theorem paperSeq_length (n : ℕ) : (paperSeq n).length = 2 ^ n := by
  have hfin : (paperSeq n).toFinset = (Finset.univ : Finset (Fin n → Bool)) := by
    ext x
    simp [mem_paperSeq]
  rw [← List.toFinset_card_of_nodup (paperSeq_nodup n), hfin, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The paper's labeling `paperBijection n` is a bijective vertex ordering of `Q_n`. -/
theorem isVertexOrdering_paperBijection (n : ℕ) :
    IsVertexOrdering (Fin n → Bool) (paperBijection n) := by
  have hcard : Nat.card (Fin n → Bool) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [isVertexOrdering_iff, hcard]
  refine ⟨fun x _ ↦ ?_, fun x _ y _ hxy ↦ ?_, fun k hk ↦ ?_⟩
  · have hlt : (paperSeq n).idxOf x < (paperSeq n).length :=
      List.idxOf_lt_length_of_mem (mem_paperSeq x)
    rw [paperSeq_length] at hlt
    exact ⟨Nat.le_add_left 1 _, by simp only [paperBijection_def]; omega⟩
  · have hidx : (paperSeq n).idxOf x = (paperSeq n).idxOf y := by
      simp only [paperBijection_def] at hxy
      omega
    exact (List.idxOf_inj (mem_paperSeq x)).mp hidx
  · rcases hk with ⟨hk1, hk2⟩
    have hlt : k - 1 < (paperSeq n).length := by rw [paperSeq_length]; omega
    refine ⟨(paperSeq n)[k - 1], Set.mem_univ _, ?_⟩
    simp only [paperBijection_def, (paperSeq_nodup n).idxOf_getElem]
    omega

/-- The set $A(x, R_n^i)$ of strings in $R_n^i$ that come *after* `x` (equivalently, strictly
smaller than `x` in lexicographic order with the same Hamming weight). -/
@[expose]
def succAfterRev {n : ℕ} (x : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun z : Fin n → Bool ↦ bitWeight z = bitWeight x ∧ toLex z < toLex x

/-- The set $B(y, S_n^j)$ of strings in $S_n^j$ that come *before* `y` (equivalently, strictly
smaller than `y` in lexicographic order with the same Hamming weight). -/
@[expose]
def precBeforeLex {n : ℕ} (y : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun z : Fin n → Bool ↦ bitWeight z = bitWeight y ∧ toLex z < toLex y

/-- Definitional expansion of `succAfterRev`. -/
theorem succAfterRev_def {n : ℕ} (x : Fin n → Bool) :
    succAfterRev x =
      Finset.univ.filter fun z : Fin n → Bool ↦ bitWeight z = bitWeight x ∧ toLex z < toLex x :=
  rfl

/-- Definitional expansion of `precBeforeLex`. -/
theorem precBeforeLex_def {n : ℕ} (y : Fin n → Bool) :
    precBeforeLex y =
      Finset.univ.filter fun z : Fin n → Bool ↦ bitWeight z = bitWeight y ∧ toLex z < toLex y :=
  rfl

/-- Notice that $A(x, R_n^i)$ and $B(x, S_n^i)$ contain the exact same strings (both consist of
strings of weight `bitWeight x` lexicographically smaller than `x`). -/
theorem succAfterRev_eq_precBeforeLex {n : ℕ} (x : Fin n → Bool) :
    succAfterRev x = precBeforeLex x := rfl

private lemma idxOf_eq_card_filter_of_pairwise {α : Type*} [DecidableEq α] {r : α → α → Prop}
    [DecidableRel r] (hasym : ∀ a b : α, r a b → ¬ r b a)
    {l : List α} (hp : l.Pairwise r) {a : α} (ha : a ∈ l) :
    l.idxOf a = (l.toFinset.filter fun b ↦ r b a).card := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b t ih =>
    have hbt_pair := List.pairwise_cons.mp hp
    by_cases hba : b = a
    · subst hba
      rw [List.idxOf_cons_eq _ rfl]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hy
      rcases hy with rfl | hyt
      · exact fun h ↦ hasym y y h h
      · exact fun h ↦ hasym b y (hbt_pair.1 y hyt) h
    · have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
      have hrba : r b a := hbt_pair.1 a hat
      have hnotmem : b ∉ t := fun hbt ↦ hasym b b (hbt_pair.1 b hbt) (hbt_pair.1 b hbt)
      have hfilt :
          ((b :: t).toFinset.filter fun y ↦ r y a) =
            insert b (t.toFinset.filter fun y ↦ r y a) := by
        ext y
        simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨hy, hyr⟩ ↦ hy.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, hyr⟩),
          fun hy ↦ hy.elim (fun h ↦ ⟨Or.inl h, h ▸ hrba⟩) (fun ⟨h, hyr⟩ ↦ ⟨Or.inr h, hyr⟩)⟩
      have hb_not_filt : b ∉ t.toFinset.filter (fun y ↦ r y a) := by
        simp [hnotmem]
      rw [List.idxOf_cons_ne _ hba, ih hbt_pair.2 hat, hfilt,
        Finset.card_insert_of_notMem hb_not_filt]

/-- Index of `x` in `lexWeightList n (bitWeight x)` equals `#(precBeforeLex x)`. -/
theorem idxOf_lexWeightList {n : ℕ} (x : Fin n → Bool) :
    (lexWeightList n (bitWeight x)).idxOf x = (precBeforeLex x).card := by
  rw [idxOf_eq_card_filter_of_pairwise (fun a b h ↦ lt_asymm h)
    (lexWeightList_pairwise n (bitWeight x)) (mem_lexWeightList.mpr rfl)]
  congr 1
  ext z
  simp only [Finset.mem_filter, List.mem_toFinset, mem_lexWeightList, precBeforeLex_def,
    Finset.mem_univ, true_and]
  exact Iff.rfl

private lemma card_filter_bitWeight_eq_split {n : ℕ} (x : Fin n → Bool) :
    n.choose (bitWeight x) = (succAfterRev x).card + 1 +
      #(Finset.univ.filter fun z : Fin n → Bool ↦
        bitWeight z = bitWeight x ∧ toLex x < toLex z) := by
  have hpart :
      (Finset.univ.filter fun z : Fin n → Bool ↦ bitWeight z = bitWeight x) =
        succAfterRev x ∪ {x} ∪
          (Finset.univ.filter fun z : Fin n → Bool ↦
            bitWeight z = bitWeight x ∧ toLex x < toLex z) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, succAfterRev_def]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · rcases lt_trichotomy (toLex z) (toLex x) with h | h | h
      · exact Or.inl (Or.inl ⟨hz, h⟩)
      · exact Or.inl (Or.inr (toLex_inj.mp h))
      · exact Or.inr ⟨hz, h⟩
    · rintro ((⟨hz, _⟩ | rfl) | ⟨hz, _⟩)
      · exact hz
      · rfl
      · exact hz
  have hd₁ : Disjoint (succAfterRev x) ({x} : Finset (Fin n → Bool)) := by
    rw [Finset.disjoint_singleton_right, succAfterRev_def, Finset.mem_filter]
    rintro ⟨_, _, h⟩
    exact lt_irrefl _ h
  have hd₂ : Disjoint (succAfterRev x ∪ {x})
      (Finset.univ.filter fun z : Fin n → Bool ↦
        bitWeight z = bitWeight x ∧ toLex x < toLex z) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, succAfterRev_def] at hz₁ hz₂
    rcases hz₁ with ⟨_, hlt⟩ | rfl
    · exact lt_asymm hlt hz₂.2
    · exact lt_irrefl _ hz₂.2
  rw [← card_filter_bitWeight_eq, hpart, Finset.card_union_of_disjoint hd₂,
    Finset.card_union_of_disjoint hd₁, Finset.card_singleton]

/-- Index of `x` in `revLexWeightList n (bitWeight x)` equals
`n.choose (bitWeight x) - 1 - #(succAfterRev x)` (and `#(succAfterRev x) < n.choose (bitWeight x)`).
-/
theorem idxOf_revLexWeightList {n : ℕ} (x : Fin n → Bool) :
    (revLexWeightList n (bitWeight x)).idxOf x =
      n.choose (bitWeight x) - 1 - (succAfterRev x).card ∧
      (succAfterRev x).card + 1 ≤ n.choose (bitWeight x) := by
  have hcard_eq := card_filter_bitWeight_eq_split x
  have hidx :
      (revLexWeightList n (bitWeight x)).idxOf x =
        #(Finset.univ.filter fun z : Fin n → Bool ↦
          bitWeight z = bitWeight x ∧ toLex x < toLex z) := by
    rw [idxOf_eq_card_filter_of_pairwise (fun a b hab hba ↦ lt_asymm hab hba)
      (revLexWeightList_pairwise n (bitWeight x)) (mem_revLexWeightList.mpr rfl)]
    congr 1
    ext z
    simp only [Finset.mem_filter, List.mem_toFinset, mem_revLexWeightList,
      Finset.mem_univ, true_and]
    exact Iff.rfl
  omega

/-- The cardinality of `succAfterRev x` + the cardinality of strings strictly *before* `x` in
`R_n^i` + `1` equals `n.choose (bitWeight x)`. -/
theorem card_succAfterRev_add_idxOf_add_one {n : ℕ} (x : Fin n → Bool) :
    (succAfterRev x).card + (revLexWeightList n (bitWeight x)).idxOf x + 1 =
      n.choose (bitWeight x) := by
  obtain ⟨hidx, hle⟩ := idxOf_revLexWeightList x
  omega

/-- Index of `x ∈ f k` inside `l.flatMap f` when `f`-images are pairwise disjoint. -/
private lemma idxOf_flatMap_of_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {l : List α} {f : α → List β} {k : α} {x : β} (hl : l.Nodup) (hk : k ∈ l)
    (hxk : x ∈ f k) (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).idxOf x =
      ((l.take (l.idxOf k)).map fun a ↦ (f a).length).sum + (f k).idxOf x := by
  induction l with
  | nil => exact absurd hk List.not_mem_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    by_cases hak : a = k
    · subst hak
      rw [List.idxOf_cons_eq _ rfl, List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.idxOf_append_of_mem hxk]
    · have hkt : k ∈ t := (List.mem_cons.mp hk).resolve_left (Ne.symm hak)
      have hxna : x ∉ f a :=
        hdisj k (List.mem_cons_of_mem a hkt) a List.mem_cons_self (Ne.symm hak) x hxk
      rw [List.idxOf_cons_ne _ hak, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.idxOf_append_of_notMem hxna, ih hl.2 hkt
          (fun b hb c hc hbc y hyb ↦
            hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc y hyb)]
      ring

private lemma mem_take_idxOf_of_pairwise {α : Type*} [DecidableEq α] {r : α → α → Prop}
    (hasym : ∀ a b : α, r a b → ¬ r b a) {l : List α} (hp : l.Pairwise r)
    {k : α} (hk : k ∈ l) (x : α) :
    x ∈ l.take (l.idxOf k) ↔ x ∈ l ∧ r x k := by
  have hk_lt : l.idxOf k < l.length := List.idxOf_lt_length_of_mem hk
  have hk_get : l[l.idxOf k] = k := List.getElem_idxOf hk_lt
  have hpair := List.pairwise_iff_getElem.mp hp
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hx
    have hi_lt : i < l.idxOf k := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hi_len : i < l.length := hi_lt.trans hk_lt
    refine ⟨List.mem_of_mem_take hx, ?_⟩
    simpa only [hk_get] using hpair i (l.idxOf k) hi_len hk_lt hi_lt
  · rintro ⟨hx, hxk⟩
    have hx_lt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
    have hx_get : l[l.idxOf x] = x := List.getElem_idxOf hx_lt
    have hidx_lt : l.idxOf x < l.idxOf k := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hxk_eq : x = k := (List.idxOf_inj hx).mp heq.symm
        exact hasym x k hxk (hxk_eq ▸ hxk)
      · have hkx : r k x := by
          simpa only [hk_get, hx_get] using hpair (l.idxOf k) (l.idxOf x) hk_lt hx_lt hlt
        exact hasym x k hxk hkx
    rw [List.mem_take_iff_getElem]
    exact ⟨l.idxOf x, Nat.lt_min.mpr ⟨hidx_lt, hx_lt⟩, hx_get⟩

private lemma take_idxOf_filter_range {n k : ℕ} (hk : k < n + 1) (hodd : Odd k) :
    ((paperOddWeights n).take ((paperOddWeights n).idxOf k)).toFinset =
      (Finset.Ico 1 k).filter Odd := by
  have hmem : k ∈ paperOddWeights n := by simp [paperOddWeights, hk, hodd]
  have hp : (paperOddWeights n).Pairwise (· < ·) :=
    (List.pairwise_lt_range (n := n + 1)).filter _
  ext r
  rw [List.mem_toFinset, mem_take_idxOf_of_pairwise (fun _ _ h ↦ Nat.lt_asymm h) hp hmem]
  simp only [paperOddWeights, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun ⟨⟨_, hrodd⟩, hrk⟩ ↦ ⟨⟨hrodd.pos, hrk⟩, hrodd⟩,
    fun ⟨⟨_, hrk⟩, hrodd⟩ ↦ ⟨⟨by omega, hrodd⟩, hrk⟩⟩

private lemma take_idxOf_revFilter_range {n k : ℕ} (hk : k < n + 1) (heven : Even k) :
    ((paperEvenWeights n).take ((paperEvenWeights n).idxOf k)).toFinset =
      (Finset.Ioc k n).filter Even := by
  have hmem : k ∈ paperEvenWeights n := by simp [paperEvenWeights, hk, heven]
  have hp : (paperEvenWeights n).Pairwise (· > ·) :=
    ((List.pairwise_reverse.mpr (List.pairwise_lt_range (n := n + 1))).imp fun h ↦ h).filter _
  ext r
  rw [List.mem_toFinset, mem_take_idxOf_of_pairwise (fun _ _ h ↦ Nat.lt_asymm h) hp hmem]
  simp only [paperEvenWeights, List.mem_filter, List.mem_reverse, List.mem_range,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨hrn, hreven⟩, hrk⟩ ↦ ⟨⟨hrk, by omega⟩, hreven⟩,
    fun ⟨⟨hrk, hrn⟩, hreven⟩ ↦ ⟨⟨by omega, hreven⟩, hrk⟩⟩

private lemma sum_odd_add_sum_even_choose (n : ℕ) :
    (∑ r ∈ (Finset.range (n + 1)).filter Odd, n.choose r) +
      (∑ r ∈ (Finset.range (n + 1)).filter Even, n.choose r) = 2 ^ n := by
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun r _ hodd heven ↦
    (Nat.not_odd_iff_even.mpr heven) hodd)]
  have hunion : (Finset.range (n + 1)).filter Odd ∪ (Finset.range (n + 1)).filter Even =
      Finset.range (n + 1) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hr ↦ (Nat.even_or_odd r).elim (fun he ↦ Or.inr ⟨hr, he⟩) (fun ho ↦ Or.inl ⟨hr, ho⟩)⟩
  rw [hunion, Nat.sum_range_choose]

/-- For `1 ≤ n`, the sum of odd binomial coefficients up to `n` equals `2 ^ (n - 1)`. -/
theorem sum_filter_odd_choose {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ (Finset.range (n + 1)).filter Odd, n.choose r = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have halt := Int.alternating_sum_range_choose_of_ne (n := m + 1) (Nat.succ_ne_zero m)
  have hsplit :
      (∑ r ∈ Finset.range (m + 2), ((-1 : ℤ) ^ r * ((m + 1).choose r : ℤ))) =
        (∑ r ∈ (Finset.range (m + 2)).filter Even, ((m + 1).choose r : ℤ)) -
          (∑ r ∈ (Finset.range (m + 2)).filter Odd, ((m + 1).choose r : ℤ)) := by
    have hunion := Finset.filter_union_filter_not_eq Even (Finset.range (m + 2))
    have hdisj : Disjoint ((Finset.range (m + 2)).filter Even)
        ((Finset.range (m + 2)).filter fun r ↦ ¬ Even r) :=
      Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h
    have hodd_eq : (Finset.range (m + 2)).filter (fun r ↦ ¬ Even r) =
        (Finset.range (m + 2)).filter Odd := by
      ext r; simp [Nat.not_even_iff_odd]
    conv_lhs => rw [← hunion, Finset.sum_union hdisj, hodd_eq]
    have h1 : (∑ r ∈ (Finset.range (m + 2)).filter Even,
          ((-1 : ℤ) ^ r * ((m + 1).choose r : ℤ))) =
        ∑ r ∈ (Finset.range (m + 2)).filter Even, ((m + 1).choose r : ℤ) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.neg_one_pow, one_mul]
    have h2 : (∑ r ∈ (Finset.range (m + 2)).filter Odd,
          ((-1 : ℤ) ^ r * ((m + 1).choose r : ℤ))) =
        - ∑ r ∈ (Finset.range (m + 2)).filter Odd, ((m + 1).choose r : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [(Finset.mem_filter.mp hr).2.neg_one_pow, neg_one_mul]
    rw [h1, h2, sub_eq_add_neg]
  rw [hsplit] at halt
  have htot := sum_odd_add_sum_even_choose (m + 1)
  have htot_z : ((∑ r ∈ (Finset.range (m + 2)).filter Odd, (m + 1).choose r : ℕ) : ℤ) +
      ((∑ r ∈ (Finset.range (m + 2)).filter Even, (m + 1).choose r : ℕ) : ℤ) =
      (2 ^ (m + 1) : ℤ) := by exact_mod_cast htot
  have heq_z : (∑ r ∈ (Finset.range (m + 2)).filter Odd, ((m + 1).choose r : ℤ)) = 2 ^ m := by
    have hpow : (2 ^ (m + 1) : ℤ) = 2 * 2 ^ m := by ring
    push_cast at htot_z
    linarith
  exact_mod_cast heq_z

/-- For `1 ≤ n`, the sum of even binomial coefficients up to `n` equals `2 ^ (n - 1)`. -/
theorem sum_filter_even_choose {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ (Finset.range (n + 1)).filter Even, n.choose r = 2 ^ (n - 1) := by
  have h1 := sum_odd_add_sum_even_choose n
  have h2 := sum_filter_odd_choose hn
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ]; ring
  omega

/-- Exact value of `paperBijection n x` when `x` has odd Hamming weight `i`. -/
theorem paperBijection_of_odd_weight {n : ℕ} {x : Fin n → Bool} (hodd : Odd (bitWeight x)) :
    paperBijection n x =
      (∑ r ∈ (Finset.Icc 1 (bitWeight x)).filter Odd, n.choose r) - (succAfterRev x).card := by
  have hle : bitWeight x ≤ n := bitWeight_le x
  have hmem_odd : x ∈ (paperOddWeights n).flatMap (revLexWeightList n) := by
    rw [List.mem_flatMap]
    exact ⟨bitWeight x, by simp [paperOddWeights, Nat.lt_succ_of_le hle, hodd],
      mem_revLexWeightList.mpr rfl⟩
  rw [paperBijection_def, paperSeq, List.idxOf_append_of_mem hmem_odd]
  have hodd_nd : (paperOddWeights n).Nodup := List.nodup_range.filter _
  have hflat := idxOf_flatMap_of_mem hodd_nd
    (by simp [paperOddWeights, Nat.lt_succ_of_le hle, hodd])
    (mem_revLexWeightList.mpr rfl : x ∈ revLexWeightList n (bitWeight x))
    (fun a _ b _ hab y hya hyb ↦ by
      rw [mem_revLexWeightList] at hya hyb
      exact hab (hya.symm.trans hyb))
  rw [hflat]
  have hsum_take :
      (((paperOddWeights n).take ((paperOddWeights n).idxOf (bitWeight x))).map
          (fun a ↦ (revLexWeightList n a).length)).sum =
        ∑ r ∈ (Finset.Ico 1 (bitWeight x)).filter Odd, n.choose r := by
    have hnd_take : ((paperOddWeights n).take ((paperOddWeights n).idxOf (bitWeight x))).Nodup :=
      hodd_nd.sublist (List.take_sublist _ _)
    rw [← List.sum_toFinset _ hnd_take, take_idxOf_filter_range (Nat.lt_succ_of_le hle) hodd]
    exact Finset.sum_congr rfl fun r _ ↦ revLexWeightList_length n r
  rw [hsum_take]
  have hsplit_icc :
      (Finset.Icc 1 (bitWeight x)).filter Odd =
        insert (bitWeight x) ((Finset.Ico 1 (bitWeight x)).filter Odd) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    have hpos := hodd.pos
    refine ⟨fun ⟨⟨hr1, hri⟩, hrodd⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hri with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hr1, hlt⟩, hrodd⟩
    · rintro (rfl | ⟨⟨hr1, hlt⟩, hrodd⟩)
      · exact ⟨⟨hpos, le_rfl⟩, hodd⟩
      · exact ⟨⟨hr1, hlt.le⟩, hrodd⟩
  have hnot : bitWeight x ∉ (Finset.Ico 1 (bitWeight x)).filter Odd := by simp
  rw [hsplit_icc, Finset.sum_insert hnot]
  obtain ⟨hidx, hsucc_le⟩ := idxOf_revLexWeightList x
  rw [hidx]
  omega

/-- Exact value of `paperBijection n x` when `x` has even Hamming weight `j`. -/
theorem paperBijection_of_even_weight {n : ℕ} {x : Fin n → Bool} (heven : Even (bitWeight x)) :
    paperBijection n x =
      2 ^ n - (∑ r ∈ (Finset.Icc 0 (bitWeight x)).filter Even, n.choose r) +
        (precBeforeLex x).card + 1 := by
  have hle : bitWeight x ≤ n := bitWeight_le x
  have hnot_odd : x ∉ (paperOddWeights n).flatMap (revLexWeightList n) := by
    rw [List.mem_flatMap]
    rintro ⟨i, hi, hxi⟩
    simp only [paperOddWeights, List.mem_filter, decide_eq_true_eq] at hi
    rw [mem_revLexWeightList] at hxi
    exact (Nat.not_odd_iff_even.mpr (hxi ▸ heven)) hi.2
  rw [paperBijection_def, paperSeq, List.idxOf_append_of_notMem hnot_odd]
  have heven_nd : (paperEvenWeights n).Nodup := (List.nodup_reverse.mpr List.nodup_range).filter _
  have hflat := idxOf_flatMap_of_mem heven_nd
    (by simp [paperEvenWeights, Nat.lt_succ_of_le hle, heven])
    (mem_lexWeightList.mpr rfl : x ∈ lexWeightList n (bitWeight x))
    (fun a _ b _ hab y hya hyb ↦ by
      rw [mem_lexWeightList] at hya hyb
      exact hab (hya.symm.trans hyb))
  rw [hflat, idxOf_lexWeightList]
  have hodd_len :
      ((paperOddWeights n).flatMap (revLexWeightList n)).length =
        ∑ r ∈ (Finset.range (n + 1)).filter Odd, n.choose r := by
    have hnd : (paperOddWeights n).Nodup := List.nodup_range.filter _
    rw [List.length_flatMap, ← List.sum_toFinset _ hnd]
    have htofin : (paperOddWeights n).toFinset = (Finset.range (n + 1)).filter Odd := by
      ext r; simp [paperOddWeights]
    rw [htofin]
    exact Finset.sum_congr rfl fun r _ ↦ revLexWeightList_length n r
  have hsum_take :
      (((paperEvenWeights n).take ((paperEvenWeights n).idxOf (bitWeight x))).map
          (fun a ↦ (lexWeightList n a).length)).sum =
        ∑ r ∈ (Finset.Ioc (bitWeight x) n).filter Even, n.choose r := by
    have hnd_take :
        ((paperEvenWeights n).take ((paperEvenWeights n).idxOf (bitWeight x))).Nodup :=
      heven_nd.sublist (List.take_sublist _ _)
    rw [← List.sum_toFinset _ hnd_take, take_idxOf_revFilter_range (Nat.lt_succ_of_le hle) heven]
    exact Finset.sum_congr rfl fun r _ ↦ lexWeightList_length n r
  rw [hodd_len, hsum_take]
  have hsplit_even :
      (Finset.range (n + 1)).filter Even =
        (Finset.Icc 0 (bitWeight x)).filter Even ∪ (Finset.Ioc (bitWeight x) n).filter Even := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
      Finset.mem_Ioc]
    rcases le_or_gt r (bitWeight x) with hrle | hrgt
    · exact ⟨fun ⟨_, he⟩ ↦ Or.inl ⟨⟨Nat.zero_le _, hrle⟩, he⟩,
        fun h ↦ h.elim (fun ⟨_, he⟩ ↦ ⟨by omega, he⟩) (fun ⟨⟨hlt, _⟩, he⟩ ↦ by omega)⟩
    · exact ⟨fun ⟨hrn, he⟩ ↦ Or.inr ⟨⟨hrgt, by omega⟩, he⟩,
        fun h ↦ h.elim (fun ⟨⟨_, hrle⟩, _⟩ ↦ by omega) (fun ⟨⟨_, hrn⟩, he⟩ ↦ ⟨by omega, he⟩)⟩
  have hdisj_even :
      Disjoint ((Finset.Icc 0 (bitWeight x)).filter Even)
        ((Finset.Ioc (bitWeight x) n).filter Even) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have htot := sum_odd_add_sum_even_choose n
  rw [hsplit_even, Finset.sum_union hdisj_even] at htot
  omega

/-- For `1 ≤ n`, the first `2 ^ (n - 1)` strings in $S_n$ (i.e., those with
`paperBijection n x ≤ 2 ^ (n - 1)`) are precisely the `n`-bit strings of odd Hamming weight. -/
theorem paperBijection_le_two_pow_sub_one_iff_odd {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    paperBijection n x ≤ 2 ^ (n - 1) ↔ Odd (bitWeight x) := by
  have hwle : bitWeight x ≤ n := bitWeight_le x
  rcases Nat.even_or_odd (bitWeight x) with heven | hodd
  · refine ⟨fun hle ↦ ?_, fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr heven)⟩
    rw [paperBijection_of_even_weight heven] at hle
    have hsub :
        (Finset.Icc 0 (bitWeight x)).filter Even ⊆ (Finset.range (n + 1)).filter Even := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢
      exact ⟨by omega, hr.2⟩
    have hsum_le :
        ∑ r ∈ (Finset.Icc 0 (bitWeight x)).filter Even, n.choose r ≤
          ∑ r ∈ (Finset.range (n + 1)).filter Even, n.choose r :=
      Finset.sum_le_sum_of_subset hsub
    rw [sum_filter_even_choose hn] at hsum_le
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [pow_succ]; ring
    omega
  · refine ⟨fun _ ↦ hodd, fun _ ↦ ?_⟩
    rw [paperBijection_of_odd_weight hodd]
    have hsub :
        (Finset.Icc 1 (bitWeight x)).filter Odd ⊆ (Finset.range (n + 1)).filter Odd := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢
      exact ⟨by omega, hr.2⟩
    have hsum_le :
        ∑ r ∈ (Finset.Icc 1 (bitWeight x)).filter Odd, n.choose r ≤
          ∑ r ∈ (Finset.range (n + 1)).filter Odd, n.choose r :=
      Finset.sum_le_sum_of_subset hsub
    rw [sum_filter_odd_choose hn] at hsum_le
    omega

/-- For odd `n` and any `n`-bit string `x` of odd Hamming weight,
`paperBijection n x + 2 ^ (n - 1) = paperBijection n (bitCompl x)`. -/
theorem paperBijection_bitCompl_of_odd {n : ℕ} (hn : Odd n) {x : Fin n → Bool}
    (hx : Odd (bitWeight x)) :
    paperBijection n x + 2 ^ (n - 1) = paperBijection n (bitCompl x) := by
  have hn_pos : 1 ≤ n := hn.pos
  have hwle : bitWeight x ≤ n := bitWeight_le x
  have hc_even : Even (bitWeight (bitCompl x)) := by
    rw [bitWeight_bitCompl]
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hx
    exact ⟨a - b, by omega⟩
  rw [paperBijection_of_odd_weight hx, paperBijection_of_even_weight hc_even, bitWeight_bitCompl]
  have hprec_eq :
      (precBeforeLex (bitCompl x)).card =
        n.choose (bitWeight x) - 1 - (succAfterRev x).card := by
    have himg :
        precBeforeLex (bitCompl x) =
          (Finset.univ.filter fun z : Fin n → Bool ↦
            bitWeight z = bitWeight x ∧ toLex x < toLex z).image bitCompl := by
      ext w
      simp only [precBeforeLex_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        bitWeight_bitCompl]
      refine ⟨fun ⟨hw1, hw2⟩ ↦ ⟨bitCompl w, ⟨?_, ?_⟩, bitCompl_bitCompl w⟩, ?_⟩
      · rw [bitWeight_bitCompl]; have := bitWeight_le w; omega
      · simpa only [bitCompl_bitCompl] using toLex_bitCompl_lt_iff.mpr hw2
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        exact ⟨by rw [bitWeight_bitCompl, hz1], by simpa only [toLex_bitCompl_lt_iff] using hz2⟩
    rw [himg, Finset.card_image_of_injective _ (bitCompl_injective n)]
    have hcard_eq := card_filter_bitWeight_eq_split x
    omega
  have hsum_symm :
      ∑ r ∈ (Finset.Icc 0 (n - bitWeight x)).filter Even, n.choose r =
        ∑ r ∈ (Finset.Icc (bitWeight x) n).filter Odd, n.choose r := by
    refine Finset.sum_bij (fun r _ ↦ n - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      obtain ⟨⟨hr0, hrle⟩, hreven⟩ := hr
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := hreven
      exact ⟨a - b, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hxr, hrn⟩, hrodd⟩ := hr
      refine ⟨n - r, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := hrodd
      exact ⟨a - b, by omega⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      exact (Nat.choose_symm (by omega : r ≤ n)).symm
  have hsum_odd_full := sum_filter_odd_choose hn_pos
  have hsplit_odd :
      (Finset.range (n + 1)).filter Odd =
        (Finset.Icc 1 (bitWeight x)).filter Odd ∪
          (Finset.Ioc (bitWeight x) n).filter Odd := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
      Finset.mem_Ioc]
    refine ⟨fun ⟨hrn, hrodd⟩ ↦ ?_, ?_⟩
    · rcases le_or_gt r (bitWeight x) with hle' | hgt'
      · exact Or.inl ⟨⟨hrodd.pos, hle'⟩, hrodd⟩
      · exact Or.inr ⟨⟨hgt', by omega⟩, hrodd⟩
    · rintro (⟨⟨_, _⟩, hrodd⟩ | ⟨⟨_, hrn⟩, hrodd⟩)
      · exact ⟨by omega, hrodd⟩
      · exact ⟨by omega, hrodd⟩
  have hdisj_odd :
      Disjoint ((Finset.Icc 1 (bitWeight x)).filter Odd)
        ((Finset.Ioc (bitWeight x) n).filter Odd) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hicc_eq :
      (Finset.Icc (bitWeight x) n).filter Odd =
        insert (bitWeight x) ((Finset.Ioc (bitWeight x) n).filter Odd) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨h1, h2⟩, ho⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, h2⟩, ho⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, ho⟩)
      · exact ⟨⟨le_rfl, hwle⟩, hx⟩
      · exact ⟨⟨h1.le, h2⟩, ho⟩
  have hnot_ioc : bitWeight x ∉ (Finset.Ioc (bitWeight x) n).filter Odd := by simp
  rw [hsplit_odd, Finset.sum_union hdisj_odd] at hsum_odd_full
  rw [hsum_symm, hicc_eq, Finset.sum_insert hnot_ioc, hprec_eq]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ]; ring
  have hsucc_le : (succAfterRev x).card + 1 ≤ n.choose (bitWeight x) :=
    (idxOf_revLexWeightList x).2
  have hmem_x : bitWeight x ∈ (Finset.Icc 1 (bitWeight x)).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx.pos, le_rfl⟩, hx⟩
  have h1 := Finset.single_le_sum (f := fun r ↦ n.choose r) (fun _ _ ↦ Nat.zero_le _) hmem_x
  rw [hpow]
  omega

end PaperBijection

/-! ### 2. Exact Ordering Strength Evaluations on $Q_3$, $Q_4$, and $Q_5$ -/

section SmallCases

private lemma orderingStrength_eq_sup_update {n : ℕ} (f : (Fin n → Bool) → ℕ) :
    (hypercubeGraph n).orderingStrength f =
      (Finset.univ : Finset (Fin n → Bool)).sup fun x ↦
        (Finset.univ : Finset (Fin n)).sup fun i ↦ f x + f (Function.update x i (!x i)) := by
  refine le_antisymm ?_ ?_
  · rw [orderingStrength_le_iff]
    intro u v huv
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp huv
    exact (Finset.le_sup (f := fun j ↦ f u + f (Function.update u j (!u j)))
      (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun x ↦
        (Finset.univ : Finset (Fin n)).sup fun j ↦ f x + f (Function.update x j (!x j)))
        (Finset.mem_univ u))
  · refine Finset.sup_le fun x _ ↦ Finset.sup_le fun i _ ↦ ?_
    exact add_le_orderingStrength f
      (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩)

/-- Exact ordering strength of `paperBijection 3` on `Q_3` is `11`. -/
theorem orderingStrength_hypercubeGraph_paperBijection_three :
    (hypercubeGraph 3).orderingStrength (paperBijection 3) = 11 := by
  rw [orderingStrength_eq_sup_update]
  decide

/-- Exact ordering strength of `paperBijection 4` on `Q_4` is `21`. -/
theorem orderingStrength_hypercubeGraph_paperBijection_four :
    (hypercubeGraph 4).orderingStrength (paperBijection 4) = 21 := by
  rw [orderingStrength_eq_sup_update]
  decide

/-- Exact ordering strength of `paperBijection 5` on `Q_5` is `40`. -/
theorem orderingStrength_hypercubeGraph_paperBijection_five :
    (hypercubeGraph 5).orderingStrength (paperBijection 5) = 40 := by
  rw [orderingStrength_eq_sup_update]
  decide

end SmallCases

end Papers.arxiv_2507_21908
