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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Order.PiLex

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Bitstring Weight, Complement, and Lexicographic Order

This module formalizes the binary-string primitives and lexicographic comparison lemmas used in
Huggan, Messinger, and Pearson (`arXiv:2507.21908`), built on `SimpleGraph.hypercubeGraph n`:

1. **Hamming weight, one's complement, and bit prefix/suffix operations**: `bitWeight`, `bitCompl`,
   `appendBit`, `initBits`, `prependBit`, `tailBits`, and their adjacency and weight laws.
2. **Lexicographic order on `Fin n → Bool`**: coordinate-witness characterization `toLex_lt_iff`,
   scoped decidability `instDecidableLexLt`, `Fin.cons` / `Fin.snoc` order decompositions, and
   one's-complement order reversal `toLex_bitCompl_lt_iff`.

## Main declarations

- `Papers.arxiv_2507_21908.bitWeight`, `Papers.arxiv_2507_21908.bitCompl`,
  `Papers.arxiv_2507_21908.appendBit`, `Papers.arxiv_2507_21908.initBits`,
  `Papers.arxiv_2507_21908.prependBit`, `Papers.arxiv_2507_21908.tailBits`.
- `Papers.arxiv_2507_21908.bitWeight_adj_eq_add_or_sub`,
  `Papers.arxiv_2507_21908.even_bitWeight_of_adj_of_odd`,
  `Papers.arxiv_2507_21908.hypercubeGraph_adj_bitCompl_iff`,
  `Papers.arxiv_2507_21908.hypercubeGraph_adj_appendBit`,
  `Papers.arxiv_2507_21908.prependBit_appendBit`.
- `Papers.arxiv_2507_21908.toLex_lt_iff`, `Papers.arxiv_2507_21908.toLex_cons_lt_iff`,
  `Papers.arxiv_2507_21908.toLex_snoc_lt_iff`, `Papers.arxiv_2507_21908.toLex_bitCompl_lt_iff`,
  `Papers.arxiv_2507_21908.toLex_cons_false_lt_true`,
  `Papers.arxiv_2507_21908.toLex_cons_same_lt_iff`.

## Source correspondence

Corresponds to the binary-string notation and lexicographic conventions in Section 2 of
`Strength_MessingerHuggan.tex`
(`arXiv:2507.21908`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_21908

open Finset SimpleGraph

/-! ### 1. Hamming Weight, One's Complement, and Bit Append / Prepend -/

section Bitstrings

/-- The Hamming weight (number of `1`-bits / `true` coordinates) of an `n`-bit string. -/
@[expose]
def bitWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ x i = true)

/-- Definitional expansion of `bitWeight`. -/
theorem bitWeight_def {n : ℕ} (x : Fin n → Bool) :
    bitWeight x = #(Finset.univ.filter fun i : Fin n ↦ x i = true) := rfl

/-- The Hamming weight of an `n`-bit string is at most `n`. -/
theorem bitWeight_le {n : ℕ} (x : Fin n → Bool) : bitWeight x ≤ n := by
  rw [bitWeight_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- The all-zeros `n`-bit string has Hamming weight `0`. -/
@[simp]
theorem bitWeight_const_false (n : ℕ) : bitWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [bitWeight_def]

/-- The all-ones `n`-bit string has Hamming weight `n`. -/
@[simp]
theorem bitWeight_const_true (n : ℕ) : bitWeight (fun _ : Fin n ↦ true) = n := by
  simp [bitWeight_def]

/-- Prefixing a bit `b` onto an `n`-bit string adds `b.toNat` to its Hamming weight. -/
@[simp]
theorem bitWeight_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    bitWeight (Fin.cons b x) = b.toNat + bitWeight x := by
  rw [bitWeight_def, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [bitWeight_def, Finset.card_filter]
  cases b <;> simp

/-- Appending a bit `b` onto an `n`-bit string adds `b.toNat` to its Hamming weight. -/
@[simp]
theorem bitWeight_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    bitWeight (Fin.snoc x b) = bitWeight x + b.toNat := by
  rw [bitWeight_def, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [bitWeight_def, Finset.card_filter]
  cases b <;> simp

/-- Flipping a single coordinate changes `bitWeight` by `1`. -/
theorem bitWeight_update_not {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitWeight (Function.update x i (!x i)) =
      if x i = true then bitWeight x - 1 else bitWeight x + 1 := by
  have hsum :
      bitWeight (Function.update x i (!x i)) + (if x i = true then 1 else 0) =
        bitWeight x + (if (!x i) = true then 1 else 0) := by
    rw [bitWeight_def, Finset.card_filter, bitWeight_def, Finset.card_filter]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if x j = true then 1 else 0)
      (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if Function.update x i (!x i) j = true then 1 else 0) =
          ∑ j ∈ Finset.univ.erase i, (if x j = true then 1 else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, hrest]
    omega
  cases hxi : x i
  · simp_all
  · simp_all; omega

/-- Adjacent vertices in `hypercubeGraph n` have weights differing by `1`. -/
theorem bitWeight_adj_eq_add_or_sub {n : ℕ} {x y : Fin n → Bool}
    (hxy : (hypercubeGraph n).Adj x y) :
    bitWeight x = bitWeight y + 1 ∨ bitWeight y = bitWeight x + 1 := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxy
  rw [bitWeight_update_not]
  cases hxi : x i
  · simp
  · have hpos : 1 ≤ bitWeight x := by
      rw [bitWeight_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
    simp
    omega

/-- If `x` and `y` are adjacent in `Q_n` and `x` has odd weight, then `y` has even weight equal to
`bitWeight x - 1` or `bitWeight x + 1`. -/
theorem even_bitWeight_of_adj_of_odd {n : ℕ} {x y : Fin n → Bool}
    (hxy : (hypercubeGraph n).Adj x y) (hx : Odd (bitWeight x)) :
    Even (bitWeight y) ∧ (bitWeight y = bitWeight x - 1 ∨ bitWeight y = bitWeight x + 1) := by
  rcases bitWeight_adj_eq_add_or_sub hxy with h | h
  · refine ⟨?_, Or.inl (by omega)⟩
    rw [h] at hx
    exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hx)
  · refine ⟨?_, Or.inr h⟩
    rw [h]
    exact hx.add_one

/-- The one's complement $\overline{x}$ of an `n`-bit string `x`, flipping every bit. -/
@[expose]
def bitCompl {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun i ↦ !x i

/-- Definitional expansion of `bitCompl`. -/
theorem bitCompl_def {n : ℕ} (x : Fin n → Bool) : bitCompl x = fun i ↦ !x i := rfl

/-- Evaluation of `bitCompl` at a coordinate. -/
@[simp, grind =]
theorem bitCompl_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) : bitCompl x i = !x i := rfl

/-- One's complement is an involution. -/
@[simp]
theorem bitCompl_bitCompl {n : ℕ} (x : Fin n → Bool) : bitCompl (bitCompl x) = x := by
  ext i
  simp

/-- One's complement is injective. -/
theorem bitCompl_injective (n : ℕ) : Function.Injective (@bitCompl n) := by
  intro x y h
  have := congrArg bitCompl h
  simpa using this

/-- One's complement interacts cleanly with `Fin.cons`. -/
@[simp]
theorem bitCompl_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    bitCompl (Fin.cons b x) = Fin.cons (!b) (bitCompl x) := by
  ext i
  cases i using Fin.cases <;> simp

/-- One's complement interacts cleanly with `Fin.snoc`. -/
@[simp]
theorem bitCompl_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    bitCompl (Fin.snoc x b) = Fin.snoc (bitCompl x) (!b) := by
  ext i
  cases i using Fin.lastCases <;> simp

/-- The one's complement of an `n`-bit string of weight `k` has weight `n - k`. -/
@[simp]
theorem bitWeight_bitCompl {n : ℕ} (x : Fin n → Bool) :
    bitWeight (bitCompl x) = n - bitWeight x := by
  rw [bitWeight_def, bitWeight_def]
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ bitCompl x i = true) =
        (Finset.univ.filter fun i : Fin n ↦ x i = true)ᶜ := by
    ext i
    simp [Bool.not_eq_true]
  rw [hfilter, Finset.card_compl, Fintype.card_fin]

/-- One's complement is an automorphism of `hypercubeGraph n`. -/
theorem hypercubeGraph_adj_bitCompl_iff {n : ℕ} {x y : Fin n → Bool} :
    (hypercubeGraph n).Adj (bitCompl x) (bitCompl y) ↔ (hypercubeGraph n).Adj x y := by
  simp only [hypercubeGraph_adj, bitCompl_apply, ne_eq, Bool.not_inj_iff]

/-- Appending bit `b` onto an `(n - 1)`-bit string `w` when `1 ≤ n`. -/
@[expose]
def appendBit {n : ℕ} (_hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) : Fin n → Bool :=
  fun i ↦ if h : i.1 < n - 1 then w ⟨i.1, h⟩ else b

/-- Definitional expansion of `appendBit`. -/
theorem appendBit_def {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    appendBit hn w b = fun i ↦ if h : i.1 < n - 1 then w ⟨i.1, h⟩ else b := rfl

/-- Dropping the last bit of an `n`-bit string when `1 ≤ n`. -/
@[expose]
def initBits {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : Fin (n - 1) → Bool :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- Definitional expansion of `initBits`. -/
theorem initBits_def {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    initBits hn x = fun i ↦ x ⟨i.1, by omega⟩ := rfl

/-- Prefixing bit `b` onto an `(n - 1)`-bit string `w` when `1 ≤ n`. -/
@[expose]
def prependBit {n : ℕ} (hn : 1 ≤ n) (b : Bool) (w : Fin (n - 1) → Bool) : Fin n → Bool :=
  fun i ↦ if h : i.1 = 0 then b else w ⟨i.1 - 1, by omega⟩

/-- Definitional expansion of `prependBit`. -/
theorem prependBit_def {n : ℕ} (hn : 1 ≤ n) (b : Bool) (w : Fin (n - 1) → Bool) :
    prependBit hn b w = fun i ↦ if h : i.1 = 0 then b else w ⟨i.1 - 1, by omega⟩ := rfl

/-- Dropping the first bit of an `n`-bit string when `1 ≤ n`. -/
@[expose]
def tailBits {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : Fin (n - 1) → Bool :=
  fun i ↦ x ⟨i.1 + 1, by omega⟩

/-- Definitional expansion of `tailBits`. -/
theorem tailBits_def {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    tailBits hn x = fun i ↦ x ⟨i.1 + 1, by omega⟩ := rfl

/-- The last bit of `appendBit hn w b` is `b`. -/
@[simp]
theorem appendBit_last {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    appendBit hn w b ⟨n - 1, by omega⟩ = b := by
  simp [appendBit]

/-- Earlier coordinates of `appendBit hn w b` recover `w`. -/
@[simp]
theorem appendBit_cast {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool)
    (i : Fin (n - 1)) : appendBit hn w b ⟨i.1, by omega⟩ = w i := by
  simp [appendBit, i.isLt]

/-- `appendBit` and `initBits` reconstruct `x` from its initial `(n - 1)` bits and last bit. -/
theorem appendBit_initBits {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    appendBit hn (initBits hn x) (x ⟨n - 1, by omega⟩) = x := by
  ext i
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hi | hi
  · have := appendBit_cast hn (initBits hn x) (x ⟨n - 1, by omega⟩) ⟨i.1, hi⟩
    simpa [initBits] using this
  · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext hi
    rw [heq, appendBit_last]

/-- `initBits` of `appendBit` recovers `w`. -/
@[simp]
theorem initBits_appendBit {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    initBits hn (appendBit hn w b) = w := by
  ext i
  exact appendBit_cast hn w b i

/-- `appendBit` is injective in `(w, b)`. -/
theorem appendBit_inj {n : ℕ} (hn : 1 ≤ n) {w₁ w₂ : Fin (n - 1) → Bool} {b₁ b₂ : Bool} :
    appendBit hn w₁ b₁ = appendBit hn w₂ b₂ ↔ w₁ = w₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hw, hb⟩ ↦ hw ▸ hb ▸ rfl⟩
  · simpa only [initBits_appendBit] using congrArg (initBits hn) h
  · have := congrFun h ⟨n - 1, by omega⟩
    simpa only [appendBit_last] using this

/-- On `Fin (m + 1) → Bool`, `appendBit` reduces to `Fin.snoc`. -/
theorem appendBit_succ {m : ℕ} (w : Fin m → Bool) (b : Bool) :
    appendBit (Nat.succ_pos m) w b = Fin.snoc w b := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [appendBit]
  | cast j => simp [appendBit, j.isLt]

/-- Weight of `appendBit hn w b`. -/
@[simp]
theorem bitWeight_appendBit {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    bitWeight (appendBit hn w b) = bitWeight w + b.toNat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [appendBit_succ, bitWeight_snoc]

/-- Complement of `appendBit`. -/
@[simp]
theorem bitCompl_appendBit {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    bitCompl (appendBit hn w b) = appendBit hn (bitCompl w) (!b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [appendBit_succ, bitCompl_snoc, appendBit_succ]

/-- `appendBit hn w true` and `appendBit hn w false` are adjacent in `hypercubeGraph n`. -/
theorem hypercubeGraph_adj_appendBit {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) :
    (hypercubeGraph n).Adj (appendBit hn w true) (appendBit hn w false) := by
  refine ⟨⟨n - 1, by omega⟩, by simp, fun j hj ↦ ?_⟩
  have hjlt : j.1 < n - 1 := by
    have := j.isLt
    have hne : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
    omega
  have hj_eq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
  rw [hj_eq]
  exact (appendBit_cast hn w true ⟨j.1, hjlt⟩).trans
    (appendBit_cast hn w false ⟨j.1, hjlt⟩).symm

/-- The first bit of `prependBit hn b w` is `b`. -/
@[simp]
theorem prependBit_zero {n : ℕ} (hn : 1 ≤ n) (b : Bool) (w : Fin (n - 1) → Bool) :
    prependBit hn b w ⟨0, hn⟩ = b := by
  simp [prependBit]

/-- Tail coordinates of `prependBit hn b w` recover `w`. -/
@[simp]
theorem prependBit_succ {n : ℕ} (hn : 1 ≤ n) (b : Bool) (w : Fin (n - 1) → Bool)
    (i : Fin (n - 1)) : prependBit hn b w ⟨i.1 + 1, by omega⟩ = w i := by
  simp [prependBit]

/-- `prependBit` and `tailBits` reconstruct `x`. -/
theorem prependBit_tailBits {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    prependBit hn (x ⟨0, hn⟩) (tailBits hn x) = x := by
  ext i
  cases hi : i.1 with
  | zero =>
    have heq : i = ⟨0, hn⟩ := Fin.ext hi
    rw [heq, prependBit_zero]
  | succ k =>
    have hk : k < n - 1 := by have := i.isLt; omega
    have heq : i = ⟨k + 1, by omega⟩ := Fin.ext hi
    rw [heq]
    exact prependBit_succ hn (x ⟨0, hn⟩) (tailBits hn x) ⟨k, hk⟩

/-- `tailBits` of `prependBit` recovers `w`. -/
@[simp]
theorem tailBits_prependBit {n : ℕ} (hn : 1 ≤ n) (b : Bool) (w : Fin (n - 1) → Bool) :
    tailBits hn (prependBit hn b w) = w := by
  ext i
  exact prependBit_succ hn b w i

/-- On `Fin (m + 1) → Bool`, `prependBit` reduces to `Fin.cons`. -/
theorem prependBit_succ_dim {m : ℕ} (b : Bool) (w : Fin m → Bool) :
    prependBit (Nat.succ_pos m) b w = Fin.cons b w := by
  ext i
  cases i using Fin.cases with
  | zero => simp [prependBit]
  | succ j => simp [prependBit]

/-- Weight of `prependBit hn b w`. -/
@[simp]
theorem bitWeight_prependBit {n : ℕ} (hn : 1 ≤ n) (b : Bool) (w : Fin (n - 1) → Bool) :
    bitWeight (prependBit hn b w) = b.toNat + bitWeight w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [prependBit_succ_dim, bitWeight_cons]

/-- Complement of `prependBit`. -/
@[simp]
theorem bitCompl_prependBit {n : ℕ} (hn : 1 ≤ n) (b : Bool) (w : Fin (n - 1) → Bool) :
    bitCompl (prependBit hn b w) = prependBit hn (!b) (bitCompl w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [prependBit_succ_dim, bitCompl_cons, prependBit_succ_dim]

/-- `prependBit` and `appendBit` commute for `2 ≤ n`. -/
theorem prependBit_appendBit {n : ℕ} (hn : 2 ≤ n) (b : Bool) (u : Fin (n - 2) → Bool) (c : Bool) :
    prependBit (by omega) b (appendBit (by omega) u c) =
      appendBit (by omega) (prependBit (by omega) b u) c := by
  ext i
  dsimp only [prependBit, appendBit]
  by_cases h0 : i.1 = 0
  · have hlt : (0 : ℕ) < n - 1 := by omega
    simp [h0, hlt]
  · by_cases hlt : i.1 < n - 1
    · have hlt2 : i.1 - 1 < n - 1 - 1 := by omega
      simp [h0, hlt, hlt2]
    · have hge : ¬ (i.1 - 1 < n - 1 - 1) := by have := i.isLt; omega
      simp [h0, hlt, hge]

end Bitstrings

/-! ### 2. Lexicographic Order on Bitstrings -/

section LexOrder

/-- Explicit coordinate-witness characterization of `toLex x < toLex y` on `Fin n → Bool`. -/
theorem toLex_lt_iff {n : ℕ} {x y : Fin n → Bool} :
    toLex x < toLex y ↔ ∃ k : Fin n, (∀ j < k, x j = y j) ∧ x k = false ∧ y k = true := by
  change Pi.Lex (· < ·) (· < ·) x y ↔ _
  simp only [Pi.Lex, Bool.lt_iff]

/-- Scoped decidable relation instance for `toLex x < toLex y` on `Fin n → Bool`. -/
scoped instance instDecidableLexLt {n : ℕ} :
    DecidableRel (fun x y : Fin n → Bool ↦ toLex x < toLex y) := fun x y ↦
  decidable_of_iff
    (∃ k : Fin n, (∀ j : Fin n, j < k → x j = y j) ∧ x k = false ∧ y k = true)
    toLex_lt_iff.symm

/-- `toLex` strict comparison under `Fin.cons`. -/
theorem toLex_cons_lt_iff {n : ℕ} {b c : Bool} {x y : Fin n → Bool} :
    toLex (Fin.cons (α := fun _ ↦ Bool) b x) <
        toLex (Fin.cons (α := fun _ ↦ Bool) c y) ↔
      (b = false ∧ c = true) ∨ (b = c ∧ toLex x < toLex y) := by
  rw [toLex_lt_iff, toLex_lt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hkx, hky⟩
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hkx hky
      exact Or.inl ⟨hkx, hky⟩
    | succ j =>
      refine Or.inr ⟨?_, j, fun j' hj' ↦ ?_, by simpa using hkx, by simpa using hky⟩
      · simpa using hk 0 (Fin.lt_def.mpr (Nat.zero_lt_succ j.1))
      · simpa using hk j'.succ (Fin.succ_lt_succ_iff.mpr hj')
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, j, hj, hjx, hjy⟩)
    · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp, by simp⟩
    · refine ⟨j.succ, fun k hk ↦ ?_, by simpa using hjx, by simpa using hjy⟩
      cases k using Fin.cases with
      | zero => simp
      | succ k' => simpa using hj k' (Fin.succ_lt_succ_iff.mp hk)

/-- `toLex` strict comparison under `Fin.snoc`. -/
theorem toLex_snoc_lt_iff {n : ℕ} {x y : Fin n → Bool} {b c : Bool} :
    toLex (Fin.snoc (α := fun _ ↦ Bool) x b) <
        toLex (Fin.snoc (α := fun _ ↦ Bool) y c) ↔
      toLex x < toLex y ∨ (x = y ∧ b = false ∧ c = true) := by
  rw [toLex_lt_iff, toLex_lt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hkx, hky⟩
    cases k using Fin.lastCases with
    | last =>
      refine Or.inr ⟨funext fun j ↦ ?_, by simpa using hkx, by simpa using hky⟩
      simpa using hk j.castSucc (Fin.castSucc_lt_last j)
    | cast j =>
      refine Or.inl ⟨j, fun j' hj' ↦ ?_, by simpa using hkx, by simpa using hky⟩
      simpa using hk j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj')
  · rintro (⟨j, hj, hjx, hjy⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨j.castSucc, fun k hk ↦ ?_, by simpa using hjx, by simpa using hjy⟩
      cases k using Fin.lastCases with
      | last => exact absurd hk (not_lt.mpr (Fin.le_last j.castSucc))
      | cast k' => simpa using hj k' (Fin.castSucc_lt_castSucc_iff.mp hk)
    · refine ⟨Fin.last n, fun k hk ↦ ?_, by simp, by simp⟩
      cases k using Fin.lastCases with
      | last => exact absurd hk (lt_irrefl _)
      | cast k' => simp

/-- One's complement strictly reverses the lexicographic order on `Fin n → Bool`. -/
@[simp]
theorem toLex_bitCompl_lt_iff {n : ℕ} {x y : Fin n → Bool} :
    toLex (bitCompl x) < toLex (bitCompl y) ↔ toLex y < toLex x := by
  simp only [toLex_lt_iff, bitCompl_apply, Bool.not_inj_iff,
    Bool.not_eq_false', Bool.not_eq_true']
  exact exists_congr fun k ↦ and_congr (forall_congr' fun j ↦ imp_congr_right fun _ ↦ eq_comm)
    and_comm

/-- Prefixing `false` always precedes prefixing `true` lexicographically. -/
theorem toLex_cons_false_lt_true {n : ℕ} (x y : Fin n → Bool) :
    toLex (Fin.cons (α := fun _ ↦ Bool) false x) <
      toLex (Fin.cons (α := fun _ ↦ Bool) true y) :=
  toLex_cons_lt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

/-- Equal-prefix `Fin.cons` preserves `toLex` order. -/
theorem toLex_cons_same_lt_iff {n : ℕ} (b : Bool) {x y : Fin n → Bool} :
    toLex (Fin.cons (α := fun _ ↦ Bool) b x) <
        toLex (Fin.cons (α := fun _ ↦ Bool) b y) ↔ toLex x < toLex y := by
  simp [toLex_cons_lt_iff]

end LexOrder

end Papers.arxiv_2507_21908
