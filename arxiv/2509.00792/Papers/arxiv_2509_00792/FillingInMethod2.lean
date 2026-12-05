module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Constructions of Sequences of
   Alternating Sum and Difference Dominated Sets", arXiv:2509.00792,
   https://arxiv.org/abs/2509.00792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00792.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Sum and Difference Dominated Sets: Filling in Method 2

This module formalizes Section 2.2 ("Filling in Method 2") of Herrmann, Hill, Phillips, Flores,
Miller, and Senger, *"Constructions of Sequences of Alternating Sum and Difference Dominated
Sets"* (`arXiv:2509.00792`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00792.IsPnOn`: predicate `IsPnOn n a b A` asserting `A ⊆ [a, b]`,
  `[2a + n, 2b - n] ⊆ A + A`, and `[-(b - a) + n, (b - a) - n] ⊆ A - A`.
* `Papers.arxiv_2509_00792.millerSet`: the Miller–Scheinerman–Orosz extension
  `L ∪ [n + 1, n + k] ∪ M ∪ [n + k + m + 1, n + 2k + m] ∪ (R + 2k + m)`.
* `Papers.arxiv_2509_00792.NoMissingRun`: predicate `NoMissingRun len lo hi M` asserting that
  every discrete subinterval `[x, x + len - 1] ⊆ [lo, hi]` meets `M`.
* `Papers.arxiv_2509_00792.thm_2_7_literal_counterexample_not_mstd` and
  `Papers.arxiv_2509_00792.thm_2_7_literal_counterexample_mdts`: explicit counterexamples
  showing that forbidding runs of `k + 1` missing elements (`NoMissingRun (k + 1)`) is
  insufficient for `IsMSTD`, yielding `#(B + B) = #(B - B) = 121` (`m = 22`) and even an MDTS set
  with `#(B + B) = 142 < 143 = #(B - B)` (`m = 33`).
* `Papers.arxiv_2509_00792.miller_scheinerman_orosz_thm1_1`: repaired theorem under the sharp
  gap condition `NoMissingRun k` (forbidding runs of `k` consecutive missing elements).
* `Papers.arxiv_2509_00792.method2Seq`: the Filling in Method 2 sequence `A_1, A_2, ...`,
  together with `method2Seq_isMDTS_even`, `method2Seq_isMSTD_odd`, `method2Seq_strict_chain`,
  `method2Seq_intDiam_step`, `method2Seq_card_step`, and concrete verification of the example
  sequence `A_1` through `A_7`.

## Source correspondence

Corresponds to Section 2.2 (`Filling in Method 2`, Definition 2.6, Theorem 2.7, Theorem 2.8, and
Table 2.2) of `ConstructionsOfAlternatingSequences.tex` (`arXiv:2509.00792`).

## Formalization Notes

1. In Theorem 2.7, `arXiv:2509.00792` states that `M` "does not have
   a run of more than `k` missing elements" (`NoMissingRun (k + 1)`), allowing runs of `k`
   consecutive missing integers. Using the paper's own `P_10` MSTD seed `A_1` (`n = 10`, `k = 10`),
   `M = {31, 42}` (`m = 22`) and `M = {31, 42, 53}` (`m = 33`) satisfy all literal hypotheses
   yet produce `#(B + B) = #(B - B) = 121` and `#(B + B) = 142 < 143 = #(B - B)`, respectively.
   Replacing `NoMissingRun (k + 1)` with `NoMissingRun k` (forbidding runs of `k` missing
   elements) repairs the theorem.
2. In Table 2.2, the diameter of `A_1 = {1, 3, 4, 8, 9, 12, 13, 15, 18, 19,
   20}` is printed as `16` (and `D(A_2)/D(A_1)` as `1.875`), whereas `max A_1 - min A_1 = 20 - 1
   = 19` (matching Table 4.1, which lists `A_1` diameter `19`).
-/

@[expose] public section

open Finset PaperLib.Finset
open scoped Pointwise

namespace Papers.arxiv_2509_00792

/-! ### The `P_n` Property -/

/-- A finite set of integers `A` is `P_n` on `[a, b]` if `A ⊆ [a, b]`, `[2a + n, 2b - n] ⊆ A + A`,
and `[-(b - a) + n, (b - a) - n] ⊆ A - A`. -/
def IsPnOn (n : ℕ) (a b : ℤ) (A : Finset ℤ) : Prop :=
  A ⊆ Icc a b ∧ Icc (2 * a + n) (2 * b - n) ⊆ A + A ∧
    Icc (-(b - a) + n) ((b - a) - n) ⊆ A - A

/-- Definitional equality unfolding `IsPnOn`. -/
theorem isPnOn_def (n : ℕ) (a b : ℤ) (A : Finset ℤ) :
    IsPnOn n a b A =
      (A ⊆ Icc a b ∧ Icc (2 * a + n) (2 * b - n) ⊆ A + A ∧
        Icc (-(b - a) + n) ((b - a) - n) ⊆ A - A) := rfl

/-- Logical characterization of `IsPnOn`. -/
@[simp, grind =]
theorem isPnOn_iff {n : ℕ} {a b : ℤ} {A : Finset ℤ} :
    IsPnOn n a b A ↔
      A ⊆ Icc a b ∧ Icc (2 * a + n) (2 * b - n) ⊆ A + A ∧
        Icc (-(b - a) + n) ((b - a) - n) ⊆ A - A := Iff.rfl

/-! ### Miller–Scheinerman–Orosz Construction and Gap Condition -/

/-- The Miller–Scheinerman–Orosz extension `L ∪ O₁ ∪ M ∪ O₂ ∪ R'`, where
`O₁ = [n + 1, n + k]`, `O₂ = [n + k + m + 1, n + 2k + m]`, and `R' = R + 2k + m`. -/
def millerSet (L R : Finset ℤ) (n k m : ℕ) (M : Finset ℤ) : Finset ℤ :=
  L ∪ Icc ((n : ℤ) + 1) ((n : ℤ) + k) ∪ M ∪
    Icc ((n : ℤ) + k + m + 1) ((n : ℤ) + 2 * k + m) ∪
    R.image (· + (2 * (k : ℤ) + m))

/-- Definitional equality unfolding `millerSet`. -/
theorem millerSet_def (L R : Finset ℤ) (n k m : ℕ) (M : Finset ℤ) :
    millerSet L R n k m M =
      L ∪ Icc ((n : ℤ) + 1) ((n : ℤ) + k) ∪ M ∪
        Icc ((n : ℤ) + k + m + 1) ((n : ℤ) + 2 * k + m) ∪
        R.image (· + (2 * (k : ℤ) + m)) := rfl

/-- Membership characterization for `millerSet`. -/
@[simp, grind =]
theorem mem_millerSet {L R : Finset ℤ} {n k m : ℕ} {M : Finset ℤ} {x : ℤ} :
    x ∈ millerSet L R n k m M ↔
      x ∈ L ∨ ((n : ℤ) + 1 ≤ x ∧ x ≤ (n : ℤ) + k) ∨ x ∈ M ∨
        ((n : ℤ) + k + m + 1 ≤ x ∧ x ≤ (n : ℤ) + 2 * k + m) ∨
        x - (2 * (k : ℤ) + m) ∈ R := by
  simp only [millerSet_def, mem_union, mem_Icc, mem_image]
  constructor
  · rintro ((((h | h) | h) | h) | ⟨r, hr, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa using hr))))
  · rintro (h | h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨x - (2 * (k : ℤ) + m), h, by omega⟩

/-- `NoMissingRun len lo hi M` holds if every discrete subinterval `[x, x + len - 1]` contained
in `[lo, hi]` meets `M`, i.e., `M` has no run of `len` consecutive missing elements in
`[lo, hi]`. -/
def NoMissingRun (len : ℕ) (lo hi : ℤ) (M : Finset ℤ) : Prop :=
  ∀ x : ℤ, Icc x (x + (len : ℤ) - 1) ⊆ Icc lo hi → (Icc x (x + (len : ℤ) - 1) ∩ M).Nonempty

/-- Definitional equality unfolding `NoMissingRun`. -/
theorem noMissingRun_def (len : ℕ) (lo hi : ℤ) (M : Finset ℤ) :
    NoMissingRun len lo hi M =
      (∀ x : ℤ, Icc x (x + (len : ℤ) - 1) ⊆ Icc lo hi →
        (Icc x (x + (len : ℤ) - 1) ∩ M).Nonempty) := rfl

/-- Logical characterization of `NoMissingRun`. -/
@[simp, grind =]
theorem noMissingRun_iff {len : ℕ} {lo hi : ℤ} {M : Finset ℤ} :
    NoMissingRun len lo hi M ↔
      ∀ x : ℤ, Icc x (x + (len : ℤ) - 1) ⊆ Icc lo hi →
        (Icc x (x + (len : ℤ) - 1) ∩ M).Nonempty := Iff.rfl

private lemma noMissingRun_iff_ball {len : ℕ} (hlen : 1 ≤ len) (lo hi : ℤ) (M : Finset ℤ) :
    NoMissingRun len lo hi M ↔
      ∀ x ∈ Icc lo (hi - (len : ℤ) + 1), ∃ y ∈ M, x ≤ y ∧ y ≤ x + (len : ℤ) - 1 := by
  rw [noMissingRun_iff]
  constructor
  · intro h x hx; rw [mem_Icc] at hx
    obtain ⟨y, hy⟩ := h x (Icc_subset_Icc (by omega) (by omega))
    rw [mem_inter, mem_Icc] at hy; exact ⟨y, hy.2, hy.1.1, hy.1.2⟩
  · intro h x hsub
    have hx_le : x ≤ x + (len : ℤ) - 1 := by omega
    have hx_lo : lo ≤ x := (mem_Icc.mp (hsub (left_mem_Icc.mpr hx_le))).1
    have hx_hi : x + (len : ℤ) - 1 ≤ hi := (mem_Icc.mp (hsub (right_mem_Icc.mpr hx_le))).2
    obtain ⟨y, hyM, hy1, hy2⟩ := h x (mem_Icc.mpr ⟨hx_lo, by omega⟩)
    exact ⟨y, mem_inter.mpr ⟨mem_Icc.mpr ⟨hy1, hy2⟩, hyM⟩⟩

/-! ### Example Seed and Literal Gap-Condition Counterexamples -/

/-- Left half `{1, 3, 4, 8, 9}` of the `P_10` MSTD seed set for Method 2. -/
def method2ExampleL : Finset ℤ := {1, 3, 4, 8, 9}

/-- Definitional equality unfolding `method2ExampleL`. -/
theorem method2ExampleL_def : method2ExampleL = {1, 3, 4, 8, 9} := rfl

/-- Right half `{12, 13, 15, 18, 19, 20}` of the `P_10` MSTD seed set for Method 2. -/
def method2ExampleR : Finset ℤ := {12, 13, 15, 18, 19, 20}

/-- Definitional equality unfolding `method2ExampleR`. -/
theorem method2ExampleR_def : method2ExampleR = {12, 13, 15, 18, 19, 20} := rfl

/-- The `P_10` MSTD seed set `A_1 = {1, 3, 4, 8, 9, 12, 13, 15, 18, 19, 20}`. -/
def method2ExampleA1 : Finset ℤ := method2ExampleL ∪ method2ExampleR

/-- Definitional equality unfolding `method2ExampleA1`. -/
theorem method2ExampleA1_def : method2ExampleA1 = method2ExampleL ∪ method2ExampleR := rfl

private def binCount (p : ℤ → Bool) (lo : ℤ) : ℕ → ℕ
  | 0 => if p lo then 1 else 0
  | d + 1 => binCount p lo d + binCount p (lo + (2 ^ d : ℕ)) d

private lemma card_filter_Icc_eq_binCount (p : ℤ → Bool) (lo : ℤ) (d : ℕ) :
    #((Icc lo (lo + (2 ^ d : ℕ) - 1)).filter (fun x ↦ p x)) = binCount p lo d := by
  induction d generalizing lo with
  | zero =>
    have hsing : Icc lo (lo + ((2 ^ 0 : ℕ) : ℤ) - 1) = {lo} := by
      ext x; rw [mem_Icc, mem_singleton]; norm_num; omega
    rw [hsing, filter_singleton, binCount]; split_ifs <;> simp
  | succ d ih =>
    have hp2 : ((2 ^ (d + 1) : ℕ) : ℤ) = (2 ^ d : ℕ) + (2 ^ d : ℕ) := by push_cast; ring
    have hunion : Icc lo (lo + ((2 ^ (d + 1) : ℕ) : ℤ) - 1) =
        Icc lo (lo + (2 ^ d : ℕ) - 1) ∪
          Icc (lo + (2 ^ d : ℕ)) (lo + (2 ^ d : ℕ) + (2 ^ d : ℕ) - 1) := by
      ext x; rw [mem_union, mem_Icc, mem_Icc, mem_Icc, hp2]; omega
    have hdisj : Disjoint (Icc lo (lo + (2 ^ d : ℕ) - 1))
        (Icc (lo + (2 ^ d : ℕ)) (lo + (2 ^ d : ℕ) + (2 ^ d : ℕ) - 1)) := by
      rw [disjoint_left]; intro x hx1 hx2; rw [mem_Icc] at hx1 hx2; omega
    rw [hunion, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _)
      (filter_subset _ _)), ih lo, ih (lo + (2 ^ d : ℕ)), binCount]

private lemma binCount_ne_zero_iff (p : ℤ → Bool) (lo : ℤ) (d : ℕ) :
    binCount p lo d ≠ 0 ↔ ∃ i : ℕ, i < 2 ^ d ∧ p (lo + i) = true := by
  rw [← card_filter_Icc_eq_binCount, Nat.ne_zero_iff_zero_lt, card_pos]
  constructor
  · rintro ⟨x, hx⟩; rw [mem_filter, mem_Icc] at hx
    have heq : lo + ((x - lo).toNat : ℤ) = x := by omega
    refine ⟨(x - lo).toNat, by omega, ?_⟩; rw [heq]; exact hx.2
  · rintro ⟨i, hi, hp⟩
    exact ⟨lo + i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hp⟩⟩

private def binMask (p : ℤ → Bool) (lo : ℤ) : ℕ → ℕ
  | 0 => if p lo then 1 else 0
  | d + 1 => binMask p lo d ||| (binMask p (lo + (2 ^ d : ℕ)) d <<< (2 ^ d))

private lemma binMask_lt (p : ℤ → Bool) (lo : ℤ) (d : ℕ) : binMask p lo d < 2 ^ (2 ^ d) := by
  induction d generalizing lo with
  | zero => rw [binMask]; split_ifs <;> decide
  | succ d ih =>
    rw [binMask]
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    refine Nat.or_lt_two_pow (lt_of_lt_of_le (ih lo)
      (Nat.pow_le_pow_right (by decide) (h2 ▸ Nat.le_add_right (2 ^ d) (2 ^ d)))) ?_
    rw [Nat.shiftLeft_eq]
    calc binMask p (lo + (2 ^ d : ℕ)) d * 2 ^ (2 ^ d)
        < 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := Nat.mul_lt_mul_of_pos_right (ih _) (Nat.two_pow_pos _)
      _ = 2 ^ (2 ^ (d + 1)) := by rw [← Nat.pow_add, h2]

private lemma testBit_binMask (p : ℤ → Bool) (lo : ℤ) (d i : ℕ) (hi : i < 2 ^ d) :
    (binMask p lo d).testBit i = p (lo + i) := by
  induction d generalizing lo i with
  | zero =>
    rcases Nat.eq_zero_of_le_zero (by omega : i ≤ 0) with rfl
    rw [binMask]; split_ifs with h <;> simp [h]
  | succ d ih =>
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [binMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hid : i < 2 ^ d
    · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]; exact ih lo i hid
    · have hid' : 2 ^ d ≤ i := by omega
      have ha0 : (binMask p lo d).testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (binMask_lt p lo d) (Nat.pow_le_pow_right (by decide) hid'))
      rw [ha0, decide_eq_true hid', Bool.true_and, Bool.false_or,
        ih (lo + (2 ^ d : ℕ)) (i - 2 ^ d) (by omega)]
      congr 1; rw [Nat.cast_sub hid']; push_cast; ring

private lemma filter_Icc_exists_binCount {B : Finset ℤ} (lo lo' : ℤ) (d : ℕ) (mask : ℕ)
    (hB_sub : B ⊆ Icc lo (lo + (2 ^ d : ℕ) - 1))
    (hmem : ∀ x : ℤ, x ∈ B ↔ lo ≤ x ∧ mask.testBit (x - lo).toNat = true) (op : ℤ → ℤ → ℤ) :
    #((Icc lo' (lo' + ((2 ^ (d + 1) : ℕ) : ℤ) - 1)).filter (fun x ↦ ∃ a ∈ B, op x a ∈ B)) =
      binCount (fun x ↦ decide (binCount (fun a ↦ mask.testBit (a - lo).toNat &&
        (lo ≤ op x a && mask.testBit (op x a - lo).toNat)) lo d ≠ 0)) lo' (d + 1) := by
  rw [← card_filter_Icc_eq_binCount]
  refine congrArg Finset.card (filter_congr fun x _ ↦ ?_)
  simp only [decide_eq_true_eq, binCount_ne_zero_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨a, haB, hopB⟩
    have := mem_Icc.mp (hB_sub haB); have heq : lo + ((a - lo).toNat : ℤ) = a := by omega
    refine ⟨(a - lo).toNat, by omega, ?_⟩
    rw [heq]; exact ⟨((hmem a).mp haB).2, (hmem (op x a)).mp hopB⟩
  · rintro ⟨i, hi, ha_tb, hop1, hop2⟩
    exact ⟨lo + i, (hmem _).mpr ⟨by omega, ha_tb⟩, (hmem _).mpr ⟨hop1, hop2⟩⟩

private lemma card_add_sub_fast (p : ℤ → Bool) {A : Finset ℤ} (lo : ℤ) (d : ℕ)
    (hA : A = (Icc lo (lo + (2 ^ d : ℕ) - 1)).filter (fun x ↦ p x))
    (mask : ℕ) (hmask : mask = binMask p lo d) (ca cd : ℕ)
    (hca : binCount (fun s ↦ decide (binCount (fun a ↦ mask.testBit (a - lo).toNat &&
      (lo ≤ s - a && mask.testBit (s - a - lo).toNat)) lo d ≠ 0)) (2 * lo) (d + 1) = ca)
    (hcd : binCount (fun x ↦ decide (binCount (fun a ↦ mask.testBit (a - lo).toNat &&
      (lo ≤ a - x && mask.testBit (a - x - lo).toNat)) lo d ≠ 0)) (-(2 ^ d : ℕ)) (d + 1) = cd) :
    #(A + A) = ca ∧ #(A - A) = cd := by
  subst hA hmask
  set B := (Icc lo (lo + (2 ^ d : ℕ) - 1)).filter (fun x ↦ p x)
  have hmem : ∀ x : ℤ,
      x ∈ B ↔ lo ≤ x ∧ (binMask p lo d).testBit (x - lo).toNat = true := fun x ↦ by
    rw [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hp⟩; have heq : lo + ((x - lo).toNat : ℤ) = x := by omega
      exact ⟨h1, by rw [testBit_binMask p lo d _ (by omega), heq]; exact hp⟩
    · rintro ⟨h1, htb⟩
      by_cases h2 : x ≤ lo + (2 ^ d : ℕ) - 1
      · have heq : lo + ((x - lo).toNat : ℤ) = x := by omega
        rw [testBit_binMask p lo d _ (by omega), heq] at htb; exact ⟨⟨h1, h2⟩, htb⟩
      · have hlt : binMask p lo d < 2 ^ (x - lo).toNat :=
          lt_of_lt_of_le (binMask_lt p lo d) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt] at htb; cases htb
  have hB_sub : B ⊆ Icc lo (lo + (2 ^ d : ℕ) - 1) := filter_subset _ _
  have hp2 : ((2 ^ (d + 1) : ℕ) : ℤ) = (2 ^ d : ℕ) + (2 ^ d : ℕ) := by push_cast; ring
  have hadd_eq : #(B + B) = #((Icc (2 * lo) (2 * lo + ((2 ^ (d + 1) : ℕ) : ℤ) - 1)).filter
      (fun s ↦ ∃ a ∈ B, s - a ∈ B)) := by
    rw [add_eq_filter_Icc hB_sub]; congr 1; ext s; rw [mem_filter, mem_filter, mem_Icc, mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, h⟩ ↦ ⟨⟨h1, by omega⟩, h⟩, fun ⟨_, a, ha, hsa⟩ ↦ ?_⟩
    have := mem_Icc.mp (hB_sub ha); have := mem_Icc.mp (hB_sub hsa)
    exact ⟨⟨by omega, by omega⟩, a, ha, hsa⟩
  have hsub_eq : #(B - B) =
      #((Icc (-((2 ^ d : ℕ) : ℤ)) (-((2 ^ d : ℕ) : ℤ) + ((2 ^ (d + 1) : ℕ) : ℤ) - 1)).filter
        (fun x ↦ ∃ a ∈ B, a - x ∈ B)) := by
    rw [sub_eq_filter_Icc hB_sub]; congr 1; ext x; rw [mem_filter, mem_filter, mem_Icc, mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, h⟩ ↦ ⟨⟨by omega, by omega⟩, h⟩, fun ⟨_, a, ha, hax⟩ ↦ ?_⟩
    have := mem_Icc.mp (hB_sub ha); have := mem_Icc.mp (hB_sub hax)
    exact ⟨⟨by omega, by omega⟩, a, ha, hax⟩
  rw [hadd_eq, filter_Icc_exists_binCount lo (2 * lo) d _ hB_sub hmem (fun s a ↦ s - a), hca,
    hsub_eq, filter_Icc_exists_binCount lo (-((2 ^ d : ℕ) : ℤ)) d _ hB_sub hmem (fun x a ↦ a - x),
    hcd]
  exact ⟨rfl, rfl⟩

private lemma method2ExampleA1_eq_filter :
    method2ExampleA1 = (Icc (1 : ℤ) (1 + (2 ^ 5 : ℕ) - 1)).filter (fun x ↦
      decide (x ∈ ({1, 3, 4, 8, 9} : Finset ℤ)) ||
        decide (x ∈ ({12, 13, 15, 18, 19, 20} : Finset ℤ))) := by
  ext x; rw [method2ExampleA1_def, method2ExampleL_def, method2ExampleR_def,
    mem_union, mem_filter, mem_Icc]
  simp only [Bool.or_eq_true, decide_eq_true_eq, mem_insert, mem_singleton]; omega

/-- Sumset cardinality `#(A_1 + A_1) = 38` for the Method 2 seed set. -/
@[simp]
theorem card_method2ExampleA1_add : #(method2ExampleA1 + method2ExampleA1) = 38 :=
  (card_add_sub_fast _ 1 5 method2ExampleA1_eq_filter 0xE598D (by decide) 38 37
    (by decide) (by decide)).1

/-- Difference-set cardinality `#(A_1 - A_1) = 37` for the Method 2 seed set. -/
@[simp]
theorem card_method2ExampleA1_sub : #(method2ExampleA1 - method2ExampleA1) = 37 :=
  (card_add_sub_fast _ 1 5 method2ExampleA1_eq_filter 0xE598D (by decide) 38 37
    (by decide) (by decide)).2

/-- The Method 2 seed set `method2ExampleA1` satisfies `IsPnOn 10 1 20`. -/
theorem isPnOn_method2ExampleA1 : IsPnOn 10 1 20 method2ExampleA1 := by
  have hsub : method2ExampleA1 ⊆ Icc 1 20 := by
    rw [method2ExampleA1_def, method2ExampleL_def, method2ExampleR_def]; decide
  rw [isPnOn_iff, add_eq_filter_Icc hsub, sub_eq_filter_Icc hsub,
    method2ExampleA1_def, method2ExampleL_def, method2ExampleR_def]
  exact ⟨by decide, by decide, by decide⟩

/-- The Method 2 seed set `method2ExampleA1` is MSTD (`37 < 38`). -/
theorem isMSTD_method2ExampleA1 : IsMSTD method2ExampleA1 := by
  rw [isMSTD_iff, card_method2ExampleA1_add, card_method2ExampleA1_sub]; omega

/-- Counterexample showing that forbidding runs of `k + 1` missing elements (`NoMissingRun 11`)
is insufficient for `IsMSTD`: with `n = 10`, `k = 10`, `m = 22`, and `M = {31, 42}`, all literal
hypotheses hold (`M ⊆ [21, 42]`, `NoMissingRun 11 21 42 M`, `21 ∉ M`), yet
`#(B + B) = #(B - B) = 121`, so `B` is not MSTD. -/
theorem thm_2_7_literal_counterexample_not_mstd :
    ({31, 42} : Finset ℤ) ⊆ Icc 21 42 ∧
      NoMissingRun 11 21 42 ({31, 42} : Finset ℤ) ∧
      (21 : ℤ) ∉ ({31, 42} : Finset ℤ) ∧
      #(millerSet method2ExampleL method2ExampleR 10 10 22 {31, 42} +
          millerSet method2ExampleL method2ExampleR 10 10 22 {31, 42}) = 121 ∧
      #(millerSet method2ExampleL method2ExampleR 10 10 22 {31, 42} -
          millerSet method2ExampleL method2ExampleR 10 10 22 {31, 42}) = 121 ∧
      ¬ IsMSTD (millerSet method2ExampleL method2ExampleR 10 10 22 {31, 42}) := by
  have hB : millerSet method2ExampleL method2ExampleR 10 10 22 {31, 42} =
      (Icc (1 : ℤ) (1 + (2 ^ 6 : ℕ) - 1)).filter (fun x ↦
        decide (x ∈ ({1, 3, 4, 8, 9} : Finset ℤ)) ||
        (decide (11 ≤ x) && decide (x ≤ 20)) ||
        decide (x ∈ ({31, 42} : Finset ℤ)) ||
        (decide (43 ≤ x) && decide (x ≤ 52)) ||
        decide (x - 42 ∈ ({12, 13, 15, 18, 19, 20} : Finset ℤ))) := by
    ext x; rw [mem_millerSet, method2ExampleL_def, method2ExampleR_def, mem_filter, mem_Icc]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_insert, mem_singleton]
    omega
  obtain ⟨hadd, hdiff⟩ :=
    card_add_sub_fast _ 1 6 hB 0x396FFE00400FFD8D (by decide) 121 121 (by decide) (by decide)
  refine ⟨by decide, ?_, by decide, hadd, hdiff, ?_⟩
  · rw [noMissingRun_iff_ball (by omega)]; decide
  · rw [isMSTD_iff, hadd, hdiff]; omega

/-- Counterexample showing that forbidding runs of `k + 1` missing elements (`NoMissingRun 11`)
can even produce an MDTS set: with `n = 10`, `k = 10`, `m = 33`, and `M = {31, 42, 53}`, all
literal hypotheses hold (`M ⊆ [21, 53]`, `NoMissingRun 11 21 53 M`, `21 ∉ M`), yet
`#(B + B) = 142 < 143 = #(B - B)`, so `B` is MDTS. -/
theorem thm_2_7_literal_counterexample_mdts :
    ({31, 42, 53} : Finset ℤ) ⊆ Icc 21 53 ∧
      NoMissingRun 11 21 53 ({31, 42, 53} : Finset ℤ) ∧
      (21 : ℤ) ∉ ({31, 42, 53} : Finset ℤ) ∧
      #(millerSet method2ExampleL method2ExampleR 10 10 33 {31, 42, 53} +
          millerSet method2ExampleL method2ExampleR 10 10 33 {31, 42, 53}) = 142 ∧
      #(millerSet method2ExampleL method2ExampleR 10 10 33 {31, 42, 53} -
          millerSet method2ExampleL method2ExampleR 10 10 33 {31, 42, 53}) = 143 ∧
      IsMDTS (millerSet method2ExampleL method2ExampleR 10 10 33 {31, 42, 53}) := by
  have hB : millerSet method2ExampleL method2ExampleR 10 10 33 {31, 42, 53} =
      (Icc (1 : ℤ) (1 + (2 ^ 7 : ℕ) - 1)).filter (fun x ↦
        decide (x ∈ ({1, 3, 4, 8, 9} : Finset ℤ)) ||
        (decide (11 ≤ x) && decide (x ≤ 20)) ||
        decide (x ∈ ({31, 42, 53} : Finset ℤ)) ||
        (decide (54 ≤ x) && decide (x ≤ 63)) ||
        decide (x - 53 ∈ ({12, 13, 15, 18, 19, 20} : Finset ℤ))) := by
    ext x; rw [mem_millerSet, method2ExampleL_def, method2ExampleR_def, mem_filter, mem_Icc]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_insert, mem_singleton]
    omega
  obtain ⟨hadd, hdiff⟩ :=
    card_add_sub_fast _ 1 7 hB 0x1CB7FF00200400FFD8D (by decide) 142 143 (by decide) (by decide)
  refine ⟨by decide, ?_, by decide, hadd, hdiff, ?_⟩
  · rw [noMissingRun_iff_ball (by omega)]; decide
  · rw [isMDTS_iff, hadd, hdiff]; omega

/-! ### Repaired Miller–Scheinerman–Orosz Theorem -/

private lemma card_Icc_int_eq {a b : ℤ} {c : ℕ} (h : (b + 1 - a : ℤ) = (c : ℤ)) :
    #(Icc a b) = c := by
  have hz : (#(Icc a b) : ℤ) = (c : ℤ) := by rw [Int.card_Icc_of_le _ _ (by omega)]; exact h
  exact Nat.cast_injective hz

private lemma one_le_of_mem_union {n : ℕ} {L R : Finset ℤ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) : 1 ≤ n := by
  rcases mem_union.mp h1 with h | h <;> [have := mem_Icc.mp (hL h); have := mem_Icc.mp (hR h)] <;>
    omega

private lemma one_mem_left_of_union {n : ℕ} {L R : Finset ℤ}
    (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n)) (h1 : (1 : ℤ) ∈ L ∪ R) : (1 : ℤ) ∈ L := by
  rcases mem_union.mp h1 with h | h
  · exact h
  · have := mem_Icc.mp (hR h); omega

private lemma two_mul_mem_right_of_union {n : ℕ} (hn1 : 1 ≤ n) {L R : Finset ℤ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (h2n : (2 * (n : ℤ)) ∈ L ∪ R) : (2 * (n : ℤ)) ∈ R := by
  rcases mem_union.mp h2n with h | h
  · have := mem_Icc.mp (hL h); omega
  · exact h

private lemma Icc_add_subset_add {B : Finset ℤ} {a b c d : ℤ}
    (h1 : Icc a b ⊆ B) (h2 : Icc c d ⊆ B) (hab : a ≤ b) (hcd : c ≤ d) :
    Icc (a + c) (b + d) ⊆ B + B := by
  rw [← Icc_add_Icc_int hab hcd]; exact add_subset_add h1 h2

private lemma Icc_sub_subset_sub {B : Finset ℤ} {a b c d : ℤ}
    (h1 : Icc a b ⊆ B) (h2 : Icc c d ⊆ B) (hab : a ≤ b) (hcd : c ≤ d) :
    Icc (a - d) (b - c) ⊆ B - B := by
  rw [← Icc_sub_Icc_int hab hcd]; exact sub_subset_sub h1 h2

private lemma millerSet_Icc_subset_add {n k m : ℕ} {L R M : Finset ℤ}
    (hn1 : 1 ≤ n) (h1L : (1 : ℤ) ∈ L) (h2nR : (2 * (n : ℤ)) ∈ R) (hk : n ≤ k)
    (hM_run : NoMissingRun k ((n : ℤ) + k + 1) ((n : ℤ) + k + m) M) :
    Icc ((n : ℤ) + 2) (3 * (n : ℤ) + 4 * k + 2 * m) ⊆
      millerSet L R n k m M + millerSet L R n k m M := by
  have hn1z : (1 : ℤ) ≤ n := Int.ofNat_le.mpr hn1
  have hkz : (n : ℤ) ≤ k := Int.ofNat_le.mpr hk
  set B := millerSet L R n k m M
  have hO1_sub : Icc ((n : ℤ) + 1) ((n : ℤ) + k) ⊆ B := fun x hx ↦
    mem_millerSet.mpr (Or.inr (Or.inl (mem_Icc.mp hx)))
  have hO2_sub : Icc ((n : ℤ) + k + m + 1) ((n : ℤ) + 2 * k + m) ⊆ B := fun x hx ↦
    mem_millerSet.mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_Icc.mp hx)))))
  have h1B : (1 : ℤ) ∈ B := mem_millerSet.mpr (Or.inl h1L)
  have htopB : 2 * (n : ℤ) + 2 * k + m ∈ B := by
    refine mem_millerSet.mpr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    rw [show 2 * (n : ℤ) + 2 * k + m - (2 * (k : ℤ) + m) = 2 * n from by ring]; exact h2nR
  have hO1_add := Icc_add_subset_add hO1_sub hO1_sub (by omega) (by omega)
  have hO12_add := Icc_add_subset_add hO1_sub hO2_sub (by omega) (by omega)
  have hO2_add := Icc_add_subset_add hO2_sub hO2_sub (by omega) (by omega)
  intro s hs; rw [mem_Icc] at hs
  by_cases h1 : s ≤ 2 * (n : ℤ) + 2 * k
  · by_cases h1a : s ≤ (n : ℤ) + k + 1
    · have hsB : s - 1 ∈ B := hO1_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa using add_mem_add h1B hsB
    · apply hO1_add; rw [mem_Icc]; omega
  · by_cases h2 : s ≤ 2 * (n : ℤ) + k + m + 1
    · obtain ⟨x, hx⟩ := hM_run (s - n - k) (Icc_subset_Icc (by omega) (by omega))
      rw [mem_inter, mem_Icc] at hx
      have hsxB : s - x ∈ B := hO1_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa using add_mem_add hsxB (mem_millerSet.mpr (Or.inr (Or.inr (Or.inl hx.2))))
    · by_cases h3 : s ≤ 2 * (n : ℤ) + 3 * k + m
      · apply hO12_add; rw [mem_Icc]; omega
      · by_cases h4 : s ≤ 2 * (n : ℤ) + 2 * k + 2 * m + 1
        · obtain ⟨x, hx⟩ := hM_run (s - n - 2 * k - m) (Icc_subset_Icc (by omega) (by omega))
          rw [mem_inter, mem_Icc] at hx
          have hsxB : s - x ∈ B := hO2_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
          simpa using add_mem_add (mem_millerSet.mpr (Or.inr (Or.inr (Or.inl hx.2)))) hsxB
        · by_cases h5 : s ≤ 2 * (n : ℤ) + 4 * k + 2 * m
          · apply hO2_add; rw [mem_Icc]; omega
          · have hsB : s - (2 * (n : ℤ) + 2 * k + m) ∈ B :=
              hO2_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
            simpa using add_mem_add hsB htopB

private lemma millerSet_tail_sub_mem {n k m : ℕ} {L R M : Finset ℤ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (hM_sub : M ⊆ Icc ((n : ℤ) + k + 1) ((n : ℤ) + k + m))
    (hM_notMem : ((n : ℤ) + k + 1) ∉ M)
    {u v : ℤ} (hu : u ∈ millerSet L R n k m M) (hv : v ∈ millerSet L R n k m M)
    (huv : (n : ℤ) + (2 * (k : ℤ) + m) ≤ u - v) :
    u - (2 * (k : ℤ) + m) ∈ R ∧ v ∈ L := by
  have hb : ∀ x ∈ millerSet L R n k m M,
      (1 ≤ x ∧ x ≤ 2 * (n : ℤ) + (2 * (k : ℤ) + m)) ∧
      (x ∉ L → (n : ℤ) + 1 ≤ x) ∧
      (x - (2 * (k : ℤ) + m) ∉ R → x ≤ (n : ℤ) + (2 * (k : ℤ) + m)) := fun x hx ↦ by
    rw [mem_millerSet] at hx
    rcases hx with h | h | h | h | h
    · have := mem_Icc.mp (hL h)
      exact ⟨⟨by omega, by omega⟩, fun hn ↦ False.elim (hn h), fun _ ↦ by omega⟩
    · exact ⟨⟨by omega, by omega⟩, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have := mem_Icc.mp (hM_sub h)
      have : x ≠ (n : ℤ) + k + 1 := fun heq ↦ hM_notMem (heq ▸ h)
      exact ⟨⟨by omega, by omega⟩, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · exact ⟨⟨by omega, by omega⟩, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have := mem_Icc.mp (hR h)
      exact ⟨⟨by omega, by omega⟩, fun _ ↦ by omega, fun hn ↦ False.elim (hn h)⟩
  obtain ⟨⟨_, hu_top⟩, _, hu_nR⟩ := hb u hu; obtain ⟨⟨hv_1, _⟩, hv_nL, _⟩ := hb v hv
  exact ⟨by by_contra h; have := hu_nR h; omega, by by_contra h; have := hv_nL h; omega⟩

private lemma card_add_millerSet_ge {n k m : ℕ} {L R M : Finset ℤ}
    (hn1 : 1 ≤ n) (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (hmid : Icc ((n : ℤ) + 2) (3 * (n : ℤ) + 4 * k + 2 * m) ⊆
      millerSet L R n k m M + millerSet L R n k m M) :
    #((L ∪ R) + (L ∪ R)) + (4 * k + 2 * m) ≤
      #(millerSet L R n k m M + millerSet L R n k m M) := by
  set A := L ∪ R; set B := millerSet L R n k m M; set c : ℤ := 2 * (k : ℤ) + m
  have hA_bounds : ∀ z ∈ A, 1 ≤ z ∧ z ≤ 2 * (n : ℤ) := fun z hz ↦ by
    rcases mem_union.mp hz with h | h <;> [have := mem_Icc.mp (hL h); have := mem_Icc.mp (hR h)] <;>
      omega
  let f : ℤ → ℤ := fun s ↦ if s ≤ 3 * (n : ℤ) then s else s + 2 * c
  have hf_inj : Function.Injective f := fun s₁ s₂ h12 ↦ by
    dsimp only [f] at h12; split_ifs at h12 <;> omega
  have hf_mem : (A + A).image f ⊆ B + B := by
    intro z hz; obtain ⟨s, hs, rfl⟩ := mem_image.mp hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
    obtain ⟨hx1, hx2⟩ := hA_bounds x hx; obtain ⟨hy1, hy2⟩ := hA_bounds y hy
    dsimp only [f]; split_ifs with hle
    · by_cases hsmall : x + y ≤ (n : ℤ) + 1
      · have mem_L : ∀ u ∈ A, u ≤ (n : ℤ) → u ∈ L := fun u hu hle ↦ by
          rcases mem_union.mp hu with h | h
          · exact h
          · have := (mem_Icc.mp (hR h)).1; omega
        exact add_mem_add (mem_millerSet.mpr (Or.inl (mem_L x hx (by omega))))
          (mem_millerSet.mpr (Or.inl (mem_L y hy (by omega))))
      · exact hmid (mem_Icc.mpr ⟨by omega, by omega⟩)
    · have mem_RB : ∀ u ∈ A, (n : ℤ) + 1 ≤ u → u + c ∈ B := fun u hu hge ↦ by
        rcases mem_union.mp hu with h | h
        · have := (mem_Icc.mp (hL h)).2; omega
        · refine mem_millerSet.mpr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
          rw [show u + c - (2 * (k : ℤ) + m) = u from by ring]; exact h
      rw [show x + y + 2 * c = (x + c) + (y + c) from by ring]
      exact add_mem_add (mem_RB x hx (by omega)) (mem_RB y hy (by omega))
  set J := Icc (3 * (n : ℤ) + 1) (3 * (n : ℤ) + 2 * c)
  have hJB : J ⊆ B + B := fun s hs ↦ by
    rw [mem_Icc] at hs; exact hmid (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hdisj : Disjoint ((A + A).image f) J := by
    rw [disjoint_left]; intro z hz1 hz2; obtain ⟨s, _, rfl⟩ := mem_image.mp hz1
    rw [mem_Icc] at hz2; dsimp only [f] at hz2; split_ifs at hz2 <;> omega
  have hle := card_le_card (union_subset hf_mem hJB)
  rwa [card_union_of_disjoint hdisj, card_image_of_injective _ hf_inj,
    card_Icc_int_eq (c := 4 * k + 2 * m) (by push_cast [c]; ring)] at hle

private lemma card_sub_millerSet_le {n k m : ℕ} {L R M : Finset ℤ}
    (hn1 : 1 ≤ n) (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (hPn : IsPnOn n 1 (2 * n) (L ∪ R))
    (hM_sub : M ⊆ Icc ((n : ℤ) + k + 1) ((n : ℤ) + k + m))
    (hM_notMem : ((n : ℤ) + k + 1) ∉ M) :
    #(millerSet L R n k m M - millerSet L R n k m M) ≤
      #((L ∪ R) - (L ∪ R)) + (4 * k + 2 * m) := by
  have hn1z : (1 : ℤ) ≤ n := Int.ofNat_le.mpr hn1
  set A := L ∪ R; set B := millerSet L R n k m M; set c : ℤ := 2 * (k : ℤ) + m
  let T := (B - B).filter (fun d ↦ d ≤ -((n : ℤ) + c) ∨ (n : ℤ) + c ≤ d)
  let Mid := (B - B).filter (fun d ↦ ¬ (d ≤ -((n : ℤ) + c) ∨ (n : ℤ) + c ≤ d))
  have hBB_sub : B - B ⊆ T ∪ Mid := fun d hd ↦ by
    by_cases h : d ≤ -((n : ℤ) + c) ∨ (n : ℤ) + c ≤ d <;>
      [exact mem_union_left _ (mem_filter.mpr ⟨hd, h⟩);
       exact mem_union_right _ (mem_filter.mpr ⟨hd, h⟩)]
  have hMid_card : #Mid ≤ (2 * n - 1) + (4 * k + 2 * m) := by
    refine le_trans (card_le_card (?_ : Mid ⊆ Icc (-((n : ℤ) + c - 1)) ((n : ℤ) + c - 1)))
      (le_of_eq (card_Icc_int_eq ?_))
    · intro d hd; have := (mem_filter.mp hd).2; rw [mem_Icc]; omega
    · rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast [c]; ring
  let g : ℤ → ℤ := fun d ↦ if d ≤ -((n : ℤ) + c) then d + c else d - c
  have hg_inj : Set.InjOn g (T : Set ℤ) := fun d₁ hd₁ d₂ hd₂ h12 ↦ by
    have hT₁ := (mem_filter.mp hd₁).2; have hT₂ := (mem_filter.mp hd₂).2
    dsimp only [g] at h12; split_ifs at h12 <;> omega
  set IA := Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)
  have hIA_sub : IA ⊆ A - A := fun d hd ↦ by
    apply (isPnOn_iff.mp hPn).2.2; rw [mem_Icc] at hd ⊢; omega
  have hg_mem : T.image g ⊆ A - A := by
    intro z hz; obtain ⟨d, hd, rfl⟩ := mem_image.mp hz; obtain ⟨hdBB, hT⟩ := mem_filter.mp hd
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hdBB
    dsimp only [g]; split_ifs with hle
    · obtain ⟨hvR, huL⟩ := millerSet_tail_sub_mem hL hR hM_sub hM_notMem hv hu (by omega)
      rw [show u - v + c = u - (v - c) from by ring]
      exact sub_mem_sub (mem_union_left R huL) (mem_union_right L hvR)
    · obtain ⟨huR, hvL⟩ := millerSet_tail_sub_mem hL hR hM_sub hM_notMem hu hv (by omega)
      rw [show u - v - c = (u - c) - v from by ring]
      exact sub_mem_sub (mem_union_right L huR) (mem_union_left R hvL)
  have hdisj : Disjoint (T.image g) IA := by
    rw [disjoint_left]; intro z hz1 hz2; obtain ⟨d, hd, rfl⟩ := mem_image.mp hz1
    have hT := (mem_filter.mp hd).2; rw [mem_Icc] at hz2; dsimp only [g] at hz2
    split_ifs at hz2 <;> omega
  have hT_le : #T + (2 * n - 1) ≤ #(A - A) := by
    have hle := card_le_card (union_subset hg_mem hIA_sub)
    rwa [card_union_of_disjoint hdisj, card_image_of_injOn hg_inj,
      card_Icc_int_eq (c := 2 * n - 1)
        (by rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring)] at hle
  have hBB_le : #(B - B) ≤ #T + #Mid := le_trans (card_le_card hBB_sub) (card_union_le T Mid)
  omega

/-- **Repaired Miller–Scheinerman–Orosz Theorem**: if `A = L ∪ R` is a `P_n`, MSTD set with
`L ⊆ [1, n]`, `R ⊆ [n + 1, 2n]`, `1, 2n ∈ A`, `k ≥ n`, and `M ⊆ [n + k + 1, n + k + m]` has no
run of `k` consecutive missing elements (`NoMissingRun k`) with `n + k + 1 ∉ M`, then
`millerSet L R n k m M` is MSTD. -/
theorem miller_scheinerman_orosz_thm1_1 {n k m : ℕ} {L R M : Finset ℤ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (h2n : (2 * (n : ℤ)) ∈ L ∪ R)
    (hPn : IsPnOn n 1 (2 * n) (L ∪ R)) (hMSTD : IsMSTD (L ∪ R))
    (hk : n ≤ k) (hM_sub : M ⊆ Icc ((n : ℤ) + k + 1) ((n : ℤ) + k + m))
    (hM_run : NoMissingRun k ((n : ℤ) + k + 1) ((n : ℤ) + k + m) M)
    (hM_notMem : ((n : ℤ) + k + 1) ∉ M) :
    IsMSTD (millerSet L R n k m M) := by
  have hn1 : 1 ≤ n := one_le_of_mem_union hL hR h1
  have hmid := millerSet_Icc_subset_add hn1 (one_mem_left_of_union hR h1)
    (two_mul_mem_right_of_union hn1 hL h2n) hk hM_run
  have hadd := card_add_millerSet_ge hn1 hL hR hmid
  have hsub := card_sub_millerSet_le hn1 hL hR hPn hM_sub hM_notMem
  rw [isMSTD_iff] at hMSTD ⊢; omega

/-! ### Filling in Method 2 Infinite Sequence -/

/-- The Filling in Method 2 sequence `A_1, A_2, ...` generated by `L`, `R`, and `n`:
`A_1 = L ∪ R`, `A_{2l} = ([(1 - l)n, (l + 1)n] \ {n}) ∪ {(l + 2)n}`, and
`A_{2l+1} = (L - ln - 1) ∪ ([(1 - l)n, (l + 1)n] \ {n}) ∪ (R + ln)` for `l ≥ 1` (with `A_0 = ∅`).
-/
def method2Seq (L R : Finset ℤ) (n : ℕ) : ℕ → Finset ℤ
  | 0 => ∅
  | 1 => L ∪ R
  | k + 2 =>
    let m := k + 2
    let l : ℤ := (m / 2 : ℕ)
    let core := (Icc ((1 - l) * n) ((l + 1) * n)).erase n
    if m % 2 = 0 then insert ((l + 2) * n) core
    else L.image (· - l * n - 1) ∪ core ∪ R.image (· + l * n)

/-- Base term `method2Seq L R n 1 = L ∪ R`. -/
theorem method2Seq_one (L R : Finset ℤ) (n : ℕ) : method2Seq L R n 1 = L ∪ R := rfl

/-- Explicit formula for even terms `method2Seq L R n (2 * l)` with `1 ≤ l`. -/
theorem method2Seq_two_mul (L R : Finset ℤ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    method2Seq L R n (2 * l) =
      insert (((l : ℤ) + 2) * n) ((Icc ((1 - (l : ℤ)) * n) (((l : ℤ) + 1) * n)).erase n) := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [show 2 * (l' + 1) = 2 * l' + 2 from by ring]
  change (if (2 * l' + 2) % 2 = 0 then _ else _) = _
  rw [ite_eq_left (by omega : (2 * l' + 2) % 2 = 0),
    show (((2 * l' + 2) / 2 : ℕ) : ℤ) = ((l' + 1 : ℕ) : ℤ) from by congr 1; omega]

/-- Explicit formula for odd terms `method2Seq L R n (2 * l + 1)` with `1 ≤ l`. -/
theorem method2Seq_two_mul_add_one (L R : Finset ℤ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    method2Seq L R n (2 * l + 1) =
      L.image (· - (l : ℤ) * n - 1) ∪
        (Icc ((1 - (l : ℤ)) * n) (((l : ℤ) + 1) * n)).erase n ∪
        R.image (· + (l : ℤ) * n) := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [show 2 * (l' + 1) + 1 = (2 * l' + 1) + 2 from by ring]
  change (if (2 * l' + 1 + 2) % 2 = 0 then _ else _) = _
  rw [ite_eq_right (by omega : (2 * l' + 1 + 2) % 2 ≠ 0),
    show (((2 * l' + 1 + 2) / 2 : ℕ) : ℤ) = ((l' + 1 : ℕ) : ℤ) from by congr 1; omega]

/-- Membership characterization for even terms `method2Seq L R n (2 * l)` (`1 ≤ l`). -/
@[simp, grind =]
theorem mem_method2Seq_two_mul {L R : Finset ℤ} {n l : ℕ} (hl : 1 ≤ l) {x : ℤ} :
    x ∈ method2Seq L R n (2 * l) ↔
      x = ((l : ℤ) + 2) * n ∨
        ((1 - (l : ℤ)) * n ≤ x ∧ x ≤ ((l : ℤ) + 1) * n ∧ x ≠ n) := by
  rw [method2Seq_two_mul L R n hl, mem_insert, mem_erase, mem_Icc]; tauto

/-- Membership characterization for odd terms `method2Seq L R n (2 * l + 1)` (`1 ≤ l`). -/
@[simp, grind =]
theorem mem_method2Seq_two_mul_add_one {L R : Finset ℤ} {n l : ℕ} (hl : 1 ≤ l) {x : ℤ} :
    x ∈ method2Seq L R n (2 * l + 1) ↔
      x + (l : ℤ) * n + 1 ∈ L ∨
        ((1 - (l : ℤ)) * n ≤ x ∧ x ≤ ((l : ℤ) + 1) * n ∧ x ≠ n) ∨
        x - (l : ℤ) * n ∈ R := by
  rw [method2Seq_two_mul_add_one L R n hl, mem_union, mem_union, mem_image, mem_erase,
    mem_Icc, mem_image]
  constructor
  · rintro ((⟨a, ha, rfl⟩ | ⟨hne, hlo, hhi⟩) | ⟨b, hb, rfl⟩)
    · exact Or.inl (by convert ha using 1; ring)
    · exact Or.inr (Or.inl ⟨hlo, hhi, hne⟩)
    · exact Or.inr (Or.inr (by convert hb using 1; ring))
  · rintro (h | ⟨hlo, hhi, hne⟩ | h)
    · exact Or.inl (Or.inl ⟨x + (l : ℤ) * n + 1, h, by omega⟩)
    · exact Or.inl (Or.inr ⟨hne, hlo, hhi⟩)
    · exact Or.inr ⟨x - (l : ℤ) * n, h, by omega⟩

private lemma two_le_of_method2 {n : ℕ} {L R : Finset ℤ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (hn : (n : ℤ) ∉ L ∪ R) : 2 ≤ n := by
  have hn1 : 1 ≤ n := one_le_of_mem_union hL hR h1
  by_contra hlt; rcases (by omega : n = 1) with rfl; exact hn h1

private lemma mem_left_bounds {n : ℕ} {L R : Finset ℤ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hn : (n : ℤ) ∉ L ∪ R) {x : ℤ} (hx : x ∈ L) :
    1 ≤ x ∧ x ≤ (n : ℤ) - 1 := by
  have := mem_Icc.mp (hL hx); have : x ≠ n := fun h ↦ hn (mem_union_left R (h ▸ hx)); omega

private lemma mem_right_bounds {n : ℕ} {R : Finset ℤ}
    (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n)) {x : ℤ} (hx : x ∈ R) :
    (n : ℤ) + 1 ≤ x ∧ x ≤ 2 * (n : ℤ) := mem_Icc.mp (hR hx)

private lemma method2Seq_two_mul_add_sub_eq {L R : Finset ℤ} {n : ℕ} (hn : 2 ≤ n)
    {l : ℕ} (hl : 1 ≤ l) :
    method2Seq L R n (2 * l) + method2Seq L R n (2 * l) =
        insert ((2 * (l : ℤ) + 4) * n) (Icc (2 * (1 - (l : ℤ)) * n) ((2 * (l : ℤ) + 3) * n)) ∧
      method2Seq L R n (2 * l) - method2Seq L R n (2 * l) =
        Icc (-(2 * (l : ℤ) + 1) * n) ((2 * (l : ℤ) + 1) * n) := by
  set E := method2Seq L R n (2 * l); set nz : ℤ := (n : ℤ)
  have hn2 : 2 ≤ nz := Int.ofNat_le.mpr hn
  have hl1 : (1 : ℤ) ≤ l := Int.ofNat_le.mpr hl
  have hln_le : nz ≤ (l : ℤ) * nz := by nlinarith
  generalize hln : (l : ℤ) * nz = ln at hln_le
  have h1l : (1 - (l : ℤ)) * nz = nz - ln := by rw [← hln]; ring
  have hl1' : ((l : ℤ) + 1) * nz = ln + nz := by rw [← hln]; ring
  have hl2 : ((l : ℤ) + 2) * nz = ln + 2 * nz := by rw [← hln]; ring
  have h2l3 : (2 * (l : ℤ) + 3) * nz = 2 * ln + 3 * nz := by rw [← hln]; ring
  have h2l4 : (2 * (l : ℤ) + 4) * nz = 2 * ln + 4 * nz := by rw [← hln]; ring
  have h2_1l : 2 * (1 - (l : ℤ)) * nz = 2 * nz - 2 * ln := by rw [← hln]; ring
  have hneg : -(2 * (l : ℤ) + 1) * nz = -(2 * ln + nz) := by rw [← hln]; ring
  have hpos : (2 * (l : ℤ) + 1) * nz = 2 * ln + nz := by rw [← hln]; ring
  have hC_sub : ∀ y : ℤ, nz - ln ≤ y → y ≤ ln + nz → y ≠ nz → y ∈ E := fun y hlo hhi hne ↦
    (mem_method2Seq_two_mul hl).mpr (Or.inr ⟨by rw [h1l]; exact hlo, by rw [hl1']; exact hhi, hne⟩)
  have htop : ln + 2 * nz ∈ E := (mem_method2Seq_two_mul hl).mpr (Or.inl hl2.symm)
  have hE1 : Icc (nz - ln) (nz - 1) ⊆ E := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hy; exact hC_sub y h1 (by omega) (by omega)
  have hE2 : Icc (nz + 1) (ln + nz) ⊆ E := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hy; exact hC_sub y (by omega) h2 (by omega)
  have hL_add := Icc_add_subset_add hE1 hE1 (by omega) (by omega)
  have hR_add := Icc_add_subset_add hE2 hE2 (by omega) (by omega)
  have hL_sub := Icc_sub_subset_sub hE1 hE1 (by omega) (by omega)
  have hRL_sub := Icc_sub_subset_sub hE2 hE1 (by omega) (by omega)
  have hLR_sub := Icc_sub_subset_sub hE1 hE2 (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · rw [h2l4, h2_1l, h2l3]; ext s; rw [mem_insert, mem_Icc]
    constructor
    · intro hs; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
      rw [mem_method2Seq_two_mul hl, h1l, hl1', hl2] at hx hy
      rcases hx with rfl | ⟨hx1, hx2, _⟩ <;> rcases hy with rfl | ⟨hy1, hy2, _⟩ <;>
        [exact Or.inl (by ring); exact Or.inr ⟨by omega, by omega⟩;
         exact Or.inr ⟨by omega, by omega⟩; exact Or.inr ⟨by omega, by omega⟩]
    · rintro (rfl | ⟨hlo, hhi⟩)
      · rw [show 2 * ln + 4 * nz = (ln + 2 * nz) + (ln + 2 * nz) from by ring]
        exact add_mem_add htop htop
      · by_cases h1 : s ≤ 2 * nz - 2
        · apply hL_add; rw [mem_Icc]; omega
        · by_cases h2 : s ≤ 2 * nz
          · rw [show s = (s - (nz + 1)) + (nz + 1) from by ring]
            exact add_mem_add (hC_sub (s - (nz + 1)) (by omega) (by omega) (by omega))
              (hC_sub (nz + 1) (by omega) (by omega) (by omega))
          · by_cases h2b : s = 2 * nz + 1
            · subst h2b; rw [show 2 * nz + 1 = (nz - 1) + (nz + 2) from by ring]
              exact add_mem_add (hC_sub (nz - 1) (by omega) (by omega) (by omega))
                (hC_sub (nz + 2) (by omega) (by omega) (by omega))
            · by_cases h3 : s ≤ 2 * ln + 2 * nz
              · apply hR_add; rw [mem_Icc]; omega
              · rw [show s = (ln + 2 * nz) + (s - (ln + 2 * nz)) from by ring]
                exact add_mem_add htop (hC_sub _ (by omega) (by omega) (by omega))
  · rw [hneg, hpos]; ext d; rw [mem_Icc]
    constructor
    · intro hd; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
      rw [mem_method2Seq_two_mul hl, h1l, hl1', hl2] at hx hy
      rcases hx with rfl | ⟨hx1, hx2, _⟩ <;> rcases hy with rfl | ⟨hy1, hy2, _⟩ <;> omega
    · rintro ⟨hlo, hhi⟩
      by_cases h1 : d ≤ -2 * ln - 1
      · rw [show d = (ln + 2 * nz + d) - (ln + 2 * nz) from by ring]
        exact sub_mem_sub (hC_sub _ (by omega) (by omega) (by omega)) htop
      · by_cases h2 : d ≤ -2
        · apply hLR_sub; rw [mem_Icc]; omega
        · by_cases h3 : d ≤ ln - 1
          · apply hL_sub; rw [mem_Icc]; omega
          · by_cases h4 : d ≤ 2 * ln
            · apply hRL_sub; rw [mem_Icc]; omega
            · rw [show d = (ln + 2 * nz) - (ln + 2 * nz - d) from by ring]
              exact sub_mem_sub htop (hC_sub _ (by omega) (by omega) (by omega))

/-- Exact sumset cardinality `#(A_{2l} + A_{2l}) = (4l + 1)n + 2` for `2 ≤ n` and `1 ≤ l`. -/
theorem card_method2Seq_two_mul_add {L R : Finset ℤ} {n : ℕ} (hn : 2 ≤ n)
    {l : ℕ} (hl : 1 ≤ l) :
    #(method2Seq L R n (2 * l) + method2Seq L R n (2 * l)) = (4 * l + 1) * n + 2 := by
  rw [(method2Seq_two_mul_add_sub_eq hn hl).1]
  have hn2 : (2 : ℤ) ≤ n := Int.ofNat_le.mpr hn
  have hl1 : (1 : ℤ) ≤ l := Int.ofNat_le.mpr hl
  have hlt : (2 * (l : ℤ) + 3) * n < (2 * (l : ℤ) + 4) * n := by nlinarith
  rw [card_insert_of_notMem (fun h ↦ by rw [mem_Icc] at h; omega),
    card_Icc_int_eq (c := (4 * l + 1) * n + 1) (by push_cast; ring)]

/-- Exact difference-set cardinality `#(A_{2l} - A_{2l}) = (4l + 2)n + 1` for `2 ≤ n` and
`1 ≤ l`. -/
theorem card_method2Seq_two_mul_sub {L R : Finset ℤ} {n : ℕ} (hn : 2 ≤ n)
    {l : ℕ} (hl : 1 ≤ l) :
    #(method2Seq L R n (2 * l) - method2Seq L R n (2 * l)) = (4 * l + 2) * n + 1 := by
  rw [(method2Seq_two_mul_add_sub_eq hn hl).2]
  exact card_Icc_int_eq (by push_cast; ring)

/-- Every even term `method2Seq L R n (2 * l)` (`l ≥ 1`) is MDTS whenever `2 ≤ n`. -/
theorem method2Seq_isMDTS_even {L R : Finset ℤ} {n : ℕ} (hn : 2 ≤ n)
    {l : ℕ} (hl : 1 ≤ l) :
    IsMDTS (method2Seq L R n (2 * l)) := by
  rw [isMDTS_iff, card_method2Seq_two_mul_add hn hl, card_method2Seq_two_mul_sub hn hl]
  nlinarith

/-- Every odd term `method2Seq L R n (2 * l + 1)` (`l ≥ 1`) is MSTD under the Method 2
hypotheses. -/
theorem method2Seq_isMSTD_odd {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (h2n : (2 * (n : ℤ)) ∈ L ∪ R)
    (hn : (n : ℤ) ∉ L ∪ R) (hPn : IsPnOn n 1 (2 * n) (L ∪ R))
    (hMSTD : IsMSTD (L ∪ R)) :
    ∀ l ≥ 1, IsMSTD (method2Seq L R n (2 * l + 1)) := by
  intro l hl
  have hn2 : 2 ≤ n := two_le_of_method2 hL hR h1 hn
  have hk : n ≤ l * n := Nat.le_mul_of_pos_left n hl
  have hln2 : 2 ≤ l * n := by nlinarith
  set c : ℤ := (n : ℤ) + (l * n : ℕ) + 1
  have hM_run : NoMissingRun (l * n) c c ∅ := by
    rw [noMissingRun_iff]; intro x hsub
    have hx_le : x ≤ x + ((l * n : ℕ) : ℤ) - 1 := by omega
    have := mem_Icc.mp (hsub (left_mem_Icc.mpr hx_le))
    have := mem_Icc.mp (hsub (right_mem_Icc.mpr hx_le))
    omega
  have hmiller := miller_scheinerman_orosz_thm1_1 hL hR h1 h2n hPn hMSTD hk
    (empty_subset _) hM_run (notMem_empty c)
  have hshift_eq :
      (millerSet L R n (l * n) 1 ∅).image ((1 : ℤ) * ·) +
          ({-(l : ℤ) * n - 1} : Finset ℤ) =
        method2Seq L R n (2 * l + 1) := by
    have hln_le : (n : ℤ) ≤ (l : ℤ) * (n : ℤ) := by
      have : (2 : ℤ) ≤ n := Int.ofNat_le.mpr hn2
      have : (1 : ℤ) ≤ l := Int.ofNat_le.mpr hl
      nlinarith
    have hcast : ((l * n : ℕ) : ℤ) = (l : ℤ) * (n : ℤ) := Nat.cast_mul l n
    generalize hln : (l : ℤ) * (n : ℤ) = ln at hln_le hcast
    have hneg_ln : -(l : ℤ) * (n : ℤ) = -ln := by rw [← hln]; ring
    have h1l : (1 - (l : ℤ)) * (n : ℤ) = (n : ℤ) - ln := by rw [← hln]; ring
    have hl1 : ((l : ℤ) + 1) * (n : ℤ) = ln + (n : ℤ) := by rw [← hln]; ring
    ext z; rw [mem_intDilation_add]
    simp only [mem_millerSet, mem_method2Seq_two_mul_add_one hl, one_mul, hcast, hln,
      hneg_ln, h1l, hl1]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases ha with haL | ⟨ha1, ha2⟩ | haM | ⟨ha3, ha4⟩ | haR
      · exact Or.inl (by convert haL using 1; ring)
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact False.elim (notMem_empty a haM)
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr (by convert haR using 1; ring))
    · rintro (hzL | ⟨hz1, hz2, hzne⟩ | hzR)
      · refine ⟨z + ln + 1, Or.inl hzL, by ring⟩
      · refine ⟨z + ln + 1, ?_, by ring⟩
        by_cases hlt : z < n
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · refine ⟨z + ln + 1, Or.inr (Or.inr (Or.inr (Or.inr ?_))), by ring⟩
        convert hzR using 1; ring
  rw [← hshift_eq, isMSTD_intDilation_add one_ne_zero]; exact hmiller

/-- Strict inclusion chain `A_m ⊂ A_{m + 1}` for all `m ≥ 1`. -/
theorem method2Seq_strict_chain {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (h2n : (2 * (n : ℤ)) ∈ L ∪ R)
    (hn : (n : ℤ) ∉ L ∪ R) :
    ∀ m ≥ 1, method2Seq L R n m ⊂ method2Seq L R n (m + 1) := by
  have hn2 : 2 ≤ n := two_le_of_method2 hL hR h1 hn
  have hn2z : (2 : ℤ) ≤ n := Int.ofNat_le.mpr hn2
  have h1L : (1 : ℤ) ∈ L := one_mem_left_of_union hR h1
  have h2nR : (2 * (n : ℤ)) ∈ R := two_mul_mem_right_of_union (by omega) hL h2n
  intro m hm
  rcases Nat.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [← two_mul]; have hl : 1 ≤ l := by omega
    have hsub : method2Seq L R n (2 * l) ⊆ method2Seq L R n (2 * l + 1) := by
      intro x hx; rw [mem_method2Seq_two_mul hl] at hx; rw [mem_method2Seq_two_mul_add_one hl]
      rcases hx with rfl | ⟨hlo, hhi, hne⟩
      · exact Or.inr (Or.inr (by convert h2nR using 1; ring))
      · exact Or.inr (Or.inl ⟨hlo, hhi, hne⟩)
    refine (ssubset_iff_of_subset hsub).mpr ⟨-(l : ℤ) * (n : ℤ), ?_, ?_⟩
    · rw [mem_method2Seq_two_mul_add_one hl]; exact Or.inl (by convert h1L using 1; ring)
    · rw [mem_method2Seq_two_mul hl]; push Not; refine ⟨by nlinarith, fun _ _ ↦ by nlinarith⟩
  · rcases eq_or_ne l 0 with rfl | hl0
    · simp only [mul_zero, zero_add, method2Seq_one]
      have hsub : L ∪ R ⊆ method2Seq L R n (2 * 1) := by
        intro x hx; rw [mem_method2Seq_two_mul le_rfl]
        rcases mem_union.mp hx with hxL | hxR
        · obtain ⟨_, _⟩ := mem_left_bounds hL hn hxL; exact Or.inr ⟨by omega, by omega, by omega⟩
        · obtain ⟨_, _⟩ := mem_right_bounds hR hxR; exact Or.inr ⟨by omega, by omega, by omega⟩
      refine (ssubset_iff_of_subset hsub).mpr ⟨0, ?_, ?_⟩
      · rw [mem_method2Seq_two_mul le_rfl]; exact Or.inr ⟨by omega, by omega, by omega⟩
      · intro h0; rcases mem_union.mp h0 with h | h <;>
          [have := (mem_left_bounds hL hn h).1; have := (mem_right_bounds hR h).1] <;> omega
    · have hl : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hsub : method2Seq L R n (2 * l + 1) ⊆ method2Seq L R n (2 * (l + 1)) := by
        intro x hx
        rw [mem_method2Seq_two_mul_add_one hl] at hx
        rw [mem_method2Seq_two_mul (by omega : 1 ≤ l + 1)]
        rcases hx with hxL | ⟨hlo, hhi, hne⟩ | hxR
        · obtain ⟨_, _⟩ := mem_left_bounds hL hn hxL; have : x < n := by nlinarith
          exact Or.inr ⟨by push_cast; nlinarith, by push_cast; nlinarith, by omega⟩
        · exact Or.inr ⟨by push_cast; nlinarith, by push_cast; nlinarith, hne⟩
        · obtain ⟨_, _⟩ := mem_right_bounds hR hxR; have : (n : ℤ) < x := by nlinarith
          exact Or.inr ⟨by push_cast; nlinarith, by push_cast; nlinarith, by omega⟩
      rw [show 2 * l + 1 + 1 = 2 * (l + 1) from by ring]
      refine (ssubset_iff_of_subset hsub).mpr ⟨((l : ℤ) + 3) * (n : ℤ), ?_, ?_⟩
      · rw [mem_method2Seq_two_mul (by omega : 1 ≤ l + 1)]; exact Or.inl (by push_cast; ring)
      · rw [mem_method2Seq_two_mul_add_one hl]; push Not
        refine ⟨fun hxL ↦ ?_, fun _ _ ↦ by nlinarith, fun hxR ↦ ?_⟩
        · have := (mem_left_bounds hL hn hxL).2; nlinarith
        · have := (mem_right_bounds hR hxR).2; nlinarith

/-- Exact diameter formula `intDiam (method2Seq L R n m) = (m + 1) * n` for all `m ≥ 2`. -/
theorem intDiam_method2Seq {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (h2n : (2 * (n : ℤ)) ∈ L ∪ R)
    (hn : (n : ℤ) ∉ L ∪ R) :
    ∀ m ≥ 2, intDiam (method2Seq L R n m) = ((m : ℤ) + 1) * n := by
  have hn2 : 2 ≤ n := two_le_of_method2 hL hR h1 hn
  have hn2z : (2 : ℤ) ≤ n := Int.ofNat_le.mpr hn2
  have h1L : (1 : ℤ) ∈ L := one_mem_left_of_union hR h1
  have h2nR : (2 * (n : ℤ)) ∈ R := two_mul_mem_right_of_union (by omega) hL h2n
  intro m hm
  rcases Nat.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [← two_mul]; have hl : 1 ≤ l := by omega
    have hlt : (1 - (l : ℤ)) * n < n := by nlinarith
    have hmin : (1 - (l : ℤ)) * n ∈ method2Seq L R n (2 * l) :=
      (mem_method2Seq_two_mul hl).mpr (Or.inr ⟨le_rfl, by nlinarith, by omega⟩)
    have hmax : ((l : ℤ) + 2) * n ∈ method2Seq L R n (2 * l) :=
      (mem_method2Seq_two_mul hl).mpr (Or.inl rfl)
    have hdiam := intDiam_eq_of_bounds hmin hmax
      (fun x hx ↦ by
        rw [mem_method2Seq_two_mul hl] at hx
        rcases hx with rfl | ⟨hlo, _, _⟩ <;> [nlinarith; exact hlo])
      (fun x hx ↦ by
        rw [mem_method2Seq_two_mul hl] at hx
        rcases hx with rfl | ⟨_, hhi, _⟩ <;> [exact le_rfl; nlinarith])
    rw [hdiam]; push_cast; ring
  · have hl : 1 ≤ l := by omega
    have hneg : -(l : ℤ) * n = -((l : ℤ) * n) := by ring
    have hmin : -(l : ℤ) * n ∈ method2Seq L R n (2 * l + 1) := by
      rw [mem_method2Seq_two_mul_add_one hl]; exact Or.inl (by convert h1L using 1; ring)
    have hmax : ((l : ℤ) + 2) * n ∈ method2Seq L R n (2 * l + 1) := by
      rw [mem_method2Seq_two_mul_add_one hl]; exact Or.inr (Or.inr (by convert h2nR using 1; ring))
    have hdiam := intDiam_eq_of_bounds hmin hmax
      (fun x hx ↦ by
        rw [mem_method2Seq_two_mul_add_one hl] at hx; rw [hneg]
        rcases hx with hxL | ⟨hlo, _, _⟩ | hxR
        · have := (mem_left_bounds hL hn hxL).1; omega
        · nlinarith
        · have := (mem_right_bounds hR hxR).1; nlinarith)
      (fun x hx ↦ by
        rw [mem_method2Seq_two_mul_add_one hl] at hx
        rcases hx with hxL | ⟨_, hhi, _⟩ | hxR
        · have := (mem_left_bounds hL hn hxL).2; nlinarith
        · nlinarith
        · have := (mem_right_bounds hR hxR).2; linarith)
    rw [hdiam]; push_cast; ring

/-- For `m ≥ 3`, the diameter of `method2Seq L R n m` is `n` larger than that of
`method2Seq L R n (m - 1)`. -/
theorem method2Seq_intDiam_step {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (h2n : (2 * (n : ℤ)) ∈ L ∪ R)
    (hn : (n : ℤ) ∉ L ∪ R) :
    ∀ m ≥ 3, intDiam (method2Seq L R n m) = intDiam (method2Seq L R n (m - 1)) + n := by
  intro m hm
  rw [intDiam_method2Seq hL hR h1 h2n hn m (by omega),
    intDiam_method2Seq hL hR h1 h2n hn (m - 1) (by omega), Int.ofNat_sub (by omega)]
  push_cast; ring

/-- **Filling in Method 2 Alternating Sequence Theorem**: under the `P_n` and MSTD hypotheses on
`A₁ = L ∪ R`, the sequence `method2Seq L R n` satisfies `A_m ⊂ A_{m + 1}` for all `m ≥ 1`,
`IsMSTD (A_{2l - 1})` and `IsMDTS (A_{2l})` for all `l ≥ 1`, and
`intDiam A_m = intDiam A_{m - 1} + n` for all `m ≥ 3`. -/
theorem method2_alternating_sequence_thm {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (h2n : (2 * (n : ℤ)) ∈ L ∪ R)
    (hn : (n : ℤ) ∉ L ∪ R) (hPn : IsPnOn n 1 (2 * n) (L ∪ R))
    (hMSTD : IsMSTD (L ∪ R)) :
    (∀ m ≥ 1, method2Seq L R n m ⊂ method2Seq L R n (m + 1)) ∧
      (∀ l ≥ 1, IsMSTD (method2Seq L R n (2 * l - 1))) ∧
      (∀ l ≥ 1, IsMDTS (method2Seq L R n (2 * l))) ∧
      (∀ m ≥ 3, intDiam (method2Seq L R n m) = intDiam (method2Seq L R n (m - 1)) + n) := by
  have hn2 : 2 ≤ n := two_le_of_method2 hL hR h1 hn
  refine ⟨method2Seq_strict_chain hL hR h1 h2n hn, fun l hl ↦ ?_,
    fun l hl ↦ method2Seq_isMDTS_even hn2 hl, method2Seq_intDiam_step hL hR h1 h2n hn⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rcases eq_or_ne k 0 with rfl | hk
  · simpa [method2Seq_one] using hMSTD
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 from by omega]
    exact method2Seq_isMSTD_odd hL hR h1 h2n hn hPn hMSTD k (Nat.pos_of_ne_zero hk)

private lemma card_erase_core {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) :
    #((Icc ((1 - (l : ℤ)) * n) (((l : ℤ) + 1) * n)).erase n) = 2 * l * n := by
  have hn2 : (2 : ℤ) ≤ n := Int.ofNat_le.mpr hn
  have hl1 : (1 : ℤ) ≤ l := Int.ofNat_le.mpr hl
  have hn_mem : (n : ℤ) ∈ Icc ((1 - (l : ℤ)) * n) (((l : ℤ) + 1) * n) :=
    mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  rw [card_erase_of_mem hn_mem, card_Icc_int_eq (c := 2 * l * n + 1) (by push_cast; ring)]
  omega

/-- Exact cardinality `#(method2Seq L R n (2 * l)) = 2 * l * n + 1` for `2 ≤ n` and `1 ≤ l`. -/
theorem card_method2Seq_two_mul (L R : Finset ℤ) {n : ℕ} (hn : 2 ≤ n)
    {l : ℕ} (hl : 1 ≤ l) :
    #(method2Seq L R n (2 * l)) = 2 * l * n + 1 := by
  rw [method2Seq_two_mul L R n hl]
  have hn2 : (2 : ℤ) ≤ n := Int.ofNat_le.mpr hn
  have hl1 : (1 : ℤ) ≤ l := Int.ofNat_le.mpr hl
  rw [card_insert_of_notMem (fun h ↦ by
    have := (mem_Icc.mp (mem_of_mem_erase h)).2; nlinarith), card_erase_core hn hl]

/-- Exact cardinality `#(method2Seq L R n (2 * l + 1)) = #(L ∪ R) + 2 * l * n` for `1 ≤ l`. -/
theorem card_method2Seq_two_mul_add_one {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (hn : (n : ℤ) ∉ L ∪ R) {l : ℕ} (hl : 1 ≤ l) :
    #(method2Seq L R n (2 * l + 1)) = #(L ∪ R) + 2 * l * n := by
  have hn2 : 2 ≤ n := two_le_of_method2 hL hR h1 hn
  have hn2z : (2 : ℤ) ≤ n := Int.ofNat_le.mpr hn2
  have hl1 : (1 : ℤ) ≤ l := Int.ofNat_le.mpr hl
  rw [method2Seq_two_mul_add_one L R n hl]
  set L' := L.image (· - (l : ℤ) * n - 1)
  set C := (Icc ((1 - (l : ℤ)) * n) (((l : ℤ) + 1) * n)).erase n
  set R' := R.image (· + (l : ℤ) * n)
  have hdisjLR : Disjoint L R := by
    rw [disjoint_left]; intro x hxL hxR
    have := (mem_left_bounds hL hn hxL).2; have := (mem_right_bounds hR hxR).1; omega
  have hdisj1 : Disjoint L' C := by
    rw [disjoint_left]; intro x hxL hxC; obtain ⟨a, ha, rfl⟩ := mem_image.mp hxL
    have := (mem_left_bounds hL hn ha).2
    have := (mem_Icc.mp (mem_of_mem_erase hxC)).1; nlinarith
  have hdisj2 : Disjoint (L' ∪ C) R' := by
    rw [disjoint_left]; intro x hx12 hxR; obtain ⟨b, hb, rfl⟩ := mem_image.mp hxR
    have hb1 := (mem_right_bounds hR hb).1
    rcases mem_union.mp hx12 with hxL | hxC
    · obtain ⟨a, ha, _⟩ := mem_image.mp hxL
      have := (mem_left_bounds hL hn ha).2; nlinarith
    · have := (mem_Icc.mp (mem_of_mem_erase hxC)).2; nlinarith
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
    card_union_of_disjoint hdisjLR, card_image_of_injective L (fun _ _ h ↦ by omega),
    card_erase_core hn2 hl, card_image_of_injective R (fun _ _ h ↦ by omega)]
  omega

/-- Two-step cardinality growth `#(method2Seq L R n (m + 2)) = #(method2Seq L R n m) + 2 * n`
for all `m ≥ 2`. -/
theorem method2Seq_card_step {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (hn : (n : ℤ) ∉ L ∪ R) :
    ∀ m ≥ 2, #(method2Seq L R n (m + 2)) = #(method2Seq L R n m) + 2 * n := by
  have hn2 : 2 ≤ n := two_le_of_method2 hL hR h1 hn
  intro m hm
  rcases Nat.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [← two_mul]; have hl : 1 ≤ l := by omega
    rw [show 2 * l + 2 = 2 * (l + 1) from by ring,
      card_method2Seq_two_mul L R hn2 (by omega : 1 ≤ l + 1),
      card_method2Seq_two_mul L R hn2 hl]
    ring
  · have hl : 1 ≤ l := by omega
    rw [show 2 * l + 1 + 2 = 2 * (l + 1) + 1 from by ring,
      card_method2Seq_two_mul_add_one hL hR h1 hn (by omega : 1 ≤ l + 1),
      card_method2Seq_two_mul_add_one hL hR h1 hn hl]
    ring

/-- One-step cardinality growth `#(method2Seq L R n m) = #(method2Seq L R n (m - 1)) + n` for
all `m ≥ 2` when `#(L ∪ R) = n + 1`. -/
theorem method2Seq_card_step_of_card_eq {L R : Finset ℤ} {n : ℕ}
    (hL : L ⊆ Icc 1 (n : ℤ)) (hR : R ⊆ Icc ((n : ℤ) + 1) (2 * n))
    (h1 : (1 : ℤ) ∈ L ∪ R) (hn : (n : ℤ) ∉ L ∪ R) (hcard : #(L ∪ R) = n + 1) :
    ∀ m ≥ 2, #(method2Seq L R n m) = #(method2Seq L R n (m - 1)) + n := by
  have hn2 : 2 ≤ n := two_le_of_method2 hL hR h1 hn
  intro m hm
  rcases Nat.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [← two_mul]
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [card_method2Seq_two_mul L R hn2 (by omega : 1 ≤ l' + 1)]
    rcases eq_or_ne l' 0 with rfl | hl'
    · rw [show 2 * (0 + 1) - 1 = 1 from rfl, method2Seq_one, hcard]; ring
    · rw [show 2 * (l' + 1) - 1 = 2 * l' + 1 from by omega,
        card_method2Seq_two_mul_add_one hL hR h1 hn (Nat.pos_of_ne_zero hl'), hcard]
      ring
  · have hl : 1 ≤ l := by omega
    rw [card_method2Seq_two_mul_add_one hL hR h1 hn hl,
      show 2 * l + 1 - 1 = 2 * l from by omega,
      card_method2Seq_two_mul L R hn2 hl, hcard]
    ring

/-! ### Concrete Example Sequence Verification -/

/-- Concrete Filling in Method 2 sequence generated by `method2ExampleL`, `method2ExampleR`,
and `n = 10`. -/
def method2ExampleSeq : ℕ → Finset ℤ :=
  method2Seq method2ExampleL method2ExampleR 10

/-- Definitional equality unfolding `method2ExampleSeq`. -/
theorem method2ExampleSeq_def :
    method2ExampleSeq = method2Seq method2ExampleL method2ExampleR 10 := rfl

private lemma method2ExampleL_sub : method2ExampleL ⊆ Icc 1 10 := by
  rw [method2ExampleL_def]; decide

private lemma method2ExampleR_sub : method2ExampleR ⊆ Icc 11 20 := by
  rw [method2ExampleR_def]; decide

private lemma one_mem_method2ExampleA1 : (1 : ℤ) ∈ method2ExampleL ∪ method2ExampleR := by
  rw [method2ExampleL_def, method2ExampleR_def]; decide

private lemma ten_notMem_method2ExampleA1 : (10 : ℤ) ∉ method2ExampleL ∪ method2ExampleR := by
  rw [method2ExampleL_def, method2ExampleR_def]; decide

/-- Exact cardinalities of `A_1` through `A_7` in the Method 2 example sequence:
`11, 21, 31, 41, 51, 61, 71`. -/
theorem card_method2ExampleSeq_one_to_seven :
    #(method2ExampleSeq 1) = 11 ∧ #(method2ExampleSeq 2) = 21 ∧
      #(method2ExampleSeq 3) = 31 ∧ #(method2ExampleSeq 4) = 41 ∧
      #(method2ExampleSeq 5) = 51 ∧ #(method2ExampleSeq 6) = 61 ∧
      #(method2ExampleSeq 7) = 71 := by
  have h1 : #(method2ExampleSeq 1) = 11 := by
    rw [method2ExampleSeq_def, method2Seq_one, method2ExampleL_def, method2ExampleR_def]; decide
  have hcard : #(method2ExampleL ∪ method2ExampleR) = 10 + 1 := by
    rw [← method2Seq_one _ _ 10, ← method2ExampleSeq_def]; exact h1
  have hstep := method2Seq_card_step_of_card_eq method2ExampleL_sub method2ExampleR_sub
    one_mem_method2ExampleA1 ten_notMem_method2ExampleA1 hcard
  rw [method2ExampleSeq_def] at h1 ⊢
  have h2 : #(method2Seq method2ExampleL method2ExampleR 10 2) = 21 := by
    simpa [h1] using hstep 2 (by decide)
  have h3 : #(method2Seq method2ExampleL method2ExampleR 10 3) = 31 := by
    simpa [h2] using hstep 3 (by decide)
  have h4 : #(method2Seq method2ExampleL method2ExampleR 10 4) = 41 := by
    simpa [h3] using hstep 4 (by decide)
  have h5 : #(method2Seq method2ExampleL method2ExampleR 10 5) = 51 := by
    simpa [h4] using hstep 5 (by decide)
  have h6 : #(method2Seq method2ExampleL method2ExampleR 10 6) = 61 := by
    simpa [h5] using hstep 6 (by decide)
  have h7 : #(method2Seq method2ExampleL method2ExampleR 10 7) = 71 := by
    simpa [h6] using hstep 7 (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Exact integer diameters of `A_1` through `A_7` in the Method 2 example sequence:
`19, 30, 40, 50, 60, 70, 80`. -/
theorem intDiam_method2ExampleSeq_one_to_seven :
    intDiam (method2ExampleSeq 1) = 19 ∧ intDiam (method2ExampleSeq 2) = 30 ∧
      intDiam (method2ExampleSeq 3) = 40 ∧ intDiam (method2ExampleSeq 4) = 50 ∧
      intDiam (method2ExampleSeq 5) = 60 ∧ intDiam (method2ExampleSeq 6) = 70 ∧
      intDiam (method2ExampleSeq 7) = 80 := by
  rw [method2ExampleSeq_def]
  have h1 : intDiam (method2Seq method2ExampleL method2ExampleR 10 1) = 19 := by
    rw [method2Seq_one, method2ExampleL_def, method2ExampleR_def]; decide
  have h20 : (20 : ℤ) ∈ method2ExampleL ∪ method2ExampleR := by
    rw [method2ExampleL_def, method2ExampleR_def]; decide
  have hdiam := intDiam_method2Seq method2ExampleL_sub method2ExampleR_sub
    one_mem_method2ExampleA1 h20 ten_notMem_method2ExampleA1
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · rw [hdiam _ (by decide)]; norm_num

private lemma method2ExampleSeq_odd_eq_filter {l : ℕ} (hl : 1 ≤ l) (lo : ℤ) (d : ℕ)
    (hlo : lo = -(l : ℤ) * 10) (hd : 20 * l + 21 ≤ 2 ^ d) :
    method2ExampleSeq (2 * l + 1) = (Icc lo (lo + (2 ^ d : ℕ) - 1)).filter
      (fun x ↦ decide (x + (l : ℤ) * 10 + 1 ∈ ({1, 3, 4, 8, 9} : Finset ℤ)) ||
        (decide ((1 - (l : ℤ)) * 10 ≤ x) && decide (x ≤ ((l : ℤ) + 1) * 10) &&
          decide (x ≠ 10)) ||
        decide (x - (l : ℤ) * 10 ∈ ({12, 13, 15, 18, 19, 20} : Finset ℤ))) := by
  subst hlo
  have hdz : (20 * (l : ℤ) + 21 : ℤ) ≤ ((2 ^ d : ℕ) : ℤ) := by exact_mod_cast hd
  ext x
  rw [method2ExampleSeq_def, mem_filter, mem_Icc, mem_method2Seq_two_mul_add_one hl,
    method2ExampleL_def, method2ExampleR_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_insert, mem_singleton]
  omega

private lemma card_add_sub_example3 :
    #(method2ExampleSeq 3 + method2ExampleSeq 3) = 80 ∧
      #(method2ExampleSeq 3 - method2ExampleSeq 3) = 79 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl]
  exact card_add_sub_fast _ (-10) 6
    (method2ExampleSeq_odd_eq_filter (l := 1) le_rfl (-10) 6 (by norm_num) (by decide))
    0x1CB7FEFFD8D (by decide) 80 79 (by decide) (by decide)

private lemma card_add_sub_example5 :
    #(method2ExampleSeq 5 + method2ExampleSeq 5) = 120 ∧
      #(method2ExampleSeq 5 - method2ExampleSeq 5) = 119 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 from rfl]
  exact card_add_sub_fast _ (-20) 6
    (method2ExampleSeq_odd_eq_filter (l := 2) (by decide) (-20) 6 (by norm_num) (by decide))
    0x1CB7FFFFBFFFFD8D (by decide) 120 119 (by decide) (by decide)

private lemma card_add_sub_example7 :
    #(method2ExampleSeq 7 + method2ExampleSeq 7) = 160 ∧
      #(method2ExampleSeq 7 - method2ExampleSeq 7) = 159 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 from rfl]
  exact card_add_sub_fast _ (-30) 7
    (method2ExampleSeq_odd_eq_filter (l := 3) (by decide) (-30) 7 (by norm_num) (by decide))
    0x1CB7FFFFFFEFFFFFFFD8D (by decide) 160 159 (by decide) (by decide)

/-- Exact sumset and difference-set cardinalities for `A_1` through `A_7` in the Method 2
example sequence: `(38, 37)`, `(52, 61)`, `(80, 79)`, `(92, 101)`, `(120, 119)`, `(132, 141)`,
and `(160, 159)`. -/
theorem card_add_sub_method2ExampleSeq_one_to_seven :
    (#(method2ExampleSeq 1 + method2ExampleSeq 1) = 38 ∧
        #(method2ExampleSeq 1 - method2ExampleSeq 1) = 37) ∧
      (#(method2ExampleSeq 2 + method2ExampleSeq 2) = 52 ∧
        #(method2ExampleSeq 2 - method2ExampleSeq 2) = 61) ∧
      (#(method2ExampleSeq 3 + method2ExampleSeq 3) = 80 ∧
        #(method2ExampleSeq 3 - method2ExampleSeq 3) = 79) ∧
      (#(method2ExampleSeq 4 + method2ExampleSeq 4) = 92 ∧
        #(method2ExampleSeq 4 - method2ExampleSeq 4) = 101) ∧
      (#(method2ExampleSeq 5 + method2ExampleSeq 5) = 120 ∧
        #(method2ExampleSeq 5 - method2ExampleSeq 5) = 119) ∧
      (#(method2ExampleSeq 6 + method2ExampleSeq 6) = 132 ∧
        #(method2ExampleSeq 6 - method2ExampleSeq 6) = 141) ∧
      (#(method2ExampleSeq 7 + method2ExampleSeq 7) = 160 ∧
        #(method2ExampleSeq 7 - method2ExampleSeq 7) = 159) := by
  have heven : ∀ l ≥ 1,
      #(method2ExampleSeq (2 * l) + method2ExampleSeq (2 * l)) = 40 * l + 12 ∧
        #(method2ExampleSeq (2 * l) - method2ExampleSeq (2 * l)) = 40 * l + 21 := by
    intro l hl
    rw [method2ExampleSeq_def, card_method2Seq_two_mul_add (by decide) hl,
      card_method2Seq_two_mul_sub (by decide) hl]
    omega
  refine ⟨⟨?_, ?_⟩, heven 1 le_rfl, card_add_sub_example3, heven 2 (by decide),
    card_add_sub_example5, heven 3 (by decide), card_add_sub_example7⟩
  · simpa [method2ExampleSeq_def, method2Seq_one, method2ExampleA1_def] using
      card_method2ExampleA1_add
  · simpa [method2ExampleSeq_def, method2Seq_one, method2ExampleA1_def] using
      card_method2ExampleA1_sub

end Papers.arxiv_2509_00792
