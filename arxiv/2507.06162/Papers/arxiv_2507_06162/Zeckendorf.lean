module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns,
   "Shifting Zeckendorf and Chung-Graham representations", arXiv:2507.06162 (v1),
   https://arxiv.org/abs/2507.06162v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06162.ZeckendorfRep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kimberling, Griffiths, and Prefix-Word API for Zeckendorf Representations

Formalization of the Kimberling and Griffiths characterizations of minimal-index classes `A_k`,
the zero-prefix sets `U_k` and `U_k^+`, the set of integers omitting `F_k`, and basic API for
valid binary Zeckendorf prefix words `IsNoAdjacentOnes`, `zeckendorfPrefixSet`, and `dekkingGamma`
for Rob Burns, *"Shifting Zeckendorf and Chung-Graham representations"* (`arXiv:2507.06162v1`).
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### 1. Kimberling's and Griffiths's characterizations of `A_k` -/

private lemma mem_zeckendorfMinClass_two_iff {x : ℕ} :
    x ∈ zeckendorfMinClass 2 ↔ 2 ∈ x.zeckendorf := by
  rw [mem_zeckendorfMinClass_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ (isZeckendorfRep_zeckendorf x).two_le_of_mem hj⟩⟩

/-- **Kimberling's characterization**: the positive integers whose Zeckendorf
representation omits `F_2 = 1` are precisely `{⌊(n : ℝ) * Real.goldenRatio⌋₊ - 1 : n ≥ 2}`. -/
theorem kimberling_compl_zeckendorfMinClass_two :
    Set.Ioi 0 \ zeckendorfMinClass 2 =
      {x : ℕ | ∃ n ≥ (2 : ℕ), x = ⌊(n : ℝ) * Real.goldenRatio⌋₊ - 1} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_Ioi, mem_zeckendorfMinClass_two_iff, Set.mem_ofPred_eq]
  rw [← mem_range_fibSuccShift_iff]
  constructor
  · rintro ⟨hxpos, m, rfl⟩
    have hmpos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hxpos
      · exact hm
    refine ⟨m + 1, by omega, ?_⟩
    rw [fibSuccShift_eq_floor]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨?_, n - 1, ?_⟩
    · have hlt : 0 < fibSuccShift (n - 1) := lt_trans (by omega) (lt_fibSuccShift (by omega))
      rwa [fibSuccShift_eq_floor, Nat.sub_add_cancel (by omega)] at hlt
    · rw [fibSuccShift_eq_floor, Nat.sub_add_cancel (by omega)]

private lemma floor_one_mul_goldenRatio :
    ⌊(1 : ℝ) * Real.goldenRatio⌋₊ = 1 := by
  rw [one_mul, Nat.floor_eq_iff Real.goldenRatio_pos.le]
  exact ⟨by exact_mod_cast Real.one_lt_goldenRatio.le,
    by norm_num; exact Real.goldenRatio_lt_two⟩

private lemma floor_add_sq_div_goldenRatio_add_eq (n : ℕ) :
    ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib 2 + n * fib 3 =
      ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ - 1 := by
  have hdiv_nn : 0 ≤ ((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio :=
    div_nonneg (add_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) Real.goldenRatio_pos.le
  have hsum : ((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio + (n : ℕ) =
      ((n + 1 : ℕ) : ℝ) * Real.goldenRatio := by
    have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    calc
      ((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio + (n : ℕ)
        = ((n : ℝ) + Real.goldenRatio ^ 2 + (n : ℝ) * Real.goldenRatio) /
            Real.goldenRatio := by rw [div_add' _ _ _ hne]
      _ = (((n + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2) / Real.goldenRatio := by
          rw [Nat.cast_add, Nat.cast_one, hsq]
          ring
      _ = ((n + 1 : ℕ) : ℝ) * Real.goldenRatio := by
          rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ hne]
  have hfl1 : ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ =
      ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ + n := by
    rw [← hsum, Nat.floor_add_natCast hdiv_nn]
  have hfl2 := floor_mul_goldenRatio_add (n + 1)
  have hf2 : fib 2 = 1 := rfl
  have hf3 : fib 3 = 2 := rfl
  rw [hf2, hf3, mul_one]
  omega

private lemma griffiths_zeckendorfMinClass_two :
    zeckendorfMinClass 2 =
      {x : ℕ | ∃ n : ℕ,
        x = ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib 2 + n * fib 3} := by
  ext x
  rw [mem_zeckendorfMinClass_iff_add le_rfl, zeckendorfZeroPrefix_eq_range_fibSuccShift_iter,
    Set.mem_ofPred_eq]
  simp only [Set.mem_range, Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hcalc : ∀ n : ℕ,
      fib 2 + fibSuccShift (fibSuccShift n) =
        ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib 2 + n * fib 3 := fun n ↦ by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have h1lt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    have hge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2 := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hfl_ge2 : 2 ≤ ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
      rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
      exact_mod_cast hge2
    rw [floor_add_sq_div_goldenRatio_add_eq, fibSuccShift_two_eq_floor, show fib 2 = 1 from rfl]
    omega
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, hcalc n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨fibSuccShift (fibSuccShift n), ⟨n, rfl⟩, (hcalc n).symm⟩

/-- **Griffiths's characterization**: for every `2 ≤ k`, `zeckendorfMinClass k` consists of all
integers `⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib k + n * fib (k + 1)`
with `n : ℕ`. -/
theorem griffiths_zeckendorfMinClass {k : ℕ} (hk : 2 ≤ k) :
    zeckendorfMinClass k =
      {x : ℕ | ∃ n : ℕ,
        x = ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib k + n * fib (k + 1)} := by
  induction k, hk using Nat.le_induction with
  | base => exact griffiths_zeckendorfMinClass_two
  | succ k hk ih =>
    rw [← image_fibSuccShift_zeckendorfMinClass hk, ih]
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      rw [show k + 1 + 1 = k + 2 from rfl]
      exact ⟨n, fibSuccShift_beatty_add_sq_div_fib hk⟩
    · rintro ⟨n, rfl⟩
      rw [show k + 1 + 1 = k + 2 from rfl]
      exact ⟨_, ⟨n, rfl⟩, fibSuccShift_beatty_add_sq_div_fib hk⟩

/-! ### 2. Zero-prefix sets `U_k` and integers omitting `F_k` -/

/-- Zero-prefix characterization: for `1 ≤ k`, `zeckendorfZeroPrefix k` is
`{⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1) : n ≥ 1}`. -/
theorem zeckendorfZeroPrefix_eq {k : ℕ} (hk : 1 ≤ k) :
    zeckendorfZeroPrefix k =
      {x : ℕ | ∃ n ≥ (1 : ℕ),
        x = ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1)} := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [zeckendorfZeroPrefix_eq_range_fibSuccShift_iter, Function.iterate_one]
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, fib_one, mul_one, Nat.sub_self, fib_zero,
      mul_zero, add_zero, show fib (1 + 1) = 1 from rfl]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, by omega, fibSuccShift_eq_floor m⟩
    · rintro ⟨n, hn, rfl⟩
      refine ⟨n - 1, ?_⟩
      rw [fibSuccShift_eq_floor, Nat.sub_add_cancel hn]
  | succ k hk ih =>
    rw [← image_fibSuccShift_zeckendorfZeroPrefix, ih]
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.add_sub_cancel]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      rw [show k + 1 + 1 = k + 2 from rfl]
      exact ⟨n, hn, fibSuccShift_beatty_mul_sub_fib hn hk⟩
    · rintro ⟨n, hn, rfl⟩
      rw [show k + 1 + 1 = k + 2 from rfl]
      exact ⟨_, ⟨n, hn, rfl⟩, fibSuccShift_beatty_mul_sub_fib hn hk⟩

private lemma zeroPrefix_formula_one {k : ℕ} (hk : 1 ≤ k) :
    ⌊((1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ * fib k + 1 * fib (k - 1) - fib (k + 1) = 0 := by
  rw [Nat.cast_one, floor_one_mul_goldenRatio, one_mul, one_mul]
  have hfib : fib (k + 1) = fib (k - 1) + fib k := by
    rw [show k + 1 = (k - 1) + 2 by omega, fib_add_two, Nat.sub_add_cancel hk]
  omega

private lemma zeroPrefix_formula_pos_of_two_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    0 < ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1) := by
  have hfl2 : 2 ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
    rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)]
    push_cast
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1lt : (1 : ℝ) ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
    nlinarith
  have hfk_pos : 1 ≤ fib k := fib_pos.mpr hk
  have hfib : fib (k + 1) = fib (k - 1) + fib k := by
    rw [show k + 1 = (k - 1) + 2 by omega, fib_add_two, Nat.sub_add_cancel hk]
  have h1 : 2 * fib k ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k := Nat.mul_le_mul_right _ hfl2
  have h2 : 2 * fib (k - 1) ≤ n * fib (k - 1) := Nat.mul_le_mul_right _ hn
  omega

/-- Positive zero-prefix characterization: for `1 ≤ k`, `zeckendorfZeroPrefixPos k` is
`{⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1) : n ≥ 2}`. -/
theorem zeckendorfZeroPrefixPos_eq {k : ℕ} (hk : 1 ≤ k) :
    zeckendorfZeroPrefixPos k =
      {x : ℕ | ∃ n ≥ (2 : ℕ),
        x = ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1)} := by
  ext x
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hxpos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | hpos
      · exact False.elim (zero_notMem_zeckendorfZeroPrefixPos k hx)
      · exact hpos
    have hx_pref : x ∈ zeckendorfZeroPrefix k := by
      rw [zeckendorfZeroPrefix_eq_insert_zeckendorfZeroPrefixPos]
      exact Set.mem_insert_of_mem 0 hx
    rw [zeckendorfZeroPrefix_eq hk, Set.mem_ofPred_eq] at hx_pref
    rcases hx_pref with ⟨n, hn, rfl⟩
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · rw [zeroPrefix_formula_one hk] at hxpos
      omega
    · exact ⟨n, hn2, rfl⟩
  · rintro ⟨n, hn2, rfl⟩
    have hxpos := zeroPrefix_formula_pos_of_two_le hk hn2
    have hx_pref :
        ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1) ∈
          zeckendorfZeroPrefix k := by
      rw [zeckendorfZeroPrefix_eq hk, Set.mem_ofPred_eq]
      exact ⟨n, by omega, rfl⟩
    rw [zeckendorfZeroPrefix_eq_insert_zeckendorfZeroPrefixPos, Set.mem_insert_iff] at hx_pref
    rcases hx_pref with h0 | hpos
    · omega
    · exact hpos

/-- Explicit parenthesized characterization of integers whose Zeckendorf representation omits
`F_k` (`2 ≤ k`). -/
theorem zeckendorf_not_mem_fib_eq_add {k : ℕ} (hk : 2 ≤ k) :
    {m : ℕ | k ∉ m.zeckendorf} =
      {x : ℕ | ∃ j < fib k, ∃ n ≥ (1 : ℕ),
        x = j + (⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib (k - 1) + n * fib (k - 2) - fib k)} := by
  ext m
  simp only [Set.mem_ofPred_eq, notMem_zeckendorf_iff_exists_add hk,
    zeckendorfZeroPrefix_eq (by omega : 1 ≤ k - 1)]
  rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega]
  constructor
  · rintro ⟨j, hj, x, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨j, hj, n, hn, rfl⟩
  · rintro ⟨j, hj, n, hn, rfl⟩
    exact ⟨j, hj, _, ⟨n, hn, rfl⟩, rfl⟩

/-- Characterization of integers whose Zeckendorf representation omits `F_k` (`2 ≤ k`) in the
left-associated subtraction form `j + ⌊n * φ⌋₊ * fib (k - 1) + n * fib (k - 2) - fib k`. -/
theorem zeckendorf_not_mem_fib_eq {k : ℕ} (hk : 2 ≤ k) :
    {m : ℕ | k ∉ m.zeckendorf} =
      {x : ℕ | ∃ j < fib k, ∃ n ≥ (1 : ℕ),
        x = j + ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib (k - 1) + n * fib (k - 2) - fib k} := by
  rw [zeckendorf_not_mem_fib_eq_add hk]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor <;>
    · rintro ⟨j, hj, n, hn, rfl⟩
      have hle : fib k ≤
          ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib (k - 1) + n * fib (k - 2) := by
        have hraw := fib_add_one_le_floor_mul_goldenRatio_fib hn (by omega : 1 ≤ k - 1)
        rwa [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] at hraw
      exact ⟨j, hj, n, hn, by omega⟩

/-! ### 3. API for valid binary prefix words `IsNoAdjacentOnes`, `R_b`, and `γ_b` -/

/-- Every entry of a valid Zeckendorf prefix word is at most `1`. -/
theorem IsNoAdjacentOnes.le_one {b : List ℕ} (hb : IsNoAdjacentOnes b) {x : ℕ} (hx : x ∈ b) :
    x ≤ 1 :=
  ((isNoAdjacentOnes_def b).mp hb).1 x hx

/-- Every in-bounds indexed entry of a valid Zeckendorf prefix word is at most `1`. -/
theorem IsNoAdjacentOnes.getElem_le_one {b : List ℕ} (hb : IsNoAdjacentOnes b) {i : ℕ}
    (hi : i < b.length) : b[i]! ≤ 1 := by
  rw [getElem!_pos b i hi]
  exact hb.le_one (List.getElem_mem hi)

/-- Every in-bounds indexed entry of a valid Zeckendorf prefix word is `0` or `1`. -/
theorem IsNoAdjacentOnes.getElem_eq_zero_or_one {b : List ℕ} (hb : IsNoAdjacentOnes b) {i : ℕ}
    (hi : i < b.length) : b[i]! = 0 ∨ b[i]! = 1 := by
  have h := hb.getElem_le_one hi
  omega

/-- No two adjacent entries of a valid Zeckendorf prefix word are both nonzero. -/
theorem IsNoAdjacentOnes.mul_succ_eq_zero {b : List ℕ} (hb : IsNoAdjacentOnes b) {i : ℕ}
    (hi : i + 1 < b.length) : b[i]! * b[i + 1]! = 0 :=
  ((isNoAdjacentOnes_def b).mp hb).2 i hi

/-- The empty word is a valid Zeckendorf prefix word. -/
@[simp, grind .]
theorem isNoAdjacentOnes_nil : IsNoAdjacentOnes [] :=
  (isNoAdjacentOnes_def []).mpr ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- A singleton word `[x]` is a valid Zeckendorf prefix word if and only if `x ≤ 1`. -/
@[simp]
theorem isNoAdjacentOnes_singleton (x : ℕ) : IsNoAdjacentOnes [x] ↔ x ≤ 1 := by
  rw [isNoAdjacentOnes_def]
  simp

private lemma getElem!_append_singleton_of_lt {b : List ℕ} {d i : ℕ} (hi : i < b.length) :
    (b ++ [d])[i]! = b[i]! := by
  rw [getElem!_pos (b ++ [d]) i (by simp; omega), getElem!_pos b i hi, List.getElem_append_left hi]

private lemma getElem!_append_singleton_self (b : List ℕ) (d : ℕ) :
    (b ++ [d])[b.length]! = d := by
  rw [getElem!_pos (b ++ [d]) b.length (by simp), List.getElem_append_right le_rfl]
  simp

/-- Appending a single digit `d` preserves `IsNoAdjacentOnes` iff `b` is valid, `d ≤ 1`,
and when `b` is nonempty the last entry of `b` and `d` have product `0`. -/
theorem isNoAdjacentOnes_append_singleton_iff {b : List ℕ} {d : ℕ} :
    IsNoAdjacentOnes (b ++ [d]) ↔
      IsNoAdjacentOnes b ∧ d ≤ 1 ∧ (0 < b.length → b[b.length - 1]! * d = 0) := by
  rw [isNoAdjacentOnes_def, isNoAdjacentOnes_def]
  constructor
  · rintro ⟨hmem, hmul⟩
    refine ⟨⟨fun x hx ↦ hmem x (List.mem_append_left [d] hx), fun i hi ↦ ?_⟩,
      hmem d (by simp), fun hbpos ↦ ?_⟩
    · have := hmul i (by simp; omega)
      rwa [getElem!_append_singleton_of_lt (by omega),
        getElem!_append_singleton_of_lt hi] at this
    · have := hmul (b.length - 1) (by simp; omega)
      rwa [getElem!_append_singleton_of_lt (by omega),
        show b.length - 1 + 1 = b.length by omega, getElem!_append_singleton_self] at this
  · rintro ⟨⟨hmem, hmul⟩, hd, hlast⟩
    refine ⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩
    · rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxb | rfl
      · exact hmem x hxb
      · exact hd
    · simp only [List.length_append, List.length_singleton] at hi
      rcases (by omega : i + 1 < b.length ∨ i + 1 = b.length) with hilt | hieq
      · rw [getElem!_append_singleton_of_lt (by omega), getElem!_append_singleton_of_lt hilt]
        exact hmul i hilt
      · have hbpos : 0 < b.length := by omega
        rw [show i = b.length - 1 by omega, getElem!_append_singleton_of_lt (by omega),
          show b.length - 1 + 1 = b.length by omega, getElem!_append_singleton_self]
        exact hlast hbpos

/-- Membership characterization for `zeckendorfPrefixSet` directly via `n.zeckendorf`. -/
theorem mem_zeckendorfPrefixSet_iff_mem_zeckendorf {b : List ℕ} {n : ℕ} :
    n ∈ zeckendorfPrefixSet b ↔
      ∀ i (hi : i < b.length), (if i + 2 ∈ n.zeckendorf then 1 else 0) = b[i] := by
  rw [mem_zeckendorfPrefixSet_iff]
  constructor
  · intro h i hi
    have := h i hi
    rwa [zeckendorfSeq_apply, getElem!_pos b i hi] at this
  · intro h i hi
    rw [zeckendorfSeq_apply, getElem!_pos b i hi]
    exact h i hi

/-- The Zeckendorf prefix set of the empty word is all of `ℕ`. -/
@[simp]
theorem zeckendorfPrefixSet_nil : zeckendorfPrefixSet [] = Set.univ := by
  ext n
  simp [mem_zeckendorfPrefixSet_iff]

/-- `dekkingGamma` on the empty word is `-1`. -/
@[simp]
theorem dekkingGamma_nil : dekkingGamma [] = -1 := by
  simp [dekkingGamma_def]

/-- Explicit value of `dekkingGamma b` when the last entry of `b` is `0`. -/
theorem dekkingGamma_of_last_eq_zero {b : List ℕ} (h : b[b.length - 1]! = 0) :
    dekkingGamma b =
      (∑ i ∈ Finset.range (b.length - 1), (b[i]! : ℤ) * fib (i + 2)) - fib (b.length + 1) := by
  rw [dekkingGamma_def, ite_eq_left h]

/-- Explicit value of `dekkingGamma b` when the last entry of `b` is nonzero. -/
theorem dekkingGamma_of_last_ne_zero {b : List ℕ} (h : b[b.length - 1]! ≠ 0) :
    dekkingGamma b =
      (∑ i ∈ Finset.range b.length, (b[i]! : ℤ) * fib (i + 2)) - fib (b.length + 2) := by
  rw [dekkingGamma_def, ite_eq_right h]

end Papers.arxiv_2507_06162
