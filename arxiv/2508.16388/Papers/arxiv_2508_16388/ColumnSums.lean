module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regula Krapf, "Arrow-chasing in Pascal's
   triangle -- Visual proofs for summation formulas involving binomial coefficients",
   arXiv:2508.16388 (v1), https://arxiv.org/abs/2508.16388v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_16388.RowSums
import Papers.arxiv_2508_16388.WeightRules

/-!
# Arrow-Chasing Proofs of Weighted Column Identities in Pascal's Triangle

This module formalizes the additive column arrow-chasing identities in Section 3 of Regula Krapf,
*Arrow-chasing in Pascal's triangle -- Visual proofs for summation formulas involving binomial
coefficients* (`arXiv:2508.16388v1`), faithfully following the paper's upward weight-rule arguments
along columns.

## Main declarations

* `Papers.arxiv_2508_16388.weighted_hockey_stick`: linearly weighted hockey stick identity
  `\sum_{k=m}^n k \binom{k}{m} = n \binom{n+1}{m+1} - \binom{n+1}{m+2}`.
* `Papers.arxiv_2508_16388.generalized_weighted_hockey_stick`: generalized hockey stick identity
  `\sum_{k=\max(l,m)}^n \binom{k}{l}\binom{k}{m} =
  \sum_{j=0}^l (-1)^j \binom{n+1}{m+j+1}\binom{n-j}{l-j}`.
* `Papers.arxiv_2508_16388.upside_down_chu_vandermonde`: upside-down Chu–Vandermonde identity
  `\sum_{k=m}^{n-l} \binom{k}{m} \binom{n-k}{l} = \binom{n+1}{l+m+1}`.
* `Papers.arxiv_2508_16388.boscarol_identity`: Boscarol's two-column identity
  `\sum_{k=m}^n \binom{k}{m} 2^{n-k} + \sum_{k=n-m}^n \binom{k}{n-m} 2^{n-k} = 2^{n+1}`.

## Source correspondence

* Section 3 (`Arrow_Chasing_arxiv.tex` lines 532–696): Theorem 10 (`thm:Hockey variant`),
  Theorem 11 (`thm:hockey gen`), Theorem 12 (`thm:Vandermonde upside down`), and Theorem 13
  (Boscarol's identity). For Theorem 14 (`thm:hor`) and the Knuth–Mateer identity, see
  `Papers.arxiv_2508_16388.SubtractiveColumnSums`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level notes.
-/

public section

namespace Papers.arxiv_2508_16388

open Finset

section Helpers

private lemma sum_Icc_succ_bot {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → M) :
    ∑ k ∈ Icc a b, f k = f a + ∑ k ∈ Icc (a + 1) b, f k := by
  rw [← Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Ico_add_one_right_eq_Icc]

end Helpers

section HockeyVariants

/-- Linearly weighted hockey stick identity
`\sum_{k=m}^n k \binom{k}{m} = n \binom{n+1}{m+1} - \binom{n+1}{m+2}` for `m < n`, proved by
propagating weights `(n, -1)` at row `n + 1` upward along columns `m + 2`, `m + 1`, and `m`. -/
theorem weighted_hockey_stick {m n : ℕ} (hmn : m < n) :
    ∑ k ∈ Icc m n, (k : ℤ) * (Nat.choose k m : ℤ) =
      (n : ℤ) * (Nat.choose (n + 1) (m + 1) : ℤ) - (Nat.choose (n + 1) (m + 2) : ℤ) := by
  have hcol2 := weighted_col_sum_telescoping (fun _ ↦ (-1 : ℤ)) (m + 1) n (by omega)
  simp only [sub_self, zero_mul, sum_const_zero, neg_one_mul, sum_neg_distrib,
    sub_neg_eq_add] at hcol2
  have hcol2' :
      ∑ k ∈ Icc (m + 1) n, (Nat.choose k (m + 1) : ℤ) = (Nat.choose (n + 1) (m + 2) : ℤ) := by
    have hidx : m + 1 + 1 = m + 2 := by omega
    rw [hidx] at hcol2
    linarith
  let b : ℕ → ℤ := fun k ↦ if k ≤ m then (m : ℤ) else (k : ℤ) - 1
  have hcol1 := weighted_col_sum_telescoping b m n (by omega)
  have hlhs :
      ∑ k ∈ Icc m n, (b k - b (k + 1)) * (Nat.choose k (m + 1) : ℤ) =
        -(Nat.choose (n + 1) (m + 2) : ℤ) := by
    rw [sum_Icc_succ_bot (by omega)]
    have hm0 : b m - b (m + 1) = 0 := by
      simp only [b, le_rfl, ↓reduceIte, show ¬(m + 1 ≤ m) by omega, Nat.cast_add, Nat.cast_one]
      ring
    rw [hm0, zero_mul, zero_add, ← hcol2', ← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    have hk1 : ¬(k ≤ m) := by omega
    have hk2 : ¬(k + 1 ≤ m) := by omega
    simp only [b, hk1, hk2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  have hrhs1 :
      ∑ k ∈ Icc m n, b (k + 1) * (Nat.choose k m : ℤ) =
        ∑ k ∈ Icc m n, (k : ℤ) * (Nat.choose k m : ℤ) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    have hk1 : ¬(k + 1 ≤ m) := by omega
    simp only [b, hk1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  have hn1 : b (n + 1) = (n : ℤ) := by
    have hn' : ¬(n + 1 ≤ m) := by omega
    simp only [b, hn', ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  rw [hlhs, hrhs1, hn1] at hcol1
  linarith

private def genHockeyCol (l m n r : ℕ) : ℤ :=
  ∑ k ∈ Icc (m + r) n, (Nat.choose (k - r) (l - r) : ℤ) * (Nat.choose k (m + r) : ℤ)

private lemma genHockeyCol_step {l m n r : ℕ} (hr : r < l) :
    genHockeyCol l m n r + genHockeyCol l m n (r + 1) =
      (Nat.choose (n + 1) (m + r + 1) : ℤ) * (Nat.choose (n - r) (l - r) : ℤ) := by
  by_cases hmn : m + r ≤ n
  · let b : ℕ → ℤ := fun k ↦
      if k < r + 1 then 0 else (Nat.choose (k - (r + 1)) (l - r) : ℤ)
    have htel := weighted_col_sum_telescoping b (m + r) n hmn
    have hlhs :
        ∑ k ∈ Icc (m + r) n, (b k - b (k + 1)) * (Nat.choose k (m + r + 1) : ℤ) =
          -genHockeyCol l m n (r + 1) := by
      unfold genHockeyCol
      rw [sum_Icc_succ_bot (by omega), ← sum_neg_distrib]
      have h0 :
          (b (m + r) - b (m + r + 1)) * (Nat.choose (m + r) (m + r + 1) : ℤ) = 0 := by
        simp [Nat.choose_succ_self]
      rw [h0, zero_add]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_Icc] at hk
      have hk1 : ¬(k < r + 1) := by omega
      have hk2 : ¬(k + 1 < r + 1) := by omega
      simp only [b, hk1, hk2, ↓reduceIte]
      have hidx1 : k + 1 - (r + 1) = k - r := by omega
      have hidx2 : k - (r + 1) = k - r - 1 := by omega
      have hidx3 : l - (r + 1) = l - r - 1 := by omega
      have hlr : l - r = (l - r - 1) + 1 := by omega
      have hkr : k - r = (k - r - 1) + 1 := by omega
      have hpas :
          (Nat.choose (k - r) (l - r) : ℤ) =
            (Nat.choose (k - r - 1) (l - r - 1) : ℤ) +
              (Nat.choose (k - r - 1) (l - r) : ℤ) := by
        have hnat : Nat.choose (k - r) (l - r) =
            Nat.choose (k - r - 1) (l - r - 1) + Nat.choose (k - r - 1) (l - r) := by
          conv_lhs => rw [hkr, hlr]
          rw [pascal_rule, ← hlr]
        exact_mod_cast hnat
      have hmr : m + (r + 1) = m + r + 1 := by omega
      rw [hidx1, hidx2, hidx3, hpas, hmr]
      ring
    have hrhs :
        ∑ k ∈ Icc (m + r) n, b (k + 1) * (Nat.choose k (m + r) : ℤ) = genHockeyCol l m n r := by
      unfold genHockeyCol
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_Icc] at hk
      have hk1 : ¬(k + 1 < r + 1) := by omega
      simp only [b, hk1, ↓reduceIte]
      have hidx : k + 1 - (r + 1) = k - r := by omega
      rw [hidx]
    have htop :
        b (n + 1) * (Nat.choose (n + 1) (m + r + 1) : ℤ) =
          (Nat.choose (n + 1) (m + r + 1) : ℤ) * (Nat.choose (n - r) (l - r) : ℤ) := by
      have hn1 : ¬(n + 1 < r + 1) := by omega
      simp only [b, hn1, ↓reduceIte]
      have hidx : n + 1 - (r + 1) = n - r := by omega
      rw [hidx, mul_comm]
    rw [hlhs, hrhs, htop] at htel
    linarith
  · have h1 : Icc (m + r) n = ∅ := Icc_eq_empty (by omega)
    have h2 : Icc (m + (r + 1)) n = ∅ := Icc_eq_empty (by omega)
    have hch : Nat.choose (n + 1) (m + r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [genHockeyCol, h1, h2, hch]

private lemma genHockeyCol_top (l m n : ℕ) :
    genHockeyCol l m n l = (Nat.choose (n + 1) (m + l + 1) : ℤ) := by
  unfold genHockeyCol
  by_cases hmln : m + l ≤ n
  · simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact_mod_cast hockey_stick hmln
  · have hemp : Icc (m + l) n = ∅ := Icc_eq_empty (by omega)
    have hch : Nat.choose (n + 1) (m + l + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hemp, hch]

private lemma genHockeyCol_zero_sum (l m n : ℕ) :
    genHockeyCol l m n 0 =
      (∑ j ∈ range l, (-1 : ℤ) ^ j * (Nat.choose (n + 1) (m + j + 1) : ℤ) *
        (Nat.choose (n - j) (l - j) : ℤ)) +
        (-1 : ℤ) ^ l * genHockeyCol l m n l := by
  have hrel : ∀ r ≤ l,
      genHockeyCol l m n r =
        (∑ j ∈ range (l - r), (-1 : ℤ) ^ j *
          (Nat.choose (n + 1) (m + (r + j) + 1) : ℤ) *
          (Nat.choose (n - (r + j)) (l - (r + j)) : ℤ)) +
          (-1 : ℤ) ^ (l - r) * genHockeyCol l m n l := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction d generalizing r with
    | zero => simp
    | succ d ihd =>
      have hd1 : r + (d + 1) - r = d + 1 := by omega
      have hd2 : r + (d + 1) - (r + 1) = d := by omega
      have hs := genHockeyCol_step (l := r + (d + 1)) (m := m) (n := n) (r := r) (by omega)
      have hih := ihd (r + 1) (by omega)
      have hidx : r + 1 + d = r + (d + 1) := by omega
      rw [hidx] at hih
      rw [hd1, sum_range_succ']
      rw [hd2] at hih
      have hshift :
          ∑ j ∈ range d, (-1 : ℤ) ^ (j + 1) *
            (Nat.choose (n + 1) (m + (r + (j + 1)) + 1) : ℤ) *
            (Nat.choose (n - (r + (j + 1))) (r + (d + 1) - (r + (j + 1))) : ℤ) =
            -(∑ j ∈ range d, (-1 : ℤ) ^ j *
              (Nat.choose (n + 1) (m + (r + 1 + j) + 1) : ℤ) *
              (Nat.choose (n - (r + 1 + j)) (r + (d + 1) - (r + 1 + j)) : ℤ)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        have h1 : r + (j + 1) = r + 1 + j := by omega
        rw [h1, pow_succ]
        ring
      rw [hshift]
      simp only [pow_zero, one_mul, Nat.add_zero]
      have hneg :
          -((-1 : ℤ) ^ d * genHockeyCol (r + (d + 1)) m n (r + (d + 1))) =
            (-1 : ℤ) ^ (d + 1) * genHockeyCol (r + (d + 1)) m n (r + (d + 1)) := by
        rw [pow_succ]
        ring
      linarith
  have h0 := hrel 0 (Nat.zero_le l)
  simpa only [Nat.sub_zero, Nat.zero_add] using h0

/-- Generalized weighted hockey stick identity
`\sum_{k=\max(l,m)}^n \binom{k}{l}\binom{k}{m} =
\sum_{j=0}^l (-1)^j \binom{n+1}{m+j+1}\binom{n-j}{l-j}` for all `l, m, n ∈ ℕ`,
proved by propagating column weights across columns `m, m + 1, ..., m + l`. -/
theorem generalized_weighted_hockey_stick (l m n : ℕ) :
    ((∑ k ∈ Icc (max l m) n, Nat.choose k l * Nat.choose k m : ℕ) : ℤ) =
      ∑ j ∈ range (l + 1), (-1 : ℤ) ^ j * (Nat.choose (n + 1) (m + j + 1) : ℤ) *
        (Nat.choose (n - j) (l - j) : ℤ) := by
  have hmax :
      ∑ k ∈ Icc (max l m) n, Nat.choose k l * Nat.choose k m =
        ∑ k ∈ Icc m n, Nat.choose k l * Nat.choose k m := by
    have hsub : Icc (max l m) n ⊆ Icc m n := by
      intro k hk
      rw [mem_Icc] at hk ⊢
      omega
    rw [← Finset.sum_subset hsub]
    intro k hk hnot
    rw [mem_Icc] at hk
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have hkl : k < l := by omega
      simp [Nat.choose_eq_zero_of_lt hkl]
    · omega
  rw [hmax, Nat.cast_sum]
  simp only [Nat.cast_mul]
  have h0 :
      ∑ k ∈ Icc m n, (Nat.choose k l : ℤ) * (Nat.choose k m : ℤ) = genHockeyCol l m n 0 := by
    simp [genHockeyCol]
  rw [h0, genHockeyCol_zero_sum, genHockeyCol_top, sum_range_succ]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]

end HockeyVariants

section UpsideDownVandermonde

private def udWeight (l m r k : ℕ) : ℕ :=
  if k ≤ l + m + 1 then Nat.choose r (l + m + 1 - k) else 0

private lemma udWeight_top (l m r : ℕ) : udWeight l m r (m + 1) = Nat.choose r l := by
  have hle : m + 1 ≤ l + m + 1 := by omega
  have hidx : l + m + 1 - (m + 1) = l := by omega
  simp [udWeight, hle, hidx]

private lemma udWeight_pascal (l m r k : ℕ) :
    udWeight l m r (k + 1) + udWeight l m r k = udWeight l m (r + 1) k := by
  by_cases hk : k ≤ l + m + 1
  · by_cases hk1 : k + 1 ≤ l + m + 1
    · have hidx : l + m + 1 - k = (l + m + 1 - (k + 1)) + 1 := by omega
      simp only [udWeight, hk, hk1, ↓reduceIte, hidx, pascal_rule]
    · have heq : k = l + m + 1 := by omega
      subst heq
      simp [udWeight]
  · have hk1 : ¬(k + 1 ≤ l + m + 1) := by omega
    simp [udWeight, hk, hk1]

private lemma upside_down_step {l m n r : ℕ} (hlmn : l + m ≤ n) (hr : r ≤ n - m) :
    (∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
        ∑ k ∈ Icc (m + 1) (n + 1 - r), udWeight l m r k * Nat.choose (n + 1 - r) k =
      (∑ k ∈ Icc (n - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
        ∑ k ∈ Icc (m + 1) (n - r), udWeight l m (r + 1) k * Nat.choose (n - r) k := by
  by_cases hrm : r = n - m
  · subst hrm
    have h1 : n + 1 - (n - m) = m + 1 := by omega
    have h2 : n - (n - m) = m := by omega
    rw [h1, h2, Icc_self, sum_singleton, Nat.choose_self, mul_one, udWeight_top]
    have hleft :
        ∑ k ∈ Icc m (n - l), Nat.choose k m * Nat.choose (n - k) l =
          Nat.choose (n - m) l +
            ∑ k ∈ Icc (m + 1) (n - l), Nat.choose k m * Nat.choose (n - k) l := by
      rw [sum_Icc_succ_bot (by omega), Nat.choose_self, one_mul]
    have hemp : Icc (m + 1) m = ∅ := Icc_eq_empty (by omega)
    rw [hleft, hemp, sum_empty, add_zero]
    ring
  · have hrlt : r < n - m := by omega
    have hrow_split :
        ∑ k ∈ Icc (m + 1) (n + 1 - r), udWeight l m r k * Nat.choose (n + 1 - r) k =
          Nat.choose r l * Nat.choose (n + 1 - r) (m + 1) +
            ∑ k ∈ Icc (m + 2) (n + 1 - r), udWeight l m r k * Nat.choose (n + 1 - r) k := by
      rw [sum_Icc_succ_bot (by omega), udWeight_top]
    have hpas_m :
        Nat.choose r l * Nat.choose (n + 1 - r) (m + 1) =
          Nat.choose r l * Nat.choose (n - r) m + Nat.choose r l * Nat.choose (n - r) (m + 1) := by
      have hnr : n + 1 - r = (n - r) + 1 := by omega
      rw [hnr, pascal_rule, mul_add]
    have hcol_split :
        (∑ k ∈ Icc (n - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) =
          (if n - r ≤ n - l then Nat.choose (n - r) m * Nat.choose r l else 0) +
            ∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l := by
      by_cases hrl : n - r ≤ n - l
      · simp only [hrl, ↓reduceIte]
        rw [sum_Icc_succ_bot hrl]
        have hidx1 : n - r + 1 = n + 1 - r := by omega
        have hidx2 : n - (n - r) = r := by omega
        rw [hidx1, hidx2]
      · have hemp1 : Icc (n - r) (n - l) = ∅ := Icc_eq_empty (by omega)
        have hemp2 : Icc (n + 1 - r) (n - l) = ∅ := Icc_eq_empty (by omega)
        simp only [hrl, ↓reduceIte, hemp1, hemp2, sum_empty, add_zero]
    have hvanish : ¬(n - r ≤ n - l) → Nat.choose r l = 0 := by
      intro hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hsecond :
        Nat.choose r l * Nat.choose (n - r) (m + 1) +
            ∑ k ∈ Icc (m + 2) (n + 1 - r), udWeight l m r k * Nat.choose (n + 1 - r) k =
          ∑ k ∈ Icc (m + 1) (n - r), udWeight l m (r + 1) k * Nat.choose (n - r) k := by
      have hnr : n + 1 - r = (n - r) + 1 := by omega
      have hsplit2 :
          ∑ k ∈ Icc (m + 2) ((n - r) + 1), udWeight l m r k * Nat.choose ((n - r) + 1) k =
            (∑ k ∈ Icc (m + 2) ((n - r) + 1), udWeight l m r k * Nat.choose (n - r) (k - 1)) +
              ∑ k ∈ Icc (m + 2) ((n - r) + 1), udWeight l m r k * Nat.choose (n - r) k := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [mem_Icc] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pascal_rule, mul_add, Nat.add_sub_cancel]
      have hshift :
          ∑ k ∈ Icc (m + 2) ((n - r) + 1), udWeight l m r k * Nat.choose (n - r) (k - 1) =
            ∑ j ∈ Icc (m + 1) (n - r), udWeight l m r (j + 1) * Nat.choose (n - r) j := by
        rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc]
        have hmap : Ico (m + 2) ((n - r) + 1 + 1) = (Ico (m + 1) ((n - r) + 1)).image (· + 1) := by
          ext x
          simp only [mem_Ico, mem_image]
          constructor
          · intro hx
            exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩
            omega
        rw [hmap, sum_image (fun a _ b _ h ↦ by omega)]
        refine sum_congr rfl fun j _ ↦ by simp
      have hdrop :
          ∑ k ∈ Icc (m + 2) ((n - r) + 1), udWeight l m r k * Nat.choose (n - r) k =
            ∑ k ∈ Icc (m + 2) (n - r), udWeight l m r k * Nat.choose (n - r) k := by
        rw [Finset.sum_Icc_succ_top (by omega)]
        simp [Nat.choose_succ_self]
      have hmerge :
          Nat.choose r l * Nat.choose (n - r) (m + 1) +
              ∑ k ∈ Icc (m + 2) (n - r), udWeight l m r k * Nat.choose (n - r) k =
            ∑ k ∈ Icc (m + 1) (n - r), udWeight l m r k * Nat.choose (n - r) k := by
        conv_rhs => rw [sum_Icc_succ_bot (by omega), udWeight_top]
      rw [hnr, hsplit2, hshift, hdrop]
      calc
        Nat.choose r l * Nat.choose (n - r) (m + 1) +
            ((∑ j ∈ Icc (m + 1) (n - r), udWeight l m r (j + 1) * Nat.choose (n - r) j) +
              ∑ k ∈ Icc (m + 2) (n - r), udWeight l m r k * Nat.choose (n - r) k)
          = (∑ j ∈ Icc (m + 1) (n - r), udWeight l m r (j + 1) * Nat.choose (n - r) j) +
              (Nat.choose r l * Nat.choose (n - r) (m + 1) +
                ∑ k ∈ Icc (m + 2) (n - r),
                  udWeight l m r k * Nat.choose (n - r) k) := by ring
        _ = (∑ j ∈ Icc (m + 1) (n - r), udWeight l m r (j + 1) * Nat.choose (n - r) j) +
              ∑ k ∈ Icc (m + 1) (n - r), udWeight l m r k * Nat.choose (n - r) k := by rw [hmerge]
        _ = ∑ k ∈ Icc (m + 1) (n - r), udWeight l m (r + 1) k * Nat.choose (n - r) k := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun k _ ↦ ?_
              rw [← add_mul, udWeight_pascal]
    rw [hrow_split, hpas_m, hcol_split]
    by_cases hrl : n - r ≤ n - l
    · simp only [hrl, ↓reduceIte]
      calc
        (∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
            (Nat.choose r l * Nat.choose (n - r) m + Nat.choose r l * Nat.choose (n - r) (m + 1) +
              ∑ k ∈ Icc (m + 2) (n + 1 - r), udWeight l m r k * Nat.choose (n + 1 - r) k)
          = (Nat.choose (n - r) m * Nat.choose r l +
              ∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
              (Nat.choose r l * Nat.choose (n - r) (m + 1) +
                ∑ k ∈ Icc (m + 2) (n + 1 - r),
                  udWeight l m r k * Nat.choose (n + 1 - r) k) := by ring
        _ = (Nat.choose (n - r) m * Nat.choose r l +
              ∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
              ∑ k ∈ Icc (m + 1) (n - r), udWeight l m (r + 1) k * Nat.choose (n - r) k := by
              rw [hsecond]
    · simp only [hrl, ↓reduceIte, hvanish hrl, zero_mul, zero_add]
      have hzero_term : Nat.choose r l * Nat.choose (n - r) (m + 1) = 0 := by
        rw [hvanish hrl, zero_mul]
      calc
        (∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
            ∑ k ∈ Icc (m + 2) (n + 1 - r), udWeight l m r k * Nat.choose (n + 1 - r) k
          = (∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
              (Nat.choose r l * Nat.choose (n - r) (m + 1) +
                ∑ k ∈ Icc (m + 2) (n + 1 - r),
                  udWeight l m r k * Nat.choose (n + 1 - r) k) := by rw [hzero_term, zero_add]
        _ = (∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
              ∑ k ∈ Icc (m + 1) (n - r), udWeight l m (r + 1) k * Nat.choose (n - r) k := by
              rw [hsecond]

/-- Upside-down Chu–Vandermonde identity
`\sum_{k=m}^{n-l} \binom{k}{m} \binom{n-k}{l} = \binom{n+1}{l+m+1}` for `l + m ≤ n`, proved by
propagating weight `1` at `\binom{n+1}{l+m+1}` upward via the additive weight rule while stopping
at column `m`. -/
theorem upside_down_chu_vandermonde {l m n : ℕ} (hlmn : l + m ≤ n) :
    ∑ k ∈ Icc m (n - l), Nat.choose k m * Nat.choose (n - k) l =
      Nat.choose (n + 1) (l + m + 1) := by
  have hinv : ∀ r ≤ n + 1 - m,
      (∑ k ∈ Icc (n + 1 - r) (n - l), Nat.choose k m * Nat.choose (n - k) l) +
          ∑ k ∈ Icc (m + 1) (n + 1 - r), udWeight l m r k * Nat.choose (n + 1 - r) k =
        Nat.choose (n + 1) (l + m + 1) := by
    intro r hr
    induction r with
    | zero =>
      have hemp : Icc (n + 1) (n - l) = ∅ := Icc_eq_empty (by omega)
      rw [Nat.sub_zero, hemp, sum_empty, zero_add]
      rw [Finset.sum_eq_single (l + m + 1)]
      · simp [udWeight]
      · intro k hk hne
        rw [mem_Icc] at hk
        by_cases hlt : k < l + m + 1
        · have hpos : 0 < l + m + 1 - k := by omega
          simp [udWeight, Nat.choose_eq_zero_of_lt hpos]
        · have hgt : ¬(k ≤ l + m + 1) := by omega
          simp [udWeight, hgt]
      · intro hnot
        exfalso
        exact hnot (mem_Icc.mpr ⟨by omega, by omega⟩)
    | succ r ih =>
      have hidx : n + 1 - (r + 1) = n - r := by omega
      have hst := upside_down_step hlmn (r := r) (by omega)
      rw [hidx, ← hst]
      exact ih (by omega)
  have hfinal := hinv (n + 1 - m) (le_rfl)
  have h1 : n + 1 - (n + 1 - m) = m := by omega
  have hemp : Icc (m + 1) m = ∅ := Icc_eq_empty (by omega)
  rw [h1, hemp, sum_empty, add_zero] at hfinal
  exact hfinal

end UpsideDownVandermonde

section Boscarol

private lemma boscarol_half_column {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Icc m n, 2 * Nat.choose n j =
      Nat.choose n m + ∑ k ∈ Icc m n, Nat.choose k m * 2 ^ (n - k) := by
  cases m with
  | zero =>
    clear hmn
    simp only [Nat.choose_zero_right, one_mul]
    rw [← Ico_add_one_right_eq_Icc, ← range_eq_Ico, ← mul_sum, row_sum n]
    have hpow : ∑ k ∈ range (n + 1), 2 ^ (n - k) = 2 ^ (n + 1) - 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, Nat.sub_self, pow_zero]
        have hshift :
            ∑ k ∈ range (n + 1), 2 ^ (n + 1 - k) = 2 * ∑ k ∈ range (n + 1), 2 ^ (n - k) := by
          rw [mul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hidx : n + 1 - k = (n - k) + 1 := by omega
          rw [hidx, pow_succ']
        rw [hshift, ih]
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        have hpos2 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
        rw [pow_succ' 2 (n + 1)]
        omega
    rw [hpow, pow_succ' 2 n]
    have hpos : 1 ≤ 2 * 2 ^ n := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    omega
  | succ m =>
    induction n, hmn using Nat.le_induction with
    | base =>
      simp [two_mul]
    | succ n hmn ih =>
      have hsplit_lhs :
          ∑ j ∈ Icc (m + 1) (n + 1), 2 * Nat.choose (n + 1) j =
            (∑ j ∈ Icc (m + 1) n, 2 * Nat.choose (n + 1) j) + 2 := by
        rw [Finset.sum_Icc_succ_top (by omega), Nat.choose_self, mul_one]
      have hpas_sum :
          ∑ j ∈ Icc (m + 1) n, 2 * Nat.choose (n + 1) j =
            (∑ j ∈ Icc (m + 1) n, 2 * Nat.choose n (j - 1)) +
              ∑ j ∈ Icc (m + 1) n, 2 * Nat.choose n j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [mem_Icc] at hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, pascal_rule, mul_add]
      have hshift :
          (∑ j ∈ Icc (m + 1) n, 2 * Nat.choose n (j - 1)) + 2 =
            2 * Nat.choose n m + ∑ j ∈ Icc (m + 1) n, 2 * Nat.choose n j := by
        rw [sum_Icc_succ_bot hmn, Nat.add_sub_cancel]
        have hrew :
            ∑ j ∈ Icc (m + 2) n, 2 * Nat.choose n (j - 1) =
              ∑ j ∈ Icc (m + 1) (n - 1), 2 * Nat.choose n j := by
          by_cases hmn' : m + 1 = n
          · subst hmn'
            simp
          · rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc]
            have hidx : n - 1 + 1 = n := by omega
            rw [hidx]
            have hmap : Ico (m + 2) (n + 1) = (Ico (m + 1) n).image (· + 1) := by
              ext x
              simp only [mem_Ico, mem_image]
              constructor
              · intro hx
                exact ⟨x - 1, by omega, by omega⟩
              · rintro ⟨y, hy, rfl⟩
                omega
            rw [hmap, sum_image (fun a _ b _ h ↦ by omega)]
            refine sum_congr rfl fun j _ ↦ by simp
        rw [hrew]
        have htop :
            (∑ j ∈ Icc (m + 1) (n - 1), 2 * Nat.choose n j) + 2 =
              ∑ j ∈ Icc (m + 1) n, 2 * Nat.choose n j := by
          have hidx : n = (n - 1) + 1 := by omega
          conv_rhs => rw [hidx, Finset.sum_Icc_succ_top (by omega), Nat.choose_self, mul_one]
          simp [← hidx]
        linarith
      have hsplit_rhs :
          ∑ k ∈ Icc (m + 1) (n + 1), Nat.choose k (m + 1) * 2 ^ (n + 1 - k) =
            (∑ k ∈ Icc (m + 1) n, Nat.choose k (m + 1) * 2 ^ (n + 1 - k)) +
              Nat.choose (n + 1) (m + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one]
      have hpow2 :
          ∑ k ∈ Icc (m + 1) n, Nat.choose k (m + 1) * 2 ^ (n + 1 - k) =
            2 * ∑ k ∈ Icc (m + 1) n, Nat.choose k (m + 1) * 2 ^ (n - k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [mem_Icc] at hk
        have hidx : n + 1 - k = (n - k) + 1 := by omega
        rw [hidx, pow_succ']
        ring
      have hpas : Nat.choose (n + 1) (m + 1) = Nat.choose n m + Nat.choose n (m + 1) :=
        pascal_rule n m
      rw [hsplit_lhs, hpas_sum, add_assoc,
        add_comm (∑ j ∈ Icc (m + 1) n, 2 * Nat.choose n j) 2, ← add_assoc, hshift,
        add_assoc, ← two_mul, ih, hsplit_rhs, hpow2, hpas]
      ring

/-- Boscarol's identity
`\sum_{k=m}^n \binom{k}{m} 2^{n-k} + \sum_{k=n-m}^n \binom{k}{n-m} 2^{n-k} = 2^{n+1}` for
`m ≤ n`, proved by interpreting `2^{n+1}` as row `n` with uniform weight `2`, splitting at
`\binom{n}{m}`, reflecting the left half via symmetry, and propagating weights upward with
doubling `2^r + 2^r = 2^{r+1}`. -/
theorem boscarol_identity {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Icc m n, Nat.choose k m * 2 ^ (n - k)) +
      ∑ k ∈ Icc (n - m) n, Nat.choose k (n - m) * 2 ^ (n - k) = 2 ^ (n + 1) := by
  have hrow : 2 ^ (n + 1) = ∑ j ∈ range (n + 1), 2 * Nat.choose n j := by
    rw [← mul_sum, row_sum n, pow_succ']
  have hsplit :
      ∑ j ∈ range (n + 1), 2 * Nat.choose n j =
        (∑ j ∈ range m, 2 * Nat.choose n j) + ∑ j ∈ Icc m n, 2 * Nat.choose n j := by
    rw [range_eq_Ico, range_eq_Ico, ← Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive (fun j ↦ 2 * Nat.choose n j) (Nat.zero_le m) (by omega)]
  have hreflect :
      (∑ j ∈ range m, 2 * Nat.choose n j) + 2 * Nat.choose n (n - m) =
        ∑ i ∈ Icc (n - m) n, 2 * Nat.choose n i := by
    have hflip :
        ∑ j ∈ range m, 2 * Nat.choose n j =
          ∑ i ∈ Icc (n - m + 1) n, 2 * Nat.choose n i := by
      have hmap : Icc (n - m + 1) n = (range m).image (fun j ↦ n - j) := by
        ext i
        simp only [mem_Icc, mem_range, mem_image]
        constructor
        · intro hi
          exact ⟨n - i, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          omega
      rw [hmap, sum_image (fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, mem_range] at ha hb
        omega)]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [Nat.choose_symm (by omega)]
    rw [hflip, sum_Icc_succ_bot (Nat.sub_le n m), add_comm]
  have h1 := boscarol_half_column hmn
  have h2 := boscarol_half_column (m := n - m) (n := n) (Nat.sub_le n m)
  have hsym : Nat.choose n (n - m) = Nat.choose n m := Nat.choose_symm hmn
  linarith

end Boscarol

end Papers.arxiv_2508_16388
