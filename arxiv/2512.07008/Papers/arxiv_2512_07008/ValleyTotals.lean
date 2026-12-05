module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Combinatorial proofs of
   totals of some statistics on Catalan words", arXiv:2512.07008,
   https://arxiv.org/abs/2512.07008v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck,
"Combinatorial proofs of totals of some statistics on Catalan words",
arXiv:2512.07008 (v1), https://arxiv.org/abs/2512.07008v1.
Original paper copyright (c) 2025 Mark Shattuck, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_07008/README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Reflection
public import Papers.arxiv_2512_07008.WordStatistics

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinatorial Proofs of Valley Totals on Catalan Words (Table 1 Rows 1–2)

Formalization of Section 2.1 (Valleys: symmetric valleys and `ℓ`-valleys) of Mark Shattuck,
*"Combinatorial proofs of totals of some statistics on Catalan words"* (`arXiv:2512.07008v1`,
`Comb_proofs.tex`, lines 80–82 and 125–158), establishing Table 1 Rows 1–2:

- **Symmetric valleys (Table 1 Row 1)**: insertion bijection
  `MarkedUpHeightGeTwo (n - ℓ - 1) ≃ MarkedDyckPath n (ud (du)^ℓ u)`, Shattuck's rightmost-visit
  decomposition of `StepPath (2 * n - 1) 1 \ {(ud)^{n-1}u}` yielding Eq. `(3)` and Eq. `(2)`,
  and `∑ w : CatalanWord n, w.symmetricValleys` in Table 1 Row 1.
- **`ℓ`-valleys (Table 1 Row 2)**: decomposition bijection
  `mathcalJ n ⊕ mathcalK n ≃ Σ j : Icc 2 n, MarkedDyckPath n (u d^j u^2)`, mirror-factor and
  reflection counts `|mathcalJ n| = (2 * n - 4).choose (n - 4)` and
  `|mathcalK n| = (2 * n - 4).choose (n - 5)` (`5 ≤ n`), and
  `∑ w : CatalanWord n, w.lValleys ℓ = (2 * n - 2 * ℓ - 1).choose (n - ℓ - 3)`.

## Main declarations

- `Papers.arxiv_2512_07008.markedUpHeightGeTwoEquivSymmValley`,
  `sum_symmetricLValleys_eq`, `stepPathOddOneEquiv`, `choose_two_mul_sub_one_eq_sum`,
  `symmValley_catalan_identity`, `even_sum_centralBinom`, `sum_symmetricValleys_eq`.
- `Papers.arxiv_2512_07008.mathcalJ`, `mathcalK`, `lValleyDecompEquiv`, `card_mathcalJ`,
  `card_mathcalK_four`, `card_mathcalK`, `sum_oneValleys_eq`, `sum_lValleys_eq`,
  `sum_valleys_eq`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Table 1 Row 1 & Section 2.1 (lines 80, 127–148; Eq. `(2)` `\eqref{symvae1}`, Eq. `(3)`
  `\eqref{symvae2}`): `markedUpHeightGeTwoEquivSymmValley`, `sum_symmetricLValleys_eq`,
  `stepPathOddOneEquiv`, `choose_two_mul_sub_one_eq_sum`, `symmValley_catalan_identity`,
  `sum_symmetricValleys_eq`.
- Table 1 Row 2 & Section 2.1 (lines 82, 149–158): `mathcalJ`, `mathcalK`,
  `lValleyDecompEquiv`, `card_mathcalJ`, `card_mathcalK_four`, `card_mathcalK`,
  `sum_oneValleys_eq`, `sum_lValleys_eq`, `sum_valleys_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Auxiliary Step-List, Dyck-Surgery, and Binomial Lemmas -/

private theorem length_replicate_DU_flatten (k : ℕ) :
    (List.replicate k [D, U]).flatten.length = 2 * k := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; simp; omega

private theorem length_replicate_UD_flatten (k : ℕ) :
    (List.replicate k [U, D]).flatten.length = 2 * k := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; simp; omega

/-- Signed height of `k` concatenated copies of `[D, U]`. -/
theorem dyckHeight_replicate_DU_flatten (k : ℕ) :
    dyckHeight (List.replicate k [D, U]).flatten = 0 := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, dyckHeight_append, ih]; simp

/-- Signed height of `k` concatenated copies of `[U, D]`. -/
theorem dyckHeight_replicate_UD_flatten (k : ℕ) :
    dyckHeight (List.replicate k [U, D]).flatten = 0 := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, dyckHeight_append, ih]; simp

private theorem minPrefixHeight_replicate_DU_flatten_succ (m : ℕ) :
    minPrefixHeight (List.replicate (m + 1) [D, U]).flatten = -1 := by
  induction m with | zero => simp | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, minPrefixHeight_append, ih]; simp

/-- Signed height of `r` downward steps `D`. -/
theorem dyckHeight_replicate_D (r : ℕ) :
    dyckHeight (List.replicate r D) = -(r : ℤ) := by
  induction r with | zero => rfl | succ r ih =>
    rw [List.replicate_succ, dyckHeight_cons_D, ih]; omega

/-- Signed height of `r` upward steps `U`. -/
theorem dyckHeight_replicate_U (r : ℕ) :
    dyckHeight (List.replicate r U) = (r : ℤ) := by
  induction r with | zero => rfl | succ r ih =>
    rw [List.replicate_succ, dyckHeight_cons_U, ih]; omega

/-- Minimum prefix height of `r` downward steps `D`. -/
theorem minPrefixHeight_replicate_D (r : ℕ) :
    minPrefixHeight (List.replicate r D) = -(r : ℤ) := by
  induction r with | zero => rfl | succ r ih =>
    rw [List.replicate_succ, minPrefixHeight_cons_D, ih]; omega

/-- Minimum prefix height of `r` upward steps `U`. -/
theorem minPrefixHeight_replicate_U (r : ℕ) :
    minPrefixHeight (List.replicate r U) = 0 := by
  induction r with | zero => rfl | succ r ih =>
    rw [List.replicate_succ, minPrefixHeight_cons_U, ih]; omega

private theorem U_append_replicate_DU_eq (k : ℕ) :
    [U] ++ (List.replicate k [D, U]).flatten =
      (List.replicate k [U, D]).flatten ++ [U] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    calc [U] ++ ([D, U] ++ (List.replicate k [D, U]).flatten)
        = [U, D] ++ ([U] ++ (List.replicate k [D, U]).flatten) := rfl
      _ = [U, D] ++ ((List.replicate k [U, D]).flatten ++ [U]) := by rw [ih]

private theorem D_append_replicate_DU_eq (k : ℕ) :
    [D] ++ (List.replicate (k + 1) [D, U]).flatten =
      [D, D] ++ (List.replicate k [U, D]).flatten ++ [U] := by
  rw [List.replicate_succ, List.flatten_cons]
  calc [D] ++ ([D, U] ++ (List.replicate k [D, U]).flatten)
      = [D, D] ++ ([U] ++ (List.replicate k [D, U]).flatten) := by
          simp only [List.cons_append, List.nil_append]
    _ = [D, D] ++ (List.replicate k [U, D]).flatten ++ [U] := by
          rw [U_append_replicate_DU_eq, List.append_assoc]

/-- Characterization of `IsDyckList (l₁ ++ τ ++ l₂)` in terms of prefix/suffix heights. -/
theorem isDyckList_middle_iff {l₁ τ l₂ : List DyckStep} :
    IsDyckList (l₁ ++ τ ++ l₂) ↔
      dyckHeight l₁ + dyckHeight τ + dyckHeight l₂ = 0 ∧
      minPrefixHeight l₁ = 0 ∧
      0 ≤ dyckHeight l₁ + minPrefixHeight τ ∧
      0 ≤ dyckHeight l₁ + dyckHeight τ + minPrefixHeight l₂ := by
  rw [isDyckList_iff_minPrefixHeight]
  simp only [dyckHeight_append, minPrefixHeight_append]
  have := minPrefixHeight_le_zero l₁
  constructor <;> intro h <;> omega

private theorem dyckHeight_symmValleyPat (ℓ : ℕ) :
    dyckHeight ([U, D] ++ (List.replicate ℓ [D, U]).flatten ++ [U]) = 1 := by
  simp [dyckHeight_replicate_DU_flatten]

private theorem minPrefixHeight_symmValleyPat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    minPrefixHeight ([U, D] ++ (List.replicate ℓ [D, U]).flatten ++ [U]) = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp [minPrefixHeight_replicate_DU_flatten_succ, dyckHeight_replicate_DU_flatten]

/-- Bridge between a `MarkedDyckPath m τ` subtype and raw step-list pairs `(left, right)`. -/
def markedDyckPathSubtypeEquiv (m h₀ : ℕ) (τ : List DyckStep) (hτ : τ.length ≤ 2 * m) :
    {x : MarkedDyckPath m τ // (h₀ : ℤ) ≤ dyckHeight x.left} ≃
      {p : List DyckStep × List DyckStep //
        p.1.length + p.2.length = 2 * m - τ.length ∧
        IsDyckList (p.1 ++ τ ++ p.2) ∧ (h₀ : ℤ) ≤ dyckHeight p.1} where
  toFun x := ⟨(x.1.left, x.1.right),
    by dsimp only; have := x.1.length_eq; simp only [List.length_append] at this; omega,
    x.1.isDyck, x.2⟩
  invFun p := ⟨⟨p.1.1, p.1.2, p.2.2.1,
    by have := p.2.1; simp only [List.length_append]; omega⟩, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binomial cardinality formula for `StepPath a b` given explicit step counts. -/
theorem card_stepPath_eq_choose {a k_down k_up : ℕ} {b : ℤ}
    (hb : |b| ≤ a) (hk1 : (a : ℤ) - b = ↑k_down + ↑k_down) (hk2 : (a : ℤ) + b = 2 * ↑k_up) :
    Fintype.card (StepPath a b) = a.choose k_up := by
  rw [card_stepPath_eq_choose_up hb ⟨k_down, hk1⟩]
  have hnonneg : 0 ≤ (a : ℤ) + b := by omega
  have hdiv : ((a : ℤ) + b).toNat / 2 = k_up := by zify; omega
  rw [hdiv]

private theorem catalan_two_val : catalan 2 = 2 := by
  rw [catalan_succ, Fin.sum_univ_two]; simp [catalan_zero]

private theorem succ_mul_catalan (m : ℕ) : (m + 1) * catalan m = (2 * m).choose m := by
  rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom m),
    Nat.centralBinom_eq_two_mul_choose]

private theorem mul_catalan_eq_choose (i : ℕ) (hi : 1 ≤ i) :
    i * catalan i = (2 * i).choose (i - 1) := by
  have h1 := succ_mul_catalan i
  have h2 := Nat.choose_succ_right_eq (2 * i) (i - 1)
  have hidx : i - 1 + 1 = i := by omega
  have hsub : 2 * i - (i - 1) = i + 1 := by omega
  rw [hidx, hsub] at h2
  have hmul : (i + 1) * (i * catalan i) = (i + 1) * (2 * i).choose (i - 1) := by
    calc (i + 1) * (i * catalan i) = ((i + 1) * catalan i) * i := by ring
      _ = (2 * i).choose i * i := by rw [h1]
      _ = (i + 1) * (2 * i).choose (i - 1) := by rw [h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) hmul

private theorem two_mul_choose_sub_one_eq (k : ℕ) (hk : 1 ≤ k) :
    2 * (2 * k - 1).choose k = (2 * k).choose k := by
  have h := Nat.choose_succ_succ (2 * k - 1) (k - 1)
  have h1 : (2 * k - 1).succ = 2 * k := by omega
  have h2 : (k - 1).succ = k := by omega
  have hsym : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ 2 * k - 1)]; congr 1; omega
  rw [h1, h2, hsym] at h; omega

/-- Identity `(2 * m + 1) * catalan m = (2 * m + 1).choose (m + 1)`. -/
theorem odd_mul_catalan_eq_choose (m : ℕ) :
    (2 * m + 1) * catalan m = (2 * m + 1).choose (m + 1) := by
  have h1 := succ_mul_catalan m
  have h2 := Nat.choose_succ_right_eq (2 * m) m
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at h2
  have h3 := Nat.choose_succ_succ (2 * m) m
  have hmul : (m + 1) * ((2 * m + 1) * catalan m) = (m + 1) * (2 * m + 1).choose (m + 1) := by
    calc (m + 1) * ((2 * m + 1) * catalan m) = ((m + 1) * catalan m) * (2 * m + 1) := by ring
      _ = (2 * m).choose m * (m + 1) + (2 * m).choose m * m := by rw [h1]; ring
      _ = (m + 1) * ((2 * m).choose m + (2 * m).choose (m + 1)) := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hmul

private theorem catalan_mono : Monotone catalan :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [catalan_succ]
    have h0 := Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ catalan i * catalan (k - i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, Nat.succ_pos k⟩)
    simpa [catalan_zero] using h0

private theorem one_le_catalan (k : ℕ) : 1 ≤ catalan k := by
  have h0 : 1 ≤ catalan 0 := by rw [catalan_zero]
  exact h0.trans (catalan_mono (Nat.zero_le k))

/-! ### Section 2.1 (Part 1): Symmetric Valleys (Table 1 Row 1) -/

/-- Insertion bijection between `MarkedUpHeightGeTwo (n - ℓ - 1)` and
`MarkedDyckPath n ([U, D] ++ (List.replicate ℓ [D, U]).flatten ++ [U])` (`1 ≤ ℓ`, `ℓ + 3 ≤ n`),
inserting `d (du)^ℓ u` immediately after the marked `U` step of height at least `2`. -/
def markedUpHeightGeTwoEquivSymmValley (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hn : ℓ + 3 ≤ n) :
    MarkedUpHeightGeTwo (n - ℓ - 1) ≃
      MarkedDyckPath n ([U, D] ++ (List.replicate ℓ [D, U]).flatten ++ [U]) where
  toFun x :=
    ⟨x.1.left, x.1.right,
      by rw [isDyckList_middle_iff, dyckHeight_symmValleyPat, minPrefixHeight_symmValleyPat hℓ]
         have hx := isDyckList_middle_iff.mp x.1.isDyck
         simp only [dyckHeight_cons_U, dyckHeight_nil] at hx
         have hge := x.2; omega,
      by have hlen := x.1.length_eq
         simp only [List.length_append, List.length_cons, List.length_nil,
           length_replicate_DU_flatten] at hlen ⊢; omega⟩
  invFun y :=
    have hy := isDyckList_middle_iff.mp y.isDyck
    have hys : dyckHeight y.left + 1 + dyckHeight y.right = 0 ∧
        minPrefixHeight y.left = 0 ∧ 0 ≤ dyckHeight y.left + (-1) ∧
        0 ≤ dyckHeight y.left + 1 + minPrefixHeight y.right := by
      rw [dyckHeight_symmValleyPat, minPrefixHeight_symmValleyPat hℓ] at hy; exact hy
    ⟨⟨y.left, y.right,
        by rw [isDyckList_middle_iff]; simp only [dyckHeight_cons_U, dyckHeight_nil,
             minPrefixHeight_cons_U, minPrefixHeight_nil]; omega,
        by have hlen := y.length_eq
           simp only [List.length_append, List.length_cons, List.length_nil,
             length_replicate_DU_flatten] at hlen ⊢; omega⟩,
      by dsimp only; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total number of symmetric `ℓ`-valleys across `CatalanWord n` for `1 ≤ ℓ` and `ℓ + 3 ≤ n`. -/
theorem sum_symmetricLValleys_eq (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hn : ℓ + 3 ≤ n) :
    ∑ w : CatalanWord n, w.symmetricLValleys ℓ =
      (n - ℓ - 1) * catalan (n - ℓ - 1) - (catalan (n - ℓ) - catalan (n - ℓ - 1)) := by
  simp_rw [CatalanWord.symmetricLValleys_eq_factorCount hℓ]
  rw [Equiv.sum_comp (catalanWordEquivDyck n)
    (fun p : {p : DyckWord // p.semilength = n} ↦
      factorCount ([U, D] ++ (List.replicate ℓ [D, U]).flatten ++ [U]) p.1.toList),
    ← card_markedDyckPath_eq_sum,
    ← Fintype.card_congr (markedUpHeightGeTwoEquivSymmValley n ℓ hℓ hn),
    card_markedUpHeightGeTwo]
  have hsub : n - ℓ - 1 + 1 = n - ℓ := by omega
  rw [hsub]

private theorem even_step_diff (l : List DyckStep) {j : ℕ} (hj : 2 * j + 2 ≤ l.length) :
    dyckHeight (l.take (2 * (j + 1))) - dyckHeight (l.take (2 * j)) ∈ ({-2, 0, 2} : Finset ℤ) := by
  have ht1 := List.take_succ_eq_append_getElem (l := l) (i := 2 * j) (by omega)
  have ht2 := List.take_succ_eq_append_getElem (l := l) (i := 2 * j + 1) (by omega)
  have h2j : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
  rw [h2j, ht2, ht1, dyckHeight_append, dyckHeight_append]
  cases l[2 * j] <;> cases l[2 * j + 1] <;> simp <;> omega

private theorem even_dyckHeight_take (l : List DyckStep) (j : ℕ) (hj : 2 * j ≤ l.length) :
    ∃ k : ℤ, dyckHeight (l.take (2 * j)) = 2 * k := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    have hstep := even_step_diff l (j := j) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
    rcases hstep with h | h | h
    · exact ⟨k - 1, by omega⟩
    · exact ⟨k, by omega⟩
    · exact ⟨k + 1, by omega⟩

private theorem exists_even_height_two {l : List DyckStep} :
    ∀ {d a b : ℕ}, b - a = d → a ≤ b → 2 * b ≤ l.length →
      2 ≤ dyckHeight (l.take (2 * a)) → dyckHeight (l.take (2 * b)) ≤ 2 →
      ∃ j, a ≤ j ∧ j ≤ b ∧ dyckHeight (l.take (2 * j)) = 2
  | 0, a, b, hd, hab, _, ha2, hb2 => by
    have heq : a = b := by omega
    subst heq; exact ⟨a, le_rfl, le_rfl, by omega⟩
  | d + 1, a, b, hd, hab, hb, ha2, hb2 => by
    by_cases ha_eq : dyckHeight (l.take (2 * a)) = 2
    · exact ⟨a, le_rfl, hab, ha_eq⟩
    · obtain ⟨ka, hka⟩ := even_dyckHeight_take l a (by omega)
      have hstep := even_step_diff l (j := a) (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
      obtain ⟨j, hj1, hj2, hjeq⟩ := exists_even_height_two (d := d) (a := a + 1) (b := b)
        (by omega) (by omega) hb (by omega) hb2
      exact ⟨j, by omega, hj2, hjeq⟩

private theorem exists_odd_height_neg_one {l : List DyckStep} :
    ∀ {d a b : ℕ}, b - a = d → a ≤ b → 2 * b ≤ l.length →
      dyckHeight (l.take (2 * a)) ≤ -2 → 0 ≤ dyckHeight (l.take (2 * b)) →
      ∃ j, a < j ∧ j ≤ b ∧ dyckHeight (l.take (2 * j - 1)) = -1
  | 0, a, b, hd, hab, _, ha2, hb2 => by
    have heq : a = b := by omega
    subst heq; omega
  | d + 1, a, b, hd, hab, hb, ha2, hb2 => by
    obtain ⟨ka, hka⟩ := even_dyckHeight_take l a (by omega)
    have hstep := even_step_diff l (j := a) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
    by_cases ha_eq : dyckHeight (l.take (2 * a)) = -2 ∧ dyckHeight (l.take (2 * (a + 1))) = 0
    · refine ⟨a + 1, by omega, by omega, ?_⟩
      have ht1 := List.take_succ_eq_append_getElem (l := l) (i := 2 * a) (by omega)
      have ht2 := List.take_succ_eq_append_getElem (l := l) (i := 2 * a + 1) (by omega)
      have hsub : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
      have h2a : 2 * (a + 1) = 2 * a + 1 + 1 := by omega
      rw [hsub, ht1, dyckHeight_append]
      rw [h2a, ht2, ht1, dyckHeight_append, dyckHeight_append] at ha_eq
      cases h0 : l[2 * a] <;> cases h1 : l[2 * a + 1] <;>
        simp_all only [dyckHeight_cons_U, dyckHeight_cons_D, dyckHeight_nil]
      all_goals omega
    · obtain ⟨j, hj1, hj2, hjeq⟩ := exists_odd_height_neg_one (d := d) (a := a + 1) (b := b)
        (by omega) (by omega) hb (by omega) hb2
      exact ⟨j, by omega, hj2, hjeq⟩

private theorem take_even_eq_replicate_UD {l : List DyckStep} :
    ∀ {d a b : ℕ}, b - a = d → a ≤ b → 2 * b ≤ l.length → dyckHeight (l.take (2 * a)) = 0 →
      (∀ j, a < j → j ≤ b → dyckHeight (l.take (2 * j)) ≠ 2) →
      (∀ j, a < j → j ≤ b → dyckHeight (l.take (2 * j - 1)) ≠ -1) →
      l.take (2 * b) = l.take (2 * a) ++ (List.replicate (b - a) [U, D]).flatten ∧
        dyckHeight (l.take (2 * b)) = 0
  | 0, a, b, hd, hab, _, ha0, _, _ => by
    have heq : b = a := by omega
    subst heq; simp only [Nat.sub_self, List.replicate_zero, List.flatten_nil, List.append_nil]
    exact ⟨trivial, ha0⟩
  | d + 1, a, b, hd, hab, hb, ha0, hno2, hno1 => by
    obtain ⟨ih_eq, ih_h⟩ := take_even_eq_replicate_UD (d := d) (a := a) (b := b - 1)
      (by omega) (by omega) (by omega) ha0
      (fun j hj1 hj2 ↦ hno2 j hj1 (by omega)) (fun j hj1 hj2 ↦ hno1 j hj1 (by omega))
    have h2b : 2 * b = 2 * (b - 1) + 1 + 1 := by omega
    have h2b1 : 2 * b - 1 = 2 * (b - 1) + 1 := by omega
    have ht1 := List.take_succ_eq_append_getElem (l := l) (i := 2 * (b - 1)) (by omega)
    have ht2 := List.take_succ_eq_append_getElem (l := l) (i := 2 * (b - 1) + 1) (by omega)
    have hn2 := hno2 b (by omega) le_rfl
    have hn1 := hno1 b (by omega) le_rfl
    rw [h2b1, ht1, dyckHeight_append, ih_h] at hn1
    rw [h2b, ht2, ht1, dyckHeight_append, dyckHeight_append, ih_h] at hn2
    cases hs0 : l[2 * (b - 1)] <;> cases hs1 : l[2 * (b - 1) + 1]
    · rw [hs0, hs1] at hn2; simp only [dyckHeight_cons_U, dyckHeight_nil] at hn2; omega
    · rw [h2b, ht2, ht1, hs0, hs1, dyckHeight_append, dyckHeight_append, ih_h, ih_eq,
        show b - a = (b - 1 - a) + 1 by omega,
        List.replicate_succ', List.flatten_append, List.flatten_singleton]
      simp only [List.append_assoc]
      exact ⟨rfl, rfl⟩
    · rw [hs0] at hn1; simp only [dyckHeight_cons_D, dyckHeight_nil] at hn1; omega
    · rw [hs0] at hn1; simp only [dyckHeight_cons_D, dyckHeight_nil] at hn1; omega

private theorem tail_U_of_odd_one {m : ℕ} {l : List DyckStep} (hlen : l.length = 2 * m + 1)
    (hh : dyckHeight l = 1) (hpre : dyckHeight (l.take (2 * m)) = 0) :
    l = l.take (2 * m) ++ [U] := by
  have ht := List.take_succ_eq_append_getElem (l := l) (i := 2 * m) (by omega)
  have htake : l.take (2 * m + 1) = l := List.take_of_length_le (by omega)
  rw [htake] at ht
  have hdh := congrArg dyckHeight ht
  rw [hh, dyckHeight_append, hpre, zero_add] at hdh
  cases hs : l[2 * m] <;> rw [hs] at hdh ht <;> simp at hdh; exact ht

private theorem dyckHeight_take_replicate_UD (m r : ℕ) :
    dyckHeight ((List.replicate m [U, D]).flatten.take r) ∈ ({0, 1} : Finset ℤ) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases r with _ | _ | r <;> simp [ih]

private theorem dyckHeight_take_replicate_DU (m r : ℕ) :
    dyckHeight ((List.replicate m [D, U]).flatten.take r) ∈ ({-1, 0} : Finset ℤ) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases r with _ | _ | r <;> simp [ih]

private theorem dyckHeight_take_D_replicate_DU_pos {m r : ℕ} (hr : 1 ≤ r) :
    dyckHeight (([D] ++ (List.replicate m [D, U]).flatten).take r) ∈ ({-2, -1} : Finset ℤ) := by
  rcases m with _ | m
  · rcases r with _ | _ | r
    · omega
    · simp
    · simp
  · rw [List.replicate_succ, List.flatten_cons]
    rcases r with _ | _ | _ | r
    · omega
    · simp
    · simp
    · have h := dyckHeight_take_replicate_DU m r
      simp only [List.nil_append, List.cons_append, List.take_succ_cons,
        dyckHeight_cons_D, dyckHeight_cons_U, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega

/-- Indices `i ∈ Icc 1 (n - 1)` where `l` visits `(2i, 2)` or `(2i - 1, -1)`. -/
def oddOneVisitSet (n : ℕ) (l : List DyckStep) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun i ↦
    dyckHeight (l.take (2 * i)) = 2 ∨ dyckHeight (l.take (2 * i - 1)) = -1

/-- Rightmost-visit specification for `i₀ = (oddOneVisitSet n p.1).max' hne`. -/
theorem max_oddOneVisitSet_spec {n : ℕ} (p : StepPath (2 * n - 1) 1)
    (hne : (oddOneVisitSet n p.1).Nonempty) :
    let i₀ := (oddOneVisitSet n p.1).max' hne
    i₀ ∈ Finset.Icc 1 (n - 1) ∧
      (dyckHeight (p.1.take (2 * i₀)) = 2 ∨ dyckHeight (p.1.take (2 * i₀ - 1)) = -1) ∧
      (∀ j, i₀ < j → j ≤ n - 1 → dyckHeight (p.1.take (2 * j)) ≠ 2) ∧
      (∀ j, i₀ < j → j ≤ n - 1 → dyckHeight (p.1.take (2 * j - 1)) ≠ -1) := by
  intro i₀
  have hmem := Finset.mem_filter.mp (Finset.max'_mem (oddOneVisitSet n p.1) hne)
  refine ⟨hmem.1, hmem.2, fun j hj1 hj2 heq ↦ ?_, fun j hj1 hj2 heq ↦ ?_⟩
  · have hle := Finset.le_max' (oddOneVisitSet n p.1) j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj2⟩, Or.inl heq⟩)
    omega
  · have hle := Finset.le_max' (oddOneVisitSet n p.1) j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj2⟩, Or.inr heq⟩)
    omega

private theorem oddOne_even_last_bounds {n : ℕ} (hn : 2 ≤ n) (p : StepPath (2 * n - 1) 1) :
    dyckHeight (p.1.take (2 * (n - 1))) = 0 ∨ dyckHeight (p.1.take (2 * (n - 1))) = 2 := by
  have hlen := p.2.1
  have ht := List.take_succ_eq_append_getElem (l := p.1) (i := 2 * (n - 1)) (by omega)
  have htake : p.1.take (2 * (n - 1) + 1) = p.1 := List.take_of_length_le (by omega)
  rw [htake] at ht
  have hdh := congrArg dyckHeight ht
  rw [p.2.2, dyckHeight_append] at hdh
  cases hs : p.1[2 * (n - 1)] <;> rw [hs] at hdh <;> simp at hdh <;> omega

/-- Signed height `dyckHeight l` is at most the total number of steps `l.length`. -/
theorem dyckHeight_le_length (l : List DyckStep) : dyckHeight l ≤ (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons s t ih => cases s <;> simp <;> omega

private theorem oddOneVisitSet_of_inl {n : ℕ} (i : Finset.Icc 1 (n - 1))
    (α : StepPath (2 * i.1) 2) :
    let l := α.1 ++ [D] ++ (List.replicate (n - i.1 - 1) [D, U]).flatten
    ∃ hne : (oddOneVisitSet n l).Nonempty, (oddOneVisitSet n l).max' hne = i.1 := by
  intro l
  have htake_i : l.take (2 * i.1) = α.1 := by
    dsimp only [l]; rw [List.append_assoc,
      List.take_append_of_le_length (by have := α.2.1; omega)]
    exact List.take_of_length_le (by have := α.2.1; omega)
  have hmem : i.1 ∈ oddOneVisitSet n l :=
    Finset.mem_filter.mpr ⟨i.2, Or.inl (by rw [htake_i, α.2.2])⟩
  refine ⟨⟨i.1, hmem⟩, le_antisymm ?_ (Finset.le_max' (oddOneVisitSet n l) i.1 hmem)⟩
  refine (Finset.max'_le_iff (oddOneVisitSet n l) ⟨i.1, hmem⟩).mpr fun j hj ↦ ?_
  have hj_mem := Finset.mem_filter.mp hj
  rcases Finset.mem_Icc.mp hj_mem.1 with ⟨hj1, _⟩
  by_cases hle : j ≤ i.1
  · exact hle
  · exfalso
    have hpos {r : ℕ} (hr : 2 * i.1 < r) : dyckHeight (l.take r) ∈ ({0, 1} : Finset ℤ) := by
      have hsp : l = α.1 ++ ([D] ++ (List.replicate (n - i.1 - 1) [D, U]).flatten) := by
        simp [l, List.append_assoc]
      have hlen_α := α.2.1
      rw [hsp, List.take_append, List.take_of_length_le (by omega), dyckHeight_append, α.2.2]
      have hm := dyckHeight_take_D_replicate_DU_pos (m := n - i.1 - 1) (r := r - α.1.length)
        (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
    rcases hj_mem.2 with h2 | h1
    · have := hpos (r := 2 * j) (by omega); simp_all
    · have := hpos (r := 2 * j - 1) (by omega); simp_all

private theorem oddOneVisitSet_of_inr {n : ℕ} (i : Finset.Icc 1 (n - 1))
    (β : StepPath (2 * i.1 - 1) (-1)) :
    let l := β.1 ++ [U] ++ (List.replicate (n - i.1 - 1) [U, D]).flatten ++ [U]
    ∃ hne : (oddOneVisitSet n l).Nonempty, (oddOneVisitSet n l).max' hne = i.1 := by
  intro l
  have htake_i : l.take (2 * i.1 - 1) = β.1 := by
    dsimp only [l]; rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by have := β.2.1; omega)]
    exact List.take_of_length_le (by have := β.2.1; omega)
  have hmem : i.1 ∈ oddOneVisitSet n l :=
    Finset.mem_filter.mpr ⟨i.2, Or.inr (by rw [htake_i, β.2.2])⟩
  refine ⟨⟨i.1, hmem⟩, le_antisymm ?_ (Finset.le_max' (oddOneVisitSet n l) i.1 hmem)⟩
  refine (Finset.max'_le_iff (oddOneVisitSet n l) ⟨i.1, hmem⟩).mpr fun j hj ↦ ?_
  have hj_mem := Finset.mem_filter.mp hj
  rcases Finset.mem_Icc.mp hj_mem.1 with ⟨hj1, hj2⟩
  rcases Finset.mem_Icc.mp i.2 with ⟨hi1, hi2⟩
  by_cases hle : j ≤ i.1
  · exact hle
  · exfalso
    have hpos {r : ℕ} (hr1 : 2 * i.1 ≤ r) (hr2 : r ≤ 2 * (n - 1)) :
        dyckHeight (l.take r) ∈ ({0, 1} : Finset ℤ) := by
      have hsp : l = (β.1 ++ [U]) ++ ((List.replicate (n - i.1 - 1) [U, D]).flatten ++ [U]) := by
        simp [l, List.append_assoc]
      have hlen1 : (β.1 ++ [U]).length = 2 * i.1 := by simp [β.2.1]; omega
      have hlen2 :
          r - (β.1 ++ [U]).length ≤ (List.replicate (n - i.1 - 1) [U, D]).flatten.length := by
        rw [length_replicate_UD_flatten, hlen1]; omega
      rw [hsp, List.take_append, List.take_of_length_le (by omega), dyckHeight_append,
        dyckHeight_append, β.2.2, List.take_append_of_le_length hlen2]
      have hm := dyckHeight_take_replicate_UD (n - i.1 - 1) (r - (β.1 ++ [U]).length)
      simp only [dyckHeight_cons_U, dyckHeight_nil, Finset.mem_insert,
        Finset.mem_singleton] at hm ⊢; omega
    rcases hj_mem.2 with h2 | h1
    · have := hpos (r := 2 * j) (by omega) (by omega); simp_all
    · have := hpos (r := 2 * j - 1) (by omega) (by omega); simp_all

private theorem sigma_stepPath_ext {n : ℕ} {i₁ i₂ : Finset.Icc 1 (n - 1)} (hi : i₁.1 = i₂.1)
    {x₁ : StepPath (2 * i₁.1) 2 ⊕ StepPath (2 * i₁.1 - 1) (-1)}
    {x₂ : StepPath (2 * i₂.1) 2 ⊕ StepPath (2 * i₂.1 - 1) (-1)}
    (hx : ∀ h : i₁.1 = i₂.1,
      (match x₁ with
       | Sum.inl α => Sum.inl ⟨α.1, h ▸ α.2.1, α.2.2⟩
       | Sum.inr β => Sum.inr ⟨β.1, h ▸ β.2.1, β.2.2⟩) = x₂) :
    (⟨i₁, x₁⟩ : Σ i : Finset.Icc 1 (n - 1),
      StepPath (2 * i.1) 2 ⊕ StepPath (2 * i.1 - 1) (-1)) = ⟨i₂, x₂⟩ := by
  rcases i₁ with ⟨v₁, hv₁⟩; rcases i₂ with ⟨v₂, hv₂⟩
  dsimp only at hi hx; subst hi
  have hx' := hx rfl
  cases x₁ <;> cases x₂ <;> simp_all

/-- Rightmost-visit decomposition of `StepPath (2 * n - 1) 1` (`2 ≤ n`), separating
`(ud)^{n-1}u` from paths with a rightmost visit to `(2i, 2)` or `(2i - 1, -1)`. -/
def stepPathOddOneEquiv (n : ℕ) (hn : 2 ≤ n) :
    StepPath (2 * n - 1) 1 ≃
      Unit ⊕ Σ i : Finset.Icc 1 (n - 1), StepPath (2 * i.1) 2 ⊕ StepPath (2 * i.1 - 1) (-1) where
  toFun p :=
    if hne : (oddOneVisitSet n p.1).Nonempty then
      let i₀ := (oddOneVisitSet n p.1).max' hne
      have hspec := max_oddOneVisitSet_spec p hne
      if hA : dyckHeight (p.1.take (2 * i₀)) = 2 then
        Sum.inr ⟨⟨i₀, hspec.1⟩, Sum.inl ⟨p.1.take (2 * i₀),
          List.length_take_of_le (by have := Finset.mem_Icc.mp hspec.1; omega), hA⟩⟩
      else
        Sum.inr ⟨⟨i₀, hspec.1⟩, Sum.inr ⟨p.1.take (2 * i₀ - 1),
          List.length_take_of_le (by have := Finset.mem_Icc.mp hspec.1; omega),
          Or.resolve_left hspec.2.1 hA⟩⟩
    else Sum.inl ()
  invFun
    | Sum.inl () =>
      ⟨(List.replicate (n - 1) [U, D]).flatten ++ [U],
        by simp only [List.length_append, List.length_cons, List.length_nil,
             length_replicate_UD_flatten]; omega,
        by simp [dyckHeight_replicate_UD_flatten]⟩
    | Sum.inr ⟨i, Sum.inl α⟩ =>
      ⟨α.1 ++ [D] ++ (List.replicate (n - i.1 - 1) [D, U]).flatten,
        by have := α.2.1; have := Finset.mem_Icc.mp i.2
           simp only [List.length_append, List.length_cons, List.length_nil,
             length_replicate_DU_flatten]; omega,
        by have := α.2.2; simp [dyckHeight_replicate_DU_flatten]; omega⟩
    | Sum.inr ⟨i, Sum.inr β⟩ =>
      ⟨β.1 ++ [U] ++ (List.replicate (n - i.1 - 1) [U, D]).flatten ++ [U],
        by have := β.2.1; have := Finset.mem_Icc.mp i.2
           simp only [List.length_append, List.length_cons, List.length_nil,
             length_replicate_UD_flatten]; omega,
        by have := β.2.2; simp [dyckHeight_replicate_UD_flatten]; omega⟩
  left_inv p := by
    have hlen := p.2.1
    by_cases hne : (oddOneVisitSet n p.1).Nonempty
    · simp only [hne, ↓reduceDIte]
      set i₀ := (oddOneVisitSet n p.1).max' hne
      have hspec := max_oddOneVisitSet_spec p hne
      rcases Finset.mem_Icc.mp hspec.1 with ⟨hi1, hi2⟩
      change 1 ≤ i₀ at hi1
      change i₀ ≤ n - 1 at hi2
      split_ifs with hA
      · change dyckHeight (p.1.take (2 * i₀)) = 2 at hA
        apply Subtype.ext
        change p.1.take (2 * i₀) ++ [D] ++ (List.replicate (n - i₀ - 1) [D, U]).flatten = p.1
        by_cases hi_last : i₀ = n - 1
        · have hA' : dyckHeight (p.1.take (2 * (n - 1))) = 2 := by rw [← hi_last]; exact hA
          rw [hi_last, show n - (n - 1) - 1 = 0 by omega, List.replicate_zero, List.flatten_nil,
            List.append_nil]
          have ht := List.take_succ_eq_append_getElem (l := p.1) (i := 2 * (n - 1)) (by omega)
          rw [List.take_of_length_le (by omega)] at ht
          have hdh := congrArg dyckHeight ht
          rw [p.2.2, dyckHeight_append, hA'] at hdh
          cases hs : p.1[2 * (n - 1)] <;> rw [hs] at hdh ht <;> simp at hdh; exact ht.symm
        · have hnm1 : dyckHeight (p.1.take (2 * (n - 1))) = 0 :=
            (oddOne_even_last_bounds hn p).resolve_right (hspec.2.2.1 (n - 1) (by omega) le_rfl)
          have hstep := even_step_diff p.1 (j := i₀) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
          have hi1_ne := hspec.2.2.1 (i₀ + 1) (by omega) (by omega)
          have hi1_not_ge : ¬ (4 ≤ dyckHeight (p.1.take (2 * (i₀ + 1)))) := fun h4 ↦ by
            obtain ⟨j, hj1, hj2, hjeq⟩ := exists_even_height_two (l := p.1)
              (d := n - 1 - (i₀ + 1)) (a := i₀ + 1) (b := n - 1)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            exact hspec.2.2.1 j (by omega) hj2 hjeq
          have hi1_zero : dyckHeight (p.1.take (2 * (i₀ + 1))) = 0 := by omega
          have htwo_D : p.1.take (2 * (i₀ + 1)) = p.1.take (2 * i₀) ++ [D, D] := by
            have ht1 := List.take_succ_eq_append_getElem (l := p.1) (i := 2 * i₀) (by omega)
            have ht2 := List.take_succ_eq_append_getElem (l := p.1) (i := 2 * i₀ + 1) (by omega)
            have h2i : 2 * (i₀ + 1) = 2 * i₀ + 1 + 1 := by omega
            rw [h2i, ht2, ht1]
            have hd := hi1_zero
            rw [h2i, ht2, ht1, dyckHeight_append, dyckHeight_append, hA] at hd
            cases hs0 : p.1[2 * i₀] <;> cases hs1 : p.1[2 * i₀ + 1] <;> simp_all
          obtain ⟨hz, hzh⟩ := take_even_eq_replicate_UD (l := p.1) (d := n - 1 - (i₀ + 1))
            (by omega) (by omega) (by omega) hi1_zero
            (fun j hj1 hj2 ↦ hspec.2.2.1 j (by omega) hj2)
            (fun j hj1 hj2 ↦ hspec.2.2.2 j (by omega) hj2)
          have htail := tail_U_of_odd_one (m := n - 1) (by omega) p.2.2 hzh
          have hrep_eq : n - i₀ - 1 = (n - 1 - (i₀ + 1)) + 1 := by omega
          conv_rhs => rw [htail]
          rw [hz, htwo_D, hrep_eq, List.append_assoc, List.append_assoc, D_append_replicate_DU_eq]
          simp only [List.append_assoc]
      · change ¬ dyckHeight (p.1.take (2 * i₀)) = 2 at hA
        apply Subtype.ext
        change p.1.take (2 * i₀ - 1) ++ [U] ++
          (List.replicate (n - i₀ - 1) [U, D]).flatten ++ [U] = p.1
        have hodd : dyckHeight (p.1.take (2 * i₀ - 1)) = -1 := Or.resolve_left hspec.2.1 hA
        have hnm1_ge : 0 ≤ dyckHeight (p.1.take (2 * (n - 1))) := by
          rcases oddOne_even_last_bounds hn p with h0 | h2 <;> omega
        have ht_i := List.take_succ_eq_append_getElem (l := p.1) (i := 2 * i₀ - 1) (by omega)
        have h2i : 2 * i₀ = 2 * i₀ - 1 + 1 := by omega
        have hdh_i := congrArg dyckHeight ht_i
        rw [← h2i, dyckHeight_append, hodd] at hdh_i
        have hi_not_neg : ¬ (dyckHeight (p.1.take (2 * i₀)) ≤ -2) := fun hneg ↦ by
          obtain ⟨j, hj1, hj2, hjeq⟩ := exists_odd_height_neg_one (l := p.1) (d := n - 1 - i₀)
            (by omega) hi2 (by omega) hneg hnm1_ge
          exact hspec.2.2.2 j hj1 hj2 hjeq
        have hi_zero : dyckHeight (p.1.take (2 * i₀)) = 0 := by
          cases hs : p.1[2 * i₀ - 1] <;> rw [hs] at hdh_i <;> simp at hdh_i <;> omega
        have hstep_U : p.1.take (2 * i₀) = p.1.take (2 * i₀ - 1) ++ [U] := by
          rw [h2i, ht_i]
          cases hs : p.1[2 * i₀ - 1] <;> rw [hs] at hdh_i ht_i <;> simp at hdh_i
          · rfl
          · omega
        obtain ⟨hz, hzh⟩ := take_even_eq_replicate_UD (l := p.1) (d := n - 1 - i₀)
          (by omega) hi2 (by omega) hi_zero hspec.2.2.1 hspec.2.2.2
        have htail := tail_U_of_odd_one (m := n - 1) (by omega) p.2.2 hzh
        conv_rhs => rw [htail]
        rw [hz, hstep_U, show n - 1 - i₀ = n - i₀ - 1 by omega]
    · simp only [hne, ↓reduceDIte]; apply Subtype.ext; dsimp only
      have hno2 : ∀ j, 0 < j → j ≤ n - 1 → dyckHeight (p.1.take (2 * j)) ≠ 2 := fun j hj1 hj2 h2 ↦
        hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, Or.inl h2⟩⟩
      have hno1 : ∀ j, 0 < j → j ≤ n - 1 → dyckHeight (p.1.take (2 * j - 1)) ≠ -1 :=
        fun j hj1 hj2 h1 ↦
          hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, Or.inr h1⟩⟩
      obtain ⟨hz, hzh⟩ := take_even_eq_replicate_UD (l := p.1) (d := n - 1)
        (by omega) (Nat.zero_le _) (by omega) rfl hno2 hno1
      have htail := tail_U_of_odd_one (m := n - 1) (by omega) p.2.2 hzh
      rw [htail, hz]; simp
  right_inv x := by
    rcases x with ⟨⟩ | ⟨i, α | β⟩
    · have hemp :
          ¬ (oddOneVisitSet n ((List.replicate (n - 1) [U, D]).flatten ++ [U])).Nonempty := by
        rintro ⟨j, hj⟩
        have hj_mem := Finset.mem_filter.mp hj
        rcases Finset.mem_Icc.mp hj_mem.1 with ⟨hj1, hj2⟩
        have hpos {r : ℕ} (hr : r ≤ 2 * (n - 1)) :
            dyckHeight (((List.replicate (n - 1) [U, D]).flatten ++ [U]).take r) ∈
              ({0, 1} : Finset ℤ) := by
          rw [List.take_append_of_le_length (by rw [length_replicate_UD_flatten]; omega)]
          exact dyckHeight_take_replicate_UD (n - 1) r
        rcases hj_mem.2 with h2 | h1
        · have := hpos (r := 2 * j) (by omega); simp_all
        · have := hpos (r := 2 * j - 1) (by omega); simp_all
      simp [hemp]
    · obtain ⟨hne, hmax⟩ := oddOneVisitSet_of_inl i α
      dsimp only; simp only [hne, ↓reduceDIte]
      have htake : (α.1 ++ [D] ++ (List.replicate (n - i.1 - 1) [D, U]).flatten).take
          (2 * (oddOneVisitSet n _).max' hne) = α.1 := by
        rw [hmax, List.append_assoc, List.take_append_of_le_length (by have := α.2.1; omega)]
        exact List.take_of_length_le (by have := α.2.1; omega)
      have hA : dyckHeight ((α.1 ++ [D] ++ (List.replicate (n - i.1 - 1) [D, U]).flatten).take
          (2 * (oddOneVisitSet n _).max' hne)) = 2 := by rw [htake, α.2.2]
      simp only [hA, ↓reduceDIte]; congr 1
      refine sigma_stepPath_ext hmax fun h ↦ ?_
      dsimp only; congr 1; ext1; exact htake
    · obtain ⟨hne, hmax⟩ := oddOneVisitSet_of_inr i β
      rcases Finset.mem_Icc.mp i.2 with ⟨hi1, hi2⟩
      dsimp only; simp only [hne, ↓reduceDIte]
      have htake_odd : (β.1 ++ [U] ++ (List.replicate (n - i.1 - 1) [U, D]).flatten ++ [U]).take
          (2 * (oddOneVisitSet n _).max' hne - 1) = β.1 := by
        rw [hmax, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by have := β.2.1; omega)]
        exact List.take_of_length_le (by have := β.2.1; omega)
      have htake_even : (β.1 ++ [U] ++ (List.replicate (n - i.1 - 1) [U, D]).flatten ++ [U]).take
          (2 * (oddOneVisitSet n _).max' hne) = β.1 ++ [U] := by
        have hlen1 : (β.1 ++ [U]).length = 2 * (oddOneVisitSet n _).max' hne := by
          rw [hmax]; simp [β.2.1]; omega
        rw [← hlen1, show β.1 ++ [U] ++ (List.replicate (n - i.1 - 1) [U, D]).flatten ++ [U] =
          (β.1 ++ [U]) ++ ((List.replicate (n - i.1 - 1) [U, D]).flatten ++ [U]) by
            simp [List.append_assoc], List.take_left]
      have hnotA : ¬ (dyckHeight ((β.1 ++ [U] ++ (List.replicate (n - i.1 - 1) [U, D]).flatten ++
          [U]).take (2 * (oddOneVisitSet n _).max' hne)) = 2) := by
        rw [htake_even, dyckHeight_append, β.2.2]; simp
      simp only [hnotA, ↓reduceDIte]; congr 1
      refine sigma_stepPath_ext hmax fun h ↦ ?_
      dsimp only; congr 1; ext1; exact htake_odd

/-- Lattice-path decomposition identity (`2 ≤ n`) expressing `(2 * n - 1).choose n` as `1` plus
rightmost-visit summands at `(2i, 2)` and `(2i - 1, -1)`. -/
theorem choose_two_mul_sub_one_eq_sum (n : ℕ) (hn : 2 ≤ n) :
    (2 * n - 1).choose n =
      1 + ∑ i ∈ Finset.Icc 1 (n - 1), ((2 * i).choose (i - 1) + (2 * i - 1).choose i) := by
  have hL : Fintype.card (StepPath (2 * n - 1) 1) = (2 * n - 1).choose n :=
    card_stepPath_eq_choose (k_down := n - 1) (k_up := n) (abs_le.mpr ⟨by omega, by omega⟩)
      (by zify [show 1 ≤ 2 * n by omega, show 1 ≤ n by omega]; omega)
      (by zify [show 1 ≤ 2 * n by omega]; omega)
  rw [← hL, Fintype.card_congr (stepPathOddOneEquiv n hn), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma]
  congr 1; rw [← Finset.sum_coe_sort (Finset.Icc 1 (n - 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Finset.mem_Icc.mp i.2 with ⟨hi1, hi2⟩
  rw [Fintype.card_sum,
    card_stepPath_eq_choose_down (abs_le.mpr ⟨by omega, by omega⟩) ⟨(i.1 : ℤ) - 1, by omega⟩,
    card_stepPath_eq_choose_down (abs_le.mpr ⟨by omega, by omega⟩) ⟨(i.1 : ℤ), by omega⟩]
  congr 1 <;> [congr 1; congr 1] <;> omega

/-- Catalan-binomial identity (`3 ≤ n`) expressing `(3 * n - 1) * catalan (n - 1)` via central
binomial partial sums. -/
theorem symmValley_catalan_identity (n : ℕ) (hn : 3 ≤ n) :
    (3 * n - 1) * catalan (n - 1) =
      1 + (2 * n - 1).choose n + (2 * n - 3).choose (n - 1) +
        ∑ i ∈ Finset.Icc 1 (n - 2), ((2 * i).choose (i - 1) + (2 * i - 1).choose i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : m + 3 - 1 = m + 2 := by omega
  have h1 : 3 * (m + 3) - 1 = (2 * (m + 2) + 1) + (m + 2 + 1) := by omega
  rw [hsub, h1, Nat.add_mul, odd_mul_catalan_eq_choose (m + 2), succ_mul_catalan (m + 2),
    ← two_mul_choose_sub_one_eq (m + 2) (by omega)]
  have hdec := choose_two_mul_sub_one_eq_sum (m + 2) (by omega)
  rw [show 2 * (m + 2) - 1 = 2 * (m + 3) - 3 by omega,
    show m + 2 - 1 = m + 3 - 2 by omega] at hdec
  rw [show 2 * (m + 2) + 1 = 2 * (m + 3) - 1 by omega, show m + 2 + 1 = m + 3 by omega,
    show 2 * (m + 2) - 1 = 2 * (m + 3) - 3 by omega, hdec]; omega

/-- Every sum of consecutive central binomial coefficients `∑ k ∈ Icc 1 n, (2 * k).choose k` is
even (`2 ∣ ...`). -/
theorem even_sum_centralBinom (n : ℕ) : 2 ∣ ∑ k ∈ Finset.Icc 1 n, (2 * k).choose k := by
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [← two_mul_choose_sub_one_eq k (Finset.mem_Icc.mp hk).1]
  exact dvd_mul_right 2 _

/-- Total number of symmetric valleys across all Catalan words of length `n` (`1 ≤ n`) equals
`(3 * n - 2) * catalan (n - 1) - (∑ k ∈ Icc 1 n, (2 * k).choose k) / 2`. -/
theorem sum_symmetricValleys_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ w : CatalanWord n, w.symmetricValleys =
      (3 * n - 2) * catalan (n - 1) - (∑ k ∈ Finset.Icc 1 n, (2 * k).choose k) / 2 := by
  have hhalf : (∑ k ∈ Finset.Icc 1 n, (2 * k).choose k) / 2 =
      ∑ k ∈ Finset.Icc 1 n, (2 * k - 1).choose k := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, (2 * k).choose k =
        2 * ∑ k ∈ Finset.Icc 1 n, (2 * k - 1).choose k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact (two_mul_choose_sub_one_eq k (Finset.mem_Icc.mp hk).1).symm
    rw [hsum, Nat.mul_div_cancel_left _ (by omega)]
  rw [hhalf]
  by_cases hn3 : 3 ≤ n
  · have hswap : ∑ w : CatalanWord n, w.symmetricValleys =
        ∑ ℓ ∈ Finset.Icc 1 (n - 3), ∑ w : CatalanWord n, w.symmetricLValleys ℓ := by
      simp_rw [CatalanWord.symmetricValleys_def]
      rw [Finset.sum_comm]
      symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n 3))
        fun ℓ hmem hnot ↦ ?_
      refine Finset.sum_eq_zero fun w _ ↦ w.symmetricLValleys_eq_zero_of_lt ?_
      simp only [Finset.mem_Icc] at hmem hnot; omega
    have hreidx : ∑ ℓ ∈ Finset.Icc 1 (n - 3), ∑ w : CatalanWord n, w.symmetricLValleys ℓ =
        ∑ i ∈ Finset.Icc 1 (n - 2), (i * catalan i - (catalan (i + 1) - catalan i)) := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ sum_symmetricLValleys_eq n ℓ
        (Finset.mem_Icc.mp hℓ).1 (by have := (Finset.mem_Icc.mp hℓ).2; omega)]
      have hzero : 1 * catalan 1 - (catalan 2 - catalan 1) = 0 := by simp [catalan_two_val]
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (n - 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ h1mem, hzero, zero_add]
      have herase : (Finset.Icc 1 (n - 2)).erase 1 = Finset.Icc 2 (n - 2) := by ext x; simp; omega
      rw [herase]
      refine Finset.sum_bij (fun ℓ _ ↦ n - ℓ - 1)
        (fun ℓ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ ⊢; omega)
        (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega)
        (fun i hi ↦ ⟨n - i - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).2; omega,
          by have := (Finset.mem_Icc.mp hi).1; omega⟩, by have := (Finset.mem_Icc.mp hi).2; omega⟩)
        (fun ℓ hℓ ↦ by
          rw [show n - ℓ - 1 + 1 = n - ℓ by have := (Finset.mem_Icc.mp hℓ).2; omega])
    have hsum_sub : ∑ i ∈ Finset.Icc 1 (n - 2), (i * catalan i - (catalan (i + 1) - catalan i)) +
        ∑ i ∈ Finset.Icc 1 (n - 2), (catalan (i + 1) - catalan i) =
        ∑ i ∈ Finset.Icc 1 (n - 2), i * catalan i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (catalan_succ_sub_le_mul_catalan i)
    have htele : ∑ i ∈ Finset.Icc 1 (n - 2), (catalan (i + 1) - catalan i) =
        catalan (n - 1) - 1 := by
      have haux : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 (m + 1), (catalan (i + 1) - catalan i) =
          catalan (m + 2) - 1 := by
        intro m; induction m with
        | zero => simp [catalan_two_val]
        | succ m ih =>
          rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
              ext x; simp; omega, Finset.sum_insert (by simp), ih]
          have h1 := one_le_catalan (m + 2)
          have h2 : catalan (m + 2) ≤ catalan (m + 2 + 1) := catalan_mono (Nat.le_succ (m + 2))
          rw [show m + 1 + 2 = m + 2 + 1 by omega]; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
      simpa [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] using haux m
    have hcat_sum : ∑ i ∈ Finset.Icc 1 (n - 2), i * catalan i =
        ∑ i ∈ Finset.Icc 1 (n - 2), (2 * i).choose (i - 1) :=
      Finset.sum_congr rfl fun i hi ↦ mul_catalan_eq_choose i (Finset.mem_Icc.mp hi).1
    have hsplit_binom : ∑ k ∈ Finset.Icc 1 n, (2 * k - 1).choose k =
        (∑ i ∈ Finset.Icc 1 (n - 2), (2 * i - 1).choose i) +
          (2 * n - 3).choose (n - 1) + (2 * n - 1).choose n := by
      rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega),
        show Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) by ext x; simp; omega,
        Finset.sum_insert (by simp; omega), show 2 * (n - 1) - 1 = 2 * n - 3 by omega]; ring
    have hid := symmValley_catalan_identity n hn3
    have hfin_split : ∑ i ∈ Finset.Icc 1 (n - 2), ((2 * i).choose (i - 1) + (2 * i - 1).choose i) =
        (∑ i ∈ Finset.Icc 1 (n - 2), (2 * i).choose (i - 1)) +
          ∑ i ∈ Finset.Icc 1 (n - 2), (2 * i - 1).choose i := Finset.sum_add_distrib
    have hrel : (3 * n - 1) * catalan (n - 1) =
        (3 * n - 2) * catalan (n - 1) + catalan (n - 1) := by
      rw [show 3 * n - 1 = (3 * n - 2) + 1 by omega, Nat.add_mul, one_mul]
    have hcat_pos := one_le_catalan (n - 1)
    rw [hswap.trans hreidx, hsplit_binom]; omega
  · have hzero : ∑ w : CatalanWord n, w.symmetricValleys = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      simp only [Finset.mem_Icc] at hℓ
      exact w.symmetricLValleys_eq_zero_of_lt (by omega)
    rw [hzero]
    rcases n with _ | _ | n
    · omega
    · rw [Finset.Icc_self, Finset.sum_singleton]; simp [catalan_zero]
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [show Finset.Icc 1 2 = insert 2 {1} by decide, Finset.sum_insert (by decide),
        Finset.sum_singleton]; simp

/-! ### Section 2.1 (Part 2): `ℓ`-Valleys (Table 1 Row 2) -/

/-- Set `J_n ⊆ D_{n-2}(u)` of marked `u` steps of height at least `2` (`1 ≤ dyckHeight x.left`). -/
abbrev mathcalJ (n : ℕ) : Type :=
  {x : MarkedDyckPath (n - 2) [U] // 1 ≤ dyckHeight x.left}

/-- Set `K_n ⊆ D_{n-2}(d)` of marked `d` steps of final height at least `2`
(`3 ≤ dyckHeight x.left`). -/
abbrev mathcalK (n : ℕ) : Type :=
  {x : MarkedDyckPath (n - 2) [D] // 3 ≤ dyckHeight x.left}

/-- Splits a `List DyckStep` at its rightmost `U` step, returning `(prefix, trailing_D_count)`. -/
def splitLastU : List DyckStep → Option (List DyckStep × ℕ)
  | [] => none
  | U :: t =>
    match splitLastU t with
    | none => some ([], t.length)
    | some (p, i) => some (U :: p, i)
  | D :: t =>
    match splitLastU t with
    | none => none
    | some (p, i) => some (D :: p, i)

private theorem splitLastU_none_iff (l : List DyckStep) :
    splitLastU l = none ↔ l = List.replicate l.length D := by
  induction l with
  | nil => simp [splitLastU]
  | cons s t ih =>
    cases s with
    | U =>
      simp only [splitLastU, List.length_cons, List.replicate_succ]
      cases splitLastU t with | none => simp | some _ => simp
    | D =>
      simp only [splitLastU, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      cases hs : splitLastU t with
      | none => simp [← ih.mp hs]
      | some _ => simp only [reduceCtorEq, false_iff]; intro h; rw [ih.mpr h] at hs; cases hs

private theorem splitLastU_some_spec {l : List DyckStep} {p : List DyckStep} {i : ℕ}
    (hs : splitLastU l = some (p, i)) : l = p ++ [U] ++ List.replicate i D := by
  induction l generalizing p i with
  | nil => simp [splitLastU] at hs
  | cons s t ih =>
    cases s with
    | U =>
      simp only [splitLastU] at hs
      cases hst : splitLastU t with
      | none =>
        rw [hst] at hs; injection hs with h; injection h with hp hi; subst hp hi
        simpa using congrArg (U :: ·) ((splitLastU_none_iff t).mp hst)
      | some q =>
        rw [hst] at hs; injection hs with h; injection h with hp hi; subst hp hi
        simpa [List.cons_append] using congrArg (U :: ·) (ih hst)
    | D =>
      simp only [splitLastU] at hs
      cases hst : splitLastU t with
      | none => rw [hst] at hs; cases hs
      | some q =>
        rw [hst] at hs; injection hs with h; injection h with hp hi; subst hp hi
        simpa [List.cons_append] using congrArg (D :: ·) (ih hst)

private theorem splitLastU_append_U_replicate_D (p : List DyckStep) (i : ℕ) :
    splitLastU (p ++ [U] ++ List.replicate i D) = some (p, i) := by
  induction p with
  | nil =>
    simp only [List.nil_append, List.singleton_append, splitLastU]
    rw [(splitLastU_none_iff _).mpr (by simp), List.length_replicate]
  | cons s t ih =>
    cases s with
    | U => rw [List.cons_append, List.cons_append, splitLastU, ih]
    | D => rw [List.cons_append, List.cons_append, splitLastU, ih]

/-- Totalized rightmost-`U` split `(prefix, trailing_D_count)` (defaulting to `([], 0)` if none). -/
def getLastU (l : List DyckStep) : List DyckStep × ℕ :=
  (splitLastU l).getD ([], 0)

/-- When `0 < dyckHeight l`, `getLastU l` decomposes `l` as `p ++ [U] ++ List.replicate i D`. -/
theorem getLastU_spec {l : List DyckStep} (hh : 0 < dyckHeight l) :
    l = (getLastU l).1 ++ [U] ++ List.replicate (getLastU l).2 D := by
  cases hs : splitLastU l with
  | some q =>
    have hq : getLastU l = q := by simp [getLastU, hs]
    rw [hq]; exact splitLastU_some_spec hs
  | none =>
    have hrep := (splitLastU_none_iff l).mp hs
    rw [hrep, dyckHeight_replicate_D] at hh; omega

private theorem getLastU_append_U_replicate_D (p : List DyckStep) (i : ℕ) :
    getLastU (p ++ [U] ++ List.replicate i D) = (p, i) := by
  simp only [getLastU, splitLastU_append_U_replicate_D, Option.getD_some]

private theorem dyckHeight_valleyPat (j : ℕ) :
    dyckHeight ([U] ++ List.replicate j D ++ [U, U]) = 3 - (j : ℤ) := by
  simp [dyckHeight_replicate_D]; omega

private theorem minPrefixHeight_valleyPat (j : ℕ) :
    minPrefixHeight ([U] ++ List.replicate j D ++ [U, U]) = min 0 (1 - (j : ℤ)) := by
  simp [minPrefixHeight_replicate_D, dyckHeight_replicate_D]; omega

private theorem sigma_markedDyckPath_ext {n : ℕ} {P : ℕ → List DyckStep}
    {j₁ j₂ : Finset.Icc 2 n} (hj : j₁ = j₂)
    {y₁ : MarkedDyckPath n (P j₁.1)} {y₂ : MarkedDyckPath n (P j₂.1)}
    (hl : y₁.left = y₂.left) (hr : y₁.right = y₂.right) :
    (⟨j₁, y₁⟩ : Σ j : Finset.Icc 2 n, MarkedDyckPath n (P j.1)) = ⟨j₂, y₂⟩ := by
  subst hj
  have hy : y₁ = y₂ := MarkedDyckPath.ext hl hr
  subst hy; rfl

/-- Decomposition bijection `(mathcalJ n ⊕ mathcalK n) ≃ Σ j : Icc 2 n, ...` (`4 ≤ n`),
sending `α' u α'' ↦ α' u d^2 u^2 α''` and `β' u d^i d β'' ↦ β' u d^{i+3} u^2 β''`. -/
def lValleyDecompEquiv (n : ℕ) (hn : 4 ≤ n) :
    (mathcalJ n ⊕ mathcalK n) ≃
      Σ j : Finset.Icc 2 n, MarkedDyckPath n ([U] ++ List.replicate j.1 D ++ [U, U]) where
  toFun
    | Sum.inl x =>
      ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩,
        ⟨x.1.left, x.1.right,
          by rw [isDyckList_middle_iff, dyckHeight_valleyPat, minPrefixHeight_valleyPat]
             simp only [Nat.cast_ofNat]
             have hx := isDyckList_middle_iff.mp x.1.isDyck
             simp only [dyckHeight_cons_U, dyckHeight_nil] at hx
             have hge := x.2; omega,
          by have := x.1.length_eq; simp only [List.length_append, List.length_cons,
               List.length_nil, List.length_replicate] at this ⊢; omega⟩⟩
    | Sum.inr x =>
      let q := getLastU x.1.left
      have hq : x.1.left = q.1 ++ [U] ++ List.replicate q.2 D :=
        getLastU_spec (by have := x.2; omega)
      have hlen_x : q.1.length + q.2 + x.1.right.length + 2 = 2 * (n - 2) := by
        have := x.1.length_eq; rw [hq] at this
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_replicate] at this; omega
      have hq_dh : dyckHeight q.1 ≤ (q.1.length : ℤ) := dyckHeight_le_length q.1
      have h3 := x.2
      have hq_h : dyckHeight x.1.left = dyckHeight q.1 + 1 - (q.2 : ℤ) := by
        rw [hq, dyckHeight_append, dyckHeight_append, dyckHeight_cons_U, dyckHeight_nil,
          dyckHeight_replicate_D]; omega
      ⟨⟨q.2 + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        ⟨q.1, x.1.right,
          by have hx := isDyckList_middle_iff.mp x.1.isDyck; rw [hq] at hx
             simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_cons_D, dyckHeight_nil,
               dyckHeight_replicate_D, minPrefixHeight_append, minPrefixHeight_cons_U,
               minPrefixHeight_cons_D, minPrefixHeight_nil, minPrefixHeight_replicate_D] at hx
             rw [isDyckList_middle_iff, dyckHeight_valleyPat, minPrefixHeight_valleyPat]
             simp only [Nat.cast_add, Nat.cast_ofNat]; omega,
          by dsimp only [q] at hlen_x ⊢
             simp only [List.length_append, List.length_cons, List.length_nil,
               List.length_replicate]; omega⟩⟩
  invFun := fun ⟨⟨j, hj⟩, y⟩ ↦
    if hj2 : j = 2 then
      Sum.inl ⟨⟨y.left, y.right,
          by have hy := isDyckList_middle_iff.mp y.isDyck
             subst hj2
             rw [dyckHeight_valleyPat, minPrefixHeight_valleyPat] at hy
             simp only [Nat.cast_ofNat, min_eq_right (by omega : 1 - (2 : ℤ) ≤ 0)] at hy
             rw [isDyckList_middle_iff]; simp only [dyckHeight_cons_U, dyckHeight_nil,
               minPrefixHeight_cons_U, minPrefixHeight_nil]; omega,
          by have hlen := y.length_eq; subst hj2
             simp only [List.length_append, List.length_cons, List.length_nil,
               List.length_replicate] at hlen ⊢; omega⟩,
        by dsimp only
           have hy := isDyckList_middle_iff.mp y.isDyck
           subst hj2
           rw [dyckHeight_valleyPat, minPrefixHeight_valleyPat] at hy
           simp only [Nat.cast_ofNat] at hy; omega⟩
    else
      let i := j - 3
      have hi : j = i + 3 := by have := (Finset.mem_Icc.mp hj).1; omega
      Sum.inr ⟨⟨y.left ++ [U] ++ List.replicate i D, y.right,
          by have hy := isDyckList_middle_iff.mp y.isDyck
             obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨i, hi⟩
             rw [dyckHeight_valleyPat, minPrefixHeight_valleyPat] at hy
             simp only [Nat.cast_add, Nat.cast_ofNat,
               min_eq_right (by omega : 1 - ((k : ℤ) + 3) ≤ 0)] at hy
             dsimp only [i]; rw [show k + 3 - 3 = k by omega]
             rw [isDyckList_middle_iff]
             simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_cons_D, dyckHeight_nil,
               dyckHeight_replicate_D, minPrefixHeight_append, minPrefixHeight_cons_U,
               minPrefixHeight_cons_D, minPrefixHeight_nil, minPrefixHeight_replicate_D]; omega,
          by have hlen := y.length_eq
             obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨i, hi⟩
             simp only [List.length_append, List.length_cons, List.length_nil,
               List.length_replicate] at hlen ⊢; omega⟩,
        by dsimp only
           have hy := isDyckList_middle_iff.mp y.isDyck
           obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨i, hi⟩
           rw [dyckHeight_valleyPat, minPrefixHeight_valleyPat] at hy
           simp only [Nat.cast_add, Nat.cast_ofNat] at hy
           simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_nil,
             dyckHeight_replicate_D]; omega⟩
  left_inv x := by
    rcases x with x | x
    · simp
    · dsimp only
      have hj_ne : ¬ (getLastU x.1.left).2 + 3 = 2 := by omega
      simp only [hj_ne, ↓reduceDIte]
      have hq : x.1.left = (getLastU x.1.left).1 ++ [U] ++
          List.replicate ((getLastU x.1.left).2 + 3 - 3) D := by
        rw [show (getLastU x.1.left).2 + 3 - 3 = (getLastU x.1.left).2 by omega]
        exact getLastU_spec (by have := x.2; omega)
      apply congrArg Sum.inr; apply Subtype.ext; ext1 <;> [exact hq.symm; rfl]
  right_inv := fun ⟨⟨j, hj⟩, y⟩ ↦ by
    dsimp only
    by_cases hj2 : j = 2
    · subst hj2; simp only [↓reduceDIte]
    · simp only [hj2, ↓reduceDIte]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      have hsub : k + 3 - 3 = k := by omega
      exact sigma_markedDyckPath_ext (P := fun m ↦ [U] ++ List.replicate m D ++ [U, U])
        (Subtype.ext ((congrArg (·.2 + 3) (getLastU_append_U_replicate_D y.left (k + 3 - 3))).trans
          (by dsimp only; omega)))
        (congrArg (·.1) (getLastU_append_U_replicate_D y.left (k + 3 - 3))) rfl

/-- Cardinality of `mathcalJ n` (`4 ≤ n`) via `markedFactorRightmostMinEquiv` and reflection in
`y = -1`. -/
theorem card_mathcalJ (n : ℕ) (hn : 4 ≤ n) :
    Fintype.card (mathcalJ n) = (2 * n - 4).choose (n - 4) := by
  have h1 := markedDyckPathSubtypeEquiv (n - 2) 1 [U] (by simp; omega)
  have h2 := markedFactorRightmostMinEquiv (2 * (n - 2) - 1) 1 [U] (by simp)
  have hlen : 2 * (n - 2) - 1 + 1 = 2 * n - 4 := by omega
  have hht : dyckHeight [U] + 1 = 2 := rfl
  refine (Fintype.card_congr (h1.trans h2)).trans ?_
  simp only [Nat.cast_one]
  rw [hlen, hht, card_stepPath_minPrefixHeight_le (by decide) (by decide),
    card_stepPath_eq_choose (k_down := n) (k_up := n - 4) (abs_le.mpr ⟨by omega, by omega⟩)
      (by zify [show 4 ≤ 2 * n by omega]; omega)
      (by zify [show 4 ≤ 2 * n by omega, show 4 ≤ n by omega]; omega)]

/-- At `n = 4`, `mathcalK 4` is empty (`Fintype.card (mathcalK 4) = 0`). -/
theorem card_mathcalK_four : Fintype.card (mathcalK 4) = 0 := by
  have h1 := markedDyckPathSubtypeEquiv 2 3 [D] (by simp)
  have h2 := markedFactorLeftmostMinEquiv 3 3 [D] (by simp)
  refine (Fintype.card_congr (h1.trans h2)).trans ?_
  rw [card_stepPath_minPrefixHeight_le (by simp) (by simp)]
  exact Fintype.card_eq_zero_iff.mpr (isEmpty_stepPath_of_not fun ⟨hab, _⟩ ↦ by
    simp only [dyckHeight_cons_D, dyckHeight_nil] at hab
    have := abs_le.mp hab; omega)

/-- Cardinality of `mathcalK n` (`5 ≤ n`) via `markedFactorLeftmostMinEquiv` and reflection in
`y = -4`. -/
theorem card_mathcalK (n : ℕ) (hn : 5 ≤ n) :
    Fintype.card (mathcalK n) = (2 * n - 4).choose (n - 5) := by
  have h1 := markedDyckPathSubtypeEquiv (n - 2) 3 [D] (by simp; omega)
  have h2 := markedFactorLeftmostMinEquiv (2 * (n - 2) - 1) 3 [D] (by simp)
  have hlen : 2 * (n - 2) - 1 + 1 = 2 * n - 4 := by omega
  have hht : dyckHeight [D] - 1 = -2 := rfl
  refine (Fintype.card_congr (h1.trans h2)).trans ?_
  simp only [Nat.cast_ofNat]
  rw [hlen, hht, card_stepPath_minPrefixHeight_le (by decide) (by decide),
    card_stepPath_eq_choose (k_down := n + 1) (k_up := n - 5) (abs_le.mpr ⟨by omega, by omega⟩)
      (by zify [show 4 ≤ 2 * n by omega]; omega)
      (by zify [show 4 ≤ 2 * n by omega, show 5 ≤ n by omega]; omega)]

/-- Total number of `1`-valleys across `CatalanWord n` for `4 ≤ n`. -/
theorem sum_oneValleys_eq (n : ℕ) (hn : 4 ≤ n) :
    ∑ w : CatalanWord n, w.lValleys 1 = (2 * n - 3).choose (n - 4) := by
  simp_rw [CatalanWord.oneValleys_eq_sum_factorCount]
  rw [Finset.sum_comm]
  have hterm (j : ℕ) :
      ∑ w : CatalanWord n,
        factorCount ([U] ++ List.replicate j D ++ [U, U]) (catalanWordEquivDyck n w).1.toList =
      Fintype.card (MarkedDyckPath n ([U] ++ List.replicate j D ++ [U, U])) := by
    rw [Equiv.sum_comp (catalanWordEquivDyck n)
      (fun p : {p : DyckWord // p.semilength = n} ↦
        factorCount ([U] ++ List.replicate j D ++ [U, U]) p.1.toList),
      ← card_markedDyckPath_eq_sum]
  simp_rw [hterm]
  rw [← Finset.sum_coe_sort (Finset.Icc 2 n), ← Fintype.card_sigma,
    ← Fintype.card_congr (lValleyDecompEquiv n hn), Fintype.card_sum, card_mathcalJ n hn]
  by_cases hn5 : 5 ≤ n
  · rw [card_mathcalK n hn5]
    have hpas := Nat.choose_succ_succ (2 * n - 4) (n - 5)
    rw [show (2 * n - 4).succ = 2 * n - 3 by omega, show (n - 5).succ = n - 4 by omega] at hpas
    omega
  · have hn4 : n = 4 := by omega
    subst hn4; rw [card_mathcalK_four]; decide

/-- Total number of `ℓ`-valleys across `CatalanWord n` (`1 ≤ ℓ`, `ℓ + 3 ≤ n`) equals
`(2 * n - 2 * ℓ - 1).choose (n - ℓ - 3)`. -/
theorem sum_lValleys_eq (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hn : ℓ + 3 ≤ n) :
    ∑ w : CatalanWord n, w.lValleys ℓ = (2 * n - 2 * ℓ - 1).choose (n - ℓ - 3) := by
  rw [sum_lValleys_eq_card_oneValleys hℓ, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : ℓ ≤ n) h),
    sum_oneValleys_eq _ (by omega)]
  congr 1 <;> omega

/-- Total number of valleys of all positive widths across `CatalanWord n`. -/
theorem sum_valleys_eq (n : ℕ) :
    ∑ w : CatalanWord n, w.valleys =
      ∑ ℓ ∈ Finset.Icc 1 (n - 3), (2 * n - 2 * ℓ - 1).choose (n - ℓ - 3) := by
  simp_rw [CatalanWord.valleys_def]
  rw [Finset.sum_comm]
  have hsplit : ∑ ℓ ∈ Finset.Icc 1 n, ∑ w : CatalanWord n, w.lValleys ℓ =
      ∑ ℓ ∈ Finset.Icc 1 (n - 3), ∑ w : CatalanWord n, w.lValleys ℓ := by
    symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n 3))
      fun ℓ hmem hnot ↦ ?_
    refine Finset.sum_eq_zero fun w _ ↦ w.lValleys_eq_zero_of_lt ?_
    simp only [Finset.mem_Icc] at hmem hnot; omega
  rw [hsplit]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
  exact sum_lValleys_eq n ℓ hℓ1 (by omega)

end Papers.arxiv_2512_07008
