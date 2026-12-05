module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02043.BoxCounting
public import Papers.arxiv_2509_02043.ShiArrangement
public import Papers.arxiv_2509_02043.TypeBBasic
public import Papers.arxiv_2509_02043.TypeDBijection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Codimension-2 Flat Restrictions of Type B Shi Arrangements

Formalizes the characteristic quasi-polynomials of the codimension-`2` flat restrictions
`(B_m ∪ {x_j = -1})^{\{x_i - x_j = 0, x_j = -1\}}` (Lemma 3.5) and
`(B_m ∪ {x_j = -1})^{\{x_i + x_j = 1, x_j = -1\}}` (Lemma 3.7) from Section 3 of
Higashitani, Konoike, Nakashima, and Ono (*Characteristic quasi-polynomials of deletions of Shi
arrangements of type C and type D*, `arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.flatResCharQuasiPoly_shiDiffZeroNegOneFlat`:
  `|M(((B_m ∪ {x_j = -1})^{x_i - x_j = 0, x_j = -1})_q)| = (q - 2m + 1)^{m - i - 2} (q - 2m + 2)^i`.
- `Papers.arxiv_2509_02043.flatResCharQuasiPoly_shiSumOneNegOneFlat`:
  `|M(((B_m ∪ {x_j = -1})^{x_i + x_j = 1, x_j = -1})_q)| = (q - 2m)^i (q - 2m + 1)^{m - i - 2}`.

## Source correspondence

- `main.tex` lines 1329–1468: Lemma 3.5.
- `main.tex` lines 1498–1663:
  Lemma 3.7.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Modular arithmetic and index-counting helpers -/

private lemma natCast_ne_zero_of_lt {q : ℕ} (n : ℕ) (hn0 : 0 < n) (hnq : n < q) :
    (n : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hnq, ZMod.val_zero] at hv; omega

private lemma zmod_small_ne {q : ℕ} (hq : 5 ≤ q) :
    ((-1 : ZMod q) ≠ 0 ∧ (-1 : ZMod q) ≠ 1) ∧ ((-2 : ZMod q) ≠ 0 ∧ (-2 : ZMod q) ≠ 1) ∧
    ((2 : ZMod q) ≠ 0 ∧ (2 : ZMod q) ≠ 1) ∧ ((3 : ZMod q) ≠ 0 ∧ (3 : ZMod q) ≠ 1) := by
  have h1 : (1 : ZMod q) ≠ 0 := by simpa using natCast_ne_zero_of_lt 1 (by omega) (by omega)
  have h2 : (2 : ZMod q) ≠ 0 := by simpa using natCast_ne_zero_of_lt 2 (by omega) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by simpa using natCast_ne_zero_of_lt 3 (by omega) (by omega)
  refine ⟨⟨neg_ne_zero.mpr h1, fun h ↦ h2 (by rw [show (2 : ZMod q) = 1 - -1 by ring, h,
      sub_self])⟩,
    ⟨neg_ne_zero.mpr h2, fun h ↦ h3 (by rw [show (3 : ZMod q) = 1 - -2 by ring, h, sub_self])⟩,
    ⟨h2, fun h ↦ h1 (by rw [show (1 : ZMod q) = 2 - 1 by ring, h, sub_self])⟩,
    ⟨h3, fun h ↦ h2 (by rw [show (2 : ZMod q) = 3 - 1 by ring, h, sub_self])⟩⟩

private lemma halfMod_ne_neg_two {q : ℕ} (he : Even q) (hq : 6 ≤ q) : halfMod q ≠ -2 := fun h ↦
  natCast_ne_zero_of_lt 4 (by omega) (by omega : 4 < q) <| by
    have h2 := halfMod_add_self he (by omega)
    rw [h] at h2; rw [show ((4 : ℕ) : ZMod q) = -(-2 + -2) by push_cast; ring, h2, neg_zero]

private lemma halfMod_ne_three {q : ℕ} (he : Even q) (hq : 8 ≤ q) : halfMod q ≠ 3 := fun h ↦
  natCast_ne_zero_of_lt 6 (by omega) (by omega : 6 < q) <| by
    have h2 := halfMod_add_self he (by omega)
    rw [h] at h2; rw [show ((6 : ℕ) : ZMod q) = 3 + 3 by push_cast; ring, h2]

private lemma circleVal_eq_neg_two_iff {q : ℕ} (hq : 5 ≤ q) {p : Fin ((q - 1) / 2) × Bool} :
    circleVal q p = -2 ↔ p.1.1 = 1 ∧ p.2 = false := by
  rw [show (-2 : ZMod q) = circleVal q (⟨1, by omega⟩, false) by simp [circleVal_def],
    circleVal_eq_iff (by omega), Prod.ext_iff, Fin.ext_iff]

private lemma circleVal_eq_three_iff {q : ℕ} (hq : 7 ≤ q) {p : Fin ((q - 1) / 2) × Bool} :
    circleVal q p = 3 ↔ p.1.1 = 2 ∧ p.2 = true := by
  rw [show (3 : ZMod q) = circleVal q (⟨2, by omega⟩, true) by simp [circleVal_def],
    circleVal_eq_iff (by omega), Prod.ext_iff, Fin.ext_iff]

private lemma card_fin_ne_two {m : ℕ} {i j : Fin m} (hij : i < j) :
    Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j} = m - 2 := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun r : Fin m ↦ r ≠ i ∧ r ≠ j) =
      Finset.univ \ {i, j} by ext; simp [not_or],
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hij.ne]

private lemma card_fin_ne_three {m : ℕ} {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j ∧ r ≠ k} = m - 3 := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun r : Fin m ↦ r ≠ i ∧ r ≠ j ∧ r ≠ k) =
      Finset.univ \ {i, j, k} by ext; simp [not_or],
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]

private lemma card_subtype_filter_fin {m : ℕ} {S : Fin m → Prop} [DecidablePred S]
    (P Q : Fin m → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ r : Fin m, (P r ∧ S r) ↔ Q r) :
    (Finset.univ.filter fun a : {s : Fin m // S s} ↦ P a.1).card =
      (Finset.univ.filter Q).card :=
  Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h a.1).mp ⟨(Finset.mem_filter.mp ha).2, a.2⟩⟩)
    (fun _ _ _ _ e ↦ Subtype.ext e)
    (fun r hr ↦ let ⟨hP, hS⟩ := (h r).mpr (Finset.mem_filter.mp hr).2
      ⟨⟨r, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩)

private lemma card_fin_gt_erase {m : ℕ} {a b : Fin m} (hab : a < b) :
    (Finset.univ.filter fun r : Fin m ↦ a < r ∧ r ≠ b).card = m - (a.1 + 2) := by
  rw [show (Finset.univ.filter fun r : Fin m ↦ a < r ∧ r ≠ b) =
      (Finset.univ.filter (a < ·)).erase b by ext; simp [and_comm],
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩), card_fin_gt]; omega

private lemma card_fin_Ioo_erase {m : ℕ} {i j k : Fin m} (hij : i < j) (hjk : j < k) :
    (Finset.univ.filter fun r : Fin m ↦ (i < r ∧ r < k) ∧ r ≠ j).card = k.1 - i.1 - 2 := by
  rw [show (Finset.univ.filter fun r : Fin m ↦ (i < r ∧ r < k) ∧ r ≠ j) =
      (Finset.univ.filter fun r ↦ i < r ∧ r < k).erase j by ext; simp [and_comm],
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk⟩),
    card_fin_Ioo]; omega

private lemma prod_eq_pow {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ S, f a = c) : ∏ a ∈ S, f a = c ^ S.card :=
  (Finset.prod_congr rfl h).trans (Finset.prod_const c)

private lemma prod_beta_cut {m : ℕ} {i j : Fin m} (hij : i < j) (F : Bool → ℕ) :
    (∏ a : {s : Fin m // s ≠ i ∧ s ≠ j}, F (decide (i < a.1))) =
      F false ^ i.1 * F true ^ (m - (i.1 + 2)) := by
  have hij' : i.1 < j.1 := hij
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a ↦ i < a.1),
    prod_eq_pow _ _ (F true) fun _ h ↦ by simp [(Finset.mem_filter.mp h).2],
    prod_eq_pow _ _ (F false) fun _ h ↦ by simp [(Finset.mem_filter.mp h).2],
    card_subtype_filter_fin (i < ·) (fun r ↦ i < r ∧ r ≠ j)
      (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
    card_subtype_filter_fin (¬ i < ·) (· < i)
      (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
    card_fin_gt_erase hij, card_fin_lt, mul_comm]

private lemma prod_beta'_two_cuts {m : ℕ} {i j k : Fin m} (hij : i < j) (hki : k ≠ i)
    (hkj : k ≠ j) (F : Bool → Bool → ℕ) :
    (∏ a : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k}, F (decide (i < a.1)) (decide (k < a.1))) =
      if k < i then
        F false false ^ k.1 * F false true ^ (i.1 - 1 - k.1) * F true true ^ (m - (i.1 + 2))
      else if k < j then
        F false false ^ i.1 * F true false ^ (k.1 - i.1 - 1) * F true true ^ (m - (k.1 + 2))
      else
        F false false ^ i.1 * F true false ^ (k.1 - i.1 - 2) * F true true ^ (m - (k.1 + 1)) := by
  have hij' : i.1 < j.1 := hij
  have hki' : k.1 ≠ i.1 := fun e ↦ hki (Fin.ext e); have hkj' : k.1 ≠ j.1 := fun e ↦ hkj (Fin.ext e)
  let β' := {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k}
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : β' ↦ i < a.1)]
  by_cases hlti : k < i
  · have hlti' : k.1 < i.1 := hlti; simp only [hlti, ↓reduceIte]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun a : β' ↦ ¬ i < a.1))
        (fun a : β' ↦ k < a.1), Finset.filter_filter, Finset.filter_filter,
      prod_eq_pow _ _ (F true true) fun a h ↦ by
        have ha := (Finset.mem_filter.mp h).2; simp [ha, lt_trans hlti ha],
      prod_eq_pow _ _ (F false true) fun a h ↦ by
        have ha := (Finset.mem_filter.mp h).2; simp [ha.1, ha.2],
      prod_eq_pow _ _ (F false false) fun a h ↦ by
        have ha := (Finset.mem_filter.mp h).2; simp [ha.1, ha.2],
      card_subtype_filter_fin (i < ·) (fun r ↦ i < r ∧ r ≠ j)
        (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
      card_subtype_filter_fin (fun r ↦ ¬ i < r ∧ k < r) (fun r ↦ k < r ∧ r < i)
        (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
      card_subtype_filter_fin (fun r ↦ ¬ i < r ∧ ¬ k < r) (· < k)
        (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
      card_fin_gt_erase hij, card_fin_Ioo, card_fin_lt,
      show i.1 - k.1 - 1 = i.1 - 1 - k.1 by omega]; ring
  · simp only [hlti, ↓reduceIte]
    have hik : i < k := lt_of_le_of_ne (not_lt.mp hlti) hki.symm; have hik' : i.1 < k.1 := hik
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun a : β' ↦ i < a.1))
        (fun a : β' ↦ k < a.1), Finset.filter_filter, Finset.filter_filter,
      prod_eq_pow _ _ (F true true) fun a h ↦ by
        have ha := (Finset.mem_filter.mp h).2; simp [ha.1, ha.2],
      prod_eq_pow _ _ (F true false) fun a h ↦ by
        have ha := (Finset.mem_filter.mp h).2; simp [ha.1, ha.2],
      prod_eq_pow _ _ (F false false) fun a h ↦ by
        have ha := (Finset.mem_filter.mp h).2; have hnk : ¬ k < a.1 := fun hk ↦ ha (lt_trans hik hk)
        simp [ha, hnk],
      card_subtype_filter_fin (¬ i < ·) (· < i)
        (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega), card_fin_lt]
    split_ifs with hltj
    · have hltj' : k.1 < j.1 := hltj
      rw [card_subtype_filter_fin (fun r ↦ i < r ∧ k < r) (fun r ↦ k < r ∧ r ≠ j)
          (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
        card_subtype_filter_fin (fun r ↦ i < r ∧ ¬ k < r) (fun r ↦ i < r ∧ r < k)
          (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
        card_fin_gt_erase hltj, card_fin_Ioo]; ring
    · have hjk : j < k := lt_of_le_of_ne (not_lt.mp hltj) hkj.symm; have hjk' : j.1 < k.1 := hjk
      rw [card_subtype_filter_fin (fun r ↦ i < r ∧ k < r) (k < ·)
          (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
        card_subtype_filter_fin (fun r ↦ i < r ∧ ¬ k < r) (fun r ↦ (i < r ∧ r < k) ∧ r ≠ j)
          (fun _ ↦ by simp only [Fin.lt_def, Fin.ext_iff, ne_eq]; omega),
        card_fin_gt, card_fin_Ioo_erase hij hjk]; ring

private lemma sum_filter_range_bij {m : ℕ} (S : Finset (Fin m)) (a len : ℕ)
    (hbound : a + len ≤ m) (f g : Fin m → ℕ) (hfg : ∀ k ∈ S, f k = g k)
    (hS : ∀ k : Fin m, k ∈ S ↔ a ≤ k.1 ∧ k.1 < a + len) :
    ∑ k ∈ S, f k = ∑ r : Fin len, g ⟨a + r.1, by have := r.2; omega⟩ :=
  (Finset.sum_congr rfl hfg).trans <|
    Finset.sum_bij (fun k hk ↦ ⟨k.1 - a, by have := (hS k).1 hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x hx y hy h ↦ Fin.ext (by
        have := (hS x).1 hx; have := (hS y).1 hy; have := Fin.mk.inj h; omega))
      (fun r _ ↦ ⟨⟨a + r.1, by have := r.2; omega⟩,
        (hS _).2 ⟨by dsimp only; omega, by dsimp only; have := r.2; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun k hk ↦ by have := (hS k).1 hk; congr 1; exact Fin.ext (by dsimp only; omega))

private lemma sum_flat_even_geom (B T m : ℕ) {i j : Fin m} (hij : i < j) :
    T ^ (m - (i.1 + 2)) * B ^ i.1 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k ≠ i ∧ k ≠ j),
        (if k < i then (B + 1) ^ k.1 * B ^ (i.1 - 1 - k.1) * T ^ (m - (i.1 + 2))
        else if k < j then (B + 1) ^ i.1 * (T + 1) ^ (k.1 - i.1 - 1) * T ^ (m - (k.1 + 2))
        else (B + 1) ^ i.1 * (T + 1) ^ (k.1 - i.1 - 2) * T ^ (m - (k.1 + 1))) =
      (B + 1) ^ i.1 * (T + 1) ^ (m - (i.1 + 2)) := by
  have hij' : i.1 < j.1 := hij; have hj' : j.1 < m := j.2
  set U := Finset.univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j
  let fn : Fin m → ℕ := fun k ↦
    if k < i then (B + 1) ^ k.1 * B ^ (i.1 - 1 - k.1) * T ^ (m - (i.1 + 2))
    else if k < j then (B + 1) ^ i.1 * (T + 1) ^ (k.1 - i.1 - 1) * T ^ (m - (k.1 + 2))
    else (B + 1) ^ i.1 * (T + 1) ^ (k.1 - i.1 - 2) * T ^ (m - (k.1 + 1))
  change T ^ (m - (i.1 + 2)) * B ^ i.1 + ∑ k ∈ U, fn k = _
  rw [← Finset.sum_filter_add_sum_filter_not U (· < i),
    ← Finset.sum_filter_add_sum_filter_not (U.filter (¬ · < i)) (· < j),
    ← add_assoc, ← add_assoc]
  have hS1 : ∑ k ∈ U.filter (· < i), fn k =
      T ^ (m - (i.1 + 2)) * ∑ r : Fin i.1, (B + 1) ^ r.1 * B ^ (i.1 - 1 - r.1) := by
    rw [sum_filter_range_bij (U.filter (· < i)) 0 i.1 (by omega) fn
        (fun k ↦ T ^ (m - (i.1 + 2)) * ((B + 1) ^ k.1 * B ^ (i.1 - 1 - k.1)))
        (fun k hk ↦ by simp [fn, (Finset.mem_filter.mp hk).2]; ring)
        (fun k ↦ by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega),
      ← Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by dsimp only; rw [zero_add]
  have hS2 : ∑ k ∈ (U.filter (¬ · < i)).filter (· < j), fn k =
      (B + 1) ^ i.1 * T ^ (m - (j.1 + 1)) *
        ∑ r : Fin (j.1 - i.1 - 1), (T + 1) ^ r.1 * T ^ (j.1 - i.1 - 1 - 1 - r.1) := by
    rw [sum_filter_range_bij ((U.filter (¬ · < i)).filter (· < j)) (i.1 + 1) (j.1 - i.1 - 1)
        (by omega) fn
        (fun k ↦ (B + 1) ^ i.1 * (T + 1) ^ (k.1 - i.1 - 1) * T ^ (m - (k.1 + 2)))
        (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_filter] at hk; simp [fn, hk.1.2, hk.2])
        (fun k ↦ by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          constructor <;> intro h <;> omega),
      Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; have := r.2; dsimp only
    rw [show i.1 + 1 + r.1 - i.1 - 1 = r.1 by omega,
      show m - (i.1 + 1 + r.1 + 2) = (m - (j.1 + 1)) + (j.1 - i.1 - 1 - 1 - r.1) by omega,
      pow_add]; ring
  have hS3 : ∑ k ∈ (U.filter (¬ · < i)).filter (¬ · < j), fn k =
      (B + 1) ^ i.1 * (T + 1) ^ (j.1 - i.1 - 1) *
        ∑ r : Fin (m - (j.1 + 1)), (T + 1) ^ r.1 * T ^ (m - (j.1 + 1) - 1 - r.1) := by
    rw [sum_filter_range_bij ((U.filter (¬ · < i)).filter (¬ · < j)) (j.1 + 1) (m - (j.1 + 1))
        (by omega) fn
        (fun k ↦ (B + 1) ^ i.1 * (T + 1) ^ (k.1 - i.1 - 2) * T ^ (m - (k.1 + 1)))
        (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_filter] at hk; simp [fn, hk.1.2, hk.2])
        (fun k ↦ by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          have := k.2; constructor <;> intro h <;> omega),
      Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only
    rw [show m - (j.1 + 1 + r.1 + 1) = m - (j.1 + 1) - 1 - r.1 by omega,
      show j.1 + 1 + r.1 - i.1 - 2 = (j.1 - i.1 - 1) + r.1 by omega, pow_add]; ring
  rw [hS1, hS2, hS3, ← mul_add, add_comm (B ^ i.1), sum_geom_step B i.1,
    show m - (i.1 + 2) = (m - (j.1 + 1)) + (j.1 - i.1 - 1) by omega, pow_add,
    show T ^ (m - (j.1 + 1)) * T ^ (j.1 - i.1 - 1) * (B + 1) ^ i.1 =
      (B + 1) ^ i.1 * T ^ (m - (j.1 + 1)) * T ^ (j.1 - i.1 - 1) by ring,
    ← mul_add, add_comm (T ^ (j.1 - i.1 - 1)), sum_geom_step T (j.1 - i.1 - 1),
    show (B + 1) ^ i.1 * T ^ (m - (j.1 + 1)) * (T + 1) ^ (j.1 - i.1 - 1) =
      (B + 1) ^ i.1 * (T + 1) ^ (j.1 - i.1 - 1) * T ^ (m - (j.1 + 1)) by ring,
    ← mul_add, add_comm (T ^ (m - (j.1 + 1))), sum_geom_step T (m - (j.1 + 1)), mul_assoc,
    ← pow_add, show (j.1 - i.1 - 1) + (m - (j.1 + 1)) = m - (i.1 + 2) by omega,
    show (m - (j.1 + 1)) + (j.1 - i.1 - 1) = m - (i.1 + 2) by omega]

/-! ### 2. Shared Type D circle, column-shift, box, and flat-restriction bridges -/

private lemma add_lt_of_lt_sub_le {a b d : ℕ} (ha : a < b - d) : a + d < b := by omega

private def IsTypeDValid (γ : Type*) [LinearOrder γ] {q : ℕ} (y : γ → ZMod q) : Prop :=
  (∀ a, 2 * y a ≠ 0) ∧
  ∀ a b : γ, a < b → y a - y b ≠ 0 ∧ y a - y b ≠ 1 ∧ y a + y b ≠ 0 ∧ y a + y b ≠ 1

private def halfModAvoid {m q : ℕ} (k a : Fin m) (z : ZMod q) : Prop :=
  (a < k → z - halfMod q ≠ 0 ∧ z - halfMod q ≠ 1 ∧ z + halfMod q ≠ 0 ∧ z + halfMod q ≠ 1) ∧
  (k < a → halfMod q - z ≠ 0 ∧ halfMod q - z ≠ 1 ∧ halfMod q + z ≠ 0 ∧ halfMod q + z ≠ 1)

private def colShiftDownEquiv {α : Type*} [LinearOrder α] {M d : ℕ} (hd : d ≤ M) :
    {f : α → Fin M × Bool // IsValidColConfig M f ∧ ∀ a, d ≤ (f a).1.1} ≃
      {g : α → Fin (M - d) × Bool // IsValidColConfig (M - d) g} where
  toFun f :=
    ⟨fun a ↦ (⟨(f.1 a).1.1 - d, by have := (f.1 a).1.2; have := f.2.2 a; omega⟩, (f.1 a).2), by
      have ⟨h1, h2, h3, h4⟩ := (isValidColConfig_def M f.1).mp f.2.1; rw [isValidColConfig_def]
      refine ⟨fun a b hab heq ↦ h1 a b hab (Fin.ext ?_), fun a b ha hb heq ↦ h2 a b ha hb ?_,
        fun a b hab ha hb heq ↦ h3 a b hab ha hb ?_, fun a b hab ha hb heq ↦ h4 a b hab ha hb ?_⟩
      · have hv := congrArg Fin.val heq; dsimp only at hv
        have := f.2.2 a; have := f.2.2 b; omega
      all_goals (dsimp only at heq; have := f.2.2 a; have := f.2.2 b; omega)⟩
  invFun g :=
    ⟨fun a ↦ (⟨(g.1 a).1.1 + d, by have := (g.1 a).1.2; omega⟩, (g.1 a).2), by
      have ⟨h1, h2, h3, h4⟩ := (isValidColConfig_def (M - d) g.1).mp g.2
      refine ⟨(isValidColConfig_def M _).mpr ⟨fun a b hab heq ↦ h1 a b hab (Fin.ext ?_),
        fun a b ha hb heq ↦ h2 a b ha hb ?_, fun a b hab ha hb heq ↦ h3 a b hab ha hb ?_,
        fun a b hab ha hb heq ↦ h4 a b hab ha hb ?_⟩, fun a ↦ by dsimp only; omega⟩
      · have hv := congrArg Fin.val heq; dsimp only at hv; omega
      all_goals (dsimp only at heq; omega)⟩
  left_inv f := Subtype.ext (funext fun a ↦ Prod.ext
    (Fin.ext (by dsimp only; have := f.2.2 a; omega)) rfl)
  right_inv g := Subtype.ext (funext fun a ↦ Prod.ext (Fin.ext (by dsimp only; omega)) rfl)

private noncomputable def typeDCircleEquiv (γ : Type*) [LinearOrder γ] {q : ℕ} (hq : 2 ≤ q) :
    {y : γ → ZMod q // IsTypeDValid γ y} ≃
      {f : γ → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} where
  toFun := fun ⟨y, h2, hpair⟩ ↦
    let f : γ → Fin ((q - 1) / 2) × Bool := fun a ↦ (circleEquiv q (by omega)).symm ⟨y a, h2 a⟩
    have hcf : ∀ a, circleVal q (f a) = y a := fun a ↦ by
      dsimp only [f]; rw [← circleEquiv_apply q (by omega)]
      exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply ⟨y a, h2 a⟩)
    ⟨f, (isValidColConfig_iff_circleVal hq f).mpr ⟨fun a b hab ↦ by
        rw [hcf a, hcf b]
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · exact ⟨sub_ne_zero.mp (hpair a b hlt).1, (hpair a b hlt).2.2.1, (hpair a b hlt).2.2.2⟩
        · exact ⟨(sub_ne_zero.mp (hpair b a hlt).1).symm,
            by rw [add_comm]; exact (hpair b a hlt).2.2.1,
            by rw [add_comm]; exact (hpair b a hlt).2.2.2⟩,
      fun a b hab ↦ by rw [hcf a, hcf b]; exact (hpair a b hab).2.1⟩⟩
  invFun := fun ⟨f, hf⟩ ↦
    have ⟨hpair, hlt⟩ := (isValidColConfig_iff_circleVal hq f).mp hf
    ⟨fun a ↦ circleVal q (f a), fun a ↦ two_mul_circleVal_ne_zero (by omega) (f a),
      fun a b hab ↦ ⟨sub_ne_zero.mpr (hpair a b hab.ne).1, hlt a b hab,
        (hpair a b hab.ne).2.1, (hpair a b hab.ne).2.2⟩⟩
  left_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| funext fun a ↦ by
    dsimp only; rw [← circleEquiv_apply q (by omega)]
    exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply ⟨y a, _⟩)
  right_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun a ↦ by
    dsimp only; apply (circleEquiv q (by omega)).injective
    rw [Equiv.apply_symm_apply]; exact Subtype.ext (circleEquiv_apply q (by omega) (f a)).symm

private noncomputable def typeDBoxEquiv (γ : Type*) [Fintype γ] [LinearOrder γ]
    {q d : ℕ} (hq : 2 ≤ q) (hd : d ≤ (q - 1) / 2) (hL : Fintype.card γ ≤ (q - 1) / 2 - d)
    (P : (γ → ZMod q) → Prop) (Q : (γ → Fin ((q - 1) / 2) × Bool) → Prop)
    (R : (γ → Fin ((q - 1) / 2 - d - Fintype.card γ + 1) × Bool) → Prop)
    (hPQ : ∀ f : γ → Fin ((q - 1) / 2) × Bool, IsValidColConfig ((q - 1) / 2) f →
      (P (fun a ↦ circleVal q (f a)) ↔ (∀ a, d ≤ (f a).1.1) ∧ Q f))
    (hQR : ∀ box : γ → Fin ((q - 1) / 2 - d - Fintype.card γ + 1) × Bool,
      Q (fun a ↦ (⟨((boxEquiv hL box).1 a).1.1 + d,
          add_lt_of_lt_sub_le ((boxEquiv hL box).1 a).1.2⟩, ((boxEquiv hL box).1 a).2)) ↔ R box) :
    {y : {y : γ → ZMod q // IsTypeDValid γ y} // P y.1} ≃
      {box : γ → Fin ((q - 1) / 2 - d - Fintype.card γ + 1) × Bool // R box} :=
  let e1 := ((typeDCircleEquiv γ hq).symm.subtypeEquiv fun f ↦ (hPQ f.1 f.2).symm).symm
  let e12 : {f : {f : γ → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, d ≤ (f.1 a).1.1) ∧ Q f.1} ≃
      {f : {f : γ → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧ ∀ a, d ≤ (f a).1.1} // Q f.1} :=
    ⟨fun ⟨⟨f, hf⟩, hd', hQ⟩ ↦ ⟨⟨f, hf, hd'⟩, hQ⟩, fun ⟨⟨f, hf, hd'⟩, hQ⟩ ↦ ⟨⟨f, hf⟩, hd', hQ⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e2 : {f : {f : γ → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧ ∀ a, d ≤ (f a).1.1} // Q f.1} ≃
      {g : {g : γ → Fin ((q - 1) / 2 - d) × Bool // IsValidColConfig ((q - 1) / 2 - d) g} //
        Q fun a ↦ (⟨(g.1 a).1.1 + d, add_lt_of_lt_sub_le (g.1 a).1.2⟩, (g.1 a).2)} :=
    ((colShiftDownEquiv hd).symm.subtypeEquiv fun _ ↦ Iff.rfl).symm
  ((e1.trans e12).trans e2).trans
    ((boxEquiv hL).subtypeEquiv (p := R) fun box ↦ (hQR box).symm).symm

private lemma halfMod_pair_circleVal_iff {m q : ℕ} {i j k : Fin m} (he : Even q) (hq : 4 ≤ q)
    (f : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k} → Fin ((q - 1) / 2) × Bool) :
    (∀ a : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k}, halfModAvoid k a.1 (circleVal q (f a))) ↔
    (∀ a : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k},
      ¬ ((f a).1.1 = (q - 1) / 2 - 1 ∧ (f a).2 = false)) ∧
    (∀ a : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k}, k < a.1 →
      ¬ ((f a).1.1 = (q - 1) / 2 - 1 ∧ (f a).2 = true)) := by
  have hcol : ∀ p : Fin ((q - 1) / 2) × Bool,
      p.1.1 + 1 = (q - 1) / 2 ↔ p.1.1 = (q - 1) / 2 - 1 := fun p ↦ by
    have := p.1.2; rcases he with ⟨t, rfl⟩; omega
  have hadd : ∀ p, halfMod q + circleVal q p = 1 ↔ p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = false :=
    fun p ↦ by rw [halfMod_def, halfMod_add_circleVal_eq_one_iff he hq, hcol]
  have hsub : ∀ p, halfMod q - circleVal q p = 1 ↔ p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = true :=
    fun p ↦ by rw [halfMod_def, halfMod_sub_circleVal_eq_one_iff he hq, hcol]
  have hsub' : ∀ p, circleVal q p - halfMod q = 1 ↔ p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = false :=
    fun p ↦ by rw [halfMod_def, circleVal_sub_halfMod_eq_one_iff he hq, hcol]
  refine ⟨fun h ↦ ⟨fun a hp ↦ ?_, fun a hka hp ↦ ?_⟩, fun ⟨hnoF, hnoT⟩ a ↦ ?_⟩
  · rcases lt_or_gt_of_ne a.2.2.2 with hlt | hlt
    · exact (h a).1 hlt |>.2.2.2 (by rw [add_comm]; exact (hadd (f a)).mpr hp)
    · exact (h a).2 hlt |>.2.2.2 ((hadd (f a)).mpr hp)
  · exact (h a).2 hka |>.2.1 ((hsub (f a)).mpr hp)
  · refine ⟨fun _ ↦ ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _).symm,
        fun h1 ↦ hnoF a ((hsub' (f a)).mp h1),
        by rw [add_comm]; exact halfMod_add_circleVal_ne_zero he (by omega) _,
        fun h1 ↦ hnoF a ((hadd (f a)).mp (by rwa [add_comm]))⟩,
      fun hka ↦ ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _),
        fun h1 ↦ hnoT a hka ((hsub (f a)).mp h1),
        halfMod_add_circleVal_ne_zero he (by omega) _,
        fun h1 ↦ hnoF a ((hadd (f a)).mp h1)⟩⟩

private def flatBetaSet {m q : ℕ} (i j : Fin m) (xi : ZMod q)
    (P : Fin m → ZMod q → Prop) : Set (Fin m → ZMod q) :=
  {x | x i = xi ∧ x j = -1 ∧
    (∀ a : {s : Fin m // s ≠ i ∧ s ≠ j}, x a.1 ≠ 0 ∧ P a.1 (x a.1)) ∧
    (∀ a b : {s : Fin m // s ≠ i ∧ s ≠ j}, a < b →
      x a.1 - x b.1 ≠ 0 ∧ x a.1 - x b.1 ≠ 1 ∧ x a.1 + x b.1 ≠ 0 ∧ x a.1 + x b.1 ≠ 1)}

private lemma natCard_flatBetaSet_two {q : ℕ} {i j : Fin 2} (hij : i < j)
    (xi : ZMod q) (P : Fin 2 → ZMod q → Prop) : Nat.card (flatBetaSet i j xi P) = 1 := by
  have hem : IsEmpty {s : Fin 2 // s ≠ i ∧ s ≠ j} := ⟨fun ⟨s, hsi, hsj⟩ ↦ hsi (Fin.ext (by
    have := s.2; have := i.2; have := j.2; have : i.1 < j.1 := hij
    have : s.1 ≠ j.1 := fun e ↦ hsj (Fin.ext e); omega))⟩
  have huniq : flatBetaSet i j xi P = {fun r ↦ if r = i then xi else -1} := by
    ext x; refine ⟨fun hx ↦ funext fun r ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hri : r = i; · simp [hri, hx.1]
      have hrj : r = j := Fin.ext (by
        have := r.2; have := i.2; have := j.2; have : i.1 < j.1 := hij
        have : r.1 ≠ i.1 := fun e ↦ hri (Fin.ext e); omega)
      simp [hrj, hij.ne', hx.2.1]
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨by simp, by simp [hij.ne'], fun a ↦ IsEmpty.elim hem a, fun a ↦ IsEmpty.elim hem a⟩
  rw [huniq, Nat.card_coe_set_eq, Set.ncard_singleton]

private def flatBetaNoHalfModEquiv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (xi : ZMod q) (P : Fin m → ZMod q → Prop) :
    {x : Fin m → ZMod q // x ∈ flatBetaSet i j xi P ∧
        ∀ a : {s : Fin m // s ≠ i ∧ s ≠ j}, 2 * x a.1 ≠ 0} ≃
      {y : {y : {s : Fin m // s ≠ i ∧ s ≠ j} → ZMod q // IsTypeDValid _ y} //
        ∀ a : {s : Fin m // s ≠ i ∧ s ≠ j}, P a.1 (y.1 a)} where
  toFun := fun ⟨x, hx, h2⟩ ↦ ⟨⟨fun a ↦ x a.1, h2, hx.2.2.2⟩, fun a ↦ (hx.2.2.1 a).2⟩
  invFun := fun ⟨⟨y, h2, hpair⟩, hy⟩ ↦
    let x : Fin m → ZMod q := fun r ↦
      if h1 : r = i then xi else if h2 : r = j then -1 else y ⟨r, h1, h2⟩
    ⟨x, ⟨by simp [x], by simp [x, hij.ne'], fun a ↦ by
        rw [show x a.1 = y a by simp [x, a.2.1, a.2.2]]
        exact ⟨fun h0 ↦ h2 a (by rw [h0, mul_zero]), hy a⟩,
      fun a b hab ↦ by
        simp only [x, a.2.1, a.2.2, b.2.1, b.2.2, ↓reduceDIte]; exact hpair a b hab⟩,
      fun a ↦ by simp only [x, a.2.1, a.2.2, ↓reduceDIte]; exact h2 a⟩
  left_inv := fun ⟨x, hx, _⟩ ↦ Subtype.ext <| funext fun r ↦ by
    dsimp only; split_ifs with h1 h2
    · exact h1 ▸ hx.1.symm
    · exact h2 ▸ hx.2.1.symm
    · rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦
    Subtype.ext <| Subtype.ext <| funext fun a ↦ by simp [a.2.1, a.2.2]

private def flatBetaAtHalfModEquiv {m q : ℕ} {i j k : Fin m} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 ≤ q) (he : Even q)
    (xi : ZMod q) (P : Fin m → ZMod q → Prop) (hPk0 : halfMod q ≠ 0) (hPk : P k (halfMod q)) :
    {x : Fin m → ZMod q // x ∈ flatBetaSet i j xi P ∧ x k = halfMod q} ≃
      {y : {y : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k} → ZMod q // IsTypeDValid _ y} //
        (∀ a : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k}, P a.1 (y.1 a)) ∧
        ∀ a : {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k}, halfModAvoid k a.1 (y.1 a)} where
  toFun := fun ⟨x, hx, hxk⟩ ↦
    let k0 : {s : Fin m // s ≠ i ∧ s ≠ j} := ⟨k, hki, hkj⟩
    ⟨⟨fun a ↦ x a.1, fun a h2 ↦ by
        rcases (two_mul_eq_zero_iff_even he hq).mp h2 with h0 | hh
        · exact (hx.2.2.1 ⟨a.1, a.2.1, a.2.2.1⟩).1 h0
        · rw [← halfMod_def] at hh; dsimp only at hh
          rcases lt_or_gt_of_ne a.2.2.2 with hlt | hlt
          · exact (hx.2.2.2 ⟨a.1, a.2.1, a.2.2.1⟩ k0 hlt).1 (by dsimp only; rw [hh, hxk, sub_self])
          · exact (hx.2.2.2 k0 ⟨a.1, a.2.1, a.2.2.1⟩ hlt).1 (by dsimp only; rw [hh, hxk, sub_self]),
      fun a b hab ↦ hx.2.2.2 ⟨a.1, a.2.1, a.2.2.1⟩ ⟨b.1, b.2.1, b.2.2.1⟩ hab⟩,
      fun a ↦ (hx.2.2.1 ⟨a.1, a.2.1, a.2.2.1⟩).2,
      fun a ↦ ⟨fun hlt ↦ hxk ▸ hx.2.2.2 ⟨a.1, a.2.1, a.2.2.1⟩ k0 hlt,
        fun hlt ↦ hxk ▸ hx.2.2.2 k0 ⟨a.1, a.2.1, a.2.2.1⟩ hlt⟩⟩
  invFun := fun ⟨⟨y, h2, hpair⟩, hy, hkpair⟩ ↦
    let x : Fin m → ZMod q := fun r ↦
      if h1 : r = i then xi else if h2 : r = j then -1 else if h3 : r = k then halfMod q
      else y ⟨r, h1, h2, h3⟩
    have hx_at : ∀ r h1 h2 h3, x r = y ⟨r, h1, h2, h3⟩ := fun _ h1 h2 h3 ↦ by simp [x, h1, h2, h3]
    have hxk : x k = halfMod q := by simp [x, hki, hkj]
    ⟨x, ⟨by simp [x], by simp [x, hij.ne'], fun a ↦ by
        by_cases hak : a.1 = k
        · rw [hak, hxk]; exact ⟨hPk0, hak ▸ hPk⟩
        · rw [hx_at a.1 a.2.1 a.2.2 hak]
          exact ⟨fun h0 ↦ h2 _ (by rw [h0, mul_zero]), hy ⟨a.1, a.2.1, a.2.2, hak⟩⟩,
      fun a b hab ↦ by
        by_cases hak : a.1 = k <;> by_cases hbk : b.1 = k
        · exact (hab.ne (Subtype.ext (hak.trans hbk.symm))).elim
        · rw [hak, hxk, hx_at b.1 b.2.1 b.2.2 hbk]; exact (hkpair _).2 (hak ▸ hab)
        · rw [hx_at a.1 a.2.1 a.2.2 hak, hbk, hxk]; exact (hkpair _).1 (hbk ▸ hab)
        · rw [hx_at a.1 a.2.1 a.2.2 hak, hx_at b.1 b.2.1 b.2.2 hbk]; exact hpair _ _ hab⟩, hxk⟩
  left_inv := fun ⟨x, hx, hxk⟩ ↦ Subtype.ext <| funext fun r ↦ by
    dsimp only; split_ifs with h1 h2 h3
    · exact h1 ▸ hx.1.symm
    · exact h2 ▸ hx.2.1.symm
    · exact h3 ▸ hxk.symm
    · rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦
    Subtype.ext <| Subtype.ext <| funext fun a ↦ by simp [a.2.1, a.2.2.1, a.2.2.2]

private lemma natCard_flatBetaSet_odd {m q : ℕ} (i j : Fin m) (ho : Odd q)
    (xi : ZMod q) (P : Fin m → ZMod q → Prop) :
    Nat.card (flatBetaSet i j xi P) =
      Nat.card {x : Fin m → ZMod q // x ∈ flatBetaSet i j xi P ∧
        ∀ a : {s : Fin m // s ≠ i ∧ s ≠ j}, 2 * x a.1 ≠ 0} :=
  Nat.card_congr
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx, fun a h2 ↦ (hx.2.2.1 a).1 ((two_mul_eq_zero_iff_odd ho).mp h2)⟩,
      fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma natCard_flatBetaSet_even {m q : ℕ} (i j : Fin m) (hq : 4 ≤ q) (he : Even q)
    (xi : ZMod q) (hxi : xi ≠ halfMod q) (P : Fin m → ZMod q → Prop) :
    Nat.card (flatBetaSet i j xi P) =
      Nat.card {x : Fin m → ZMod q // x ∈ flatBetaSet i j xi P ∧
        ∀ a : {s : Fin m // s ≠ i ∧ s ≠ j}, 2 * x a.1 ≠ 0} +
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k ≠ i ∧ k ≠ j),
        Nat.card {x : Fin m → ZMod q // x ∈ flatBetaSet i j xi P ∧ x k = halfMod q} := by
  rw [natCard_split_halfMod (by omega) (flatBetaSet i j xi P)
    (Finset.univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j)
    (fun x hx r hr s hs hrx hsx ↦ by
      by_contra hne
      have hr' := Finset.mem_filter.mp hr; have hs' := Finset.mem_filter.mp hs
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hx.2.2.2 ⟨r, hr'.2⟩ ⟨s, hs'.2⟩ hlt).1 (by rw [hrx, hsx, sub_self])
      · exact (hx.2.2.2 ⟨s, hs'.2⟩ ⟨r, hr'.2⟩ hlt).1 (by rw [hrx, hsx, sub_self]))
    (fun x hx r hrx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun hri ↦ hxi (hx.1.symm.trans (hri ▸ hrx)),
      fun hrj ↦ halfMod_ne_neg_one he hq (hrx.symm.trans (hrj ▸ hx.2.1))⟩)]
  congr 1
  refine Nat.card_congr
    ⟨fun ⟨x, hx, hnh⟩ ↦ ⟨x, hx, fun a h2 ↦ by
        have h2' := (two_mul_eq_zero_iff_even he (by omega)).mp h2
        rw [← halfMod_def] at h2'; exact h2'.elim (hx.2.2.1 a).1 (hnh a.1)⟩,
      fun ⟨x, hx, h2⟩ ↦ ⟨x, hx, fun r hr ↦ by
        by_cases hri : r = i; · exact hxi (hx.1.symm.trans (hri ▸ hr))
        by_cases hrj : r = j; · exact halfMod_ne_neg_one he hq (hr.symm.trans (hrj ▸ hx.2.1))
        exact h2 ⟨r, hri, hrj⟩ (by
          rw [hr, halfMod_def]; exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma mem_flatBeta_general_iff {m q : ℕ} {i j : Fin m} (hij : i < j)
    (skipDiff : Bool) (xi : ZMod q) (hxi01 : xi ≠ 0 ∧ xi ≠ 1) (hq : 5 ≤ q)
    (hij_pair : if skipDiff then xi + (-1) ≠ 0 ∧ xi + (-1) ≠ 1 else xi - (-1) ≠ 0 ∧ xi - (-1) ≠ 1)
    (P : Fin m → ZMod q → Prop)
    (hP : ∀ r z, r ≠ i → r ≠ j →
      ((z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ z ≠ 2 ∧ z ≠ xi ∧ z ≠ -xi ∧ z ≠ 1 - xi ∧
        (r < i → z ≠ xi + 1) ∧ (i < r → z ≠ xi - 1) ∧ (j < r → z ≠ -2)) ↔ (z ≠ 0 ∧ P r z)))
    (x : Fin m → ZMod q) :
    (x i = xi ∧ x j = -1 ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ s t : Fin m, s < t → (skipDiff = false ∨ (s, t) ≠ (i, j)) →
        x s - x t ≠ 0 ∧ x s - x t ≠ 1) ∧
      (∀ s t : Fin m, s < t → (skipDiff = true ∨ (s, t) ≠ (i, j)) →
        x s + x t ≠ 0 ∧ x s + x t ≠ 1)) ↔
      x ∈ flatBetaSet i j xi P := by
  have hneg1 := (zmod_small_ne hq).1
  constructor
  · rintro ⟨hxi, hxj, hc, hdiff, hsum⟩
    have hru : ∀ r u, r ≠ u → (r, u) ≠ (i, j) → (u, r) ≠ (i, j) →
        x r - x u ≠ 0 ∧ x r + x u ≠ 0 ∧ x r + x u ≠ 1 := fun r u hne h1 h2 ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨(hdiff r u h (Or.inr h1)).1, hsum r u h (Or.inr h1)⟩)
        fun h ↦ ⟨fun e ↦ (hdiff u r h (Or.inr h2)).1 (by rw [← neg_sub, e, neg_zero]),
          by rw [add_comm]; exact (hsum u r h (Or.inr h2)).1,
          by rw [add_comm]; exact (hsum u r h (Or.inr h2)).2⟩
    refine ⟨hxi, hxj, fun a ↦ by
        have hi := hru a.1 i a.2.1 (by simp [hij.ne]) (by simp [a.2.2])
        have hj := hru a.1 j a.2.2 (by simp [a.2.1]) (by simp [hij.ne'])
        exact (hP a.1 (x a.1) a.2.1 a.2.2).mp ⟨(hc a.1).1, (hc a.1).2,
          fun ha ↦ hj.1 (by rw [ha, hxj, sub_self]), fun ha ↦ hj.2.2 (by rw [ha, hxj]; ring),
          fun ha ↦ hi.1 (by rw [ha, hxi, sub_self]), fun ha ↦ hi.2.1 (by rw [ha, hxi]; ring),
          fun ha ↦ hi.2.2 (by rw [ha, hxi]; ring),
          fun hai ha ↦ (hdiff a.1 i hai (Or.inr (by simp [hij.ne]))).2 (by rw [ha, hxi]; ring),
          fun hia ha ↦ (hdiff i a.1 hia (Or.inr (by simp [a.2.2]))).2 (by rw [hxi, ha]; ring),
          fun hja ha ↦ (hdiff j a.1 hja (Or.inr (by simp [hij.ne']))).2 (by rw [hxj, ha]; ring)⟩,
      fun a b hab ↦
        have hne : (a.1, b.1) ≠ (i, j) := by simp [a.2.1]
        ⟨(hdiff a.1 b.1 hab (Or.inr hne)).1, (hdiff a.1 b.1 hab (Or.inr hne)).2,
         (hsum a.1 b.1 hab (Or.inr hne)).1, (hsum a.1 b.1 hab (Or.inr hne)).2⟩⟩
  · rintro ⟨hxi, hxj, hbeta, hpair⟩
    have hb' : ∀ r (hr1 : r ≠ i) (hr2 : r ≠ j),
        x r ≠ 0 ∧ x r ≠ 1 ∧ x r ≠ -1 ∧ x r ≠ 2 ∧ x r ≠ xi ∧ x r ≠ -xi ∧ x r ≠ 1 - xi ∧
          (r < i → x r ≠ xi + 1) ∧ (i < r → x r ≠ xi - 1) ∧ (j < r → x r ≠ -2) :=
      fun r hr1 hr2 ↦ (hP r (x r) hr1 hr2).mpr (hbeta ⟨r, hr1, hr2⟩)
    have hi_pair : ∀ r (hr1 : r ≠ i) (hr2 : r ≠ j),
        (r < i → x r - x i ≠ 0 ∧ x r - x i ≠ 1) ∧ (i < r → x i - x r ≠ 0 ∧ x i - x r ≠ 1) ∧
        (x i + x r ≠ 0 ∧ x i + x r ≠ 1) := fun r hr1 hr2 ↦ by
      rcases hb' r hr1 hr2 with ⟨_, _, _, _, hxi', hnxi, h1xi, hlti, hgti, _⟩
      exact ⟨fun hlt ↦ ⟨fun h ↦ hxi' ((sub_eq_zero.mp h).trans hxi),
          fun h ↦ hlti hlt (by rw [eq_add_of_sub_eq h, hxi, add_comm])⟩,
        fun hlt ↦ ⟨fun h ↦ hxi' ((sub_eq_zero.mp h).symm.trans hxi),
          fun h ↦ hgti hlt (by rw [show x r = x i - (x i - x r) by ring, h, hxi])⟩,
        ⟨fun h ↦ hnxi (by rw [eq_neg_of_add_eq_zero_right h, hxi]),
          fun h ↦ h1xi (by rw [show x r = (x i + x r) - x i by ring, h, hxi])⟩⟩
    have hj_pair : ∀ r (hr1 : r ≠ i) (hr2 : r ≠ j),
        (r < j → x r - x j ≠ 0 ∧ x r - x j ≠ 1) ∧ (j < r → x j - x r ≠ 0 ∧ x j - x r ≠ 1) ∧
        (x j + x r ≠ 0 ∧ x j + x r ≠ 1) := fun r hr1 hr2 ↦ by
      rcases hb' r hr1 hr2 with ⟨h0, h1, hm1, h2, _, _, _, _, _, hgtj⟩
      exact ⟨fun _ ↦ ⟨fun h ↦ hm1 ((sub_eq_zero.mp h).trans hxj),
          fun h ↦ h0 (by rw [eq_add_of_sub_eq h, hxj, add_neg_cancel])⟩,
        fun hlt ↦ ⟨fun h ↦ hm1 ((sub_eq_zero.mp h).symm.trans hxj),
          fun h ↦ hgtj hlt (by rw [show x r = x j - (x j - x r) by ring, h, hxj]; ring)⟩,
        ⟨fun h ↦ h1 (by rw [eq_neg_of_add_eq_zero_right h, hxj, neg_neg]),
          fun h ↦ h2 (by rw [show x r = (x j + x r) - x j by ring, h, hxj]; ring)⟩⟩
    have hother : ∀ s t : Fin m, s < t → (s, t) ≠ (i, j) →
        (x s - x t ≠ 0 ∧ x s - x t ≠ 1) ∧ (x s + x t ≠ 0 ∧ x s + x t ≠ 1) := fun s t hst hne ↦ by
      by_cases hsi : s = i
      · subst hsi; have h := hi_pair t hst.ne' fun e ↦ hne (Prod.ext rfl e)
        exact ⟨h.2.1 hst, h.2.2⟩
      · by_cases hsj : s = j
        · subst hsj; have h := hj_pair t (lt_trans hij hst).ne' hst.ne'; exact ⟨h.2.1 hst, h.2.2⟩
        · by_cases hti : t = i
          · subst hti; have h := hi_pair s hsi hsj; exact ⟨h.1 hst, by rw [add_comm]; exact h.2.2⟩
          · by_cases htj : t = j
            · subst htj; have h := hj_pair s hsi hsj; exact ⟨h.1 hst, by rw [add_comm]; exact h.2.2⟩
            · have hp := hpair ⟨s, hsi, hsj⟩ ⟨t, hti, htj⟩ hst
              exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
    refine ⟨hxi, hxj, fun s ↦ ?_, fun s t hst hok ↦ ?_, fun s t hst hok ↦ ?_⟩
    · by_cases hsi : s = i; · subst hsi; rw [hxi]; exact hxi01
      by_cases hsj : s = j; · subst hsj; rw [hxj]; exact hneg1
      exact ⟨(hb' s hsi hsj).1, (hb' s hsi hsj).2.1⟩
    · by_cases hne : (s, t) = (i, j)
      · rcases Prod.ext_iff.mp hne with ⟨rfl, rfl⟩
        cases skipDiff
        · rw [hxi, hxj]; exact hij_pair
        · exact ((hok.resolve_left (by decide)) rfl).elim
      · exact (hother s t hst hne).1
    · by_cases hne : (s, t) = (i, j)
      · rcases Prod.ext_iff.mp hne with ⟨rfl, rfl⟩
        cases skipDiff
        · exact ((hok.resolve_left (by decide)) rfl).elim
        · rw [hxi, hxj]; exact hij_pair
      · exact (hother s t hst hne).2

/-! ### 3. Unified codimension-2 flat counting engine and Lemmas 3.5 and 3.7 -/

private def flatP {m q : ℕ} (isDiff : Bool) (i r : Fin m) (z : ZMod q) : Prop :=
  if isDiff then z ≠ 1 ∧ z ≠ -1 ∧ z ≠ 2 ∧ (i < r → z ≠ -2)
  else z ≠ 1 ∧ z ≠ -1 ∧ z ≠ 2 ∧ z ≠ -2 ∧ (r < i → z ≠ 3)

private def flatColAvoid {m q : ℕ} (isDiff : Bool) (i a : Fin m)
    (p : Fin ((q - 1) / 2) × Bool) : Prop :=
  if isDiff then ¬ (p.1.1 = 1 ∧ p.2 = true) ∧ (i < a → ¬ (p.1.1 = 1 ∧ p.2 = false))
  else a < i → ¬ (p.1.1 = 2 ∧ p.2 = true)

private abbrev flatBoxAvoid {m K : ℕ} (isDiff : Bool) (hK : 0 < K) (i a : Fin m)
    (b : Fin K × Bool) : Prop :=
  if isDiff then b ≠ (⟨0, hK⟩, true) ∧ (i < a → b ≠ (⟨0, hK⟩, false))
  else a < i → b ≠ (⟨0, hK⟩, true)

private lemma flat_circle_iff {γ : Type*} {m q : ℕ} (isDiff : Bool) (hq : 7 ≤ q)
    (idx : γ → Fin m) (i : Fin m) (f : γ → Fin ((q - 1) / 2) × Bool) :
    (∀ a : γ, flatP isDiff i (idx a) (circleVal q (f a))) ↔
      (∀ a : γ, (if isDiff then 1 else 2) ≤ (f a).1.1) ∧
        ∀ a : γ, flatColAvoid isDiff i (idx a) (f a) := by
  cases isDiff
  · simp only [flatP, flatColAvoid, Bool.false_eq_true, ↓reduceIte, ne_eq,
      circleVal_eq_one_iff (by omega : 3 ≤ q), circleVal_eq_neg_one_iff (by omega : 3 ≤ q),
      circleVal_eq_two_iff (by omega : 5 ≤ q), circleVal_eq_neg_two_iff (by omega : 5 ≤ q),
      circleVal_eq_three_iff hq]
    refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun a ha ↦ (h a).2.2.2.2 ha⟩, fun ⟨hd, h3⟩ a ↦ ?_⟩
    · have h1 := (h a).1; have hm1 := (h a).2.1; have h2 := (h a).2.2.1; have hm2 := (h a).2.2.2.1
      cases hb : (f a).2 <;> simp [hb] at h1 hm1 h2 hm2 <;> omega
    · have := hd a; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
        fun _ ↦ by omega, fun hi ↦ h3 a hi⟩
  · simp only [flatP, flatColAvoid, ↓reduceIte, ne_eq,
      circleVal_eq_one_iff (by omega : 3 ≤ q), circleVal_eq_neg_one_iff (by omega : 3 ≤ q),
      circleVal_eq_two_iff (by omega : 5 ≤ q), circleVal_eq_neg_two_iff (by omega : 5 ≤ q)]
    refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun a ↦ ⟨(h a).2.2.1, fun ha ↦ (h a).2.2.2 ha⟩⟩,
      fun ⟨hd, h2⟩ a ↦ ?_⟩
    · have h1 := (h a).1; have hm1 := (h a).2.1
      cases hb : (f a).2 <;> simp [hb] at h1 hm1 <;> omega
    · have := hd a; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, (h2 a).1, fun hi ↦ (h2 a).2 hi⟩

private lemma flat_box_shift_iff {m q d : ℕ} (isDiff : Bool) (hd : d = if isDiff then 1 else 2)
    (i : Fin m) {γ : Type*} [Fintype γ] [LinearOrder γ] (idx : γ → Fin m)
    (hidx : ∀ a b : γ, a ≤ b → idx a ≤ idx b) (hL : Fintype.card γ ≤ (q - 1) / 2 - d)
    (box : γ → Fin ((q - 1) / 2 - d - Fintype.card γ + 1) × Bool) :
    (∀ a : γ, flatColAvoid isDiff i (idx a)
        (⟨((boxEquiv hL box).1 a).1.1 + d, add_lt_of_lt_sub_le ((boxEquiv hL box).1 a).1.2⟩,
          ((boxEquiv hL box).1 a).2)) ↔
      ∀ a : γ, flatBoxAvoid isDiff (Nat.succ_pos _) i (idx a) (box a) := by
  subst hd; cases isDiff
  · simp only [flatColAvoid, flatBoxAvoid, Bool.false_eq_true, ↓reduceIte,
      show ∀ n : ℕ, n + 2 = 2 ↔ n = 0 from fun _ ↦ by omega]
    exact boxEquiv_avoid_zero_true_lower_iff hL box (fun a ↦ idx a < i)
      fun _ _ hb hab ↦ lt_of_le_of_lt (hidx _ _ hab) hb
  · simp only [flatColAvoid, flatBoxAvoid, ↓reduceIte, forall_and,
      show ∀ n : ℕ, n + 1 = 1 ↔ n = 0 from fun _ ↦ by omega,
      boxEquiv_avoid_zero_true_iff hL box]
    exact and_congr_right fun h1 ↦ boxEquiv_avoid_zero_false_upper_iff hL box h1
      (fun a ↦ i < idx a) fun _ _ ha hab ↦ lt_of_lt_of_le ha (hidx _ _ hab)

private lemma card_flatBeta_no_halfMod {m q : ℕ} (isDiff : Bool) {i j : Fin m} (hij : i < j)
    (hm3 : 3 ≤ m) (hq : 2 * m + 1 ≤ q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ flatBetaSet i j (if isDiff then -1 else 2) (flatP isDiff i) ∧
        ∀ a : {s : Fin m // s ≠ i ∧ s ≠ j}, 2 * x a.1 ≠ 0} =
      (2 * ((q - 1) / 2 - (if isDiff then 1 else 2) - (m - 2) + 1) - 1) ^ i.1 *
        (2 * ((q - 1) / 2 - (if isDiff then 1 else 2) - (m - 2) + 1) -
          (if isDiff then 2 else 0)) ^ (m - (i.1 + 2)) := by
  let β := {s : Fin m // s ≠ i ∧ s ≠ j}
  have hcardβ : Fintype.card β = m - 2 := card_fin_ne_two hij
  let d := if isDiff then 1 else 2
  have hd : d ≤ (q - 1) / 2 := by dsimp only [d]; cases isDiff <;> simp <;> omega
  have hL : Fintype.card β ≤ (q - 1) / 2 - d := by
    rw [hcardβ]; dsimp only [d]; cases isDiff <;> simp <;> omega
  let K := (q - 1) / 2 - d - Fintype.card β + 1
  let R : β → Fin K × Bool → Prop := fun a b ↦ flatBoxAvoid isDiff (Nat.succ_pos _) i a.1 b
  rw [Nat.card_congr ((flatBetaNoHalfModEquiv hij (if isDiff then -1 else 2) (flatP isDiff i)).trans
      (typeDBoxEquiv β (by omega) hd hL
        (fun y ↦ ∀ a : β, flatP isDiff i a.1 (y a))
        (fun f ↦ ∀ a : β, flatColAvoid isDiff i a.1 (f a))
        (fun box ↦ ∀ a, R a (box a))
        (fun f _ ↦ flat_circle_iff isDiff (by omega) Subtype.val i f)
        (fun box ↦ flat_box_shift_iff isDiff rfl i Subtype.val (fun _ _ h ↦ h) hL box))),
    natCard_pi_pred R]
  let F : Bool → ℕ := fun b ↦ if b then 2 * K - (if isDiff then 2 else 0) else 2 * K - 1
  have hcard : ∀ a : β, (Finset.univ.filter (R a)).card = F (decide (i < a.1)) := fun a ↦ by
    dsimp only [R, F, flatBoxAvoid]
    have hna : i < a.1 → ¬ a.1 < i := fun h ↦ not_lt_of_gt h
    have ha : ¬ i < a.1 → a.1 < i := fun h ↦ lt_of_le_of_ne (not_lt.mp h) a.2.1
    cases isDiff <;> by_cases hi : i < a.1
    · simp [hi, hna hi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    · simp [hi, ha hi, card_compl_one]
    · simp only [hi, decide_true, ↓reduceIte, true_implies]
      rw [card_compl_two (by simp :
        (⟨0, Nat.succ_pos _⟩, true) ≠ ((⟨0, Nat.succ_pos _⟩, false) : Fin K × Bool))]
    · simp [hi, card_compl_one]
  rw [Finset.prod_congr rfl fun a _ ↦ hcard a, prod_beta_cut hij F]
  dsimp only [F, K, d]; rw [hcardβ]; simp only [Bool.false_eq_true, ↓reduceIte]

private lemma card_flatBeta_at_halfMod {m q : ℕ} (isDiff : Bool) {i j k : Fin m} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    let B := if isDiff then q - 2 * m + 1 else q - 2 * m - 1
    Nat.card {x : Fin m → ZMod q //
        x ∈ flatBetaSet i j (if isDiff then -1 else 2) (flatP isDiff i) ∧ x k = halfMod q} =
      if k < i then
        (B + 1) ^ k.1 * B ^ (i.1 - 1 - k.1) * (q - 2 * m) ^ (m - (i.1 + 2))
      else if k < j then
        (B + 1) ^ i.1 * (q - 2 * m + 1) ^ (k.1 - i.1 - 1) * (q - 2 * m) ^ (m - (k.1 + 2))
      else
        (B + 1) ^ i.1 * (q - 2 * m + 1) ^ (k.1 - i.1 - 2) * (q - 2 * m) ^ (m - (k.1 + 1)) := by
  intro B
  have hm3 : 3 ≤ m := by
    have := i.2; have := j.2; have := k.2
    have : k.1 ≠ i.1 := fun e ↦ hki (Fin.ext e); have : k.1 ≠ j.1 := fun e ↦ hkj (Fin.ext e); omega
  have hq8 : 8 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  let β' := {s : Fin m // s ≠ i ∧ s ≠ j ∧ s ≠ k}
  have hcardβ' : Fintype.card β' = m - 3 := card_fin_ne_three hij.ne hki.symm hkj.symm
  let d := if isDiff then 1 else 2; let M := (q - 1) / 2 - d
  have hM : 0 < M := by
    dsimp only [M, d]; cases isDiff <;> rcases he with ⟨t, rfl⟩ <;> simp <;> omega
  have hd : d ≤ (q - 1) / 2 := by dsimp only [d]; cases isDiff <;> simp <;> omega
  have hL : Fintype.card β' ≤ M := by
    dsimp only [M, d]; rw [hcardβ']; cases isDiff <;> rcases he with ⟨t, rfl⟩ <;> simp <;> omega
  let K := M - Fintype.card β' + 1
  have h2K : 2 * K = if isDiff then q - 2 * m + 4 else q - 2 * m + 2 := by
    dsimp only [K, M, d]; rw [hcardβ']; cases isDiff <;> rcases he with ⟨t, rfl⟩ <;> simp <;> omega
  have hK2 : 2 ≤ K := by
    cases isDiff <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2K <;> omega
  let b0T : Fin K × Bool := (⟨0, Nat.succ_pos _⟩, true)
  let b0F : Fin K × Bool := (⟨0, Nat.succ_pos _⟩, false)
  let bLT : Fin K × Bool := (Fin.last (M - Fintype.card β'), true)
  let bLF : Fin K × Bool := (Fin.last (M - Fintype.card β'), false)
  have h0FLF : b0F ≠ bLF := fun e ↦ by
    have hv := congrArg (fun p ↦ p.1.1) e; simp [b0F, bLF, Fin.val_last] at hv; omega
  have h0TLT : b0T ≠ bLT := fun e ↦ by
    have hv := congrArg (fun p ↦ p.1.1) e; simp [b0T, bLT, Fin.val_last] at hv; omega
  let R : β' → Fin K × Bool → Prop := fun a b ↦
    flatBoxAvoid isDiff (Nat.succ_pos _) i a.1 b ∧ b ≠ bLF ∧ (k < a.1 → b ≠ bLT)
  let Q : (β' → Fin ((q - 1) / 2) × Bool) → Prop := fun f ↦
    (∀ a : β', flatColAvoid isDiff i a.1 (f a)) ∧
      (∀ a : β', ¬ ((f a).1.1 = (q - 1) / 2 - 1 ∧ (f a).2 = false)) ∧
      (∀ a : β', k < a.1 → ¬ ((f a).1.1 = (q - 1) / 2 - 1 ∧ (f a).2 = true))
  have hPk : flatP isDiff i k (halfMod q) := by
    cases isDiff
    · exact ⟨halfMod_ne_one he (by omega), halfMod_ne_neg_one he (by omega),
        halfMod_ne_two he (by omega), halfMod_ne_neg_two he (by omega),
        fun _ ↦ halfMod_ne_three he hq8⟩
    · exact ⟨halfMod_ne_one he (by omega), halfMod_ne_neg_one he (by omega),
        halfMod_ne_two he (by omega), fun _ ↦ halfMod_ne_neg_two he (by omega)⟩
  have hPQ : ∀ f : β' → Fin ((q - 1) / 2) × Bool, IsValidColConfig ((q - 1) / 2) f →
      (((∀ a : β', flatP isDiff i a.1 (circleVal q (f a))) ∧
        ∀ a : β', halfModAvoid k a.1 (circleVal q (f a))) ↔
        (∀ a : β', d ≤ (f a).1.1) ∧ Q f) := fun f _ ↦ by
    dsimp only [Q]; rw [flat_circle_iff isDiff (by omega) Subtype.val i f,
      halfMod_pair_circleVal_iff he (by omega) f]; tauto
  have hQR : ∀ box : β' → Fin K × Bool,
      Q (fun a ↦ (⟨((boxEquiv hL box).1 a).1.1 + d,
          add_lt_of_lt_sub_le ((boxEquiv hL box).1 a).1.2⟩,
        ((boxEquiv hL box).1 a).2)) ↔ ∀ a : β', R a (box a) := fun box ↦ by
    dsimp only [Q]
    have hl : ∀ n : ℕ, n + d = (q - 1) / 2 - 1 ↔ n = M - 1 := fun _ ↦ by
      dsimp only [M, d]; cases isDiff <;> rcases he with ⟨t, rfl⟩ <;> simp <;> omega
    simp only [hl]
    rw [flat_box_shift_iff isDiff rfl i Subtype.val (fun _ _ h ↦ h) hL box,
      boxEquiv_avoid_last_upper_iff hL hM box (fun a : β' ↦ k < a.1)
        fun _ _ ha hab ↦ lt_of_lt_of_le ha hab]
    exact ⟨fun ⟨h1, h2, h3⟩ a ↦ ⟨h1 a, h2 a, fun hk ↦ h3 a hk⟩,
      fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2.1, fun a hk ↦ (h a).2.2 hk⟩⟩
  rw [Nat.card_congr ((flatBetaAtHalfModEquiv hij hki hkj (by omega) he
      (if isDiff then -1 else 2) (flatP isDiff i) (halfMod_ne_zero he (by omega)) hPk).trans
      (typeDBoxEquiv β' (by omega) hd hL
        (fun y ↦ (∀ a : β', flatP isDiff i a.1 (y a)) ∧ ∀ a : β', halfModAvoid k a.1 (y a))
        Q (fun box ↦ ∀ a, R a (box a)) hPQ hQR)),
    natCard_pi_pred R]
  let F : Bool → Bool → ℕ := fun bi bk ↦
    if bi then (if bk then q - 2 * m else q - 2 * m + 1) else (if bk then B else B + 1)
  have hcard : ∀ a : β',
      (Finset.univ.filter (R a)).card = F (decide (i < a.1)) (decide (k < a.1)) := fun a ↦ by
    dsimp only [R, F, flatBoxAvoid, B]
    have hlt_iff : a.1 < i ↔ ¬ i < a.1 :=
      ⟨fun h ↦ not_lt_of_gt h, fun h ↦ lt_of_le_of_ne (not_lt.mp h) a.2.1⟩
    have h0TF : b0T ≠ b0F := by simp [b0T, b0F]
    have hFT : b0F ≠ bLT := by simp [b0F, bLT]
    have hLFLT : bLF ≠ bLT := by simp [bLF, bLT]
    have h0TLF : b0T ≠ bLF := by simp [b0T, bLF]
    cases isDiff <;> [simp only [Bool.false_eq_true, ↓reduceIte] at h2K ⊢;
        simp only [↓reduceIte] at h2K ⊢] <;>
      by_cases hia : i < a.1 <;> by_cases hka : k < a.1 <;>
      simp only [hlt_iff, hia, hka, not_true_eq_false, not_false_eq_true, decide_true,
        decide_false, ↓reduceIte, Bool.false_eq_true, true_implies, false_implies,
        and_true, true_and, and_assoc]
    · rw [card_compl_two hLFLT]; omega
    · rw [card_compl_one]; omega
    · rw [card_compl_three h0TLF h0TLT hLFLT]; omega
    · rw [card_compl_two h0TLF]; omega
    · rw [card_compl_four h0TF h0TLF h0TLT h0FLF hFT hLFLT]; omega
    · rw [card_compl_three h0TF h0TLF h0FLF]; omega
    · rw [card_compl_three h0TLF h0TLT hLFLT]; omega
    · rw [card_compl_two h0TLF]; omega
  rw [Finset.prod_congr rfl fun a _ ↦ hcard a, prod_beta'_two_cuts hij hki hkj F]
  dsimp only [F]; simp only [Bool.false_eq_true, ↓reduceIte]

private lemma natCard_flatBetaSet_formula {m q : ℕ} (isDiff : Bool) {i j : Fin m}
    (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    Nat.card (flatBetaSet i j (if isDiff then (-1 : ZMod q) else 2) (flatP isDiff i)) =
      ((if isDiff then q - 2 * m + 1 else q - 2 * m - 1) + 1) ^ i.1 *
        (q - 2 * m + 1) ^ (m - (i.1 + 2)) := by
  have hij' : i.1 < j.1 := hij; have hj' : j.1 < m := j.2
  by_cases hm2 : m = 2
  · subst hm2
    rw [natCard_flatBetaSet_two hij, show i.1 = 0 by omega, show 2 - (0 + 2) = 0 by omega,
      pow_zero, pow_zero, mul_one]
  · have hm3 : 3 ≤ m := by omega
    by_cases ho : Odd q
    · rw [natCard_flatBetaSet_odd i j ho, card_flatBeta_no_halfMod isDiff hij hm3 hq]
      rcases ho with ⟨t, rfl⟩; cases isDiff
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show 2 * ((2 * t + 1 - 1) / 2 - 2 - (m - 2) + 1) - 1 = 2 * t + 1 - 2 * m by omega,
          show 2 * ((2 * t + 1 - 1) / 2 - 2 - (m - 2) + 1) - 0 = 2 * t + 1 - 2 * m + 1 by omega,
          show 2 * t + 1 - 2 * m - 1 + 1 = 2 * t + 1 - 2 * m by omega]
      · simp only [↓reduceIte]
        rw [show 2 * ((2 * t + 1 - 1) / 2 - 1 - (m - 2) + 1) - 1 = 2 * t + 1 - 2 * m + 2 by omega,
          show 2 * ((2 * t + 1 - 1) / 2 - 1 - (m - 2) + 1) - 2 = 2 * t + 1 - 2 * m + 1 by omega,
          show 2 * t + 1 - 2 * m + 1 + 1 = 2 * t + 1 - 2 * m + 2 by omega]
    · have he : Even q := Nat.not_odd_iff_even.mp ho
      have hq8 : 8 ≤ q := by rcases he with ⟨t, rfl⟩; omega
      have hxi : (if isDiff then (-1 : ZMod q) else 2) ≠ halfMod q := by
        cases isDiff
        · exact (halfMod_ne_two he (by omega)).symm
        · exact (halfMod_ne_neg_one he (by omega)).symm
      rw [natCard_flatBetaSet_even i j (by omega) he _ hxi,
        card_flatBeta_no_halfMod isDiff hij hm3 hq]
      set B := if isDiff then q - 2 * m + 1 else q - 2 * m - 1
      have hno : (2 * ((q - 1) / 2 - (if isDiff then 1 else 2) - (m - 2) + 1) - 1) ^ i.1 *
          (2 * ((q - 1) / 2 - (if isDiff then 1 else 2) - (m - 2) + 1) -
            (if isDiff then 2 else 0)) ^ (m - (i.1 + 2)) =
          (q - 2 * m) ^ (m - (i.1 + 2)) * B ^ i.1 := by
        dsimp only [B]; cases isDiff <;> rcases he with ⟨t, rfl⟩ <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [show 2 * ((t + t - 1) / 2 - 2 - (m - 2) + 1) - 1 = t + t - 2 * m - 1 by omega,
            show 2 * ((t + t - 1) / 2 - 2 - (m - 2) + 1) - 0 = t + t - 2 * m by omega, mul_comm]
        · rw [show 2 * ((t + t - 1) / 2 - 1 - (m - 2) + 1) - 1 = t + t - 2 * m + 1 by omega,
            show 2 * ((t + t - 1) / 2 - 1 - (m - 2) + 1) - 2 = t + t - 2 * m by omega, mul_comm]
      rw [hno, Finset.sum_congr rfl fun k hk ↦
        card_flatBeta_at_halfMod isDiff hij (Finset.mem_filter.mp hk).2.1
          (Finset.mem_filter.mp hk).2.2 hq he]
      exact sum_flat_even_geom B (q - 2 * m) m hij

/-- Characteristic quasi-polynomial of the codimension-`2` flat restriction
`(B_m ∪ {x_j = -1})^{\{x_i - x_j = 0, x_j = -1\}}` for `i < j` and `2 * m + 1 ≤ q`. -/
theorem flatResCharQuasiPoly_shiDiffZeroNegOneFlat {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    flatResCharQuasiPoly (shiTypeBInsertNegOne j) (shiDiffZeroNegOneFlat i j) q =
      (q - 2 * m + 1) ^ (m - (i.1 + 2)) * (q - 2 * m + 2) ^ i.1 := by
  have hij' : i.1 < j.1 := hij; have hj' : j.1 < m := j.2; have hq5 : 5 ≤ q := by omega
  have hset : modRestrictionSet (shiTypeBInsertNegOne j) (shiDiffZeroNegOneFlat i j) q =
      flatBetaSet i j (if true then (-1 : ZMod q) else 2) (flatP true i) := Set.ext fun x ↦ by
    have hgen := mem_flatBeta_general_iff hij true (-1) (zmod_small_ne hq5).1 hq5
      (by simp only [↓reduceIte]; rw [show (-1 : ZMod q) + (-1) = -2 by ring]
          exact (zmod_small_ne hq5).2.1)
      (flatP true i) (fun r z _ _ ↦ by
        simp only [flatP, ↓reduceIte]
        rw [show -(-1 : ZMod q) = 1 by ring, show (1 : ZMod q) - -1 = 2 by ring,
          show (-1 : ZMod q) + 1 = 0 by ring, show (-1 : ZMod q) - 1 = -2 by ring]
        exact ⟨fun ⟨h0, h1, hm1, h2, _, _, _, _, hir, _⟩ ↦ ⟨h0, h1, hm1, h2, hir⟩,
          fun ⟨h0, h1, hm1, h2, hir⟩ ↦
            ⟨h0, h1, hm1, h2, hm1, h1, h2, fun _ ↦ h0, hir, fun hjr ↦ hir (lt_trans hij hjr)⟩⟩) x
    simp only [Bool.true_eq_false, false_or, true_or, true_implies] at hgen
    exact (mem_modRestrictionSet_shiDiffZeroNegOneFlat_iff hij).trans hgen
  rw [flatResCharQuasiPoly_def, hset, natCard_flatBetaSet_formula true hij hq]
  simp only [↓reduceIte]; rw [show q - 2 * m + 1 + 1 = q - 2 * m + 2 by omega, mul_comm]

/-- Characteristic quasi-polynomial of the codimension-`2` flat restriction
`(B_m ∪ {x_j = -1})^{\{x_i + x_j = 1, x_j = -1\}}` for `i < j` and `2 * m + 1 ≤ q`. -/
theorem flatResCharQuasiPoly_shiSumOneNegOneFlat {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    flatResCharQuasiPoly (shiTypeBInsertNegOne j) (shiSumOneNegOneFlat i j) q =
      (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 2)) := by
  have hij' : i.1 < j.1 := hij; have hj' : j.1 < m := j.2; have hq5 : 5 ≤ q := by omega
  have hset : modRestrictionSet (shiTypeBInsertNegOne j) (shiSumOneNegOneFlat i j) q =
      flatBetaSet i j (if false then (-1 : ZMod q) else 2) (flatP false i) := Set.ext fun x ↦ by
    have hgen := mem_flatBeta_general_iff hij false 2 (zmod_small_ne hq5).2.2.1 hq5
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [show (2 : ZMod q) - (-1) = 3 by ring]
          exact (zmod_small_ne hq5).2.2.2)
      (flatP false i) (fun r z _ _ ↦ by
        simp only [flatP, Bool.false_eq_true, ↓reduceIte]
        rw [show -(2 : ZMod q) = -2 by ring, show (1 : ZMod q) - 2 = -1 by ring,
          show (2 : ZMod q) + 1 = 3 by ring, show (2 : ZMod q) - 1 = 1 by ring]
        exact ⟨fun ⟨h0, h1, hm1, h2, _, hm2, _, hri, _, _⟩ ↦ ⟨h0, h1, hm1, h2, hm2, hri⟩,
          fun ⟨h0, h1, hm1, h2, hm2, hri⟩ ↦
            ⟨h0, h1, hm1, h2, h2, hm2, hm1, hri, fun _ ↦ h1, fun _ ↦ hm2⟩⟩) x
    simp only [Bool.false_eq_true, false_or, true_or, true_implies] at hgen
    exact (mem_modRestrictionSet_shiSumOneNegOneFlat_iff hij).trans hgen
  rw [flatResCharQuasiPoly_def, hset, natCard_flatBetaSet_formula false hij hq]
  simp only [Bool.false_eq_true, ↓reduceIte]; rw [show q - 2 * m - 1 + 1 = q - 2 * m by omega]

end Papers.arxiv_2509_02043
