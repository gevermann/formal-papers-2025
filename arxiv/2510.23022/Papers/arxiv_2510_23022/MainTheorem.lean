module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic
public import Papers.arxiv_2510_23022.ExcludedSizes
public import Papers.arxiv_2510_23022.ThreeFoldSumset
public import Papers.arxiv_2510_23022.QuadraticRange
public import Papers.arxiv_2510_23022.HypercubeAndGenFunc
public import Papers.arxiv_2510_23022.ComponentGenFuncs
public import Papers.arxiv_2510_23022.SparseProductFormulas
public import Papers.arxiv_2510_23022.SparseProductBounds
public import Papers.arxiv_2510_23022.ConnectedFamilyDefs
public import Papers.arxiv_2510_23022.ConnectedFamily
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Range Theorem and Future Directions

Formalization of the conclusion of Section 4.3.4 (`lemmaMain`), Section 1 (`thmgeneralh`,
`remarkasterisk`, `Finset.RajagopalAsymptoticRange`), and Section 5 (`minimalThreshold`,
`Finset.RajagopalFullRangeConjecture`, `Finset.RajagopalDiameterLowerBoundConjecture`, and the
conditional gap `2 * h * k - 3 * h + 2`) of Isaac Rajagopal, *Possible Sizes of Sumsets*
(`arXiv:2510.23022`, Discrete Analysis 2026).

## Main declarations

* `Papers.arxiv_2510_23022.lemmaMain`
* `Papers.arxiv_2510_23022.remarkasterisk`
* `Papers.arxiv_2510_23022.thmgeneralh`
* `Papers.arxiv_2510_23022.rajagopalAsymptoticRange_holds`
* `Papers.arxiv_2510_23022.minimalThreshold`,
  `Papers.arxiv_2510_23022.minimalThreshold_le_exp`,
  `Papers.arxiv_2510_23022.rajagopalFullRangeConjecture_iff_minimal_threshold`
* `Papers.arxiv_2510_23022.rajagopalDiameterLowerBound_tight`,
  `Papers.arxiv_2510_23022.card_nsmul_le_mul_intDiam_add_one`,
  `Papers.arxiv_2510_23022.gap_implied_by_conjlargeh`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022):
* Section 4.1 & 4.3.4, Proposition `\label{lemmaMain}` (L462–464, proof L741–748): `lemmaMain`.
* Section 1 & 4.1, Theorem `\label{thmgeneralh}` (L275–277, L468–470): `thmgeneralh`,
  `rajagopalAsymptoticRange_holds`.
* Section 1, Remark `\label{remarkasterisk}` (L279–281): `remarkasterisk`.
* Section 5.1, minimal threshold `k_h'` and Conjecture `\label{mainconj}` (L854):
  `minimalThreshold`, `minimalThreshold_le_exp`,
  `rajagopalFullRangeConjecture_iff_minimal_threshold`.
* Section 5.2, Conjecture `\label{conjlargeh}` and gap `2 * h * k - 3 * h + 2` (L861–865):
  `rajagopalDiameterLowerBound_tight`, `card_nsmul_le_mul_intDiam_add_one`,
  `gap_implied_by_conjlargeh`, `fullRangeFormula_false_of_conjlargeh`.
* Section 5.3, restricted sumsets `\widehat{\calr}(h,k)` (L872–874):
  `restrictedSumsetSizeSet_int_def`, `restrictedSumsetSizeSet_two_int`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section LargeRangeUnion

private lemma three_le_sub_floor {h k : ℕ} (hh : 4 ≤ h) (hk : 2 ^ (20 * h ^ 2) ≤ k) :
    4 ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) := by
  have hk10 : 2 ^ 10 ≤ k := le_trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by nlinarith : 10 ≤ 20 * h ^ 2)) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_r : (1024 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1024 ≤ k by omega)
  have hk_cubed : (1024 : ℝ) ≤ (k : ℝ) ^ 3 :=
    hk_r.trans (le_self_pow₀ (by linarith : (1 : ℝ) ≤ k) (by norm_num))
  have hrpow_pow : ((2 : ℝ) * (k : ℝ) ^ (7 / 10 : ℝ)) ^ 10 ≤ (k : ℝ) ^ 10 := by
    calc ((2 : ℝ) * (k : ℝ) ^ (7 / 10 : ℝ)) ^ 10
        = (2 : ℝ) ^ 10 * ((k : ℝ) ^ (7 / 10 : ℝ)) ^ (10 : ℕ) := by ring
      _ = 1024 * (k : ℝ) ^ 7 := by
          rw [← Real.rpow_natCast ((k : ℝ) ^ (7 / 10 : ℝ)) 10, ← Real.rpow_mul hk_pos.le]
          norm_num
      _ ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hk_cubed (by positivity)
      _ = (k : ℝ) ^ 10 := by ring
  have h2rpow : 2 * (k : ℝ) ^ (7 / 10 : ℝ) ≤ (k : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) hk_pos.le (by norm_num : 10 ≠ 0)).mp hrpow_pow
  have hfl : (Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) : ℝ) ≤ (k : ℝ) ^ (7 / 10 : ℝ) :=
    Nat.floor_le (by positivity)
  have h2fl_r : ((2 * Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) : ℕ) : ℝ) ≤ (k : ℝ) := by
    push_cast; linarith
  have h2fl : 2 * Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) ≤ k := by exact_mod_cast h2fl_r
  omega

private lemma four_mul_sub_two_le_c {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    4 * (h - 2) + 2 ≤ c := by
  have h1 : 4 * (h - 2) + 2 ≤ 14 * h ^ 2 := by zify [show 2 ≤ h by omega]; nlinarith
  exact h1.trans (Nat.lt_two_pow_self.le.trans hc)

private lemma abCorner_twos_sum {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    2 ≤ c - 4 * (h - 2) ∧
      (∑ _m ∈ Finset.Icc 3 h, (2 : ℕ)) + (∑ _m ∈ Finset.Icc 2 (h - 1), (2 : ℕ)) +
        (c - 4 * (h - 2)) = c := by
  have hle := four_mul_sub_two_le_c hh hc
  have hs1 : ∑ _m ∈ Finset.Icc 3 h, (2 : ℕ) = 2 * (h - 2) := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega
  have hs2 : ∑ _m ∈ Finset.Icc 2 (h - 1), (2 : ℕ) = 2 * (h - 2) := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega
  rw [hs1, hs2]
  omega

private lemma card_nsmul_abCornerOne_eq_abCornerLast {h k b : ℕ} (hh : 4 ≤ h)
    (hk : 2 ^ (20 * h ^ 2) ≤ k) (hb4 : 4 ≤ b)
    (hb_hi : b ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))) :
    (h • abCornerOne h b (k - b)).card =
      (h • abCornerLast h (b - 1) (k - (b - 1))).card := by
  let c := k - b
  have hc : 2 ^ (14 * h ^ 2) ≤ c := c_ge_pow_of_le_sub_floor hk hb_hi
  have hc' : 2 ^ (14 * h ^ 2) ≤ k - (b - 1) :=
    c_ge_pow_of_le_sub_floor hk (by omega : b - 1 ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)))
  have hsum1 := abCorner_twos_sum hh hc
  have hsum2 := abCorner_twos_sum hh hc'
  have hbk : b ≤ k := le_trans hb_hi (Nat.sub_le _ _)
  have hc_succ : k - (b - 1) = c + 1 := by dsimp [c]; omega
  have htr1 := genFunc_sparseSetC_trunc_twos (h := h) (c := c) hh
    (s := fun _ ↦ 2) (t := fun _ ↦ 2) (th := c - 4 * (h - 2))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsum1.1 hsum1.2
  have htr2 := genFunc_sparseSetC_trunc_twos (h := h) (c := k - (b - 1)) hh
    (s := fun _ ↦ 2) (t := fun _ ↦ 2) (th := k - (b - 1) - 4 * (h - 2))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsum2.1 hsum2.2
  have hd := lemmadense_d (h := h) (ℓ := b) (by omega) (by omega)
  have hF1 : SeriesTruncEq h (genFunc (abCornerOne h b c))
      (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹ *
        genFunc (denseSetB h ((h - 1) * (b - 3) + 1) (b - 1))) *
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹) := by
    rw [abCornerOne_eq_abSet hh, genFunc_abSet]
    exact hd.mul_congr htr1
  have hF2 : SeriesTruncEq h (genFunc (abCornerLast h (b - 1) (k - (b - 1))))
      (genFunc (denseSetB h ((h - 1) * (b - 3) + 1) (b - 1)) *
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ (k - (b - 1)))⁻¹) := by
    rw [abCornerLast_eq_abSet hh, show b - 1 - 2 = b - 3 by omega, genFunc_abSet]
    exact (SeriesTruncEq.refl h _).mul_congr htr2
  have hpow : ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹ *
        genFunc (denseSetB h ((h - 1) * (b - 3) + 1) (b - 1))) *
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ =
      genFunc (denseSetB h ((h - 1) * (b - 3) + 1) (b - 1)) *
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ (k - (b - 1)))⁻¹ := by
    rw [hc_succ, ← PowerSeries.inv_pow, ← PowerSeries.inv_pow, pow_succ']
    ring
  have heq := (seriesTruncEq_iff.mp (hF1.trans (hpow ▸ hF2.symm))) h le_rfl
  rw [coeff_genFunc, coeff_genFunc] at heq
  exact Nat.cast_injective heq

private lemma card_nsmul_abCornerOne_three {h k : ℕ} (hh : 4 ≤ h)
    (hk : 2 ^ (20 * h ^ 2) ≤ k) :
    (h • abCornerOne h 3 (k - 3)).card = Nat.choose (h + k - 1) h := by
  have hb_hi : 3 ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) := by
    have := three_le_sub_floor hh hk; omega
  have hc : 2 ^ (14 * h ^ 2) ≤ k - 3 := c_ge_pow_of_le_sub_floor hk hb_hi
  have hsum := abCorner_twos_sum hh hc
  have htr := genFunc_sparseSetC_trunc_twos (h := h) (c := k - 3) hh
    (s := fun _ ↦ 2) (t := fun _ ↦ 2) (th := k - 3 - 4 * (h - 2))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsum.1 hsum.2
  have hdense := lemmadense_c (h := h) (by omega)
  have hF : SeriesTruncEq h (genFunc (abCornerOne h 3 (k - 3)))
      (((1 - PowerSeries.X : PowerSeries ℝ) ^ 3)⁻¹ *
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ (k - 3))⁻¹) := by
    rw [abCornerOne_eq_abSet hh, genFunc_abSet]
    exact hdense.mul_congr htr
  have hpow : ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3)⁻¹ *
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ (k - 3))⁻¹ =
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ k)⁻¹ := by
    rw [← PowerSeries.inv_pow, ← PowerSeries.inv_pow, ← PowerSeries.inv_pow, ← pow_add,
      show 3 + (k - 3) = k by omega]
  have heq := (seriesTruncEq_iff.mp hF) h le_rfl
  rw [hpow, coeff_genFunc, inv_one_sub_X_coeff] at heq
  exact Nat.cast_injective heq

private lemma isConnectedFamily_abUnion {h k b₀ : ℕ} (hh : 4 ≤ h)
    (hk : 2 ^ (20 * h ^ 2) ≤ k) (hb₀3 : 3 ≤ b₀)
    (hb₀_hi : b₀ ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))) :
    IsConnectedFamily h k ((Finset.Icc 3 b₀).biUnion fun b ↦ abFamily h b (k - b)) := by
  obtain ⟨n, rfl⟩ : ∃ n, b₀ = 3 + n := ⟨b₀ - 3, by omega⟩
  induction n with
  | zero =>
    simpa using lemmaAb hh hk (by omega : 3 ≤ 3) (by omega)
  | succ m ih =>
    have hm_hi : 3 + m ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) := by omega
    have ih' := ih (by omega) hm_hi
    have hnext := lemmaAb hh hk (by omega : 3 ≤ 3 + (m + 1)) hb₀_hi
    have hIcc : Finset.Icc 3 (3 + (m + 1)) = insert (3 + (m + 1)) (Finset.Icc 3 (3 + m)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hsplit : (Finset.Icc 3 (3 + (m + 1))).biUnion (fun b ↦ abFamily h b (k - b)) =
        (Finset.Icc 3 (3 + m)).biUnion (fun b ↦ abFamily h b (k - b)) ∪
          abFamily h (3 + (m + 1)) (k - (3 + (m + 1))) := by
      rw [hIcc, Finset.biUnion_insert, Finset.union_comm]
    rw [hsplit]
    refine ih'.union hnext ?_
    have hc_prev : 2 ^ (14 * h ^ 2) ≤ k - (3 + m) := c_ge_pow_of_le_sub_floor hk hm_hi
    have hc_cur : 2 ^ (14 * h ^ 2) ≤ k - (3 + (m + 1)) := c_ge_pow_of_le_sub_floor hk hb₀_hi
    refine ⟨abCornerLast h (3 + m) (k - (3 + m)), ?_,
      abCornerOne h (3 + (m + 1)) (k - (3 + (m + 1))),
      abCornerOne_mem_abFamily hh hc_cur, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨3 + m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        abCornerLast_mem_abFamily hh hc_prev⟩
    · exact (card_nsmul_abCornerOne_eq_abCornerLast hh hk (by omega : 4 ≤ 3 + (m + 1))
        hb₀_hi).symm

private lemma card_nsmul_abCornerOne_lo_le {h k : ℕ} (hh : 4 ≤ h)
    (hk : 2 ^ (20 * h ^ 2) ≤ k) :
    let b₀ := k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))
    ((h • abCornerOne h b₀ (k - b₀)).card : ℝ) ≤
      ((h : ℝ) + 1) * (2 : ℝ) ^ h * (h : ℝ) ^ 2 *
        (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) := by
  intro b₀
  let c₀ := k - b₀
  have hb₀3 : 3 ≤ b₀ := by have := three_le_sub_floor hh hk; omega
  have hc₀ : 2 ^ (14 * h ^ 2) ≤ c₀ := c_ge_pow_of_le_sub_floor hk le_rfl
  have hc₀_pos : 1 ≤ c₀ := Nat.one_le_of_lt (lt_of_lt_of_le (by positivity) hc₀)
  have hc₀_eq : c₀ = Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) := by
    have hfl := floor_rpow_seven_tenths_le (le_trans (Nat.one_le_pow _ 2 (by norm_num)) hk)
    dsimp [c₀, b₀]; omega
  have hsum := abCorner_twos_sum hh hc₀
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_trans (Nat.one_le_pow (20 * h ^ 2) 2 (by norm_num)) hk
  have hc₀_le_rpow : (c₀ : ℝ) ≤ (k : ℝ) ^ (7 / 10 : ℝ) := by
    rw [hc₀_eq]; exact Nat.floor_le (by positivity)
  have hh_le_c₀ : h ≤ c₀ := by
    have h1 : h ≤ 14 * h ^ 2 := by nlinarith
    exact h1.trans (Nat.lt_two_pow_self.le.trans hc₀)
  rw [abCornerOne_eq_abSet hh, card_nsmul_abSet]
  push_cast
  have hterm : ∀ η ∈ Finset.range (h + 1),
      ((η • sparseSetC h (fun _ ↦ 2) (fun _ ↦ 2) (c₀ - 4 * (h - 2))).card : ℝ) *
        (((h - η) • denseSetB h 1 b₀).card : ℝ) ≤
      (2 : ℝ) ^ h * (h : ℝ) ^ 2 * (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) := by
    intro η hη
    rw [Finset.mem_range] at hη
    have hC_eq : (η • sparseSetC h (fun _ ↦ 2) (fun _ ↦ 2) (c₀ - 4 * (h - 2))).card =
        Nat.choose (η + c₀ - 1) η :=
      card_nsmul_sparseSetC_twos hh (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsum.1 hsum.2 (by omega)
    have hC_le : ((η • sparseSetC h (fun _ ↦ 2) (fun _ ↦ 2) (c₀ - 4 * (h - 2))).card : ℝ) ≤
        (2 : ℝ) ^ η * (k : ℝ) ^ ((7 / 10 : ℝ) * (η : ℝ)) := by
      rw [hC_eq]
      have hch := choose_add_sub_le_two_pow hc₀_pos (by omega : η ≤ c₀)
      have hpow : (c₀ : ℝ) ^ η ≤ (k : ℝ) ^ ((7 / 10 : ℝ) * (η : ℝ)) := by
        calc (c₀ : ℝ) ^ η ≤ ((k : ℝ) ^ (7 / 10 : ℝ)) ^ η :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hc₀_le_rpow η
          _ = (k : ℝ) ^ ((7 / 10 : ℝ) * (η : ℝ)) := by
              rw [← Real.rpow_natCast ((k : ℝ) ^ (7 / 10 : ℝ)), ← Real.rpow_mul (by positivity)]
      calc (Nat.choose (η + c₀ - 1) η : ℝ)
          ≤ (2 * (c₀ : ℝ)) ^ η := hch
        _ = (2 : ℝ) ^ η * (c₀ : ℝ) ^ η := mul_pow 2 (c₀ : ℝ) η
        _ ≤ (2 : ℝ) ^ η * (k : ℝ) ^ ((7 / 10 : ℝ) * (η : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2_le : (2 : ℝ) ^ η ≤ (2 : ℝ) ^ h :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    rcases Nat.eq_or_lt_of_le (by omega : η ≤ h) with hη_eq | hη_lt
    · have hB1 : ((h - η) • denseSetB h 1 b₀).card = 1 := by
        rw [hη_eq, Nat.sub_self, zero_nsmul, Finset.card_zero]
      rw [hB1, Nat.cast_one, mul_one]
      have h1h : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 h (by omega)
      have hrpow_h : (k : ℝ) ^ ((7 / 10 : ℝ) * (η : ℝ)) ≤
          (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) := by
        refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
        have : (η : ℝ) = (h : ℝ) := by exact_mod_cast hη_eq
        linarith
      calc ((η • sparseSetC h (fun _ ↦ 2) (fun _ ↦ 2) (c₀ - 4 * (h - 2))).card : ℝ)
          ≤ (2 : ℝ) ^ η * (k : ℝ) ^ ((7 / 10 : ℝ) * (η : ℝ)) := hC_le
        _ ≤ (2 : ℝ) ^ h * (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) :=
            mul_le_mul h2_le hrpow_h (by positivity) (by positivity)
        _ ≤ ((2 : ℝ) ^ h * (h : ℝ) ^ 2) * (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) := by
            nlinarith [mul_le_mul_of_nonneg_left h1h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ h),
              show (0 : ℝ) ≤ (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) by positivity]
        _ = _ := by ring
    · have hB_le : (((h - η) • denseSetB h 1 b₀).card : ℝ) ≤ (h : ℝ) ^ 2 * (k : ℝ) := by
        rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ h - η) with h1 | h2
        · rw [← h1, one_nsmul, denseSetB_card (by omega) hb₀3 (by omega)]
          have hbk : (b₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k _
          have hsq : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 h (by omega)
          nlinarith [show (0 : ℝ) ≤ (b₀ : ℝ) by positivity]
        · have hlb := lemmadense_b (by omega : 1 ≤ h) hb₀3 (by norm_num : 1 ≤ 1)
            (by omega : 1 ≤ (h - 1) * (b₀ - 2) + 1) h2 (by omega : h - η ≤ h)
          have hbk : b₀ ≤ k := Nat.sub_le k _
          exact_mod_cast hlb.le.trans (Nat.mul_le_mul_left (h ^ 2) hbk)
      have hrpow_η : (k : ℝ) ^ ((7 / 10 : ℝ) * (η : ℝ)) ≤
          (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1)) := by
        refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
        have hle_h1 : (η : ℝ) ≤ (h : ℝ) - 1 := by
          have : η ≤ h - 1 := by omega
          zify [show 1 ≤ h by omega] at this
          exact_mod_cast this
        linarith
      have hmul_k : (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1)) * (k : ℝ) =
          (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) := by
        nth_rw 2 [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add (by positivity)]
      calc ((η • sparseSetC h (fun _ ↦ 2) (fun _ ↦ 2) (c₀ - 4 * (h - 2))).card : ℝ) *
            (((h - η) • denseSetB h 1 b₀).card : ℝ)
          ≤ ((2 : ℝ) ^ h * (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1))) *
              ((h : ℝ) ^ 2 * (k : ℝ)) :=
            mul_le_mul (hC_le.trans (mul_le_mul h2_le hrpow_η (by positivity) (by positivity)))
              hB_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ h * (h : ℝ) ^ 2 * ((k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1)) * (k : ℝ)) := by
            ring
        _ = _ := by rw [hmul_k]
  calc ∑ η ∈ Finset.range (h + 1),
        ((η • sparseSetC h (fun _ ↦ 2) (fun _ ↦ 2) (c₀ - 4 * (h - 2))).card : ℝ) *
          (((h - η) • denseSetB h 1 b₀).card : ℝ)
      ≤ ∑ _η ∈ Finset.range (h + 1),
          (2 : ℝ) ^ h * (h : ℝ) ^ 2 * (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) :=
        Finset.sum_le_sum hterm
    _ = ((h : ℝ) + 1) * ((2 : ℝ) ^ h * (h : ℝ) ^ 2 *
          (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = _ := by ring

private lemma abUnion_interval_subset {h k : ℕ} (hh : 4 ≤ h) (hk : 2 ^ (20 * h ^ 2) ≤ k) :
    let b₀ := k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))
    Set.Icc ((h • abCornerOne h b₀ (k - b₀)).card) (Nat.choose (h + k - 1) h) ⊆
      Finset.sumsetSizeSet ℤ ⟨h, by omega⟩ k := by
  intro b₀ t ht
  have hb₀3 : 3 ≤ b₀ := by have := three_le_sub_floor hh hk; omega
  have hconn := isConnectedFamily_abUnion hh hk hb₀3 le_rfl
  rw [isConnectedFamily_iff] at hconn
  obtain ⟨a, b, hI⟩ := hconn.2
  have hc₀ : 2 ^ (14 * h ^ 2) ≤ k - b₀ := c_ge_pow_of_le_sub_floor hk le_rfl
  have hc₃ : 2 ^ (14 * h ^ 2) ≤ k - 3 :=
    c_ge_pow_of_le_sub_floor hk (by omega : 3 ≤ b₀)
  have hmem_lo : (h • abCornerOne h b₀ (k - b₀)).card ∈ Set.Icc a b := by
    rw [← hI]
    exact ⟨abCornerOne h b₀ (k - b₀), Finset.mem_biUnion.mpr ⟨b₀,
      Finset.mem_Icc.mpr ⟨hb₀3, le_rfl⟩, abCornerOne_mem_abFamily hh hc₀⟩, rfl⟩
  have hmem_hi : Nat.choose (h + k - 1) h ∈ Set.Icc a b := by
    rw [← hI, ← card_nsmul_abCornerOne_three hh hk]
    exact ⟨abCornerOne h 3 (k - 3), Finset.mem_biUnion.mpr ⟨3,
      Finset.mem_Icc.mpr ⟨le_rfl, hb₀3⟩, abCornerOne_mem_abFamily hh hc₃⟩, rfl⟩
  rw [Set.mem_Icc] at ht hmem_lo hmem_hi
  have ht_ab : t ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨hmem_lo.1.trans ht.1, ht.2.trans hmem_hi.2⟩
  rw [← hI] at ht_ab
  obtain ⟨A, hA_mem, hA_sum⟩ := ht_ab
  have hA_card : A.card = k := hconn.1 A hA_mem
  rw [← hA_sum]
  exact mem_sumsetSizeSet_of_fin_pi (one_le_compADim h) (h := ⟨h, by omega⟩) hA_card

private lemma abUnion_covers_quarter_pow {h k : ℕ} (hh : 4 ≤ h) (hk : 2 ^ (20 * h ^ 2) ≤ k) :
    Set.Icc (k ^ h / 4 ^ (2 * h ^ 2)) (Nat.choose (h + k - 1) h) ⊆
      Finset.sumsetSizeSet ℤ ⟨h, by omega⟩ k := by
  let b₀ := k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_trans (Nat.one_le_pow (20 * h ^ 2) 2 (by norm_num)) hk
  have hlo := card_nsmul_abCornerOne_lo_le hh hk
  dsimp only at hlo
  have hconst_le : ((h : ℝ) + 1) * (2 : ℝ) ^ h * (h : ℝ) ^ 2 * (4 : ℝ) ^ (2 * h ^ 2) ≤
      (2 : ℝ) ^ (6 * h ^ 2 * (h - 1)) := by
    have hsq := sq_le_two_pow hh
    have hh1 : h + 1 ≤ 2 ^ h := (by nlinarith : h + 1 ≤ h ^ 2).trans hsq
    have hh1r : (h : ℝ) + 1 ≤ (2 : ℝ) ^ h := by exact_mod_cast hh1
    have hsqr : (h : ℝ) ^ 2 ≤ (2 : ℝ) ^ h := by exact_mod_cast hsq
    have h4pow : (4 : ℝ) ^ (2 * h ^ 2) = (2 : ℝ) ^ (4 * h ^ 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        show 2 * (2 * h ^ 2) = 4 * h ^ 2 by ring]
    have hexp : 4 * h ^ 2 + 3 * h ≤ 6 * h ^ 2 * (h - 1) := by
      have h18 : 18 * h ^ 2 ≤ 6 * h ^ 2 * (h - 1) := by
        calc 18 * h ^ 2 = 6 * h ^ 2 * 3 := by ring
          _ ≤ 6 * h ^ 2 * (h - 1) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    calc ((h : ℝ) + 1) * (2 : ℝ) ^ h * (h : ℝ) ^ 2 * (4 : ℝ) ^ (2 * h ^ 2)
        ≤ (2 : ℝ) ^ h * (2 : ℝ) ^ h * (2 : ℝ) ^ h * (2 : ℝ) ^ (4 * h ^ 2) := by
          rw [h4pow]; gcongr
      _ = (2 : ℝ) ^ (4 * h ^ 2 + 3 * h) := by rw [← pow_add, ← pow_add, ← pow_add]; ring
      _ ≤ (2 : ℝ) ^ (6 * h ^ 2 * (h - 1)) := pow_le_pow_right₀ (by norm_num) hexp
  have h2_le_krpow : (2 : ℝ) ^ (6 * h ^ 2 * (h - 1)) ≤
      (k : ℝ) ^ ((3 / 10 : ℝ) * ((h : ℝ) - 1)) := by
    have hkr : (2 : ℝ) ^ (20 * h ^ 2) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexp_nonneg : 0 ≤ (3 / 10 : ℝ) * ((h : ℝ) - 1) := by
      have : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hkr hexp_nonneg
    have hlhs : ((2 : ℝ) ^ (20 * h ^ 2)) ^ ((3 / 10 : ℝ) * ((h : ℝ) - 1)) =
        (2 : ℝ) ^ (6 * h ^ 2 * (h - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      congr 1
      have h1h : 1 ≤ h := by omega
      push_cast [h1h]
      ring
    exact hlhs ▸ hpow
  have hmul_k : (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) *
      (k : ℝ) ^ ((3 / 10 : ℝ) * ((h : ℝ) - 1)) = (k : ℝ) ^ h := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
    congr 1
    ring
  have hprod_real : ((h • abCornerOne h b₀ (k - b₀)).card : ℝ) * (4 : ℝ) ^ (2 * h ^ 2) ≤
      (k : ℝ) ^ h := by
    calc ((h • abCornerOne h b₀ (k - b₀)).card : ℝ) * (4 : ℝ) ^ (2 * h ^ 2)
        ≤ (((h : ℝ) + 1) * (2 : ℝ) ^ h * (h : ℝ) ^ 2 * (4 : ℝ) ^ (2 * h ^ 2)) *
            (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) := by
          nlinarith [hlo, show (0 : ℝ) ≤ (4 : ℝ) ^ (2 * h ^ 2) by positivity]
      _ ≤ (k : ℝ) ^ ((3 / 10 : ℝ) * ((h : ℝ) - 1)) *
            (k : ℝ) ^ ((7 / 10 : ℝ) * ((h : ℝ) - 1) + 1) :=
          mul_le_mul_of_nonneg_right (hconst_le.trans h2_le_krpow) (by positivity)
      _ = (k : ℝ) ^ h := by rw [mul_comm, hmul_k]
  have hprod_nat : (h • abCornerOne h b₀ (k - b₀)).card * 4 ^ (2 * h ^ 2) ≤ k ^ h := by
    exact_mod_cast hprod_real
  have hlo_div : (h • abCornerOne h b₀ (k - b₀)).card ≤ k ^ h / 4 ^ (2 * h ^ 2) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hprod_nat
  intro t ht
  exact abUnion_interval_subset hh hk (Set.mem_Icc.mpr ⟨hlo_div.trans ht.1, ht.2⟩)

end LargeRangeUnion

section MainTheorems

/-- Proposition `lemmaMain`: for `h ≥ 4` and `ε > 0`, there exists `k₀` such
that for every `k > k₀`, the entire integer interval `[⌈ε * k ^ h⌉, Nat.choose (h + k - 1) h]` is
contained in `Finset.sumsetSizeSet ℤ h k`. -/
theorem lemmaMain (h : ℕ+) (hh : 4 ≤ (h : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k > k₀,
      Set.Icc (Nat.ceil (ε * (k : ℝ) ^ (h : ℕ))) (Nat.choose ((h : ℕ) + k - 1) h) ⊆
        Finset.sumsetSizeSet ℤ h k := by
  let C : ℝ := ((h : ℝ) + 1) * (2 : ℝ) ^ (h : ℕ) * (h : ℝ) ^ 2
  let k₀ : ℕ := Nat.ceil ((C / ε) ^ 2) + 2 ^ (20 * (h : ℕ) ^ 2)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk_pow : 2 ^ (20 * (h : ℕ) ^ 2) ≤ k := by dsimp [k₀] at hk; omega
  have hk_gt : (C / ε) ^ 2 < (k : ℝ) := by
    have h1 : (C / ε) ^ 2 ≤ (Nat.ceil ((C / ε) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((C / ε) ^ 2) < k := by
      dsimp only [k₀] at hk
      exact lt_of_le_of_lt (Nat.le_add_right _ _) hk
    have h2r : (Nat.ceil ((C / ε) ^ 2) : ℝ) < (k : ℝ) := by exact_mod_cast h2
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_trans (Nat.one_le_pow (20 * (h : ℕ) ^ 2) 2 (by norm_num)) hk_pow
  have hk_half : C / ε ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (C / ε) ^ 2 ≤ ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
      exact hk_gt.le
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp h1
  have hk_exp : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ ((3 / 10 : ℝ) * (((h : ℕ) : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by
      have : (4 : ℝ) ≤ ((h : ℕ) : ℝ) := by exact_mod_cast hh
      linarith)
  have hC_eps : C ≤ ε * (k : ℝ) ^ ((3 / 10 : ℝ) * (((h : ℕ) : ℝ) - 1)) := by
    have := hk_half.trans hk_exp
    rwa [div_le_iff₀ hε, mul_comm _ ε] at this
  have hmul_k : (k : ℝ) ^ ((7 / 10 : ℝ) * (((h : ℕ) : ℝ) - 1) + 1) *
      (k : ℝ) ^ ((3 / 10 : ℝ) * (((h : ℕ) : ℝ) - 1)) = (k : ℝ) ^ (h : ℕ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
    congr 1
    ring
  let b₀ := k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))
  have hlo := card_nsmul_abCornerOne_lo_le hh hk_pow
  dsimp only at hlo
  have hlo_eps : (((h : ℕ) • abCornerOne (h : ℕ) b₀ (k - b₀)).card : ℝ) ≤
      ε * (k : ℝ) ^ (h : ℕ) := by
    calc (((h : ℕ) • abCornerOne (h : ℕ) b₀ (k - b₀)).card : ℝ)
        ≤ C * (k : ℝ) ^ ((7 / 10 : ℝ) * (((h : ℕ) : ℝ) - 1) + 1) := hlo
      _ ≤ (ε * (k : ℝ) ^ ((3 / 10 : ℝ) * (((h : ℕ) : ℝ) - 1))) *
            (k : ℝ) ^ ((7 / 10 : ℝ) * (((h : ℕ) : ℝ) - 1) + 1) :=
          mul_le_mul_of_nonneg_right hC_eps (by positivity)
      _ = ε * (k : ℝ) ^ (h : ℕ) := by rw [mul_assoc, mul_comm _ ((k : ℝ) ^ _), hmul_k]
  have hlo_ceil : ((h : ℕ) • abCornerOne (h : ℕ) b₀ (k - b₀)).card ≤
      Nat.ceil (ε * (k : ℝ) ^ (h : ℕ)) :=
    Nat.cast_le.mp (hlo_eps.trans (Nat.le_ceil _))
  intro t ht
  exact abUnion_interval_subset hh hk_pow (Set.mem_Icc.mpr ⟨hlo_ceil.trans ht.1, ht.2⟩)

/-- Explicit threshold from Remark `remarkasterisk`: for every `h : ℕ+`,
the full-range characterization holds for every `k > 2 ^ (20 * (h : ℕ) ^ 2) - 1`. -/
theorem remarkasterisk (h : ℕ+) {k : ℕ} (hk : 2 ^ (20 * (h : ℕ) ^ 2) - 1 < k) :
    Finset.sumsetSizeSet ℤ h k =
      Set.Icc ((h : ℕ) * k - (h : ℕ) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (Finset.rajagopalMissingSet h k : Set ℕ) := by
  have hk_pow : 2 ^ (20 * (h : ℕ) ^ 2) ≤ k := by
    have : 1 ≤ 2 ^ (20 * (h : ℕ) ^ 2) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hk3 : 3 ≤ k := by
    have : 2 ^ 20 ≤ 2 ^ (20 * (h : ℕ) ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (by have := h.pos; nlinarith)
    omega
  rcases Nat.lt_or_ge (h : ℕ) 4 with hh4 | hh4
  · have hcases : (h : ℕ) = 1 ∨ (h : ℕ) = 2 ∨ (h : ℕ) = 3 := by have := h.pos; omega
    have hmul : (h : ℕ) * (k - 1) + 1 = (h : ℕ) * k - (h : ℕ) + 1 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rcases hcases with h1 | h2 | h3
    · have hh_eq : h = 1 := PNat.coe_injective h1
      subst hh_eq
      simp only [PNat.val_ofNat] at hmul ⊢
      simpa [hmul] using Finset.rajagopalFullRange_one (by omega : 1 < k)
    · have hh_eq : h = 2 := PNat.coe_injective h2
      subst hh_eq
      simp only [PNat.val_ofNat] at hmul ⊢
      simpa [hmul] using Finset.rajagopalFullRange_two (by omega : 2 < k)
    · have hh_eq : h = 3 := PNat.coe_injective h3
      subst hh_eq
      have hmul_mem := Finset.mul_mem_sumsetSizeSet_int 3 hk3
      rw [thmh3 (by omega : 2 < k)] at hmul_mem
      have h9_le : 3 * k ≤ Nat.choose (k + 2) 3 := by
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc, PNat.val_ofNat] at hmul_mem
        omega
      simp only [PNat.val_ofNat]
      rw [thmh3 (by omega : 2 < k), rajagopalMissingSet_three hk3]
      ext t
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc, Set.mem_sdiff, Finset.mem_coe,
        Finset.mem_singleton]
      rw [show 3 + k - 1 = k + 2 by omega]
      omega
  · refine Set.Subset.antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · refine ⟨(trivial_bound (by omega : 1 ≤ k)).1 ht, ?_⟩
      exact Set.disjoint_right.mp (mainthm h k) ht
    · obtain ⟨ht_Icc, ht_miss⟩ := ht
      rw [Set.mem_Icc] at ht_Icc
      rcases le_or_gt t (k ^ (h : ℕ) / 4 ^ (2 * (h : ℕ) ^ 2)) with hle | hgt
      · have hk_quad : 4 ^ (h : ℕ) * (h : ℕ) ^ 2 < k := by
          have hsq := sq_le_two_pow hh4
          have hpow1 : 4 ^ (h : ℕ) * (h : ℕ) ^ 2 ≤ 2 ^ (3 * (h : ℕ)) := by
            calc 4 ^ (h : ℕ) * (h : ℕ) ^ 2
                = (2 ^ 2) ^ (h : ℕ) * (h : ℕ) ^ 2 := by norm_num
              _ = 2 ^ (2 * (h : ℕ)) * (h : ℕ) ^ 2 := by rw [← pow_mul]
              _ ≤ 2 ^ (2 * (h : ℕ)) * 2 ^ (h : ℕ) := Nat.mul_le_mul_left _ hsq
              _ = 2 ^ (3 * (h : ℕ)) := by
                  rw [← pow_add, show 2 * (h : ℕ) + (h : ℕ) = 3 * (h : ℕ) by ring]
          have hpow2 : 2 ^ (3 * (h : ℕ)) < 2 ^ (20 * (h : ℕ) ^ 2) :=
            Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
          exact (hpow1.trans_lt hpow2).trans_le hk_pow
        exact lemmaQuadratic h hk_quad ⟨Set.mem_Icc.mpr ⟨ht_Icc.1, hle⟩, ht_miss⟩
      · exact abUnion_covers_quarter_pow hh4 hk_pow (Set.mem_Icc.mpr ⟨hgt.le, ht_Icc.2⟩)

/-- Theorem `thmgeneralh`: for every `h : ℕ+`, there exists `k₀` such
that for all `k > k₀`,
`sumsetSizeSet ℤ h k = [h * k - h + 1, choose (h + k - 1) h] \ rajagopalMissingSet h k`. -/
theorem thmgeneralh (h : ℕ+) :
    ∃ k₀ : ℕ, ∀ k > k₀,
      Finset.sumsetSizeSet ℤ h k =
        Set.Icc ((h : ℕ) * k - (h : ℕ) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
          (Finset.rajagopalMissingSet h k : Set ℕ) :=
  ⟨2 ^ (20 * (h : ℕ) ^ 2) - 1, fun _ hk ↦ remarkasterisk h hk⟩

/-- `Finset.RajagopalAsymptoticRange` holds unconditionally. -/
theorem rajagopalAsymptoticRange_holds : Finset.RajagopalAsymptoticRange := by
  rw [Finset.rajagopalAsymptoticRange_iff]
  refine ⟨mainthm, fun h ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := thmgeneralh h
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk)
  rw [hk₀ k hk, Nat.mul_sub_left_distrib, Nat.mul_one]

end MainTheorems

section FutureDirections

/-- Minimal natural number `k_h'` (Section 5.1) such that the exact range formula holds for all
`k > k_h'`. -/
noncomputable def minimalThreshold (h : ℕ+) : ℕ :=
  sInf {k₀ : ℕ | ∀ k > k₀,
    Finset.sumsetSizeSet ℤ h k =
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (Finset.rajagopalMissingSet h k : Set ℕ)}

theorem minimalThreshold_def (h : ℕ+) :
    minimalThreshold h =
      sInf {k₀ : ℕ | ∀ k > k₀,
        Finset.sumsetSizeSet ℤ h k =
          Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
            (Finset.rajagopalMissingSet h k : Set ℕ)} := by
  rfl

/-- Characterization of `minimalThreshold h` via `Nat.sInf_mem`. -/
theorem minimalThreshold_spec (h : ℕ+) :
    ∀ k > minimalThreshold h,
      Finset.sumsetSizeSet ℤ h k =
        Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
          (Finset.rajagopalMissingSet h k : Set ℕ) := by
  have hne : {k₀ : ℕ | ∀ k > k₀,
      Finset.sumsetSizeSet ℤ h k =
        Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
          (Finset.rajagopalMissingSet h k : Set ℕ)}.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := (Finset.rajagopalAsymptoticRange_iff.mp rajagopalAsymptoticRange_holds).2 h
    exact ⟨k₀, hk₀⟩
  exact Nat.sInf_mem hne

/-- Upper bound on `minimalThreshold h` from any valid threshold `k₀`. -/
theorem minimalThreshold_le (h : ℕ+) {k₀ : ℕ}
    (hk₀ : ∀ k > k₀,
      Finset.sumsetSizeSet ℤ h k =
        Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
          (Finset.rajagopalMissingSet h k : Set ℕ)) :
    minimalThreshold h ≤ k₀ :=
  Nat.sInf_le hk₀

/-- Exponential upper bound `k_h' ≤ 2 ^ (20 * h ^ 2)` from Remark `remarkasterisk`. -/
theorem minimalThreshold_le_exp (h : ℕ+) :
    minimalThreshold h ≤ 2 ^ (20 * (h : ℕ) ^ 2) := by
  refine minimalThreshold_le h fun k hk ↦ ?_
  have h1pow : 1 ≤ 2 ^ (20 * (h : ℕ) ^ 2) := Nat.one_le_pow _ 2 (by norm_num)
  have hk' : 2 ^ (20 * (h : ℕ) ^ 2) - 1 < k := by omega
  have h1 : 1 ≤ k := by omega
  simpa [Nat.mul_sub_left_distrib] using remarkasterisk h hk'

/-- Section 5.1 reformulation: `Finset.RajagopalFullRangeConjecture` is equivalent to
`minimalThreshold h ≤ h` for every `h : ℕ+`. -/
theorem rajagopalFullRangeConjecture_iff_minimal_threshold :
    Finset.RajagopalFullRangeConjecture ↔ ∀ h : ℕ+, minimalThreshold h ≤ (h : ℕ) := by
  rw [Finset.rajagopalFullRangeConjecture_iff]
  constructor
  · intro hconj h
    exact minimalThreshold_le h (fun k hk ↦ hconj h k hk)
  · intro hle h k hk
    exact minimalThreshold_spec h k (lt_of_le_of_lt (hle h) hk)

/-- Tightness of `Finset.RajagopalDiameterLowerBoundConjecture` (Section 5.2): for every `k ≥ 3`
and `d ≥ k - 1`, `Icc 0 (k - 2) ∪ {d}` has cardinality `k` and diameter `d`. -/
theorem rajagopalDiameterLowerBound_tight {k d : ℕ} (hk : 3 ≤ k) (hd : k - 1 ≤ d) :
    let A : Finset ℤ := Finset.Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(d : ℤ)}
    A.card = k ∧ Finset.intDiam A = d := by
  intro A
  have hd_not : (d : ℤ) ∉ Finset.Icc (0 : ℤ) ((k : ℤ) - 2) := by
    rw [Finset.mem_Icc]
    omega
  have hcard : A.card = k := by
    dsimp only [A]
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hd_not, Int.card_Icc]
    omega
  have h0 : (0 : ℤ) ∈ A := Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h1 : (1 : ℤ) ∈ A := Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hnn : ∀ x ∈ A, 0 ≤ x := fun x hx ↦ by
    simp only [A, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx
    omega
  have hgcd : A.gcd Int.natAbs = 1 :=
    Nat.dvd_one.mp (by simpa using Finset.gcd_dvd (f := Int.natAbs) h1)
  have hnorm : PaperLib.Finset.IsNormalized A :=
    PaperLib.Finset.isNormalized_iff.mpr ⟨h0, hnn, hgcd⟩
  have hmax : A.max' hnorm.nonempty = (d : ℤ) := by
    refine le_antisymm ?_ (Finset.le_max' A (d : ℤ) (Finset.mem_union_right _ (by simp)))
    rw [Finset.max'_le_iff]
    intro x hx
    simp only [A, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx
    omega
  refine ⟨hcard, ?_⟩
  rw [Finset.IsNormalized.intDiam_eq_max' hnorm, hmax, Int.toNat_natCast]

/-- Trivial diameter upper bound (Section 5.2): `(h • A).card ≤ h * Finset.intDiam A + 1` for
every nonempty `A : Finset ℤ` and `h : ℕ`. -/
theorem card_nsmul_le_mul_intDiam_add_one {A : Finset ℤ} (hA : A.Nonempty) (h : ℕ) :
    (h • A).card ≤ h * Finset.intDiam A + 1 := by
  obtain ⟨a, step, _, hsub⟩ := Finset.exists_isAPCover_intDiam hA
  have hsub_ns : h • A ⊆ (Finset.range (h * Finset.intDiam A + 1)).image
      fun i : ℕ ↦ (h : ℤ) * a + (i : ℤ) * step := by
    induction h with
    | zero =>
      intro z hz
      rw [zero_nsmul, Finset.mem_zero] at hz
      subst hz
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    | succ m ih =>
      intro z hz
      rw [succ_nsmul, Finset.mem_add] at hz
      obtain ⟨u, hu, v, hv, rfl⟩ := hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (ih hu)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hsub hv)
      rw [Finset.mem_range] at hi hj
      refine Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · push_cast; ring
  exact (Finset.card_le_card hsub_ns).trans
    (Finset.card_image_le.trans (by rw [Finset.card_range]))

private lemma card_nsmul_Icc_union_singleton_ge {h k d : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k)
    (hd : 2 * k - 2 ≤ d) :
    2 * h * k - 2 * h - k + 1 ≤ (h • (Finset.Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(d : ℤ)})).card := by
  let S := Finset.Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(d : ℤ)}
  have hunion : h • S = (Finset.range (h + 1)).biUnion fun t ↦
      Finset.Icc ((t : ℤ) * (d : ℤ)) ((t : ℤ) * (d : ℤ) + ((h - t : ℕ) : ℤ) * ((k : ℤ) - 2)) := by
    induction h with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · have hm1 : m = 1 := by omega
        subst hm1
        change 2 • S = _
        rw [two_nsmul]
        ext z
        simp only [Finset.mem_add, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, S,
          Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨x, hx | rfl, y, hy | rfl, rfl⟩
          · exact ⟨0, by omega, by omega, by omega⟩
          · exact ⟨1, by omega, by omega, by omega⟩
          · exact ⟨1, by omega, by omega, by omega⟩
          · exact ⟨2, by omega, by omega, by omega⟩
        · rintro ⟨t, ht, hzL, hzR⟩
          rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
          · have hIcc : z ∈ Finset.Icc (0 : ℤ) ((k : ℤ) - 2) +
                Finset.Icc (0 : ℤ) ((k : ℤ) - 2) := by
              rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega), add_zero,
                Finset.mem_Icc]
              exact ⟨by omega, by omega⟩
            obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hIcc
            exact ⟨x, Or.inl (Finset.mem_Icc.mp hx), y, Or.inl (Finset.mem_Icc.mp hy), rfl⟩
          · exact ⟨d, Or.inr rfl, z - d, Or.inl (by omega), by ring⟩
          · exact ⟨d, Or.inr rfl, d, Or.inr rfl, by omega⟩
      · rw [succ_nsmul, ih hm2]
        ext z
        simp only [Finset.mem_add, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, S,
          Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨u, ⟨t, ht, huL, huR⟩, b, hb | rfl, rfl⟩
          · refine ⟨t, by omega, by linarith, ?_⟩
            rw [show ((m + 1 - t : ℕ) : ℤ) = ((m - t : ℕ) : ℤ) + 1 by omega]; linarith
          · refine ⟨t + 1, by omega, by push_cast; linarith, ?_⟩
            rw [show m + 1 - (t + 1) = m - t by omega]; push_cast; linarith
        · rintro ⟨t, ht, hzL, hzR⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | ht_lt
          · rw [Nat.sub_self] at hzR; simp only [Nat.cast_zero, zero_mul, add_zero] at hzR
            refine ⟨(m : ℤ) * (d : ℤ), ⟨m, by omega, by simp⟩, (d : ℤ), Or.inr rfl, ?_⟩
            rw [le_antisymm hzR hzL]; push_cast; ring
          · have hIcc : z ∈ Finset.Icc ((t : ℤ) * (d : ℤ))
                ((t : ℤ) * (d : ℤ) + ((m - t : ℕ) : ℤ) * ((k : ℤ) - 2)) +
                Finset.Icc (0 : ℤ) ((k : ℤ) - 2) := by
              rw [PaperLib.Finset.Icc_add_Icc_int (le_add_of_nonneg_right
                  (mul_nonneg (Nat.cast_nonneg _) (by omega))) (by omega),
                add_zero, Finset.mem_Icc]
              refine ⟨hzL, ?_⟩
              have hcast : ((m + 1 - t : ℕ) : ℤ) = ((m - t : ℕ) : ℤ) + 1 := by omega
              rw [hcast] at hzR
              linarith
            obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_add.mp hIcc
            rw [Finset.mem_Icc] at hu hb; exact ⟨u, ⟨t, by omega, hu.1, hu.2⟩, b, Or.inl hb, rfl⟩
  let L : ℕ → ℤ := fun t ↦ (t : ℤ) * (d : ℤ)
  let R : ℕ → ℤ := fun t ↦ (t : ℤ) * (d : ℤ) + ((h - t : ℕ) : ℤ) * ((k : ℤ) - 2)
  have hLR : ∀ t ≤ h, L t ≤ R t := fun t _ ↦ by
    have : 0 ≤ ((h - t : ℕ) : ℤ) * ((k : ℤ) - 2) := mul_nonneg (Nat.cast_nonneg _) (by omega)
    dsimp [L, R]; linarith
  have hL_mono : ∀ t < h, L t < L (t + 1) := fun t _ ↦ by
    dsimp [L]
    have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
    linarith
  have hR_mono : ∀ t < h, R t < R (t + 1) := fun t ht ↦ by
    dsimp [R]
    rw [show ((h - t : ℕ) : ℤ) = ((h - (t + 1) : ℕ) : ℤ) + 1 by omega]
    have hkd : (k : ℤ) - 2 < (d : ℤ) := by omega
    linarith
  change ((h • S).card) ≥ _
  rw [hunion]
  change _ ≤ ((Finset.range (h + 1)).biUnion fun t ↦ Finset.Icc (L t) (R t)).card
  rw [card_biUnion_Icc_int_of_strictMono hLR hL_mono hR_mono]
  have h0 : (R 0 - L 0).toNat + 1 = h * (k - 2) + 1 := by
    dsimp [L, R]
    simp only [zero_mul, zero_add, sub_zero]
    zify [show 2 ≤ k by omega]
    rw [Int.toNat_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by omega))]
  have hterm : ∀ t ∈ Finset.range h,
      min (R (t + 1) - R t).toNat ((R (t + 1) - L (t + 1)).toNat + 1) =
        min (d - (k - 2)) ((h - (t + 1)) * (k - 2) + 1) := fun t ht ↦ by
    rw [Finset.mem_range] at ht
    have hRd : R (t + 1) - R t = (((d - (k - 2) : ℕ) : ℤ)) := by
      dsimp [R]; rw [show ((h - t : ℕ) : ℤ) = ((h - (t + 1) : ℕ) : ℤ) + 1 by omega]
      zify [show 2 ≤ k by omega, show k - 2 ≤ d by omega]; ring
    have hRL : R (t + 1) - L (t + 1) = ((h - (t + 1) : ℕ) : ℤ) * ((k : ℤ) - 2) := by
      dsimp [L, R]; ring
    have hRL_nat : (R (t + 1) - L (t + 1)).toNat = (h - (t + 1)) * (k - 2) := by
      rw [hRL]; zify [show 2 ≤ k by omega]
      exact Int.toNat_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by omega))
    rw [hRd, Int.toNat_natCast, hRL_nat]
  rw [h0, Finset.sum_congr rfl hterm]
  have hrefl : ∑ t ∈ Finset.range h, min (d - (k - 2)) ((h - 1 - t) * (k - 2) + 1) =
      ∑ t ∈ Finset.range h, min (d - (k - 2)) ((h - (t + 1)) * (k - 2) + 1) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.mem_range] at ht; rw [show h - 1 - t = h - (t + 1) by omega]
  rw [← hrefl, Finset.sum_range_reflect (fun u ↦ min (d - (k - 2)) (u * (k - 2) + 1)) h]
  have hsplit : ∑ u ∈ Finset.range h, min (d - (k - 2)) (u * (k - 2) + 1) ≥
      1 + (k - 1) + (h - 2) * k := by
    have hsum_lo : ∑ u ∈ Finset.range h, min (d - (k - 2)) (u * (k - 2) + 1) ≥
        ∑ u ∈ Finset.range h, if u = 0 then 1 else if u = 1 then k - 1 else k := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      split_ifs with h0' h1'
      · subst h0'; simp only [zero_mul, zero_add]; omega
      · subst h1'; simp only [one_mul]; omega
      · have hu2 : 2 ≤ u := by omega
        have h2k : 2 * (k - 2) ≤ u * (k - 2) := Nat.mul_le_mul_right _ hu2
        omega
    have hsum_eval : ∑ u ∈ Finset.range h, (if u = 0 then 1 else if u = 1 then k - 1 else k) =
        1 + (k - 1) + (h - 2) * k := by
      have h01 : 0 < h := by omega
      have h12 : 1 < h := by omega
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot h01,
        Finset.sum_eq_sum_Ico_succ_bot h12]
      have hrest : ∑ u ∈ Finset.Ico 2 h, (if u = 0 then 1 else if u = 1 then k - 1 else k) =
          (h - 2) * k := by
        have hcongr : ∀ u ∈ Finset.Ico 2 h,
            (if u = 0 then 1 else if u = 1 then k - 1 else k) = k := fun u hu ↦ by
          rw [Finset.mem_Ico] at hu
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      rw [hrest]
      simp only [↓reduceIte, one_ne_zero]
      ring
    linarith
  rw [Nat.sub_sub]
  zify [show 2 ≤ h by omega, show 2 ≤ k by omega, show 1 ≤ k by omega,
    show 2 * h + k ≤ 2 * h * k by nlinarith] at hsplit ⊢
  nlinarith

private lemma choose_two_le_of_le_half {n m : ℕ} (hm2 : 2 ≤ m) (hm_half : m ≤ n / 2) :
    Nat.choose n 2 ≤ Nat.choose n m := by
  induction m, hm2 using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Conditional gap (Section 5.2): assuming `Finset.RajagopalDiameterLowerBoundConjecture`,
whenever `3 ≤ k` and `h > k + 1`, the integer `2 * h * k - 3 * h + 2` lies inside
`[h * (k - 1) + 1, choose (h + k - 1) h] \ rajagopalMissingSet h k` yet does not belong to
`Finset.sumsetSizeSet ℤ h k`. -/
theorem gap_implied_by_conjlargeh
    (hconj : Finset.RajagopalDiameterLowerBoundConjecture)
    (h : ℕ+) {k : ℕ} (hk : 3 ≤ k) (hhk : k + 1 < (h : ℕ)) :
    let t := 2 * (h : ℕ) * k - 3 * (h : ℕ) + 2
    t ∈ Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
      (Finset.rajagopalMissingSet h k : Set ℕ) ∧
      t ∉ Finset.sumsetSizeSet ℤ h k := by
  intro t
  have hh5 : 5 ≤ (h : ℕ) := by omega
  have hlo : (h : ℕ) * (k - 1) + 1 ≤ t := by
    dsimp [t]
    zify [show 1 ≤ k by omega, show 3 * (h : ℕ) ≤ 2 * (h : ℕ) * k by nlinarith]
    nlinarith
  have hhi : t ≤ Nat.choose ((h : ℕ) + k - 1) h := by
    have hch1 : Nat.choose ((h : ℕ) + k - 1) 2 ≤ Nat.choose ((h : ℕ) + k - 1) (k - 1) :=
      choose_two_le_of_le_half (by omega) (by omega)
    have hch2 : Nat.choose ((h : ℕ) + k - 1) (k - 1) = Nat.choose ((h : ℕ) + k - 1) h := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ (h : ℕ) + k - 1),
        show (h : ℕ) + k - 1 - (k - 1) = (h : ℕ) by omega]
    have hch_two : t ≤ Nat.choose ((h : ℕ) + k - 1) 2 := by
      rw [Nat.choose_two_right]
      have hmul : 2 * t ≤ ((h : ℕ) + k - 1) * ((h : ℕ) + k - 1 - 1) := by
        dsimp [t]
        rw [show (h : ℕ) + k - 1 - 1 = (h : ℕ) + k - 2 by omega]
        zify [show 1 ≤ (h : ℕ) + k by omega, show 2 ≤ (h : ℕ) + k by omega,
          show 3 * (h : ℕ) ≤ 2 * (h : ℕ) * k by nlinarith]
        nlinarith [sq_nonneg ((h : ℤ) - (k : ℤ))]
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    exact hch_two.trans (hch1.trans_eq hch2)
  have hnot_miss : t ∉ (Finset.rajagopalMissingSet h k : Set ℕ) := fun hm ↦ by
    have hb := (mem_rajagopalMissingSet_bounds (Finset.mem_coe.mp hm)).2
    dsimp [t] at hb
    rw [Nat.sub_sub] at hb
    have h3hk : 3 * (h : ℕ) + k ≤ 2 * (h : ℕ) * k := by nlinarith
    zify [show 3 * (h : ℕ) ≤ 2 * (h : ℕ) * k by nlinarith, h3hk] at hb
    linarith
  refine ⟨⟨Set.mem_Icc.mpr ⟨hlo, hhi⟩, hnot_miss⟩, fun ht ↦ ?_⟩
  rw [Finset.mem_sumsetSizeSet_iff] at ht
  obtain ⟨A, hAcard, hAsum⟩ := ht
  rw [Finset.pnatSumset_eq_nsmul] at hAsum
  by_cases hdiam : Finset.intDiam A ≤ 2 * k - 3
  · have hup := card_nsmul_le_mul_intDiam_add_one (Finset.card_pos.mp (by omega : 0 < A.card)) h
    have hmul : (h : ℕ) * Finset.intDiam A ≤ (h : ℕ) * (2 * k - 3) :=
      Nat.mul_le_mul_left _ hdiam
    dsimp [t] at hAsum
    have h2k : 3 ≤ 2 * k := by omega
    have h3hk : 3 * (h : ℕ) ≤ 2 * (h : ℕ) * k := by nlinarith
    zify [h2k, h3hk] at hup hmul hAsum
    linarith
  · have hconj_A := Finset.rajagopalDiameterLowerBoundConjecture_iff.mp hconj h k hk A hAcard
    have hge := card_nsmul_Icc_union_singleton_ge (by omega : 2 ≤ (h : ℕ)) hk
      (by omega : 2 * k - 2 ≤ Finset.intDiam A)
    dsimp [t] at hAsum
    rw [Nat.sub_sub] at hge
    have hsub1 : 3 * (h : ℕ) ≤ 2 * (h : ℕ) * k := by nlinarith
    have hsub2 : 2 * (h : ℕ) + k ≤ 2 * (h : ℕ) * k := by nlinarith
    zify [hsub1, hsub2] at hAsum hge
    have hconj_z :
        (((h : ℕ) • (Finset.Icc (0 : ℤ) ((k : ℤ) - 2) ∪
          {(Finset.intDiam A : ℤ)})).card : ℤ) ≤ (((h : ℕ) • A).card : ℤ) :=
      Int.ofNat_le.mpr hconj_A
    linarith

/-- Assuming `Finset.RajagopalDiameterLowerBoundConjecture`, the full-range formula from
Conjecture `mainconj` fails whenever `3 ≤ k` and `h > k + 1`. -/
theorem fullRangeFormula_false_of_conjlargeh
    (hconj : Finset.RajagopalDiameterLowerBoundConjecture)
    (h : ℕ+) {k : ℕ} (hk : 3 ≤ k) (hhk : k + 1 < (h : ℕ)) :
    Finset.sumsetSizeSet ℤ h k ≠
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (Finset.rajagopalMissingSet h k : Set ℕ) := by
  intro heq
  have hgap := gap_implied_by_conjlargeh hconj h hk hhk
  rw [heq] at hgap
  exact hgap.2 hgap.1

/-- Canonical definition of the restricted sumset-size range `\widehat{\calr}(h,k)` from
Section 5.3 (`\ref{sectfuturedirections}`). -/
theorem restrictedSumsetSizeSet_int_def (h : ℕ+) (k : ℕ) :
    Finset.restrictedSumsetSizeSet ℤ h k =
      {t : ℕ | ∃ A : Finset ℤ, A.card = k ∧ (Finset.restrictedSumset h A).card = t} :=
  Finset.restrictedSumsetSizeSet_def ℤ h k

/-- Two-fold restricted sumset-size range `\widehat{\calr}(2,k)` in `ℤ` for `k ≥ 2`. -/
theorem restrictedSumsetSizeSet_two_int {k : ℕ} (hk : 2 ≤ k) :
    Finset.restrictedSumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 3) (k * (k - 1) / 2) :=
  Finset.two_restrictedSumsetSizeSet_int_eq hk

end FutureDirections

end Papers.arxiv_2510_23022
