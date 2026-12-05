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
public import Papers.arxiv_2510_23022.HypercubeAndGenFunc
public import Papers.arxiv_2510_23022.ComponentGenFuncs
public import Papers.arxiv_2510_23022.SparseProductFormulas
public import Papers.arxiv_2510_23022.SparseProductBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Stepwise Sumset Bounds for `A = B_{j, b} ⊔ C`

Explicit nonasymptotic bounds on the change in `|h A|` when incrementing a single sparse parameter
`s_μ` (`3 ≤ μ ≤ h`) or `t_μ` (`2 ≤ μ ≤ h - 1`) while decrementing `t_h`, corresponding to
`(\star)`, `(\star\star)`, and `\eqref{eq501}`–`\eqref{eq504}` of Section 4.3.4 in Isaac Rajagopal,
*Possible Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026).

## Main declarations

* `Papers.arxiv_2510_23022.card_nsmul_abSet_step_s_top`
* `Papers.arxiv_2510_23022.card_nsmul_abSet_step_s`
* `Papers.arxiv_2510_23022.card_nsmul_abSet_step_t`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 4.3.4:
* Unit drop `\delta_1 = 1` for `s_h ↦ s_h + 1` (L718): `card_nsmul_abSet_step_s_top`.
* Bounds `\eqref{eq501}`–`\eqref{eq502}` for `s_μ ↦ s_μ + 1` (`3 ≤ μ ≤ h - 1`, L722–725):
  `card_nsmul_abSet_step_s`.
* Bounds `\eqref{eq503}`–`\eqref{eq504}` for `t_μ ↦ t_μ + 1` (`2 ≤ μ ≤ h - 1`, L726–729):
  `card_nsmul_abSet_step_t`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section StepBounds

/-- Exact unit drop `|h A| = |h A'| + 1` when incrementing `s_h` by `1` and decrementing `t_h`
by `1`. -/
theorem card_nsmul_abSet_step_s_top {h j b c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, 2 ≤ s m ∧ s m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)))
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), 2 ≤ t m ∧ t m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)))
    (hsum : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    (h • abSet h j b s t th).card =
      (h • abSet h j b (Function.update s h (s h + 1)) t (th - 1)).card + 1 := by
  have hth := th_ge_three_fourths hh hc (fun m hm ↦ (hs m hm).2) (fun m hm ↦ (ht m hm).2) hsum
  have hh_mem : h ∈ Finset.Icc 3 h := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hdiff := genFunc_sparseSetC_diff_s hh hh_mem (hs h hh_mem).1 hth.2.1 hsum
  have hcoeff : ∀ η ≤ h,
      ((η • sparseSetC h s t th).card : ℝ) -
        ((η • sparseSetC h (Function.update s h (s h + 1)) t (th - 1)).card : ℝ) =
      if η = h then 1 else 0 := by
    intro η hη
    have heq := (seriesTruncEq_iff.mp hdiff) η hη
    rw [map_sub, coeff_genFunc, coeff_genFunc] at heq
    rw [heq, mul_left_comm, PowerSeries.coeff_X_pow_mul']
    split_ifs with hleh h_eq
    · subst η
      rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hinv0 : PowerSeries.coeff 0 (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹) = 1 := by simp
      have hP0 := abs_coeff_one_sub_X_pow_pow_le (by omega : 1 ≤ h) (hs h hh_mem).1
        ((Nat.le_floor_iff (by positivity)).mp (hs h hh_mem).2)
      have hP := sparseSetC_prod_bound hh hc hs ht _ hP0.1 (fun i _ ↦ hP0.2 i)
        ((Finset.Icc 3 h).erase h) (Finset.Icc 2 (h - 1))
        (Finset.erase_subset _ _) Finset.Subset.rfl
      dsimp only at hP
      rw [hinv0, hP.1, mul_one]
    · exfalso; omega
    · exfalso; omega
    · rfl
  have hnat : ∀ η ≤ h,
      (η • sparseSetC h s t th).card =
        (η • sparseSetC h (Function.update s h (s h + 1)) t (th - 1)).card +
          (if η = h then 1 else 0) := fun η hη ↦ by
    have hr := hcoeff η hη
    split_ifs at hr ⊢
    · exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    · exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  rw [card_nsmul_abSet, card_nsmul_abSet, Finset.sum_range_succ, Finset.sum_range_succ,
    Nat.sub_self, zero_nsmul]
  simp only [Finset.card_zero, mul_one]
  have h0h := hnat h le_rfl
  rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at h0h
  rw [h0h]
  have hpref : ∑ η ∈ Finset.range h,
      (η • sparseSetC h s t th).card * ((h - η) • denseSetB h j b).card =
      ∑ η ∈ Finset.range h,
        (η • sparseSetC h (Function.update s h (s h + 1)) t (th - 1)).card *
          ((h - η) • denseSetB h j b).card := by
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [Finset.mem_range] at hη
    have h1 := hnat η (by omega)
    rw [ite_eq_right_iff.mpr (by omega), add_zero] at h1
    rw [h1]
  rw [hpref]
  ring

private lemma denseSetB_card_nsmul_le {h j b m : ℕ} (hh : 4 ≤ h) (hb : 3 ≤ b)
    (hj1 : 1 ≤ j) (hj : j ≤ (h - 1) * (b - 2) + 1) (hm : m ≤ h) :
    (m • denseSetB h j b).card ≤ h ^ 2 * b := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · rw [zero_nsmul, Finset.card_zero]
      exact Nat.mul_le_mul (Nat.one_le_pow 2 h (by omega)) (by omega : 1 ≤ b)
    · rw [one_nsmul, denseSetB_card (by omega) hb hj]
      have hsq : 1 ≤ h ^ 2 := Nat.one_le_pow 2 h (by omega)
      exact Nat.le_mul_of_pos_left b hsq
  · exact Nat.le_of_lt (lemmadense_b (by omega) hb hj1 hj hm2 hm)

private lemma sum_range_succ_succ_split {h : ℕ} (hh : 2 ≤ h) (f : ℕ → ℝ) :
    ∑ η ∈ Finset.range (h + 1), f η =
      (∑ η ∈ Finset.range (h - 1), f η) + f (h - 1) + f h := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_sub_one, Finset.sum_range_succ]

private lemma sum_diff_step_bounds {h j b c d₀ : ℕ} {scale : ℝ}
    (hh : 4 ≤ h) (hb : 3 ≤ b) (hj1 : 1 ≤ j) (hj : j ≤ (h - 1) * (b - 2) + 1)
    (hc : 2 ^ (14 * h ^ 2) ≤ c) (hd₀3 : 3 ≤ d₀) (hd₀h : d₀ ≤ h) (hscale : 0 ≤ scale)
    (C₁ C₂ : ℕ → ℕ)
    (hC_step : ∀ η ≤ h,
      (if η < d₀ then (0 : ℝ) else
        (3 / 4 : ℝ) * scale * (Nat.choose (η - d₀ + c - 1) (η - d₀) : ℝ)) ≤
        (C₁ η : ℝ) - (C₂ η : ℝ) ∧
      (C₁ η : ℝ) - (C₂ η : ℝ) ≤
        (if η < d₀ then (0 : ℝ) else
          (5 / 4 : ℝ) * scale * (Nat.choose (η - d₀ + c - 1) (η - d₀) : ℝ))) :
    (∑ η ∈ Finset.range (h + 1), C₂ η * ((h - η) • denseSetB h j b).card) ≤
        (∑ η ∈ Finset.range (h + 1), C₁ η * ((h - η) • denseSetB h j b).card) ∧
      (3 / 4 : ℝ) * scale * (Nat.choose (h - d₀ + c - 1) (h - d₀) : ℝ) +
          (if d₀ ≤ h - 1 then
            (3 / 4 : ℝ) * scale * (b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ)
          else 0) ≤
        ((∑ η ∈ Finset.range (h + 1), C₁ η * ((h - η) • denseSetB h j b).card : ℕ) : ℝ) -
          ((∑ η ∈ Finset.range (h + 1), C₂ η * ((h - η) • denseSetB h j b).card : ℕ) : ℝ) ∧
      ((∑ η ∈ Finset.range (h + 1), C₁ η * ((h - η) • denseSetB h j b).card : ℕ) : ℝ) -
          ((∑ η ∈ Finset.range (h + 1), C₂ η * ((h - η) • denseSetB h j b).card : ℕ) : ℝ) ≤
        scale * ((5 / 4 : ℝ) * (Nat.choose (h - d₀ + c - 1) (h - d₀) : ℝ) +
          if d₀ ≤ h - 1 then
            (2 : ℝ) * (b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ)
          else 0) := by
  have hc_pos : 1 ≤ c := Nat.one_le_of_lt (lt_of_lt_of_le (by positivity) hc)
  have hC_mono : ∀ η ≤ h, C₂ η ≤ C₁ η := fun η hη ↦ by
    have hlo := (hC_step η hη).1
    have hnn : (0 : ℝ) ≤ (C₁ η : ℝ) - (C₂ η : ℝ) := by
      split_ifs at hlo
      · exact hlo
      · exact hlo.trans' (by positivity)
    exact Nat.cast_le.mp (sub_nonneg.mp hnn)
  have hsum_mono : ∑ η ∈ Finset.range (h + 1), C₂ η * ((h - η) • denseSetB h j b).card ≤
      ∑ η ∈ Finset.range (h + 1), C₁ η * ((h - η) • denseSetB h j b).card :=
    Finset.sum_le_sum fun η hη ↦
      Nat.mul_le_mul_right _ (hC_mono η (Nat.lt_succ_iff.mp (Finset.mem_range.mp hη)))
  let D : ℕ → ℝ := fun η ↦ (C₁ η : ℝ) - (C₂ η : ℝ)
  have hD_nn : ∀ η ≤ h, 0 ≤ D η := fun η hη ↦ by
    have hlo := (hC_step η hη).1
    split_ifs at hlo
    · exact hlo
    · exact hlo.trans' (by positivity)
  have hdiff_sum :
      ((∑ η ∈ Finset.range (h + 1), C₁ η * ((h - η) • denseSetB h j b).card : ℕ) : ℝ) -
        ((∑ η ∈ Finset.range (h + 1), C₂ η * ((h - η) • denseSetB h j b).card : ℕ) : ℝ) =
      ∑ η ∈ Finset.range (h + 1), D η * (((h - η) • denseSetB h j b).card : ℝ) := by
    push_cast; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun η _ ↦ by dsimp [D]; ring
  have hlo_h := (hC_step h le_rfl).1
  rw [ite_eq_right_iff.mpr (by omega)] at hlo_h
  have hhi_h := (hC_step h le_rfl).2
  rw [ite_eq_right_iff.mpr (by omega)] at hhi_h
  rcases Nat.eq_or_lt_of_le hd₀h with rfl | hd₀_lt
  · rw [ite_eq_right_iff.mpr (by omega), add_zero, ite_eq_right_iff.mpr (by omega), add_zero]
    have hzero : ∑ η ∈ Finset.range d₀, D η * (((d₀ - η) • denseSetB d₀ j b).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun η hη ↦ by
        rw [Finset.mem_range] at hη
        have hlo := (hC_step η (by omega)).1
        have hhi := (hC_step η (by omega)).2
        rw [ite_eq_left_iff.mpr (fun hge ↦ absurd hη hge)] at hlo hhi
        rw [show D η = 0 from le_antisymm hhi hlo, zero_mul]
    have hsum_top : ∑ η ∈ Finset.range (d₀ + 1), D η * (((d₀ - η) • denseSetB d₀ j b).card : ℝ) =
        D d₀ := by
      rw [Finset.sum_range_succ, hzero, zero_add, Nat.sub_self, zero_nsmul]
      simp only [Finset.card_zero, Nat.cast_one, mul_one]
    rw [hdiff_sum, hsum_top]
    exact ⟨hsum_mono, hlo_h, by linarith⟩
  · have hd₀_le : d₀ ≤ h - 1 := by omega
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hd₀_le hnot),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hd₀_le hnot)]
    have hsplit2 : ∑ η ∈ Finset.range (h + 1), D η * (((h - η) • denseSetB h j b).card : ℝ) =
        (∑ η ∈ Finset.range (h - 1), D η * (((h - η) • denseSetB h j b).card : ℝ)) +
          D (h - 1) * (b : ℝ) + D h := by
      rw [sum_range_succ_succ_split (by omega : 2 ≤ h), Nat.sub_self, zero_nsmul,
        show h - (h - 1) = 1 by omega, one_nsmul, denseSetB_card (by omega) hb hj]
      simp only [Finset.card_zero, Nat.cast_one, mul_one]
    have hlo_h1 := (hC_step (h - 1) (by omega)).1
    rw [ite_eq_right_iff.mpr (by omega)] at hlo_h1
    have hhi_h1 := (hC_step (h - 1) (by omega)).2
    rw [ite_eq_right_iff.mpr (by omega)] at hhi_h1
    have htail_nn : 0 ≤ ∑ η ∈ Finset.range (h - 1), D η * (((h - η) • denseSetB h j b).card : ℝ) :=
      Finset.sum_nonneg fun η hη ↦
        mul_nonneg (hD_nn η (by rw [Finset.mem_range] at hη; omega)) (Nat.cast_nonneg _)
    have hlo_eq : (3 / 4 : ℝ) * scale * (Nat.choose (h - d₀ + c - 1) (h - d₀) : ℝ) +
        (3 / 4 : ℝ) * scale * (b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ) ≤
        ∑ η ∈ Finset.range (h + 1), D η * (((h - η) • denseSetB h j b).card : ℝ) := by
      rw [hsplit2]
      have hmul_b : (3 / 4 : ℝ) * scale * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ) *
          (b : ℝ) ≤ D (h - 1) * (b : ℝ) := mul_le_mul_of_nonneg_right hlo_h1 (Nat.cast_nonneg _)
      linarith
    have htail_hi : ∑ η ∈ Finset.range (h - 1), D η * (((h - η) • denseSetB h j b).card : ℝ) ≤
        scale * ((3 / 4 : ℝ) * (b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ)) := by
      have hterm : ∀ η ∈ Finset.range (h - 1),
          D η * (((h - η) • denseSetB h j b).card : ℝ) ≤
            scale * (((5 / 4 : ℝ) * (h : ℝ) ^ 3 / (c : ℝ)) *
              ((b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ))) := fun η hη ↦ by
        rw [Finset.mem_range] at hη
        have hD_hi := (hC_step η (by omega)).2
        have hB_hi : (((h - η) • denseSetB h j b).card : ℝ) ≤ (h : ℝ) ^ 2 * (b : ℝ) := by
          exact_mod_cast denseSetB_card_nsmul_le hh hb hj1 hj (by omega)
        by_cases hlt : η < d₀
        · rw [ite_eq_left_iff.mpr (fun hge ↦ absurd hlt hge)] at hD_hi
          exact (mul_nonpos_of_nonpos_of_nonneg hD_hi (Nat.cast_nonneg _)).trans (by positivity)
        · rw [ite_eq_right_iff.mpr (fun hlt' ↦ absurd hlt' hlt)] at hD_hi
          have hratio := choose_pred_ratio_le hc_pos (by omega : η - d₀ ≤ h - 1 - d₀)
          have hr_le : ((h - 1 - d₀ : ℕ) : ℝ) ^ (h - 1 - d₀ - (η - d₀)) ≤
              (h : ℝ) ^ (h - 1 - d₀ - (η - d₀)) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : h - 1 - d₀ ≤ h)) _
          have hcr_div : (Nat.choose (η - d₀ + c - 1) (η - d₀) : ℝ) ≤
              ((h : ℝ) / (c : ℝ)) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ) := by
            have h1 : (Nat.choose (η - d₀ + c - 1) (η - d₀) : ℝ) ≤
                ((h : ℝ) / (c : ℝ)) ^ (h - 1 - d₀ - (η - d₀)) *
                  (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ) := by
              rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by exact_mod_cast hc_pos) _)]
              exact hratio.trans (mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg _))
            have hhc1 : (h : ℝ) / (c : ℝ) ≤ 1 := by
              rw [div_le_one (by exact_mod_cast hc_pos)]
              have h1c : (c : ℝ) ^ (1 / 10 : ℝ) ≤ (c : ℝ) :=
                (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc_pos) (by norm_num)).trans_eq
                  (Real.rpow_one _)
              have hh4 : (h : ℝ) ≤ 8 * (h : ℝ) ^ 4 := by
                have : h ≤ 8 * h ^ 4 :=
                  le_trans (Nat.le_self_pow (by norm_num : 4 ≠ 0) h) (by omega)
                exact_mod_cast this
              linarith [eight_mul_pow_four_le_c_rpow hh hc]
            have hpow_le : ((h : ℝ) / (c : ℝ)) ^ (h - 1 - d₀ - (η - d₀)) ≤ (h : ℝ) / (c : ℝ) := by
              rw [← Nat.sub_add_cancel (by omega : 1 ≤ h - 1 - d₀ - (η - d₀)), pow_succ']
              exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hhc1)
            exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
          calc D η * (((h - η) • denseSetB h j b).card : ℝ)
              ≤ ((5 / 4 : ℝ) * scale * (Nat.choose (η - d₀ + c - 1) (η - d₀) : ℝ)) *
                  ((h : ℝ) ^ 2 * (b : ℝ)) :=
                mul_le_mul hD_hi hB_hi (Nat.cast_nonneg _) (by positivity)
            _ ≤ ((5 / 4 : ℝ) * scale * (((h : ℝ) / (c : ℝ)) *
                  (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ))) *
                  ((h : ℝ) ^ 2 * (b : ℝ)) := by gcongr
            _ = _ := by ring
      have hsum_le := (Finset.sum_le_sum hterm).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hhc : ((h - 1 : ℕ) : ℝ) * ((5 / 4 : ℝ) * (h : ℝ) ^ 3 / (c : ℝ)) ≤ 3 / 4 := by
        have h1 : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
        have h8 : 8 * (h : ℝ) ^ 4 ≤ (c : ℝ) := by
          have h1c : (c : ℝ) ^ (1 / 10 : ℝ) ≤ (c : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc_pos) (by norm_num)).trans_eq
              (Real.rpow_one _)
          linarith [eight_mul_pow_four_le_c_rpow hh hc]
        have hnum : ((h - 1 : ℕ) : ℝ) * ((5 / 4 : ℝ) * (h : ℝ) ^ 3) ≤ (3 / 4 : ℝ) * (c : ℝ) := by
          calc ((h - 1 : ℕ) : ℝ) * ((5 / 4 : ℝ) * (h : ℝ) ^ 3)
              ≤ (h : ℝ) * ((5 / 4 : ℝ) * (h : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (5 / 4 : ℝ) * (h : ℝ) ^ 4 := by ring
            _ ≤ (3 / 4 : ℝ) * (8 * (h : ℝ) ^ 4) := by
                nlinarith [pow_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h) 4]
            _ ≤ (3 / 4 : ℝ) * (c : ℝ) := mul_le_mul_of_nonneg_left h8 (by norm_num)
        rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast hc_pos)]; exact hnum
      calc _ ≤ scale * ((((h - 1 : ℕ) : ℝ) * ((5 / 4 : ℝ) * (h : ℝ) ^ 3 / (c : ℝ))) *
            ((b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ))) :=
            hsum_le.trans_eq (by ring)
        _ ≤ scale *
              ((3 / 4 : ℝ) * ((b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhc (by positivity)) hscale
        _ = _ := by ring
    have hhi_eq : ∑ η ∈ Finset.range (h + 1), D η * (((h - η) • denseSetB h j b).card : ℝ) ≤
        scale * ((5 / 4 : ℝ) * (Nat.choose (h - d₀ + c - 1) (h - d₀) : ℝ) +
          (2 : ℝ) * (b : ℝ) * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ)) := by
      rw [hsplit2]
      have hmul_b : D (h - 1) * (b : ℝ) ≤
          (5 / 4 : ℝ) * scale * (Nat.choose (h - 1 - d₀ + c - 1) (h - 1 - d₀) : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right hhi_h1 (Nat.cast_nonneg _)
      linarith
    rw [hdiff_sum]; exact ⟨hsum_mono, hlo_eq, hhi_eq⟩

/-- Quantitative step bounds (`\eqref{eq501}`–`\eqref{eq502}`) when incrementing `s_μ`
(`3 ≤ μ ≤ h - 1`) by `1` and decrementing `t_h` by `1`. -/
theorem card_nsmul_abSet_step_s {h j b c μ : ℕ} (hh : 4 ≤ h) (hb : 3 ≤ b)
    (hj1 : 1 ≤ j) (hj : j ≤ (h - 1) * (b - 2) + 1) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    (hμ3 : 3 ≤ μ) (hμh : μ ≤ h - 1) {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, 2 ≤ s m ∧ s m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)))
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), 2 ≤ t m ∧ t m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)))
    (hsum : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    let A := abSet h j b s t th
    let A' := abSet h j b (Function.update s μ (s μ + 1)) t (th - 1)
    (h • A').card ≤ (h • A).card ∧
      (3 / 4 : ℝ) * (Nat.choose (h - μ + c - 1) (h - μ) : ℝ) +
          (3 / 4 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) ≤
        ((h • A).card : ℝ) - ((h • A').card : ℝ) ∧
      ((h • A).card : ℝ) - ((h • A').card : ℝ) ≤
        (5 / 4 : ℝ) * (Nat.choose (h - μ + c - 1) (h - μ) : ℝ) +
          (2 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) := by
  intro A A'
  have hth := th_ge_three_fourths hh hc (fun m hm ↦ (hs m hm).2) (fun m hm ↦ (ht m hm).2) hsum
  have hμ_mem : μ ∈ Finset.Icc 3 h := Finset.mem_Icc.mpr ⟨hμ3, by omega⟩
  have hdiff := genFunc_sparseSetC_diff_s hh hμ_mem (hs μ hμ_mem).1 hth.2.1 hsum
  have hc_pos : 1 ≤ c := Nat.one_le_of_lt (lt_of_lt_of_le (by positivity) hc)
  have hP0 := abs_coeff_one_sub_X_pow_pow_le (by omega : 1 ≤ μ) (hs μ hμ_mem).1
    ((Nat.le_floor_iff (by positivity)).mp (hs μ hμ_mem).2)
  have hP := sparseSetC_prod_bound hh hc hs ht _ hP0.1 (fun i _ ↦ hP0.2 i)
    ((Finset.Icc 3 h).erase μ) (Finset.Icc 2 (h - 1)) (Finset.erase_subset _ _) Finset.Subset.rfl
  dsimp only at hP
  have hC_step : ∀ η ≤ h,
      (if η < μ then (0 : ℝ) else
        (3 / 4 : ℝ) * (1 : ℝ) * (Nat.choose (η - μ + c - 1) (η - μ) : ℝ)) ≤
        ((η • sparseSetC h s t th).card : ℝ) -
          ((η • sparseSetC h (Function.update s μ (s μ + 1)) t (th - 1)).card : ℝ) ∧
      ((η • sparseSetC h s t th).card : ℝ) -
          ((η • sparseSetC h (Function.update s μ (s μ + 1)) t (th - 1)).card : ℝ) ≤
        (if η < μ then (0 : ℝ) else
          (5 / 4 : ℝ) * (1 : ℝ) * (Nat.choose (η - μ + c - 1) (η - μ) : ℝ)) := by
    intro η hη
    have heq := (seriesTruncEq_iff.mp hdiff) η hη
    rw [map_sub, coeff_genFunc, coeff_genFunc] at heq
    rw [heq]
    split_ifs with hlt
    · rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
      simp
    · simpa only [mul_one] using coeff_inv_one_sub_X_mul_X_pow_prod_bounds hc_pos (by omega : μ ≤ η)
        hη hP.1 hP.2 (two_h_mul_crpow_bd hh hc)
  have hmain := sum_diff_step_bounds hh hb hj1 hj hc hμ3 (by omega) zero_le_one
    (fun η ↦ (η • sparseSetC h s t th).card)
    (fun η ↦ (η • sparseSetC h (Function.update s μ (s μ + 1)) t (th - 1)).card) hC_step
  simp only [ite_eq_left_iff.mpr (fun hnot ↦ absurd hμh hnot), show h - 1 - μ = h - μ - 1 by omega,
    mul_one, one_mul] at hmain
  rw [card_nsmul_abSet, card_nsmul_abSet]
  exact hmain

/-- Quantitative step bounds (`\eqref{eq503}`–`\eqref{eq504}`) when incrementing `t_μ`
(`2 ≤ μ ≤ h - 1`) by `1` and decrementing `t_h` by `1`. -/
theorem card_nsmul_abSet_step_t {h j b c μ : ℕ} (hh : 4 ≤ h) (hb : 3 ≤ b)
    (hj1 : 1 ≤ j) (hj : j ≤ (h - 1) * (b - 2) + 1) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    (hμ2 : 2 ≤ μ) (hμh : μ ≤ h - 1) {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, 2 ≤ s m ∧ s m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)))
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), 2 ≤ t m ∧ t m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)))
    (hsum : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    let A := abSet h j b s t th
    let A' := abSet h j b s (Function.update t μ (t μ + 1)) (th - 1)
    (h • A').card ≤ (h • A).card ∧
      (3 / 4 : ℝ) * ((t μ - 1 : ℕ) : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) ≤
        ((h • A).card : ℝ) - ((h • A').card : ℝ) ∧
      ((h • A).card : ℝ) - ((h • A').card : ℝ) ≤
        ((t μ - 1 : ℕ) : ℝ) * ((5 / 4 : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) +
          if μ ≤ h - 2 then
            (2 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ)
          else 0) := by
  intro A A'
  have hth := th_ge_three_fourths hh hc (fun m hm ↦ (hs m hm).2) (fun m hm ↦ (ht m hm).2) hsum
  have hμ_mem : μ ∈ Finset.Icc 2 (h - 1) := Finset.mem_Icc.mpr ⟨hμ2, hμh⟩
  obtain ⟨Q, hQ0, hQbd, hdiff⟩ := genFunc_sparseSetC_diff_t hh hμ_mem (ht μ hμ_mem).1 hth.2.1 hsum
  have hc_pos : 1 ≤ c := Nat.one_le_of_lt (lt_of_lt_of_le (by positivity) hc)
  have h4_rpow : 4 ≤ (c : ℝ) ^ (1 / 10 : ℝ) := by
    have h4 : 4 ≤ 8 * h ^ 4 :=
      le_trans hh (le_trans (Nat.le_self_pow (by norm_num : 4 ≠ 0) h) (by omega))
    have h4r : (4 : ℝ) ≤ 8 * (h : ℝ) ^ 4 := by exact_mod_cast h4
    linarith [eight_mul_pow_four_le_c_rpow hh hc]
  have hQ_rpow : ∀ i, |PowerSeries.coeff i Q| ≤ ((c : ℝ) ^ (9 / 10 : ℝ)) ^ i := fun i ↦ by
    cases i with
    | zero => rw [hQ0]; simp
    | succ k =>
      have ht_le : ((t μ + 1 : ℕ) : ℝ) ≤ 2 * (c : ℝ) ^ (8 / 10 : ℝ) := by
        have h1 : (t μ : ℝ) ≤ (c : ℝ) ^ (8 / 10 : ℝ) :=
          le_trans (by exact_mod_cast (ht μ hμ_mem).2) (Nat.floor_le (by positivity))
        have h2 : (2 : ℝ) ≤ (t μ : ℝ) := by exact_mod_cast (ht μ hμ_mem).1
        push_cast; linarith
      have h2t : 2 * ((t μ + 1 : ℕ) : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) := by
        have hmul : (c : ℝ) ^ (8 / 10 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ) = (c : ℝ) ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_add (by exact_mod_cast hc_pos)]; norm_num
        calc 2 * ((t μ + 1 : ℕ) : ℝ) ≤ 4 * (c : ℝ) ^ (8 / 10 : ℝ) := by linarith
          _ ≤ (c : ℝ) ^ (1 / 10 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right h4_rpow (by positivity)
          _ = (c : ℝ) ^ (9 / 10 : ℝ) := by rw [mul_comm, hmul]
      have h2pow : 2 * ((t μ + 1 : ℕ) : ℝ) ^ (k + 1) ≤ (2 * ((t μ + 1 : ℕ) : ℝ)) ^ (k + 1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by
          exact_mod_cast (Nat.le_self_pow (Nat.succ_ne_zero k) 2 : 2 ≤ 2 ^ (k + 1))) (by positivity)
      exact (hQbd (k + 1)).trans (h2pow.trans (pow_le_pow_left₀ (by positivity) h2t (k + 1)))
  have hP := sparseSetC_prod_bound hh hc hs ht Q hQ0 (fun i _ ↦ hQ_rpow i)
    (Finset.Icc 3 h) ((Finset.Icc 2 (h - 1)).erase μ) Finset.Subset.rfl (Finset.erase_subset _ _)
  dsimp only at hP
  have hC_step : ∀ η ≤ h,
      (if η < μ + 1 then (0 : ℝ) else
        (3 / 4 : ℝ) * ((t μ - 1 : ℕ) : ℝ) *
          (Nat.choose (η - (μ + 1) + c - 1) (η - (μ + 1)) : ℝ)) ≤
        ((η • sparseSetC h s t th).card : ℝ) -
          ((η • sparseSetC h s (Function.update t μ (t μ + 1)) (th - 1)).card : ℝ) ∧
      ((η • sparseSetC h s t th).card : ℝ) -
          ((η • sparseSetC h s (Function.update t μ (t μ + 1)) (th - 1)).card : ℝ) ≤
        (if η < μ + 1 then (0 : ℝ) else
          (5 / 4 : ℝ) * ((t μ - 1 : ℕ) : ℝ) *
            (Nat.choose (η - (μ + 1) + c - 1) (η - (μ + 1)) : ℝ)) := by
    intro η hη
    have heq := (seriesTruncEq_iff.mp hdiff) η hη
    rw [map_sub, coeff_genFunc, coeff_genFunc, PowerSeries.smul_eq_C_mul,
      PowerSeries.coeff_C_mul] at heq
    rw [heq]
    split_ifs with hlt
    · rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]; simp
    · have hbd := coeff_inv_one_sub_X_mul_X_pow_prod_bounds hc_pos (by omega : μ + 1 ≤ η) hη
        hP.1 hP.2 (two_h_mul_crpow_bd hh hc)
      have ht_nn : (0 : ℝ) ≤ ((t μ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor
      · calc (3 / 4 : ℝ) * ((t μ - 1 : ℕ) : ℝ) *
              (Nat.choose (η - (μ + 1) + c - 1) (η - (μ + 1)) : ℝ)
            = ((t μ - 1 : ℕ) : ℝ) *
                ((3 / 4 : ℝ) * (Nat.choose (η - (μ + 1) + c - 1) (η - (μ + 1)) : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hbd.1 ht_nn
      · calc _ ≤ ((t μ - 1 : ℕ) : ℝ) *
                ((5 / 4 : ℝ) * (Nat.choose (η - (μ + 1) + c - 1) (η - (μ + 1)) : ℝ)) :=
              mul_le_mul_of_nonneg_left hbd.2 ht_nn
          _ = _ := by ring
  have hmain := sum_diff_step_bounds hh hb hj1 hj hc (by omega : 3 ≤ μ + 1) (by omega : μ + 1 ≤ h)
    (Nat.cast_nonneg _) (fun η ↦ (η • sparseSetC h s t th).card)
    (fun η ↦ (η • sparseSetC h s (Function.update t μ (t μ + 1)) (th - 1)).card) hC_step
  rw [show h - (μ + 1) = h - μ - 1 by omega, show h - 1 - (μ + 1) = h - μ - 2 by omega] at hmain
  rw [card_nsmul_abSet, card_nsmul_abSet]
  refine ⟨hmain.1, ?_, ?_⟩
  · have hnn : (0 : ℝ) ≤ if μ + 1 ≤ h - 1 then
        (3 / 4 : ℝ) * ((t μ - 1 : ℕ) : ℝ) * (b : ℝ) *
          (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ) else 0 := by
      split_ifs <;> positivity
    linarith [hmain.2.1]
  · refine hmain.2.2.trans_eq ?_
    simp only [show (μ + 1 ≤ h - 1) ↔ (μ ≤ h - 2) by omega]

end StepBounds

end Papers.arxiv_2510_23022
