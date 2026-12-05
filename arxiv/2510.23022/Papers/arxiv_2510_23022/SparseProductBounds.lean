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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Generating-Function Product Bounds for Sparse Components

Quantitative coefficient and sumset-size bounds for Section 4.3.4 (`\ref{sssection: finish}`) of
Isaac Rajagopal, *Possible Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026):

* Exponential and binomial inequalities (`sq_le_two_pow`, `two_pow_exp_le_c_rpow`,
  `eight_mul_pow_four_le_c_rpow`, `th_ge_three_fourths`, `choose_pred_ratio_le`,
  `choose_succ_le_two_mul`, `choose_mono_left`, `choose_add_sub_le_two_pow`).
* Explicit power-series coefficient bounds for `prodP_S`, `prodP_T`, `(1 - X ^ μ) ^ (ℓ - 2)`,
  and finite-order products `((1 - X) ^ c)⁻¹ * (X ^ d₀ * P)` when `4 * h ^ 2 * M ≤ c`.
* Upper bound `card_nsmul_sparseSetC_le` on `|η C|` when `c ≥ 2 ^ (14 * h ^ 2)`.

## Main declarations

* `Papers.arxiv_2510_23022.th_ge_three_fourths`
* `Papers.arxiv_2510_23022.choose_pred_ratio_le`
* `Papers.arxiv_2510_23022.abs_coeff_prodP_S_le`, `Papers.arxiv_2510_23022.abs_coeff_prodP_T_le`
* `Papers.arxiv_2510_23022.abs_coeff_one_sub_X_pow_pow_le`
* `Papers.arxiv_2510_23022.coeff_inv_one_sub_X_mul_X_pow_prod_bounds`
* `Papers.arxiv_2510_23022.sparseSetC_prod_bound`
* `Papers.arxiv_2510_23022.card_nsmul_sparseSetC_le`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 4.3.4:
* Parameter threshold `t_h ≥ (3/4) * c ≥ 3` (L699–701): `th_ge_three_fourths`.
* Product coefficient estimates for `\eqref{eq201}` (L706–717):
  `coeff_inv_one_sub_X_mul_X_pow_prod_bounds`, `sparseSetC_prod_bound`, `card_nsmul_sparseSetC_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section QuantProdBounds

private lemma pow_le_self_of_nonneg_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ {n : ℕ}, 1 ≤ n → x ^ n ≤ x
  | 0, hn => by omega
  | n + 1, _ => by
    rw [pow_succ']
    exact mul_le_of_le_one_right hx0 (pow_le_one₀ hx0 hx1)

/-- `h ^ 2 ≤ 2 ^ h` for all `h ≥ 4`. -/
theorem sq_le_two_pow {h : ℕ} (hh : 4 ≤ h) : h ^ 2 ≤ 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

/-- `2 ^ (h ^ 2 + h + 2) ≤ c ^ (1 / 10)` whenever `h ≥ 4` and `c ≥ 2 ^ (14 * h ^ 2)`. -/
theorem two_pow_exp_le_c_rpow {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    (2 : ℝ) ^ (h ^ 2 + h + 2) ≤ (c : ℝ) ^ (1 / 10 : ℝ) := by
  have hc_real : (2 : ℝ) ^ (14 * h ^ 2) ≤ (c : ℝ) := by exact_mod_cast hc
  have h1 : ((2 : ℝ) ^ (14 * h ^ 2)) ^ (1 / 10 : ℝ) ≤ (c : ℝ) ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hc_real (by norm_num)
  have h2 : ((2 : ℝ) ^ (14 * h ^ 2)) ^ (1 / 10 : ℝ) =
      (2 : ℝ) ^ (((14 * h ^ 2 : ℕ) : ℝ) * (1 / 10 : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (14 * h ^ 2), ← Real.rpow_mul (by norm_num)]
  have hexp : ((h ^ 2 + h + 2 : ℕ) : ℝ) ≤ ((14 * h ^ 2 : ℕ) : ℝ) * (1 / 10 : ℝ) := by
    have hnat : 10 * (h ^ 2 + h + 2) ≤ 14 * h ^ 2 := by nlinarith
    have hnat_r : (10 : ℝ) * ((h ^ 2 + h + 2 : ℕ) : ℝ) ≤ ((14 * h ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have h3 : (2 : ℝ) ^ (h ^ 2 + h + 2) ≤
      (2 : ℝ) ^ (((14 * h ^ 2 : ℕ) : ℝ) * (1 / 10 : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (h ^ 2 + h + 2)]
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp
  exact h3.trans (h2.symm ▸ h1)

/-- `8 * h ^ 4 ≤ 2 ^ (h ^ 2 + h + 2)` for all `h ≥ 4`. -/
theorem eight_mul_pow_four_le_two_pow {h : ℕ} (hh : 4 ≤ h) :
    8 * h ^ 4 ≤ 2 ^ (h ^ 2 + h + 2) := by
  have hsq := sq_le_two_pow hh
  have hexp : 2 * h + 3 ≤ h ^ 2 + h + 2 := by nlinarith
  calc 8 * h ^ 4 = 2 ^ 3 * (h ^ 2) ^ 2 := by ring
    _ ≤ 2 ^ 3 * (2 ^ h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq 2)
    _ = 2 ^ (2 * h + 3) := by rw [← pow_mul, ← pow_add, add_comm 3 (h * 2), mul_comm h 2]
    _ ≤ 2 ^ (h ^ 2 + h + 2) := Nat.pow_le_pow_right (by norm_num) hexp

/-- `8 * h ^ 4 ≤ c ^ (1 / 10)` whenever `h ≥ 4` and `c ≥ 2 ^ (14 * h ^ 2)`. -/
theorem eight_mul_pow_four_le_c_rpow {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    8 * (h : ℝ) ^ 4 ≤ (c : ℝ) ^ (1 / 10 : ℝ) :=
  (by exact_mod_cast eight_mul_pow_four_le_two_pow hh :
    8 * (h : ℝ) ^ 4 ≤ (2 : ℝ) ^ (h ^ 2 + h + 2)).trans (two_pow_exp_le_c_rpow hh hc)

/-- Under the sparse parameter bounds and `c ≥ 2 ^ (14 * h ^ 2)`, the remainder `t_h` satisfies
`t_h ≥ (3 / 4) * c` and `3 ≤ t_h ≤ c`. -/
theorem th_ge_three_fourths {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, s m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)))
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), t m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)))
    (hsum : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    (3 / 4 : ℝ) * (c : ℝ) ≤ (th : ℝ) ∧ 3 ≤ th ∧ th ≤ c := by
  have hc_lt : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by norm_num)) hc
  have hc_pos : 0 < c := by omega
  have hcr89 : (c : ℝ) ^ (8 / 10 : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) :=
    (Real.rpow_le_rpow_left_iff (by exact_mod_cast hc_lt)).mpr (by norm_num)
  have hs_bd : ∀ m ∈ Finset.Icc 3 h, (s m : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) := fun m hm ↦ by
    exact_mod_cast (Nat.le_floor_iff (by positivity)).mp (hs m hm)
  have ht_bd : ∀ m ∈ Finset.Icc 2 (h - 1), (t m : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) := fun m hm ↦
    (le_trans (Nat.floor_le (by positivity)) hcr89).trans' (by exact_mod_cast ht m hm)
  have hsum_bd : ((∑ m ∈ Finset.Icc 3 h, s m : ℕ) : ℝ) +
      ((∑ m ∈ Finset.Icc 2 (h - 1), t m : ℕ) : ℝ) ≤
      (2 * (h : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ) := by
    push_cast
    have h1 : ∑ m ∈ Finset.Icc 3 h, (s m : ℝ) ≤
        ((Finset.Icc 3 h).card : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) :=
      (Finset.sum_le_sum hs_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : ∑ m ∈ Finset.Icc 2 (h - 1), (t m : ℝ) ≤
        ((Finset.Icc 2 (h - 1)).card : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) :=
      (Finset.sum_le_sum ht_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h1r : ((Finset.Icc 3 h).card : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 3 h).card ≤ h)
    have h2r : ((Finset.Icc 2 (h - 1)).card : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 (h - 1)).card ≤ h)
    nlinarith [show (0 : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) by positivity]
  have hmul_c : (c : ℝ) ^ (9 / 10 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ) = (c : ℝ) := by
    rw [← Real.rpow_add (by exact_mod_cast hc_pos),
      show (9 / 10 : ℝ) + (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hrpow1 : 8 * (h : ℝ) ≤ (c : ℝ) ^ (1 / 10 : ℝ) := by
    have h4 : (h : ℝ) ≤ (h : ℝ) ^ 4 := by
      exact_mod_cast Nat.le_self_pow (by norm_num : 4 ≠ 0) h
    linarith [eight_mul_pow_four_le_c_rpow hh hc]
  have hquarter : (2 * (h : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ) ≤ (1 / 4 : ℝ) * (c : ℝ) := by
    have hle : (2 * (h : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ) ≤
        ((1 / 4 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [hmul_c]
  have hsum_r : ((∑ m ∈ Finset.Icc 3 h, s m : ℕ) : ℝ) +
      ((∑ m ∈ Finset.Icc 2 (h - 1), t m : ℕ) : ℝ) + (th : ℝ) = (c : ℝ) := by
    exact_mod_cast hsum
  have hth_lo : (3 / 4 : ℝ) * (c : ℝ) ≤ (th : ℝ) := by linarith
  have hc16 : 16 ≤ c := le_trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by nlinarith : 4 ≤ 14 * h ^ 2)) hc
  have hth3 : 3 ≤ th := by
    have hlo12 : (3 : ℝ) ≤ (3 / 4 : ℝ) * (c : ℝ) := by
      calc (3 : ℝ) ≤ (3 / 4 : ℝ) * (16 : ℝ) := by norm_num
        _ ≤ (3 / 4 : ℝ) * (c : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hc16) (by norm_num)
    exact_mod_cast hlo12.trans hth_lo
  exact ⟨hth_lo, hth3, by omega⟩

/-- Binomial coefficient ratio bound `choose (ν + c - 1) ν * c ^ (r - ν) ≤ r ^ (r - ν) *
choose (r + c - 1) r`. -/
theorem choose_pred_ratio_le {c ν r : ℕ} (hc : 1 ≤ c) (hν : ν ≤ r) :
    (Nat.choose (ν + c - 1) ν : ℝ) * (c : ℝ) ^ (r - ν) ≤
      (r : ℝ) ^ (r - ν) * (Nat.choose (r + c - 1) r : ℝ) := by
  have hrec : ∀ d : ℕ, (Nat.choose (ν + c - 1) ν : ℝ) * (c : ℝ) ^ d ≤
      ((ν + d : ℕ) : ℝ) ^ d * (Nat.choose (ν + d + c - 1) (ν + d) : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hch := Nat.add_one_mul_choose_eq (ν + d + c - 1) (ν + d)
      have hadd' : ν + (d + 1) + c - 1 = ν + d + c := by omega
      rw [show ν + d + c - 1 + 1 = ν + d + c by omega] at hch
      have hstep_nat : c * Nat.choose (ν + d + c - 1) (ν + d) ≤
          Nat.choose (ν + (d + 1) + c - 1) (ν + (d + 1)) * (ν + d + 1) := by
        rw [hadd', show ν + (d + 1) = ν + d + 1 by omega, ← hch]
        exact Nat.mul_le_mul_right _ (by omega)
      have hstep : (Nat.choose (ν + d + c - 1) (ν + d) : ℝ) * (c : ℝ) ≤
          ((ν + d + 1 : ℕ) : ℝ) * (Nat.choose (ν + (d + 1) + c - 1) (ν + (d + 1)) : ℝ) := by
        exact_mod_cast hstep_nat.trans_eq' (mul_comm _ _) |>.trans_eq (mul_comm _ _)
      have hpow_le : ((ν + d : ℕ) : ℝ) ^ d ≤ ((ν + (d + 1) : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : ν + d ≤ ν + (d + 1))) d
      have hadd_r : ((ν + d + 1 : ℕ) : ℝ) = ((ν + (d + 1) : ℕ) : ℝ) := by push_cast; ring
      calc (Nat.choose (ν + c - 1) ν : ℝ) * (c : ℝ) ^ (d + 1)
          = ((Nat.choose (ν + c - 1) ν : ℝ) * (c : ℝ) ^ d) * (c : ℝ) := by rw [pow_succ]; ring
        _ ≤ (((ν + d : ℕ) : ℝ) ^ d * (Nat.choose (ν + d + c - 1) (ν + d) : ℝ)) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)
        _ = ((ν + d : ℕ) : ℝ) ^ d * ((Nat.choose (ν + d + c - 1) (ν + d) : ℝ) * (c : ℝ)) := by
            ring
        _ ≤ ((ν + d : ℕ) : ℝ) ^ d *
              (((ν + (d + 1) : ℕ) : ℝ) *
                (Nat.choose (ν + (d + 1) + c - 1) (ν + (d + 1)) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hadd_r ▸ hstep) (by positivity)
        _ ≤ ((ν + (d + 1) : ℕ) : ℝ) ^ d *
              (((ν + (d + 1) : ℕ) : ℝ) *
                (Nat.choose (ν + (d + 1) + c - 1) (ν + (d + 1)) : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = ((ν + (d + 1) : ℕ) : ℝ) ^ (d + 1) *
              (Nat.choose (ν + (d + 1) + c - 1) (ν + (d + 1)) : ℝ) := by
            rw [pow_succ']; ring
  simpa [show ν + (r - ν) = r by omega] using hrec (r - ν)

/-- Stepwise upper ratio `choose (r + c - 1) r ≤ 2 * c * choose (r - 1 + c - 1) (r - 1)`. -/
theorem choose_succ_le_two_mul {c r : ℕ} (hr : 1 ≤ r) (hrc : r ≤ c) :
    (Nat.choose (r + c - 1) r : ℝ) ≤ 2 * (c : ℝ) * (Nat.choose (r - 1 + c - 1) (r - 1) : ℝ) := by
  have hch := Nat.add_one_mul_choose_eq (r - 1 + c - 1) (r - 1)
  rw [show r - 1 + c - 1 + 1 = r + c - 1 by omega, show r - 1 + 1 = r by omega] at hch
  have hle : Nat.choose (r + c - 1) r ≤ Nat.choose (r + c - 1) r * r :=
    Nat.le_mul_of_pos_right _ hr
  rw [← hch] at hle
  have hle2 : (r + c - 1) * Nat.choose (r - 1 + c - 1) (r - 1) ≤
      2 * c * Nat.choose (r - 1 + c - 1) (r - 1) := Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast hle.trans hle2

/-- Monotonicity of `r ↦ choose (r + c - 1) r` when `1 ≤ c`. -/
theorem choose_mono_left {c a b : ℕ} (hc : 1 ≤ c) (hab : a ≤ b) :
    Nat.choose (a + c - 1) a ≤ Nat.choose (b + c - 1) b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hch := Nat.add_one_mul_choose_eq (m + c - 1) m
    have hle : (m + 1) * Nat.choose (m + c - 1) m ≤
        (m + c - 1 + 1) * Nat.choose (m + c - 1) m :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hch, show m + c - 1 + 1 = m.succ + c - 1 by omega,
      show m + 1 = m.succ by rfl, mul_comm m.succ _] at hle
    exact ih.trans (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos m))

/-- Crude power upper bound `choose (r + c - 1) r ≤ (2 * c) ^ r` for `1 ≤ c` and `r ≤ c`. -/
theorem choose_add_sub_le_two_pow {c r : ℕ} (hc : 1 ≤ c) (hrc : r ≤ c) :
    (Nat.choose (r + c - 1) r : ℝ) ≤ (2 * (c : ℝ)) ^ r := by
  have h1 : ∀ k : ℕ, k ≤ c → Nat.choose (k + c - 1) k ≤ (k + c - 1) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hch := Nat.add_one_mul_choose_eq (k + c - 1) k
      rw [show k + c - 1 + 1 = k + 1 + c - 1 by omega] at hch
      have hle : Nat.choose (k + 1 + c - 1) (k + 1) ≤
          Nat.choose (k + 1 + c - 1) (k + 1) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      rw [← hch] at hle
      rw [show k + 1 + c - 1 = k + c by omega] at hle ⊢
      have hpow1 : (k + c - 1) ^ k ≤ (k + c) ^ k := Nat.pow_le_pow_left (by omega) k
      have hpow2 : (k + c) * Nat.choose (k + c - 1) k ≤ (k + c) * (k + c) ^ k :=
        Nat.mul_le_mul_left _ ((ih (by omega)).trans hpow1)
      exact hle.trans (hpow2.trans_eq (pow_succ' (k + c) k).symm)
  exact_mod_cast (h1 r hrc).trans (Nat.pow_le_pow_left (by omega : r + c - 1 ≤ 2 * c) r)

private lemma abs_coeff_mul_le_add_pow {h : ℕ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {P₁ P₂ : PowerSeries ℝ}
    (hP₁0 : PowerSeries.coeff 0 P₁ = 1) (hP₂0 : PowerSeries.coeff 0 P₂ = 1)
    (hP₁ : ∀ i ≤ h, |PowerSeries.coeff i P₁| ≤ M₁ ^ i)
    (hP₂ : ∀ i ≤ h, |PowerSeries.coeff i P₂| ≤ M₂ ^ i) :
    PowerSeries.coeff 0 (P₁ * P₂) = 1 ∧
      ∀ i ≤ h, |PowerSeries.coeff i (P₁ * P₂)| ≤ (M₁ + M₂) ^ i := by
  constructor
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hP₁0, hP₂0, mul_one]
  · intro i hi
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have htri := Finset.abs_sum_le_sum_abs (fun ν ↦
      PowerSeries.coeff ν P₁ * PowerSeries.coeff (i - ν) P₂) (Finset.range (i + 1))
    simp only [abs_mul] at htri
    have hsum : ∑ ν ∈ Finset.range (i + 1),
        |PowerSeries.coeff ν P₁| * |PowerSeries.coeff (i - ν) P₂| ≤
        ∑ ν ∈ Finset.range (i + 1), M₁ ^ ν * M₂ ^ (i - ν) * (Nat.choose i ν : ℝ) := by
      refine Finset.sum_le_sum fun ν hν ↦ ?_
      rw [Finset.mem_range] at hν
      have h1 := hP₁ ν (by omega)
      have h2 := hP₂ (i - ν) (by omega)
      have hch : (1 : ℝ) ≤ (Nat.choose i ν : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      calc |PowerSeries.coeff ν P₁| * |PowerSeries.coeff (i - ν) P₂|
          ≤ M₁ ^ ν * M₂ ^ (i - ν) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ M₁ ^ ν * M₂ ^ (i - ν) * (Nat.choose i ν : ℝ) :=
            le_mul_of_one_le_right (by positivity) hch
    exact htri.trans (hsum.trans_eq (add_pow M₁ M₂ i).symm)

private lemma abs_coeff_finset_prod_le {h : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (s : Finset ℕ) (P : ℕ → PowerSeries ℝ)
    (hP0 : ∀ m ∈ s, PowerSeries.coeff 0 (P m) = 1)
    (hPB : ∀ m ∈ s, ∀ i ≤ h, |PowerSeries.coeff i (P m)| ≤ B ^ i) :
    PowerSeries.coeff 0 (∏ m ∈ s, P m) = 1 ∧
      ∀ i ≤ h, |PowerSeries.coeff i (∏ m ∈ s, P m)| ≤ ((s.card : ℝ) * B) ^ i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one,
      Finset.card_empty, Nat.cast_zero, zero_mul, true_and]
    intro i _
    cases i with
    | zero => simp
    | succ i => rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]; simp
  | @insert a s has ih =>
    obtain ⟨ih0, ihb⟩ := ih (fun m hm ↦ hP0 m (Finset.mem_insert_of_mem hm))
      (fun m hm i hi ↦ hPB m (Finset.mem_insert_of_mem hm) i hi)
    rw [Finset.prod_insert has]
    have hmul := abs_coeff_mul_le_add_pow hB (mul_nonneg (Nat.cast_nonneg _) hB)
      (hP0 a (Finset.mem_insert_self a s)) ih0
      (fun i hi ↦ by simpa using hPB a (Finset.mem_insert_self a s) i hi) ihb
    refine ⟨hmul.1, fun i hi ↦ (hmul.2 i hi).trans_eq ?_⟩
    rw [Finset.card_insert_of_notMem has, Nat.cast_succ]; ring

/-- Coefficient growth bound `|coeff i (prodP_S m ℓ)| ≤ B ^ i` when `2 ≤ m`, `2 ≤ ℓ ≤ B`. -/
theorem abs_coeff_prodP_S_le {m ℓ : ℕ} {B : ℝ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (hℓB : (ℓ : ℝ) ≤ B) :
    PowerSeries.coeff 0 (prodP_S m ℓ) = 1 ∧
      ∀ i, |PowerSeries.coeff i (prodP_S m ℓ)| ≤ B ^ i := by
  obtain ⟨Q, _, hQbd, hQeq⟩ := lemmaHSML_factor hm hℓ
  rw [prodP_S_def, hQeq]
  constructor
  · rw [map_sub, PowerSeries.coeff_one, ite_eq_left_iff.mpr (by omega),
      PowerSeries.smul_eq_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), mul_zero, sub_zero]
  · intro i
    rw [map_sub, PowerSeries.smul_eq_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    by_cases hi0 : i = 0
    · subst hi0; rw [ite_eq_right_iff.mpr (by omega)]; simp
    · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hi0), zero_sub, abs_neg]
      split_ifs with him
      · rw [abs_mul, Nat.abs_cast]
        have hbd : ((ℓ - 2 : ℕ) : ℝ) * |PowerSeries.coeff (i - m) Q| ≤
            (ℓ : ℝ) * (ℓ : ℝ) ^ (i - m) :=
          mul_le_mul (by exact_mod_cast (by omega : ℓ - 2 ≤ ℓ)) (hQbd _) (abs_nonneg _)
            (by positivity)
        have hpow : (ℓ : ℝ) * (ℓ : ℝ) ^ (i - m) = (ℓ : ℝ) ^ (i - m + 1) := (pow_succ' _ _).symm
        have hle1 : (ℓ : ℝ) ^ (i - m + 1) ≤ (ℓ : ℝ) ^ i :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by omega)
        exact hbd.trans (hpow ▸ hle1.trans (pow_le_pow_left₀ (by positivity) hℓB i))
      · simp only [mul_zero, abs_zero]; exact pow_nonneg (le_trans (by positivity) hℓB) i

/-- Coefficient growth bound `|coeff i (prodP_T m ℓ)| ≤ B ^ i` when `2 ≤ m`, `2 ≤ ℓ ≤ B`. -/
theorem abs_coeff_prodP_T_le {m ℓ : ℕ} {B : ℝ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (hℓB : (ℓ : ℝ) ≤ B) :
    PowerSeries.coeff 0 (prodP_T m ℓ) = 1 ∧
      ∀ i, |PowerSeries.coeff i (prodP_T m ℓ)| ≤ B ^ i := by
  obtain ⟨Q, _, hQbd, hQeq⟩ := lemmaHTML_factor hm hℓ
  rw [prodP_T_def, hQeq]
  constructor
  · rw [map_sub, PowerSeries.coeff_one, ite_eq_left_iff.mpr (by omega),
      PowerSeries.smul_eq_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), mul_zero, sub_zero]
  · intro i
    rw [map_sub, PowerSeries.smul_eq_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    by_cases hi0 : i = 0
    · subst hi0; rw [ite_eq_right_iff.mpr (by omega)]; simp
    · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hi0), zero_sub, abs_neg]
      split_ifs with him
      · rw [abs_mul, Nat.abs_cast]
        have hch2 : 2 * Nat.choose (ℓ - 1) 2 ≤ ℓ ^ 2 := by
          have hdvd : 2 ∣ (ℓ - 1) * (ℓ - 1 - 1) := by
            rcases Nat.even_or_odd (ℓ - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
            · refine ⟨k * (ℓ - 1 - 1), ?_⟩; rw [hk]; ring
            · refine ⟨(2 * k + 1) * k, ?_⟩; rw [hk, Nat.add_sub_cancel]; ring
          have h1 : 2 * Nat.choose (ℓ - 1) 2 = (ℓ - 1) * (ℓ - 1 - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' hdvd
          rw [h1, sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have hbd : (Nat.choose (ℓ - 1) 2 : ℝ) * |PowerSeries.coeff (i - (m + 1)) Q| ≤
            (Nat.choose (ℓ - 1) 2 : ℝ) * (2 * (ℓ : ℝ) ^ (i - (m + 1))) :=
          mul_le_mul_of_nonneg_left (hQbd _) (Nat.cast_nonneg _)
        have hbd2 : (Nat.choose (ℓ - 1) 2 : ℝ) * (2 * (ℓ : ℝ) ^ (i - (m + 1))) ≤
            (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ (i - (m + 1)) := by
          calc _ = ((2 * Nat.choose (ℓ - 1) 2 : ℕ) : ℝ) * (ℓ : ℝ) ^ (i - (m + 1)) := by
                push_cast; ring
            _ ≤ ((ℓ ^ 2 : ℕ) : ℝ) * (ℓ : ℝ) ^ (i - (m + 1)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hch2) (by positivity)
            _ = _ := by push_cast; rfl
        have hpow : (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ (i - (m + 1)) = (ℓ : ℝ) ^ (2 + (i - (m + 1))) :=
          (pow_add _ _ _).symm
        have hle1 : (ℓ : ℝ) ^ (2 + (i - (m + 1))) ≤ (ℓ : ℝ) ^ i :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by omega)
        exact hbd.trans (hbd2.trans (hpow ▸ hle1.trans (pow_le_pow_left₀ (by positivity) hℓB i)))
      · simp only [mul_zero, abs_zero]; exact pow_nonneg (le_trans (by positivity) hℓB) i

/-- Coefficient growth bound for `(1 - X ^ μ) ^ (ℓ - 2)` when `1 ≤ μ` and `2 ≤ ℓ ≤ B`. -/
theorem abs_coeff_one_sub_X_pow_pow_le {μ ℓ : ℕ} {B : ℝ} (hμ : 1 ≤ μ) (hℓ : 2 ≤ ℓ)
    (hℓB : (ℓ : ℝ) ≤ B) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X ^ μ : PowerSeries ℝ) ^ (ℓ - 2)) = 1 ∧
      ∀ i, |PowerSeries.coeff i ((1 - PowerSeries.X ^ μ : PowerSeries ℝ) ^ (ℓ - 2))| ≤ B ^ i := by
  have hexp : (1 - PowerSeries.X ^ μ : PowerSeries ℝ) ^ (ℓ - 2) =
      ∑ k ∈ Finset.range (ℓ - 2 + 1),
        ((-1 : ℝ) ^ k * (Nat.choose (ℓ - 2) k : ℝ)) •
          (PowerSeries.X : PowerSeries ℝ) ^ (k * μ) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm μ k, PowerSeries.smul_eq_C_mul,
      map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [hexp]
  constructor
  · rw [map_sum]
    simp_rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0, show μ ≠ 0 by omega]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro i
    rw [map_sum]
    simp_rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
    by_cases hex : ∃ k₀ ∈ Finset.range (ℓ - 2 + 1), i = k₀ * μ
    · obtain ⟨k₀, hk₀, rfl⟩ := hex
      rw [Finset.sum_eq_single k₀]
      · simp only [↓reduceIte, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          Nat.abs_cast]
        have hch : Nat.choose (ℓ - 2) k₀ ≤ (ℓ - 2) ^ k₀ := by
          generalize ℓ - 2 = d at hk₀ ⊢
          induction k₀ generalizing d with
          | zero => simp
          | succ k ih =>
            cases d with
            | zero => simp
            | succ m =>
              have hle : Nat.choose (m + 1) (k + 1) ≤ Nat.choose (m + 1) (k + 1) * (k + 1) :=
                Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
              rw [← Nat.add_one_mul_choose_eq] at hle
              have hstep : Nat.choose m k ≤ (m + 1) ^ k :=
                (ih m (Finset.mem_range.mpr (by rw [Finset.mem_range] at hk₀; omega))).trans
                  (Nat.pow_le_pow_left (Nat.le_succ m) k)
              have hmul : (m + 1) * Nat.choose m k ≤ (m + 1) * (m + 1) ^ k :=
                Nat.mul_le_mul_left (m + 1) hstep
              exact hle.trans (hmul.trans_eq (pow_succ' (m + 1) k).symm)
        have h1 : (Nat.choose (ℓ - 2) k₀ : ℝ) ≤ (ℓ : ℝ) ^ k₀ := by
          exact_mod_cast hch.trans (Nat.pow_le_pow_left (by omega) k₀)
        have h2 : (ℓ : ℝ) ^ k₀ ≤ (ℓ : ℝ) ^ (k₀ * μ) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) (Nat.le_mul_of_pos_right k₀ hμ)
        exact h1.trans (h2.trans (pow_le_pow_left₀ (by positivity) hℓB (k₀ * μ)))
      · intro k _ hne
        simp [show k₀ * μ ≠ k * μ from fun h ↦ hne (Nat.eq_of_mul_eq_mul_right hμ h).symm]
      · intro hnot; exact absurd hk₀ hnot
    · rw [Finset.sum_eq_zero]
      · simp only [abs_zero]; exact pow_nonneg (le_trans (by positivity) hℓB) i
      · intro k hk; rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨k, hk, h⟩ hex, mul_zero]

/-- Two-sided relative error bound within `[3 / 4, 5 / 4]` of `choose (η - d₀ + c - 1) (η - d₀)`
for the `η`-th coefficient of `((1 - X) ^ c)⁻¹ * (X ^ d₀ * P)` whenever `4 * h ^ 2 * M ≤ c`. -/
theorem coeff_inv_one_sub_X_mul_X_pow_prod_bounds {h c d₀ η : ℕ} {M : ℝ} (hc : 1 ≤ c)
    (hd₀ : d₀ ≤ η) (hη : η ≤ h) {P : PowerSeries ℝ}
    (hP0 : PowerSeries.coeff 0 P = 1) (hPM : ∀ i ≤ h, |PowerSeries.coeff i P| ≤ M ^ i)
    (hMc : (4 : ℝ) * (h : ℝ) ^ 2 * M ≤ (c : ℝ)) :
    (3 / 4 : ℝ) * (Nat.choose (η - d₀ + c - 1) (η - d₀) : ℝ) ≤
        PowerSeries.coeff η (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
          (PowerSeries.X ^ d₀ * P)) ∧
      PowerSeries.coeff η (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
          (PowerSeries.X ^ d₀ * P)) ≤
        (5 / 4 : ℝ) * (Nat.choose (η - d₀ + c - 1) (η - d₀) : ℝ) := by
  let r := η - d₀
  have hr : r ≤ h := by omega
  have heq : PowerSeries.coeff η (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        (PowerSeries.X ^ d₀ * P)) =
      PowerSeries.coeff r (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ * P) := by
    rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega)]
  rw [heq]
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hsub0 : η - d₀ = 0 := hr0
    rw [hr0, hsub0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, inv_one_sub_X_coeff, hP0]
    simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    norm_num
  · have hsub := coeff_mul_sub_self_eq_sum (F := ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹)
      hP0 r
    rw [inv_one_sub_X_coeff] at hsub
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (by simpa using hPM 1 (by omega))
    have hhh_pos : 0 < h := by omega
    have herr_le : |PowerSeries.coeff r (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ * P) -
        (Nat.choose (r + c - 1) r : ℝ)| ≤ (1 / 4 : ℝ) * (Nat.choose (r + c - 1) r : ℝ) := by
      rw [hsub]
      have htri := Finset.abs_sum_le_sum_abs (fun ν ↦
        PowerSeries.coeff ν (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹) *
          PowerSeries.coeff (r - ν) P) (Finset.range r)
      simp only [abs_mul] at htri
      have hterm : ∑ ν ∈ Finset.range r,
          |PowerSeries.coeff ν (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹)| *
            |PowerSeries.coeff (r - ν) P| ≤
          ∑ _ν ∈ Finset.range r, (1 / (4 * (h : ℝ))) * (Nat.choose (r + c - 1) r : ℝ) := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        rw [Finset.mem_range] at hν
        rw [inv_one_sub_X_coeff, Nat.abs_cast]
        have hcr := choose_pred_ratio_le hc (by omega : ν ≤ r)
        have hhr : (r : ℝ) ^ (r - ν) ≤ (h : ℝ) ^ (r - ν) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr) _
        have hcr_h : (Nat.choose (ν + c - 1) ν : ℝ) ≤
            ((h : ℝ) / (c : ℝ)) ^ (r - ν) * (Nat.choose (r + c - 1) r : ℝ) := by
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by exact_mod_cast hc) _)]
          exact hcr.trans (mul_le_mul_of_nonneg_right hhr (Nat.cast_nonneg _))
        have hmul := mul_le_mul hcr_h (hPM (r - ν) (by omega)) (abs_nonneg _) (by positivity)
        have hpow_comb : (((h : ℝ) / (c : ℝ)) ^ (r - ν) * (Nat.choose (r + c - 1) r : ℝ)) *
            M ^ (r - ν) = (((h : ℝ) * M) / (c : ℝ)) ^ (r - ν) * (Nat.choose (r + c - 1) r : ℝ) := by
          rw [div_pow, div_pow, mul_pow]; ring
        have hratio : ((h : ℝ) * M) / (c : ℝ) ≤ 1 / (4 * (h : ℝ)) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hc) (by positivity)]
          linarith
        have hpow_one : (((h : ℝ) * M) / (c : ℝ)) ^ (r - ν) ≤ 1 / (4 * (h : ℝ)) := by
          have h1 : (((h : ℝ) * M) / (c : ℝ)) ^ (r - ν) ≤ (1 / (4 * (h : ℝ))) ^ (r - ν) :=
            pow_le_pow_left₀ (by positivity) hratio _
          have h2 : (1 / (4 * (h : ℝ))) ^ (r - ν) ≤ 1 / (4 * (h : ℝ)) :=
            pow_le_self_of_nonneg_of_le_one (by positivity)
              (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ h by exact_mod_cast hhh_pos])
                (by positivity)) (by omega)
          exact h1.trans h2
        exact hmul.trans (hpow_comb ▸ mul_le_mul_of_nonneg_right hpow_one (Nat.cast_nonneg _))
      have hsum_const :
          ∑ _ν ∈ Finset.range r, (1 / (4 * (h : ℝ))) * (Nat.choose (r + c - 1) r : ℝ) ≤
          (1 / 4 : ℝ) * (Nat.choose (r + c - 1) r : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hr_le : (r : ℝ) * (1 / (4 * (h : ℝ))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (r : ℝ) ≤ (h : ℝ) := by exact_mod_cast hr
          linarith
        calc (r : ℝ) * ((1 / (4 * (h : ℝ))) * (Nat.choose (r + c - 1) r : ℝ))
            = ((r : ℝ) * (1 / (4 * (h : ℝ)))) * (Nat.choose (r + c - 1) r : ℝ) := by ring
          _ ≤ (1 / 4 : ℝ) * (Nat.choose (r + c - 1) r : ℝ) :=
              mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg _)
      exact htri.trans (hterm.trans hsum_const)
    rw [abs_sub_le_iff] at herr_le
    exact ⟨by linarith, by linarith⟩

/-- Auxiliary bound `4 * h ^ 2 * (2 * h * c ^ (9 / 10)) ≤ c` for `h ≥ 4`, `c ≥ 2 ^ (14 * h ^ 2)`. -/
theorem two_h_mul_crpow_bd {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    (4 : ℝ) * (h : ℝ) ^ 2 * ((2 * (h : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ)) ≤ (c : ℝ) := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hmul : (c : ℝ) ^ (9 / 10 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ) = (c : ℝ) := by
    rw [← Real.rpow_add (by exact_mod_cast hc_pos),
      show (9 / 10 : ℝ) + (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h8 : 8 * (h : ℝ) ^ 3 ≤ (c : ℝ) ^ (1 / 10 : ℝ) := by
    have h3 : h ^ 3 ≤ h ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (h : ℝ) ^ 3 ≤ (h : ℝ) ^ 4 := by exact_mod_cast h3
    linarith [eight_mul_pow_four_le_c_rpow hh hc]
  calc (4 : ℝ) * (h : ℝ) ^ 2 * ((2 * (h : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ))
      = (8 * (h : ℝ) ^ 3) * (c : ℝ) ^ (9 / 10 : ℝ) := by ring
    _ ≤ (c : ℝ) ^ (1 / 10 : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = (c : ℝ) := by rw [mul_comm, hmul]

/-- Coefficient bound on products `P0 * ∏_{m ∈ S₁} prodP_S m (s m) * ∏_{m ∈ S₂} prodP_T m (t m)`. -/
theorem sparseSetC_prod_bound {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    {s t : ℕ → ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, 2 ≤ s m ∧ s m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)))
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), 2 ≤ t m ∧ t m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)))
    (P0 : PowerSeries ℝ) (hP0_coeff : PowerSeries.coeff 0 P0 = 1)
    (hP0_bd : ∀ i ≤ h, |PowerSeries.coeff i P0| ≤ ((c : ℝ) ^ (9 / 10 : ℝ)) ^ i)
    (S₁ S₂ : Finset ℕ) (hS₁ : S₁ ⊆ Finset.Icc 3 h) (hS₂ : S₂ ⊆ Finset.Icc 2 (h - 1)) :
    let P := P0 * (∏ m ∈ S₁, prodP_S m (s m)) * (∏ m ∈ S₂, prodP_T m (t m))
    PowerSeries.coeff 0 P = 1 ∧
      ∀ i ≤ h, |PowerSeries.coeff i P| ≤ ((2 * (h : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ)) ^ i := by
  let B : ℝ := (c : ℝ) ^ (9 / 10 : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hc_lt : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by norm_num)) hc
  have hcr89 : (c : ℝ) ^ (8 / 10 : ℝ) ≤ B :=
    (Real.rpow_le_rpow_left_iff (by exact_mod_cast hc_lt)).mpr (by norm_num)
  have hS_bd := abs_coeff_finset_prod_le (h := h) hB0 S₁ (fun m ↦ prodP_S m (s m))
    (fun m hm ↦ (abs_coeff_prodP_S_le (by have := (Finset.mem_Icc.mp (hS₁ hm)).1; omega)
      (hs m (hS₁ hm)).1 ((Nat.le_floor_iff hB0).mp (hs m (hS₁ hm)).2)).1)
    (fun m hm i _ ↦ (abs_coeff_prodP_S_le (by have := (Finset.mem_Icc.mp (hS₁ hm)).1; omega)
      (hs m (hS₁ hm)).1 ((Nat.le_floor_iff hB0).mp (hs m (hS₁ hm)).2)).2 i)
  have hT_bd := abs_coeff_finset_prod_le (h := h) hB0 S₂ (fun m ↦ prodP_T m (t m))
    (fun m hm ↦ (abs_coeff_prodP_T_le (by have := (Finset.mem_Icc.mp (hS₂ hm)).1; omega)
      (ht m (hS₂ hm)).1 (le_trans (by exact_mod_cast (ht m (hS₂ hm)).2)
        ((Nat.floor_le (by positivity)).trans hcr89))).1)
    (fun m hm i _ ↦ (abs_coeff_prodP_T_le (by have := (Finset.mem_Icc.mp (hS₂ hm)).1; omega)
      (ht m (hS₂ hm)).1 (le_trans (by exact_mod_cast (ht m (hS₂ hm)).2)
        ((Nat.floor_le (by positivity)).trans hcr89))).2 i)
  have h01 := abs_coeff_mul_le_add_pow hB0 (mul_nonneg (Nat.cast_nonneg _) hB0) hP0_coeff hS_bd.1
    (fun i hi ↦ by simpa using hP0_bd i hi) hS_bd.2
  have h02 := abs_coeff_mul_le_add_pow (add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg _) hB0))
    (mul_nonneg (Nat.cast_nonneg _) hB0) h01.1 hT_bd.1 h01.2 hT_bd.2
  refine ⟨h02.1, fun i hi ↦ (h02.2 i hi).trans ?_⟩
  have hc1 : S₁.card ≤ (Finset.Icc 3 h).card := Finset.card_le_card hS₁
  have hc2 : S₂.card ≤ (Finset.Icc 2 (h - 1)).card := Finset.card_le_card hS₂
  have hcard_sum : 1 + S₁.card + S₂.card ≤ 2 * h := by
    have : (Finset.Icc 3 h).card = h - 2 := by rw [Nat.card_Icc]; omega
    have : (Finset.Icc 2 (h - 1)).card = h - 2 := by rw [Nat.card_Icc]; omega
    omega
  refine pow_le_pow_left₀ (by positivity) ?_ i
  have hcs : (1 : ℝ) + (S₁.card : ℝ) + (S₂.card : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hcard_sum
  calc B + (S₁.card : ℝ) * B + (S₂.card : ℝ) * B
      = (1 + (S₁.card : ℝ) + (S₂.card : ℝ)) * B := by ring
    _ ≤ (2 * (h : ℝ)) * B := mul_le_mul_of_nonneg_right hcs hB0

/-- Upper bound `|η C| ≤ (5 / 4) * choose (η + c - 1) η` for all `η ≤ h`. -/
theorem card_nsmul_sparseSetC_le {h c η : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, 2 ≤ s m ∧ s m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)))
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), 2 ≤ t m ∧ t m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)))
    (hsum : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c)
    (hη : η ≤ h) :
    ((η • sparseSetC h s t th).card : ℝ) ≤ (5 / 4 : ℝ) * (Nat.choose (η + c - 1) η : ℝ) := by
  have hth := th_ge_three_fourths hh hc (fun m hm ↦ (hs m hm).2) (fun m hm ↦ (ht m hm).2) hsum
  have htr := (seriesTruncEq_iff.mp (genFunc_sparseSetC_trunc hh (by omega : 2 ≤ th) hsum)) η hη
  rw [coeff_genFunc] at htr
  have hP := sparseSetC_prod_bound hh hc hs ht 1 (by simp)
    (fun i _ ↦ by
      cases i with
      | zero => simp
      | succ i =>
        rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
        simp only [abs_zero]; positivity)
    (Finset.Icc 3 h) (Finset.Icc 2 (h - 1)) Finset.Subset.rfl Finset.Subset.rfl
  dsimp only at hP
  rw [one_mul] at hP
  have hbd := coeff_inv_one_sub_X_mul_X_pow_prod_bounds
    (by exact_mod_cast (lt_of_lt_of_le (by positivity) hc)) (Nat.zero_le η) hη hP.1 hP.2
    (two_h_mul_crpow_bd hh hc)
  simpa [htr] using hbd.2

end QuantProdBounds

end Papers.arxiv_2510_23022
