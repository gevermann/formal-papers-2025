module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Pan, Jeffrey Remmel, "Counting
   alternating permutations with restricted prefix and suffix", arXiv:2502.10727,
   https://arxiv.org/abs/2502.10727. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10727.Defs
public import Papers.arxiv_2502_10727.LengthThreePrefix
public import Papers.arxiv_2502_10727.LengthFourPrefix
public import Papers.arxiv_2502_10727.PrefixAndSuffix
public import Papers.arxiv_2502_10727.PrefixAndSuffixEGF

import PaperLib.Combinatorics.AlternatingPerm.Circular
import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancy Counterexamples

Compiling counterexample theorems under standard Lean axioms for every verified mathematical
discrepancy in `main.tex` (`arXiv:2502.10727`). See
`Papers/arxiv_2502_10727/README.md` (`## Formalization Notes`) for full prose documentation and
links to the repaired theorems.

## Main declarations

* `erratum_sec2_1_sigma1_sub_sigma2_eq_one` (`main.tex:256`): `σ_1 - σ_2 = 1` is impossible in
  `A_n` (`n ≥ 2`), so its count is `0 ≠ E_{n - 1}` (intended condition is `σ_1 - σ_3 = 1`).
* `erratum_sec2_3_case1_three_ne` (`main.tex:333`): `|A^{σ_2 > σ_3 + 1 > σ_1 + 1}(3)| ≠
  |A^{132}(3)| - |A^{231}(2)|` (`0 ≠ 1`).
* `erratum_sec2_3_combined_egf_sec_x_ne` (`main.tex:361`): `sec x` inside the `dt`-integral
  differs from the actual `sec t` integrand at `x = π / 4`.
* `erratum_sec3_1_pat1324_seven_ne` (`main.tex:406`): `|A^{1324}(7)| = 64 ≠ 112`.
* `erratum_sec3_2_pat1423_order_empty` (`main.tex:431`): no alternating permutation satisfies
  `σ_1 < σ_4 < σ_2 < σ_3` (pattern `1423` is `σ_1 < σ_3 < σ_4 < σ_2`).
* `erratum_sec3_4_strict_ineq_four_false` (`main.tex:521-523`): strict inequality
  `|A^{1324}(n)| > |A^{1423}(n)| > |A^{3412}(n)|` fails at `n = 4` (`1 = 1 = 1`).
* `erratum_sec3_4_sign_error_ne` (`main.tex:531, 541`): sign error `+ 3n E_{n - 1}` vs
  `- 3n E_{n - 1}` in `|A^{1423}(n)| - |A^{3412}(n)|` fails at `n = 4` (`0 ≠ 48`).
* `erratum_sec4_3_egf_pat2413_pat2413_ne` (`main.tex:670`): printed closed form
  `(x^2 - 4)(x^2 + 2x sin x - 6) sec x / 4` disagrees with `f^{2413}_{2413}` at degree `8`.
* `erratum_sec4_3_pat2413_pat2413_sixteen_ne` (`main.tex:672`):
  `|A^{2413}_{2413}(16)| = 741170433 ≠ 741197433`.
* `erratum_sec4_6_missing_term_ne` (`main.tex:769`): missing `- 4 f^{3412}_{2413}` term in the
  partition subtraction disagrees with `f^{3412}_{3412}` at degree `8`.
-/

public section

namespace Papers.arxiv_2502_10727

open Equiv PowerSeries PaperLib PaperLib.PowerSeries MeasureTheory

/-- Erratum (`main.tex:256`): in any up-down permutation `σ ∈ A_n` (`n ≥ 2`), `σ_1 < σ_2`, so
no element of `A_n` satisfies `σ_1 - σ_2 = 1`; its count is `0 ≠ E_{n - 1}`. -/
theorem erratum_sec2_1_sigma1_sub_sigma2_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ((Perm.upDownPerms n).filter fun σ ↦
      (σ ⟨0, by omega⟩).val = (σ ⟨1, by omega⟩).val + 1) = ∅ ∧
    ((Perm.upDownPerms n).filter fun σ ↦
      (σ ⟨0, by omega⟩).val = (σ ⟨1, by omega⟩).val + 1).card ≠ Nat.eulerZigzag (n - 1) := by
  have hempty : ((Perm.upDownPerms n).filter fun σ ↦
      (σ ⟨0, by omega⟩).val = (σ ⟨1, by omega⟩).val + 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff] at hσ
    have h01 := (Perm.isUpDown_iff σ).mp hσ.1 0 (by omega)
    simp only [Even.zero, ↓reduceIte] at h01
    have hlt : (σ ⟨0, by omega⟩).val < (σ ⟨1, by omega⟩).val := h01
    omega
  refine ⟨hempty, ?_⟩
  rw [hempty, Finset.card_empty]
  exact (Nat.eulerZigzag_pos (n - 1)).ne

/-- Erratum (`main.tex:333`): at `n = 3`, `|A^{σ_2 > σ_3 + 1 > σ_1 + 1}(3)| = 0`, whereas
`|A^{132}(3)| - |A^{231}(2)| = 1 - 0 = 1`. -/
theorem erratum_sec2_3_case1_three_ne :
    (prefixMidGap132Set 3).card ≠
      (prefixAltSet pat132 3).card - (prefixAltSet pat231 2).card :=
  card_prefixMidGap132Set_three_ne

/-- Erratum (`main.tex:361`): replacing `sec t` by `sec x` inside `∫_0^x t (sec t + tan t) dt`
gives a strictly different value at `x = π / 4`. -/
theorem erratum_sec2_3_combined_egf_sec_x_ne :
    (Real.cos (Real.pi / 4))⁻¹ + Real.tan (Real.pi / 4) -
        ∫ t in (0 : ℝ)..(Real.pi / 4), t * ((Real.cos (Real.pi / 4))⁻¹ + Real.tan t) ≠
      (Real.cos (Real.pi / 4))⁻¹ + Real.tan (Real.pi / 4) -
        ∫ t in (0 : ℝ)..(Real.pi / 4), t * ((Real.cos t)⁻¹ + Real.tan t) := by
  have hpi : (0 : ℝ) < Real.pi / 4 := by positivity
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hcont1 : ContinuousOn (fun t : ℝ ↦ t * ((Real.cos t)⁻¹ + Real.tan t))
      (Set.Icc 0 (Real.pi / 4)) := by
    refine continuousOn_id.mul ((Real.continuous_cos.continuousOn.inv₀ fun t ht ↦
      (hcos_pos t ht).ne').add ?_)
    exact Real.continuousOn_tan.mono fun t ht ↦ (hcos_pos t ht).ne'
  have hcont2 : ContinuousOn (fun t : ℝ ↦ t * ((Real.cos (Real.pi / 4))⁻¹ + Real.tan t))
      (Set.Icc 0 (Real.pi / 4)) := by
    refine continuousOn_id.mul (continuousOn_const.add ?_)
    exact Real.continuousOn_tan.mono fun t ht ↦ (hcos_pos t ht).ne'
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      t * ((Real.cos t)⁻¹ + Real.tan t) ≤
        t * ((Real.cos (Real.pi / 4))⁻¹ + Real.tan t) := by
    intro t ht
    have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos t :=
      Real.strictAntiOn_cos.antitoneOn ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht.2
    have hinv : (Real.cos t)⁻¹ ≤ (Real.cos (Real.pi / 4))⁻¹ :=
      inv_anti₀ (hcos_pos (Real.pi / 4) ⟨hpi.le, le_rfl⟩) hcos_le
    exact mul_le_mul_of_nonneg_left (by linarith) ht.1
  have hlt : ∃ c ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      c * ((Real.cos c)⁻¹ + Real.tan c) <
        c * ((Real.cos (Real.pi / 4))⁻¹ + Real.tan c) := by
    refine ⟨Real.pi / 8, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hcos_lt : Real.cos (Real.pi / 4) < Real.cos (Real.pi / 8) :=
      Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hinv : (Real.cos (Real.pi / 8))⁻¹ < (Real.cos (Real.pi / 4))⁻¹ :=
      inv_strictAnti₀ (hcos_pos (Real.pi / 4) ⟨hpi.le, le_rfl⟩) hcos_lt
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith [Real.pi_pos])
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
    hcont1 hcont2 (fun t ht ↦ hle t ⟨ht.1.le, ht.2⟩) hlt
  linarith

/-- Erratum (`main.tex:406`): `|A^{1324}(7)| = 64`, not `112`. -/
theorem erratum_sec3_1_pat1324_seven_ne :
    (prefixAltSet pat1324 7).card = 64 ∧ (prefixAltSet pat1324 7).card ≠ 112 :=
  ⟨card_prefixAltSet_pat1324_seven, by rw [card_prefixAltSet_pat1324_seven]; decide⟩

/-- Erratum (`main.tex:431`): no alternating permutation `σ ∈ A_n` (`n ≥ 4`) satisfies
`σ_1 < σ_4 < σ_2 < σ_3` (which contradicts `σ_2 > σ_3`); pattern `1423` is
`σ_1 < σ_3 < σ_4 < σ_2`. -/
theorem erratum_sec3_2_pat1423_order_empty {n : ℕ} (hn : 4 ≤ n) {σ : Perm (Fin n)}
    (hσ : σ ∈ Perm.upDownPerms n) :
    ¬ (σ ⟨0, by omega⟩ < σ ⟨3, by omega⟩ ∧ σ ⟨3, by omega⟩ < σ ⟨1, by omega⟩ ∧
        σ ⟨1, by omega⟩ < σ ⟨2, by omega⟩) := by
  rintro ⟨_, _, h12⟩
  have h21 := (Perm.isUpDown_iff σ).mp (Perm.mem_upDownPerms_iff.mp hσ) 1 (by omega)
  simp only [Nat.not_even_one, ↓reduceIte] at h21
  exact lt_asymm h12 h21

/-- Erratum (`main.tex:521-523`): the strict inequality
`|A^{1324}(n)| > |A^{1423}(n)| > |A^{3412}(n)|` fails at `n = 4`, where all counts equal `1`. -/
theorem erratum_sec3_4_strict_ineq_four_false :
    ¬ ((prefixAltSet pat1324 4).card > (prefixAltSet pat1423 4).card ∧
        (prefixAltSet pat1423 4).card > (prefixAltSet pat3412 4).card) := by
  rcases card_prefixAltSet_four_eq with ⟨h1, _, h2, _, h3⟩
  omega

/-- Erratum (`main.tex:531, 541`): the printed `+ 3 n E_{n - 1}` sign in
`|A^{1423}(n)| - |A^{3412}(n)|` fails at `n = 4` (`0 ≠ 48`; actual sign is `- 3 n E_{n - 1}`). -/
theorem erratum_sec3_4_sign_error_ne :
    ((prefixAltSet pat1423 4).card : ℝ) - (prefixAltSet pat3412 4).card ≠
      6 * (Nat.eulerZigzag 4 : ℝ) -
        (1 / 2 : ℝ) * 4 * (4 - 1) * (Nat.eulerZigzag 2 : ℝ) +
        3 * 4 * (Nat.eulerZigzag 3 : ℝ) := by
  rw [card_prefixAltSet_pat1423_four, card_prefixAltSet_pat3412_four,
    Nat.eulerZigzag_four, Nat.eulerZigzag_two, Nat.eulerZigzag_three]
  norm_num

private lemma coeff_inv_cos_eq (k : ℕ) :
    coeff k (Ring.inverse (cos ℝ)) =
      if Even k then (Nat.eulerZigzag k : ℝ) / (Nat.factorial k : ℝ) else 0 := by
  let S : PowerSeries ℝ := PowerSeries.mk fun j ↦
    if Even j then (Nat.eulerZigzag j : ℝ) / (Nat.factorial j : ℝ) else 0
  let T : PowerSeries ℝ := PowerSeries.mk fun j ↦
    if Even j then 0 else (Nat.eulerZigzag j : ℝ) / (Nat.factorial j : ℝ)
  have hST : S + T = eulerZigzagSeries ℝ := by
    ext j; rw [map_add, coeff_mk, coeff_mk, coeff_eulerZigzagSeries]; split_ifs <;> simp
  have hcos_odd (r : ℕ) (hr : ¬ Even r) : coeff r (cos ℝ) = 0 := by
    rw [cos, coeff_mk]; simp [hr]
  have hmul : cos ℝ * S = 1 := by
    have h := cos_mul_eulerZigzagSeries ℝ
    rw [← hST, mul_add] at h
    ext j
    have hj := congrArg (coeff j) h
    rw [map_add, map_add, coeff_one] at hj
    by_cases he : Even j
    · rcases he with ⟨m, rfl⟩
      have hm : Even (m + m) := ⟨m, rfl⟩
      have hT0 : coeff (m + m) (cos ℝ * T) = 0 := by
        rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        by_cases h1 : Even p.1
        · have h2 : Even p.2 :=
            (Nat.even_add.mp ((Finset.mem_antidiagonal.mp hp).symm ▸ hm)).mp h1
          simp [T, coeff_mk, h2]
        · simp [hcos_odd p.1 h1]
      have hsin0 : coeff (m + m) (sin ℝ) = 0 := by
        rw [sin, coeff_mk]; simp [hm]
      rw [hT0, add_zero, hsin0, add_zero] at hj
      rwa [coeff_one]
    · rw [coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd (by rw [h0]; exact Even.zero) he]
      rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases h1 : Even p.1
      · have h2 : ¬ Even p.2 := fun h2 ↦ he ((Finset.mem_antidiagonal.mp hp) ▸ h1.add h2)
        simp [S, coeff_mk, h2]
      · simp [hcos_odd p.1 h1]
  have hunit : IsUnit (cos ℝ) := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, cos, coeff_mk]; simp)
  have hinv : S = Ring.inverse (cos ℝ) := by
    rw [← one_mul (Ring.inverse (cos ℝ)), ← hmul, mul_comm (cos ℝ) S, mul_assoc,
      Ring.mul_inverse_cancel _ hunit, mul_one]
  rw [← hinv]; exact coeff_mk _ _

private lemma coeff_sin_mul_inv_cos_eq (k : ℕ) :
    coeff k (sin ℝ * Ring.inverse (cos ℝ)) =
      if Even k then 0 else (Nat.eulerZigzag k : ℝ) / (Nat.factorial k : ℝ) := by
  have hunit : IsUnit (cos ℝ) := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, cos, coeff_mk]; simp)
  have hmul : cos ℝ * (Ring.inverse (cos ℝ) + sin ℝ * Ring.inverse (cos ℝ)) = 1 + sin ℝ := by
    have h1 : cos ℝ * Ring.inverse (cos ℝ) = 1 := Ring.mul_inverse_cancel _ hunit
    calc cos ℝ * (Ring.inverse (cos ℝ) + sin ℝ * Ring.inverse (cos ℝ))
        = cos ℝ * Ring.inverse (cos ℝ) + sin ℝ * (cos ℝ * Ring.inverse (cos ℝ)) := by ring
      _ = 1 + sin ℝ := by rw [h1, mul_one]
  have heq : Ring.inverse (cos ℝ) + sin ℝ * Ring.inverse (cos ℝ) = eulerZigzagSeries ℝ := by
    have h2 : cos ℝ * (Ring.inverse (cos ℝ) + sin ℝ * Ring.inverse (cos ℝ)) =
        cos ℝ * eulerZigzagSeries ℝ := hmul.trans (cos_mul_eulerZigzagSeries ℝ).symm
    have h3 := congrArg (Ring.inverse (cos ℝ) * ·) h2
    rwa [← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul, one_mul] at h3
  have hk := congrArg (coeff k) heq
  rw [map_add, coeff_inv_cos_eq, coeff_eulerZigzagSeries] at hk
  simp only [map_div₀, map_natCast] at hk
  by_cases he : Even k <;> simp only [he, ↓reduceIte] at hk ⊢ <;> linarith

/-- Erratum (`main.tex:670`): the simplified formula
`(x^2 - 4)(x^2 + 2 x sin x - 6) sec x / 4` disagrees with the actual EGF `f^{2413}_{2413}` at
degree `8` (their difference is `-153 / 8! ≠ 0`). -/
theorem erratum_sec4_3_egf_pat2413_pat2413_ne :
    coeff 8 (prefixSuffixEGF pat2413 pat2413) ≠
      coeff 8 (((1 / 4 : ℝ) • ((X ^ 2 - 4) * (X ^ 2 + 2 * X * sin ℝ - 6)) : PowerSeries ℝ) *
        Ring.inverse (cos ℝ)) := by
  rw [coeff_prefixSuffixEGF_pat2413_pat2413 (by decide : 8 ≤ 8)]
  intro heq
  have hdiff : coeff 8 ((((1 / 4 : ℝ) • (X ^ 4 - 8 * X ^ 2 + 36 + (4 * X ^ 3 - 24 * X) * sin ℝ) -
      (1 / 4 : ℝ) • ((X ^ 2 - 4) * (X ^ 2 + 2 * X * sin ℝ - 6))) : PowerSeries ℝ) *
      Ring.inverse (cos ℝ)) = 0 := by
    rw [sub_mul, map_sub, heq, sub_self]
  have halg : (((1 / 4 : ℝ) • (X ^ 4 - 8 * X ^ 2 + 36 + (4 * X ^ 3 - 24 * X) * sin ℝ) -
      (1 / 4 : ℝ) • ((X ^ 2 - 4) * (X ^ 2 + 2 * X * sin ℝ - 6))) : PowerSeries ℝ) *
      Ring.inverse (cos ℝ) =
      (1 / 4 : ℝ) • ((C (2 : ℝ) * (X ^ 2 * Ring.inverse (cos ℝ)) +
        C (12 : ℝ) * Ring.inverse (cos ℝ)) +
        (C (2 : ℝ) * (X ^ 3 * (sin ℝ * Ring.inverse (cos ℝ))) -
          C (16 : ℝ) * (X * (sin ℝ * Ring.inverse (cos ℝ))))) := by
    simp only [smul_eq_C_mul, map_ofNat]; ring
  rw [halg, map_smul, map_add, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, show (8 : ℕ) = 6 + 2 by decide, coeff_X_pow_mul,
    show 6 + 2 = 5 + 3 by decide, coeff_X_pow_mul,
    show 5 + 3 = 7 + 1 by decide,
    show coeff (7 + 1) (X * (sin ℝ * Ring.inverse (cos ℝ))) =
      coeff 7 (sin ℝ * Ring.inverse (cos ℝ)) from by
        simpa only [pow_one] using coeff_X_pow_mul (sin ℝ * Ring.inverse (cos ℝ)) 1 7,
    show 7 + 1 = 8 by decide, coeff_inv_cos_eq, coeff_inv_cos_eq, coeff_sin_mul_inv_cos_eq,
    coeff_sin_mul_inv_cos_eq] at hdiff
  have he5 : Nat.eulerZigzag 5 = 16 := Nat.eulerZigzag_five
  have he6 : Nat.eulerZigzag 6 = 61 := Nat.eulerZigzag_six
  have he7 : Nat.eulerZigzag 7 = 272 := by
    have h := card_prefixAltSet_pat1324 3
    have h34 : (3 : ℕ) + 4 = 7 := by decide
    have h32 : (3 : ℕ) + 2 = 5 := by decide
    rw [h34, h32, card_prefixAltSet_pat1324_seven, he5] at h
    have hc : (7 : ℕ).choose 2 = 21 := by decide
    rw [hc] at h; omega
  have he8 : Nat.eulerZigzag 8 = 1385 := by
    have h := card_prefixAltSet_pat1324 4
    have h44 : (4 : ℕ) + 4 = 8 := by decide
    have h42 : (4 : ℕ) + 2 = 6 := by decide
    rw [h44, h42, card_prefixAltSet_pat1324_eight, he6] at h
    have hc : (8 : ℕ).choose 2 = 28 := by decide
    rw [hc] at h; omega
  have h5odd : ¬ Even 5 := by decide
  have h7odd : ¬ Even 7 := by decide
  have h6even : Even 6 := by decide
  have h8even : Even 8 := by decide
  simp only [h5odd, h7odd, h6even, h8even, ↓reduceIte, smul_eq_mul, he5, he6, he7, he8] at hdiff
  norm_num [Nat.factorial] at hdiff

/-- Erratum (`main.tex:672`): `|A^{2413}_{2413}(16)| = 741170433`, not `741197433`. -/
theorem erratum_sec4_3_pat2413_pat2413_sixteen_ne :
    (prefixSuffixAltSet pat2413 pat2413 16).card = 741170433 ∧
    (prefixSuffixAltSet pat2413 pat2413 16).card ≠ 741197433 :=
  ⟨card_prefixSuffixAltSet_pat2413_pat2413_initial.2.2.2.2,
    by rw [card_prefixSuffixAltSet_pat2413_pat2413_initial.2.2.2.2]; decide⟩

/-- Erratum (`main.tex:769`): omitting `- 4 f^{3412}_{2413}` from the 25-pair partition formula
for `f^{3412}_{3412}` fails at degree `8` (giving `157 / 8!` instead of `17 / 8!`). -/
theorem erratum_sec4_6_missing_term_ne :
    coeff 8 (prefixSuffixEGF pat3412 pat3412) ≠
      coeff 8 (Ring.inverse (cos ℝ) -
        4 * prefixSuffixEGF pat1324 pat1324 -
        8 * prefixSuffixEGF pat1423 pat1423 -
        4 * prefixSuffixEGF pat2413 pat2413 -
        4 * prefixSuffixEGF pat3412 pat1324) := by
  have h8 : Nat.eulerZigzag 8 = 1385 := by
    have h := card_prefixAltSet_pat1324 4
    have h44 : (4 : ℕ) + 4 = 8 := by decide
    have h42 : (4 : ℕ) + 2 = 6 := by decide
    rw [h44, h42, card_prefixAltSet_pat1324_eight, Nat.eulerZigzag_six] at h
    have hc : (8 : ℕ).choose 2 = 28 := by decide
    rw [hc] at h; omega
  have h4 : (4 : PowerSeries ℝ) = C 4 := (map_ofNat C 4).symm
  have h8c : (8 : PowerSeries ℝ) = C 8 := (map_ofNat C 8).symm
  rw [h4, h8c]
  simp only [map_sub, coeff_C_mul, coeff_prefixSuffixEGF, coeff_inv_cos_eq]
  have h8even : Even 8 := by decide
  simp only [show (8 : ℕ) ≤ 8 by decide, h8even, ↓reduceIte, h8,
    card_prefixSuffixAltSet_pat1324_pat1324_initial.1,
    card_prefixSuffixAltSet_pat1423_pat1423_initial.1,
    card_prefixSuffixAltSet_pat2413_pat2413_initial.1,
    card_prefixSuffixAltSet_pat3412_pat1324_initial.1,
    card_prefixSuffixAltSet_pat3412_pat3412_initial.1]
  norm_num [Nat.factorial]

end Papers.arxiv_2502_10727
