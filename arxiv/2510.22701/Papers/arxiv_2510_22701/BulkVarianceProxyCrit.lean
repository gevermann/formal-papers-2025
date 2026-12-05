module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.IncompleteBeta

import Papers.arxiv_2510_22701.BulkVarianceProxy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Critical d = 2 Riemann-Sum Asymptotics for Bulk Variance Proxy

Critical $d = 2$ Riemann-sum convergence for the incomplete beta integrals $I_0(k/n)^2$ and
$I_{(\kappa_n - 1)/n}(k/n)^2$ (Lemma 7.1, equation `\label{d2sumI}`) and the
logarithmic bulk variance proxy limit $(\log n)^{-1} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k}
\to 1/9$ (Lemma 4.7), proved under standard Lean axioms (`arXiv:2510.22701v2`). See
`Papers.arxiv_2510_22701.BulkVarianceProxy` for the $d > 2$ case and shared bounds.

## Main declarations

* `Papers.arxiv_2510_22701.tendsto_riemannSum_incompleteBeta_zero_two`: first $d = 2$
  Riemann-sum limit $\frac{1}{n \log n} \sum_{k = \kappa_n + 2}^n (k/n)^{-4} I_0(k/n)^2 \to 4/9$
  of Lemma 7.1 (`\label{LS2}`, equation `\label{d2sumI}`).
* `Papers.arxiv_2510_22701.tendsto_riemannSum_incompleteBeta_shifted_two`: second $d = 2$
  Riemann-sum limit
  $\frac{1}{n \log n} \sum_{k = \kappa_n}^{n - 1} (k/n)^{-4} I_{(\kappa_n - 1)/n}(k/n)^2 \to
  4/9$ of Lemma 7.1 (`\label{LS2}`, equation `\label{d2sumI}`).
* `Papers.arxiv_2510_22701.tendsto_sum_integral_varianceProxy_two`: $d = 2$ bulk variance proxy
  limit $(\log n)^{-1} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k} \to 1/9$ (Lemma 4.7).

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
Section 4 Lemma 4.7 (`\label{LS}`, lines 947–954) and Section 7 Lemma 7.1 (`\label{LS2}`, equation
`\label{d2sumI}`, lines 1814–1897) together with the proof of Lemma 4.7 (lines 1899–1928) for
$d = 2$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Critical Case $d = 2$ (Lemmas 7.1 & 4.7) -/

private theorem one_sub_rpow_neg_half_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    1 ≤ (1 - x) ^ (-(1 : ℝ) / 2) ∧ (1 - x) ^ (-(1 : ℝ) / 2) ≤ 1 + 2 * x := by
  have hx1 : 0 < 1 - x := by linarith only [hx]
  refine ⟨(Real.one_rpow (-(1 : ℝ) / 2)).symm.trans_le
    (Real.rpow_le_rpow_of_nonpos hx1 (by linarith only [hx0] : 1 - x ≤ 1) (by norm_num)), ?_⟩
  have hsq : 1 ≤ (1 + 2 * x) ^ 2 * (1 - x) := by
    have h1 : (1 + 2 * x) ^ 2 * (1 - x) - 1 = x * (3 - 4 * (x * x)) := by ring
    have hx2 : x * x ≤ 1 / 4 := (mul_le_mul hx hx hx0 (by norm_num)).trans_eq (by norm_num)
    linarith only [h1, mul_nonneg hx0 (by linarith only [hx2] : 0 ≤ 3 - 4 * (x * x))]
  have hinv : (1 - x)⁻¹ ≤ (1 + 2 * x) ^ 2 :=
    (inv_le_iff_one_le_mul₀ hx1).mpr (by linarith only [hsq])
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hx1.le, ← Real.inv_rpow hx1.le]
  exact (Real.rpow_le_rpow (by positivity) hinv (by norm_num)).trans_eq (by
    rw [← Real.rpow_natCast (1 + 2 * x) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one])

private theorem rpow_five_halves_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    x ^ ((5 : ℝ) / 2) ≤ 1 / 2 * x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [Real.zero_rpow (by norm_num : (5 : ℝ) / 2 ≠ 0),
      Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), mul_zero, le_rfl]
  · rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0 _)).trans_eq (mul_comm _ _)

private theorem incompleteBeta_two_zero_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    2 / 3 * t ^ ((3 : ℝ) / 2) ≤ incompleteBeta 2 0 t ∧
      incompleteBeta 2 0 t ≤ 2 / 3 * t ^ ((3 : ℝ) / 2) + 4 / 5 * t ^ ((5 : ℝ) / 2) := by
  rw [incompleteBeta_def]
  have hint_mid := intervalIntegrable_incompleteBeta_integrand (d := 2) (by norm_num)
    ⟨le_rfl, zero_le_one⟩ ⟨ht0, by linarith only [ht]⟩
  have hint_lo : IntervalIntegrable (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (1 : ℝ) / 2)
  have hint_32 : IntervalIntegrable (fun x : ℝ ↦ 2 * x ^ ((3 : ℝ) / 2)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (3 : ℝ) / 2)).const_mul 2
  have hint_lo_val : ∫ x in (0 : ℝ)..t, x ^ ((1 : ℝ) / 2) = 2 / 3 * t ^ ((3 : ℝ) / 2) := by
    rw [integral_rpow (Or.inl (by norm_num : -1 < (1 : ℝ) / 2)),
      show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]; ring
  have hint_hi_val : ∫ x in (0 : ℝ)..t, (x ^ ((1 : ℝ) / 2) + 2 * x ^ ((3 : ℝ) / 2)) =
      2 / 3 * t ^ ((3 : ℝ) / 2) + 4 / 5 * t ^ ((5 : ℝ) / 2) := by
    rw [intervalIntegral.integral_add hint_lo hint_32, intervalIntegral.integral_const_mul,
      hint_lo_val, integral_rpow (Or.inl (by norm_num : -1 < (3 : ℝ) / 2)),
      show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]; ring
  refine ⟨hint_lo_val ▸ intervalIntegral.integral_mono_on ht0 hint_lo hint_mid fun x hx ↦ ?_,
    (intervalIntegral.integral_mono_on ht0 hint_mid (hint_lo.add hint_32) fun x hx ↦ ?_).trans_eq
      hint_hi_val⟩
  · have hb := (one_sub_rpow_neg_half_bounds hx.1 (le_trans hx.2 ht)).1
    rw [show (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 by norm_num,
      show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx.1 ((1 : ℝ) / 2))
  · have hb := (one_sub_rpow_neg_half_bounds hx.1 (le_trans hx.2 ht)).2
    rw [show (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 by norm_num,
      show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]
    have hmul := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx.1 ((1 : ℝ) / 2))
    have hpow : x ^ ((1 : ℝ) / 2) * x = x ^ ((3 : ℝ) / 2) := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp only [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0),
          Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), zero_mul]
      · calc x ^ ((1 : ℝ) / 2) * x = x ^ ((1 : ℝ) / 2) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) / 2 + 1) := (Real.rpow_add hx_pos _ _).symm
          _ = x ^ ((3 : ℝ) / 2) := by norm_num
    linarith only [hmul, hpow]

private theorem abs_incompleteBeta_two_sq_sub_le {b t : ℝ} (hb0 : 0 ≤ b) (hbt : b ≤ t)
    (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    |t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2 - (4 / 9 : ℝ) * t⁻¹| ≤
      8 / 5 + 32 / 15 * b ^ ((3 : ℝ) / 2) * t ^ (-(5 : ℝ) / 2) := by
  set A : ℝ := incompleteBeta 2 b t
  set B : ℝ := 2 / 3 * t ^ ((3 : ℝ) / 2)
  have ht1 : t ≤ 1 := by linarith only [ht]
  have hb1 : b ≤ 1 := by linarith only [hbt, ht]
  have hA0 : 0 ≤ A := incompleteBeta_nonneg 2 hb0 hbt ht1
  have hA_le_zero : A ≤ incompleteBeta 2 0 t :=
    incompleteBeta_anti_left (d := 2) (by norm_num) le_rfl hb0 hb1 ⟨ht0.le, ht1⟩
  have hIt := incompleteBeta_two_zero_bounds ht0.le ht
  have ht52 := rpow_five_halves_le ht0.le ht
  have hAB_nn : 0 ≤ A + B := add_nonneg hA0 (mul_nonneg (by norm_num) (Real.rpow_nonneg ht0.le _))
  have h45 : 4 / 5 * t ^ ((5 : ℝ) / 2) ≤ 2 / 5 * t ^ ((3 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left ht52 (by norm_num)).trans_eq (by ring)
  have ht32_nn : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
  have hAB_le : A + B ≤ 2 * t ^ ((3 : ℝ) / 2) := by
    dsimp [B]; linarith only [hA_le_zero, hIt.2, h45, ht32_nn]
  have hsub : A = incompleteBeta 2 0 t - incompleteBeta 2 0 b :=
    eq_sub_of_add_eq' (incompleteBeta_zero_add (by norm_num) ⟨hb0, hb1⟩ ⟨ht0.le, ht1⟩)
  have hIb := incompleteBeta_two_zero_bounds hb0 (le_trans hbt ht)
  have hb_nn : 0 ≤ incompleteBeta 2 0 b := incompleteBeta_nonneg 2 le_rfl hb0 hb1
  have hb_le : incompleteBeta 2 0 b ≤ 16 / 15 * b ^ ((3 : ℝ) / 2) :=
    by linarith only [hIb.2, rpow_five_halves_le hb0 (le_trans hbt ht)]
  have ht52_nn : 0 ≤ 4 / 5 * t ^ ((5 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg ht0.le _)
  have hb32_nn : 0 ≤ 16 / 15 * b ^ ((3 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hb0 _)
  have h_abs_diff : |A - B| ≤ 4 / 5 * t ^ ((5 : ℝ) / 2) + 16 / 15 * b ^ ((3 : ℝ) / 2) :=
    abs_le.mpr ⟨by dsimp [B]; linarith only [hsub, hIt.1, hb_le, ht52_nn],
      by dsimp [B]; linarith only [hsub, hIt.2, hb_nn, hb32_nn]⟩
  have h_sq_diff : |A ^ 2 - B ^ 2| ≤ 8 / 5 * (t ^ ((5 : ℝ) / 2) * t ^ ((3 : ℝ) / 2)) +
      32 / 15 * b ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2) := by
    rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul, abs_of_nonneg hAB_nn]
    exact (mul_le_mul h_abs_diff hAB_le hAB_nn (by positivity)).trans_eq (by ring)
  have hB_sq : t ^ (-4 : ℝ) * B ^ 2 = (4 / 9 : ℝ) * t⁻¹ := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast (t ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul ht0.le,
      show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 3 by norm_num, mul_left_comm, ← Real.rpow_add ht0,
      show (-4 : ℝ) + 3 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have ht4_pos : 0 < t ^ (-4 : ℝ) := Real.rpow_pos_of_pos ht0 (-4)
  have h43 : t ^ (-4 : ℝ) * (t ^ ((5 : ℝ) / 2) * t ^ ((3 : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add ht0, show (5 : ℝ) / 2 + 3 / 2 = 4 by norm_num, ← Real.rpow_add ht0,
      show (-4 : ℝ) + 4 = 0 by norm_num, Real.rpow_zero]
  have h43' : t ^ (-4 : ℝ) * t ^ ((3 : ℝ) / 2) = t ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_add ht0, show (-4 : ℝ) + 3 / 2 = -(5 : ℝ) / 2 by norm_num]
  refine (le_trans (le_of_eq (by rw [← hB_sq, ← mul_sub, abs_mul, abs_of_pos ht4_pos]))
    (mul_le_mul_of_nonneg_left h_sq_diff ht4_pos.le)).trans_eq ?_
  calc t ^ (-4 : ℝ) * (8 / 5 * (t ^ ((5 : ℝ) / 2) * t ^ ((3 : ℝ) / 2)) +
        32 / 15 * b ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2))
      = 8 / 5 * (t ^ (-4 : ℝ) * (t ^ ((5 : ℝ) / 2) * t ^ ((3 : ℝ) / 2))) +
        32 / 15 * b ^ ((3 : ℝ) / 2) * (t ^ (-4 : ℝ) * t ^ ((3 : ℝ) / 2)) := by ring
    _ = 8 / 5 + 32 / 15 * b ^ ((3 : ℝ) / 2) * t ^ (-(5 : ℝ) / 2) := by rw [h43, h43', mul_one]

private theorem abs_integral_incompleteBeta_two_half_sub_le {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1 / 2) :
    |(∫ t in a..(1 / 2 : ℝ), t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2) -
        (4 / 9 : ℝ) * (-Real.log a)| ≤
      20 / 9 + 4 / 9 * |Real.log (1 / 2)| := by
  let F : ℝ → ℝ := fun t ↦ t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2
  have h0notin : (0 : ℝ) ∉ uIcc a (1 / 2 : ℝ) := by
    rw [uIcc_of_le ha]; intro h; linarith only [ha0, h.1]
  have h1 : IntervalIntegrable F volume a (1 / 2) :=
    intervalIntegrable_incompleteBeta_sq (by norm_num) ⟨hb0, by linarith only [hba, ha]⟩ ha0 ha
      (by norm_num)
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      ((continuousOn_inv₀.mono (t := Icc a (1 / 2)) fun _ ht ↦
        Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le ha0 ht.1).ne').integrableOn_Icc)
  have hdiff : (∫ t in a..(1 / 2 : ℝ), F t) - (4 / 9 : ℝ) * (-Real.log a) =
      (∫ t in a..(1 / 2 : ℝ), (F t - (4 / 9 : ℝ) * t⁻¹)) + (4 / 9 : ℝ) * Real.log (1 / 2) := by
    rw [intervalIntegral.integral_sub h1 (hinv.const_mul (4 / 9 : ℝ)),
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by norm_num),
      Real.log_div (by norm_num) ha0.ne']; ring
  have hint_err : |∫ t in a..(1 / 2 : ℝ), (F t - (4 / 9 : ℝ) * t⁻¹)| ≤ 20 / 9 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le ha
      (Filter.Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact abs_incompleteBeta_two_sq_sub_le hb0 (le_trans hba ht.1.le)
          (lt_trans ha0 ht.1) ht.2)
      ((intervalIntegrable_const (μ := volume)).add ((intervalIntegral.intervalIntegrable_rpow
        (Or.inr h0notin)).const_mul _))
    rw [Real.norm_eq_abs, intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0notin)).const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, h0notin⟩),
      show -(5 : ℝ) / 2 + 1 = -(3 : ℝ) / 2 by norm_num] at hnorm
    have h1' : ((1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) - a ^ (-(3 : ℝ) / 2)) / (-(3 : ℝ) / 2) ≤
        2 / 3 * a ^ (-(3 : ℝ) / 2) := by
      linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (-(3 : ℝ) / 2)]
    have hb_prod : b ^ ((3 : ℝ) / 2) *
        (((1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) - a ^ (-(3 : ℝ) / 2)) / (-(3 : ℝ) / 2)) ≤ 2 / 3 := by
      refine (mul_le_mul_of_nonneg_left h1' (Real.rpow_nonneg hb0 _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb0 hba (by norm_num))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)
          (Real.rpow_nonneg ha0.le (-(3 : ℝ) / 2)))).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add ha0, show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    linarith only [hnorm, mul_le_mul_of_nonneg_left hb_prod (by norm_num : (0 : ℝ) ≤ 32 / 15), ha0]
  rw [hdiff]
  refine (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 9)]; linarith only [hint_err])

private theorem integral_incompleteBeta_two_tail_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    0 ≤ ∫ t in (1 / 2 : ℝ)..1, t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2 ∧
      ∫ t in (1 / 2 : ℝ)..1, t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2 ≤
        8 * (incompleteBeta 2 0 1) ^ 2 := by
  have hb1 : b ≤ 1 := by linarith only [hb]
  have hint := intervalIntegrable_incompleteBeta_sq (d := 2) (by norm_num) ⟨hb0, hb1⟩
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) le_rfl
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (by linarith only [ht.1]) _) (sq_nonneg _), ?_⟩
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1) hint
    intervalIntegrable_const fun t ht ↦ by
      have ht0 : 0 ≤ t := by linarith only [ht.1]
      have hIb := le_trans (incompleteBeta_anti_left (d := 2) (by norm_num) le_rfl hb0 hb1
          ⟨ht0, ht.2⟩)
        (incompleteBeta_mono_right (d := 2) (by norm_num) ⟨le_rfl, zero_le_one⟩ ht0 ht.2 le_rfl)
      exact mul_le_mul (rpow_neg_four_le_sixteen ht.1)
        (pow_le_pow_left₀ (incompleteBeta_nonneg 2 hb0 (hb.trans ht.1) ht.2) hIb 2)
        (sq_nonneg _) (by norm_num)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith only [hmono]

private theorem tendsto_integral_incompleteBeta_two_div_log {a b : ℕ → ℝ}
    (ha0 : ∀ᶠ n in atTop, 0 < a n)
    (hba : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ a n)
    (ha_half : ∀ᶠ n in atTop, a n ≤ 1 / 2)
    (ha_log : Tendsto (fun n ↦ (-Real.log (a n)) / Real.log (n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (∫ t in a n..1, t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2) /
        Real.log (n : ℝ))
      atTop (𝓝 (4 / 9)) := by
  set C : ℝ := 20 / 9 + 4 / 9 * |Real.log (1 / 2)| + 8 * (incompleteBeta 2 0 1) ^ 2
  have hC_lim : Tendsto (fun n : ℕ ↦ C / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hmain : Tendsto (fun n : ℕ ↦ (4 / 9 : ℝ) * ((-Real.log (a n)) / Real.log (n : ℝ)))
      atTop (𝓝 (4 / 9)) := by simpa only [mul_one] using ha_log.const_mul (4 / 9 : ℝ)
  have hbound : ∀ᶠ n in atTop,
      |(∫ t in a n..1, t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2) / Real.log (n : ℝ) -
          (4 / 9 : ℝ) * ((-Real.log (a n)) / Real.log (n : ℝ))| ≤ C / Real.log (n : ℝ) := by
    filter_upwards [ha0, hba, ha_half, eventually_ge_atTop 2] with n han0 ⟨hbn0, hbna⟩ han hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hb1 : b n ≤ 1 := by linarith only [hbna, han]
    have hsplit : (∫ t in a n..(1 / 2 : ℝ), t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2) +
        (∫ t in (1 / 2 : ℝ)..1, t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2) =
        ∫ t in a n..1, t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_incompleteBeta_sq (d := 2) (by norm_num) ⟨hbn0, hb1⟩ han0 han
          (by norm_num))
        (intervalIntegrable_incompleteBeta_sq (d := 2) (by norm_num) ⟨hbn0, hb1⟩
          (by norm_num) (by norm_num) le_rfl)
    have h1 := abs_le.mp (abs_integral_incompleteBeta_two_half_sub_le han0 hbn0 hbna han)
    have h2 := integral_incompleteBeta_two_tail_le hbn0 (le_trans hbna han)
    have h8_nn : (0 : ℝ) ≤ 8 * (incompleteBeta 2 0 1) ^ 2 := by positivity
    have herr : |(∫ t in a n..1, t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2) -
        (4 / 9 : ℝ) * (-Real.log (a n))| ≤ C :=
      abs_le.mpr ⟨by dsimp [C]; linarith only [hsplit, h1.1, h2.1, h8_nn],
        by dsimp [C]; linarith only [hsplit, h1.2, h2.2]⟩
    rw [← mul_div_assoc (4 / 9 : ℝ), ← sub_div, abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right herr hlog_pos.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmain.sub hC_lim)
    (by simpa only [add_zero] using hmain.add hC_lim)
    (hbound.mono fun _ h ↦ by linarith only [(abs_le.mp h).1])
    (hbound.mono fun _ h ↦ by linarith only [(abs_le.mp h).2])

private theorem sum_one_div_Icc_le : ∀ {m : ℕ}, 1 ≤ m →
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ)
  | 0, hm => absurd hm (by norm_num)
  | 1, _ => by simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
      Real.log_one, add_zero, le_rfl]
  | m + 2, _ => by
    have ih := sum_one_div_Icc_le (by omega : 1 ≤ m + 1)
    have h_pos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h_pos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h_pos1 h_pos2)
    rw [Real.log_div h_pos1.ne' h_pos2.ne'] at hlog
    have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
        Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
        rw [one_sub_div h_pos2.ne']; push_cast; ring
      linarith only [hlog, this]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]; linarith only [ih, hstep]

private theorem log_le_two_mul_rpow_half {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ ((1 : ℝ) / 2) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 2))
  rw [Real.log_rpow hx] at h; linarith only [h]

private theorem riemannSum_incompleteBeta_two_head_le {n M lo : ℕ} {b : ℝ}
    (hlo1 : 1 ≤ lo) (hloM : lo ≤ M) (hMn : (M : ℝ) / (n : ℝ) ≤ 1 / 2)
    (hnR : (0 : ℝ) < (n : ℝ)) (hb0 : 0 ≤ b) (hblo : b ≤ (lo : ℝ) / (n : ℝ)) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc lo M, ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
        (incompleteBeta 2 b ((k : ℝ) / (n : ℝ))) ^ 2 ≤
          (256 / 225 : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hterm : ∀ k ∈ Finset.Icc lo M, (1 / (n : ℝ)) * (((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
      (incompleteBeta 2 b ((k : ℝ) / (n : ℝ))) ^ 2) ≤ (256 / 225 : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_pos : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hnR
    have hk_half : (k : ℝ) / (n : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk.2) hnR.le).trans hMn
    have hk1 : (k : ℝ) / (n : ℝ) ≤ 1 := by linarith only [hk_half]
    have hbk : b ≤ (k : ℝ) / (n : ℝ) :=
      hblo.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk.1) hnR.le)
    have h1 := incompleteBeta_anti_left (d := 2) (by norm_num) le_rfl hb0 (hbk.trans hk1)
      ⟨hk_pos.le, hk1⟩
    have h2 := (incompleteBeta_two_zero_bounds hk_pos.le hk_half).2
    have hsq := pow_le_pow_left₀ (incompleteBeta_nonneg 2 hb0 hbk hk1)
      (by linarith only [h1, h2, rpow_five_halves_le hk_pos.le hk_half] :
        incompleteBeta 2 b ((k : ℝ) / (n : ℝ)) ≤ 16 / 15 * ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) 2
    have hF : ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta 2 b ((k : ℝ) / (n : ℝ))) ^ 2 ≤
        (256 / 225 : ℝ) * ((n : ℝ) / (k : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hk_pos.le _)).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) 2,
          ← Real.rpow_mul hk_pos.le, show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 3 by norm_num,
          mul_left_comm, ← Real.rpow_add hk_pos, show (-4 : ℝ) + 3 = -1 by norm_num,
          Real.rpow_neg_one, inv_div]; norm_num)
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    exact (mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq
      (by field_simp [hnR.ne', hk_ne])
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_left hlo1) fun _ _ _ ↦ by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (sum_one_div_Icc_le (hlo1.trans hloM)) (by norm_num))

private theorem riemannSum_incompleteBeta_two_bounds {n M lo hi : ℕ} {b : ℝ}
    (hlo1 : 1 ≤ lo) (hloM : lo ≤ M) (hM1 : M + 1 ≤ n) (hhi_lo : n - 1 ≤ hi) (hhi_n : hi ≤ n)
    (hb0 : 0 ≤ b) (hblo : b ≤ (lo : ℝ) / (n : ℝ)) (hMn : (M : ℝ) / (n : ℝ) ≤ 1 / 2) :
    (1 / (1 + (1 : ℝ) / (M : ℝ)) ^ 4) *
          (∫ t in ((M : ℝ) / (n : ℝ))..1, t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2) -
        (1 / (n : ℝ)) * (incompleteBeta 2 0 1) ^ 2 ≤
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc lo hi,
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta 2 b ((k : ℝ) / (n : ℝ))) ^ 2 ∧
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc lo hi,
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta 2 b ((k : ℝ) / (n : ℝ))) ^ 2 ≤
      (256 / 225 : ℝ) * (1 + Real.log (M : ℝ)) + (1 + (1 : ℝ) / (M : ℝ)) ^ 4 *
          (∫ t in ((M : ℝ) / (n : ℝ))..1, t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2) +
        (1 / (n : ℝ)) * (incompleteBeta 2 0 1) ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 1 ≤ M := hlo1.trans hloM
  have hbm : b ≤ (M : ℝ) / (n : ℝ) :=
    hblo.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hloM) hnR.le)
  have hbm1 : b ≤ 1 := hbm.trans ((div_le_one hnR).mpr (Nat.cast_le.mpr (by omega)))
  have htop_le : (incompleteBeta 2 b 1) ^ 2 ≤ (incompleteBeta 2 0 1) ^ 2 :=
    pow_le_pow_left₀ (incompleteBeta_nonneg 2 hb0 hbm1 le_rfl)
      (incompleteBeta_anti_left (d := 2) (by norm_num) le_rfl hb0 hbm1 ⟨zero_le_one, le_rfl⟩) 2
  let F : ℝ → ℝ := fun t ↦ t ^ (-4 : ℝ) * (incompleteBeta 2 b t) ^ 2
  refine ⟨?_, ?_⟩
  · have hlow : 1 / (1 + (1 : ℝ) / (M : ℝ)) ^ 4 * ∫ t in ((M : ℝ) / (n : ℝ))..1, F t ≤
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (M + 1) n, F ((k : ℝ) / (n : ℝ)) := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact integral_incompleteBeta_sq_le_riemannSum (d := 2) (by norm_num) hM_pos hM1 hb0 hbm
    have hsplit : ∑ k ∈ Finset.Icc (M + 1) n, F ((k : ℝ) / (n : ℝ)) =
        (incompleteBeta 2 b 1) ^ 2 + ∑ k ∈ Finset.Icc (M + 1) (n - 1), F ((k : ℝ) / (n : ℝ)) := by
      rw [show Finset.Icc (M + 1) n = insert n (Finset.Icc (M + 1) (n - 1)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (fun h ↦ by rw [Finset.mem_Icc] at h; omega)]
      simp only [F, div_self hnR.ne', Real.one_rpow, one_mul]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ ↦ F ((k : ℝ) / (n : ℝ)))
      (Finset.Icc_subset_Icc (hloM.trans (Nat.le_succ _)) hhi_lo)
      fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left htop_le (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    rw [hsplit, mul_add] at hlow; linarith only [hlow, h1, h2]
  · have hsub_union : Finset.Icc lo hi ⊆
        Finset.Icc lo M ∪ insert n (Finset.Icc (M + 1) (n - 1)) := fun k hk ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert] at hk ⊢; omega
    have hdisj : Disjoint (Finset.Icc lo M) (insert n (Finset.Icc (M + 1) (n - 1))) :=
      Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by
        simp only [Finset.mem_Icc, Finset.mem_insert] at h₁ h₂; omega
    have hsum_split := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : ℕ ↦ F ((k : ℝ) / (n : ℝ))) hsub_union
      fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    rw [Finset.sum_union hdisj,
      Finset.sum_insert (fun h ↦ by rw [Finset.mem_Icc] at h; omega),
      show F ((n : ℝ) / (n : ℝ)) = (incompleteBeta 2 b 1) ^ 2 by
        simp only [F, div_self hnR.ne', Real.one_rpow, one_mul]] at hsum_split
    have hhead := riemannSum_incompleteBeta_two_head_le hlo1 hloM hMn hnR hb0 hblo
    have hmid := riemannSum_le_integral_incompleteBeta_sq (d := 2) (by norm_num) hM_pos hM1 hb0 hbm
    have hmul := mul_le_mul_of_nonneg_left hsum_split (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    have htop1 := mul_le_mul_of_nonneg_left htop_le (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    rw [mul_add, mul_add] at hmul; linarith only [hmul, hhead, hmid, htop1]

private theorem tendsto_M_two_div_and_log_div {κ : ℕ → ℕ} (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_div : Tendsto (fun n ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    let M : ℕ → ℕ := fun n ↦ max (κ n + 2) (Nat.floor (Real.log (n : ℝ)) + 1)
    Tendsto (fun n ↦ (1 : ℝ) / (M n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Real.log (M n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  intro M
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ le_trans (by omega : 1 ≤ κ n + 2) (le_max_left _ _)
  have hM_top : Tendsto (fun n ↦ (M n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.lt_floor_add_one (Real.log (n : ℝ))).le.trans (by
      exact_mod_cast le_max_right (κ n + 2) (Nat.floor (Real.log (n : ℝ)) + 1))) hlog_top
  have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlog_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlog_top
  refine ⟨by simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hM_top,
    ?_, ?_⟩
  · have h_up : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) + 3 * ((1 : ℝ) / (n : ℝ)) +
        2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using ((hκ_div.add (h_inv.const_mul 3)).add
        (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_le : (M n : ℝ) ≤ (κ n : ℝ) + 3 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (M n : ℝ) ≤ ((κ n + 2 : ℕ) : ℝ) +
          ((Nat.floor (Real.log (n : ℝ)) + 1 : ℕ) : ℝ) := by
        exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      push_cast at h1
      linarith only [h1, Nat.floor_le (Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n))),
        log_le_two_mul_rpow_half hnR]
    exact (div_le_div_of_nonneg_right hM_le hnR.le).trans_eq (by
      rw [add_div, add_div, mul_div_assoc, ← Real.rpow_sub_one hnR.ne',
        show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring]; ring)
  · have h_up : Tendsto (fun n : ℕ ↦ Real.log 6 / Real.log (n : ℝ) +
        Real.log (κ n : ℝ) / Real.log (n : ℝ) + 2 * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_one_div, mul_zero, zero_add, add_zero] using
        ((hlog_inv.const_mul (Real.log 6)).add hκ_log_div).add
          (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_top).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (hM_ge1 n)))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    · filter_upwards [hκ1, hlog_top.eventually_ge_atTop 1, eventually_ge_atTop 2] with n
          hκn1 hlog1 hn2
      have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hκ_pos : (0 : ℝ) < (κ n : ℝ) := Nat.cast_pos.mpr hκn1
      have hκR1 : (1 : ℝ) ≤ (κ n : ℝ) := by exact_mod_cast hκn1
      have hM_le_prod : (M n : ℝ) ≤ 6 * (κ n : ℝ) * Real.log (n : ℝ) := by
        rcases le_total (κ n + 2) (Nat.floor (Real.log (n : ℝ)) + 1) with hle | hle
        · have h1 : (M n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
            dsimp [M]; rw [max_eq_right hle]; push_cast
            linarith only [hlog1, Nat.floor_le (by linarith only [hlog1] : 0 ≤ Real.log (n : ℝ))]
          exact h1.trans (by nlinarith only [hκR1, hlog1])
        · have h1 : (M n : ℝ) ≤ 3 * (κ n : ℝ) := by
            dsimp [M]; rw [max_eq_left hle]; push_cast; linarith only [hκR1]
          exact h1.trans (by nlinarith only [hκR1, hlog1])
      have hlog_M : Real.log (M n : ℝ) ≤
          Real.log 6 + Real.log (κ n : ℝ) + 2 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        refine (Real.log_le_log (Nat.cast_pos.mpr (hM_ge1 n)) hM_le_prod).trans ?_
        rw [Real.log_mul (by positivity) hlog_n.ne', Real.log_mul (by norm_num) hκ_pos.ne']
        linarith only [log_le_two_mul_rpow_half hlog_n]
      exact (div_le_div_of_nonneg_right hlog_M hlog_n.le).trans_eq (by
        rw [add_div, add_div, mul_div_assoc, ← Real.rpow_sub_one hlog_n.ne',
          show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring])

private theorem tendsto_riemannSum_incompleteBeta_two_general
    {κ lo hi : ℕ → ℕ} {b : ℕ → ℝ}
    (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_div : Tendsto (fun n ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0))
    (hlo : ∀ᶠ n in atTop, 1 ≤ lo n ∧ lo n ≤ κ n + 2)
    (hhi : ∀ᶠ n in atTop, n - 1 ≤ hi n ∧ hi n ≤ n)
    (hb : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ (lo n : ℝ) / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) * Real.log (n : ℝ))) *
        ∑ k ∈ Finset.Icc (lo n) (hi n),
          ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
            (incompleteBeta 2 (b n) ((k : ℝ) / (n : ℝ))) ^ 2)
      atTop (𝓝 (4 / 9)) := by
  let M : ℕ → ℕ := fun n ↦ max (κ n + 2) (Nat.floor (Real.log (n : ℝ)) + 1)
  have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ le_trans (by omega : 1 ≤ κ n + 2) (le_max_left _ _)
  obtain ⟨hM_inv, hM_div, hM_log_div⟩ := tendsto_M_two_div_and_log_div hκ1 hκ_div hκ_log_div
  have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlog_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hI_lim : Tendsto (fun n ↦ (∫ t in ((M n : ℝ) / (n : ℝ))..1,
      t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 (4 / 9)) := by
    refine tendsto_integral_incompleteBeta_two_div_log
      (eventually_ge_atTop 1 |>.mono fun n hn1 ↦
        div_pos (Nat.cast_pos.mpr (hM_ge1 n)) (Nat.cast_pos.mpr hn1))
      (by filter_upwards [hb, hlo] with n ⟨hbn0, hbn_le⟩ ⟨_, hlo_le⟩
          exact ⟨hbn0, hbn_le.trans (div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (hlo_le.trans (le_max_left _ _))) (Nat.cast_nonneg _))⟩)
      ((hM_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le) ?_
    have hlog_sub : Tendsto (fun n ↦ 1 - Real.log (M n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hM_log_div
    refine hlog_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_n : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    rw [Real.log_div (Nat.cast_pos.mpr (hM_ge1 n)).ne' (Nat.cast_pos.mpr (by omega)).ne',
      neg_sub, sub_div, div_self hlog_n]
  set I : ℕ → ℝ := fun n ↦ (∫ t in ((M n : ℝ) / (n : ℝ))..1,
    t ^ (-4 : ℝ) * (incompleteBeta 2 (b n) t) ^ 2) / Real.log (n : ℝ)
  set q : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) * Real.log (n : ℝ))) * (incompleteBeta 2 0 1) ^ 2
  have hq_lim : Tendsto q atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ) * ((1 : ℝ) / Real.log (n : ℝ))) *
        (incompleteBeta 2 0 1) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_mul] using (h_inv.mul hlog_inv).mul_const ((incompleteBeta 2 0 1) ^ 2)
    exact h0.congr fun n ↦ by dsimp [q]; rw [div_mul_div_comm, one_mul]
  set L : ℕ → ℝ := fun n ↦ (1 / (1 + (1 : ℝ) / (M n : ℝ)) ^ 4) * I n - q n
  set U : ℕ → ℝ := fun n ↦ (256 / 225 : ℝ) * ((1 + Real.log (M n : ℝ)) / Real.log (n : ℝ)) +
    (1 + (1 : ℝ) / (M n : ℝ)) ^ 4 * I n + q n
  have hL_lim : Tendsto L atTop (𝓝 (4 / 9)) := by
    have h1 : Tendsto (fun n ↦ 1 / (1 + (1 : ℝ) / (M n : ℝ)) ^ 4) atTop (𝓝 1) := by
      simpa only [one_div, add_zero, one_pow, inv_one] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add hM_inv).pow 4).inv₀ (by norm_num)
    simpa only [one_mul, sub_zero] using (h1.mul hI_lim).sub hq_lim
  have hU_lim : Tendsto U atTop (𝓝 (4 / 9)) := by
    have hhead : Tendsto (fun n ↦ (256 / 225 : ℝ) * ((1 + Real.log (M n : ℝ)) / Real.log (n : ℝ)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (256 / 225 : ℝ) * ((1 : ℝ) / Real.log (n : ℝ) +
          Real.log (M n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
        simpa only [add_zero, mul_zero] using (hlog_inv.add hM_log_div).const_mul (256 / 225 : ℝ)
      exact h0.congr fun n ↦ by rw [add_div]
    have h1 : Tendsto (fun n ↦ (1 + (1 : ℝ) / (M n : ℝ)) ^ 4) atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).add hM_inv).pow 4
    simpa only [zero_add, one_mul, add_zero] using (hhead.add (h1.mul hI_lim)).add hq_lim
  have hev : ∀ᶠ n in atTop, L n ≤ (1 / ((n : ℝ) * Real.log (n : ℝ))) *
      ∑ k ∈ Finset.Icc (lo n) (hi n), ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
        (incompleteBeta 2 (b n) ((k : ℝ) / (n : ℝ))) ^ 2 ∧
      (1 / ((n : ℝ) * Real.log (n : ℝ))) * ∑ k ∈ Finset.Icc (lo n) (hi n),
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta 2 (b n) ((k : ℝ) / (n : ℝ))) ^ 2 ≤
          U n := by
    filter_upwards [hlo, hhi, hb, hM_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 8] with n ⟨hlo1, hlo_le⟩ ⟨hhi_lo, hhi_hi⟩ ⟨hbn0, hbn_le⟩ hM_q hn8
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h4 : 4 * M n < n := by
      have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hnR).mp hM_q) (by norm_num : (0 : ℝ) < 4)
      rw [← mul_assoc, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_mul] at h1
      exact_mod_cast h1
    have hM1_le : M n + 1 ≤ n := by omega
    have h := riemannSum_incompleteBeta_two_bounds hlo1 (hlo_le.trans (le_max_left _ _)) hM1_le
      hhi_lo hhi_hi hbn0 hbn_le (le_trans hM_q.le (by norm_num))
    refine ⟨?_, ?_⟩
    · refine (div_le_div_of_nonneg_right h.1 hlog_n.le).trans_eq' ?_ |>.trans_eq ?_
      · dsimp [L, I, q]; rw [sub_div, mul_div_assoc, mul_div_right_comm, div_div]
      · rw [mul_div_right_comm, div_div]
    · refine (le_trans ?_ (div_le_div_of_nonneg_right h.2 hlog_n.le)).trans_eq ?_
      · rw [mul_div_right_comm, div_div]
      · dsimp [U, I, q]
        rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_right_comm, div_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- First $d = 2$ Riemann-sum convergence in Lemma 7.1 (`\label{LS2}`, equation `\label{d2sumI}`):
for $\kappa_n \ge 1$ eventually with $\kappa_n / n \to 0$ and $\log \kappa_n / \log n \to 0$,
$\frac{1}{n \log n} \sum_{k = \kappa_n + 2}^n (k/n)^{-4} I_0(k/n)^2 \to 4/9$. -/
theorem tendsto_riemannSum_incompleteBeta_zero_two {κ : ℕ → ℕ}
    (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_div : Tendsto (fun n ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) * Real.log (n : ℝ))) *
        ∑ k ∈ Finset.Icc (κ n + 2) n,
          ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta 2 0 ((k : ℝ) / (n : ℝ))) ^ 2)
      atTop (𝓝 (4 / 9)) :=
  tendsto_riemannSum_incompleteBeta_two_general hκ1 hκ_div hκ_log_div
    (Filter.Eventually.of_forall fun _ ↦ ⟨by omega, le_rfl⟩)
    (Filter.Eventually.of_forall fun _ ↦ ⟨Nat.sub_le _ _, le_rfl⟩)
    (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by positivity⟩)

/-- Second $d = 2$ Riemann-sum convergence in Lemma 7.1 (`\label{LS2}`, equation `\label{d2sumI}`):
for $\kappa_n \ge 1$ eventually with $\kappa_n / n \to 0$ and $\log \kappa_n / \log n \to 0$,
$\frac{1}{n \log n} \sum_{k = \kappa_n}^{n - 1} (k/n)^{-4} I_{(\kappa_n - 1)/n}(k/n)^2 \to
4/9$. -/
theorem tendsto_riemannSum_incompleteBeta_shifted_two {κ : ℕ → ℕ}
    (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_div : Tendsto (fun n ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) * Real.log (n : ℝ))) *
        ∑ k ∈ Finset.Icc (κ n) (n - 1),
          ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
            (incompleteBeta 2 (((κ n - 1 : ℕ) : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ))) ^ 2)
      atTop (𝓝 (4 / 9)) :=
  tendsto_riemannSum_incompleteBeta_two_general hκ1 hκ_div hκ_log_div
    (hκ1.mono fun _ h ↦ ⟨h, Nat.le_add_right _ 2⟩)
    (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, Nat.sub_le _ _⟩)
    (Filter.Eventually.of_forall fun _ ↦
      ⟨by positivity, div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
        (Nat.cast_nonneg _)⟩)

/-- Bulk variance proxy limit for $d = 2$ (Lemma 4.7): for $0 < \alpha < 1/2$ and
$\kappa_n \to \infty$ with $\kappa_n / n \to 0$ and $\log \kappa_n / \log n \to 0$,
$(\log n)^{-1} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k} \to 1/9$. -/
theorem tendsto_sum_integral_varianceProxy_two {α : ℝ} {κ : ℕ → ℕ}
    (hα0 : 0 < α) (hα : α < 1 / 2)
    (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_div : Tendsto (fun n ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
            ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n) /
          Real.log (n : ℝ))
      atTop (𝓝 (1 / 9)) := by
  have hd1 : (1 : ℝ) < 2 := by norm_num
  have hκ1 : ∀ᶠ n : ℕ in atTop, 1 ≤ κ n :=
    (hκ_top.eventually_ge_atTop 1).mono fun _ hn ↦ Nat.one_le_cast.mp hn
  have hlam_div := tendsto_lambdaCutoff_div_nat hα
  have hlog_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlam_log_div :
      Tendsto (fun n : ℕ ↦ (lambdaCutoff α n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((lambdaCutoff α n : ℝ) / (n : ℝ)) *
        ((1 : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlam_div.mul hlog_inv
    exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one]
  have hκ_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (κ n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hκ_top
  set S_zero : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) * Real.log (n : ℝ))) *
    ∑ j ∈ Finset.Icc (κ n + 2) n,
      ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta 2 0 ((j : ℝ) / (n : ℝ))) ^ 2
  set S_shift : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) * Real.log (n : ℝ))) *
    ∑ j ∈ Finset.Icc (κ n) (n - 1), ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
      (incompleteBeta 2 (((κ n - 1 : ℕ) : ℝ) / (n : ℝ)) ((j : ℝ) / (n : ℝ))) ^ 2
  set U : ℕ → ℝ := fun n ↦ (1 + (1 : ℝ) / (κ n : ℝ)) ^ 4 * (1 / 4 : ℝ) * S_zero n
  set L : ℕ → ℝ := fun n ↦ (1 / (1 + (1 : ℝ) / (κ n : ℝ))) ^ 4 * (1 / 4 : ℝ) *
    (S_shift n - ((lambdaCutoff α n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) *
      (16 * (incompleteBeta 2 0 1) ^ 2))
  have hU_lim : Tendsto U atTop (𝓝 (1 / 9)) := by
    have h1 : Tendsto (fun n ↦ (1 + (1 : ℝ) / (κ n : ℝ)) ^ 4 * (1 / 4 : ℝ)) atTop (𝓝 (1 / 4)) := by
      simpa only [add_zero, one_pow, one_mul] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add hκ_inv).pow 4).mul_const (1 / 4 : ℝ)
    simpa only [show (1 / 4 : ℝ) * (4 / 9 : ℝ) = 1 / 9 by norm_num] using
      h1.mul (tendsto_riemannSum_incompleteBeta_zero_two hκ1 hκ_div hκ_log_div)
  have hL_lim : Tendsto L atTop (𝓝 (1 / 9)) := by
    have h1 :
        Tendsto (fun n ↦ (1 / (1 + (1 : ℝ) / (κ n : ℝ))) ^ 4 * (1 / 4 : ℝ)) atTop (𝓝 (1 / 4)) := by
      have h0 : Tendsto (fun n ↦ (1 + (1 : ℝ) / (κ n : ℝ))⁻¹ ^ 4 * (1 / 4 : ℝ)) atTop
          (𝓝 (1 / 4)) := by
        simpa only [add_zero, inv_one, one_pow, one_mul] using
          ((((tendsto_const_nhds (x := (1 : ℝ))).add hκ_inv).inv₀ (by norm_num)).pow 4).mul_const
            (1 / 4 : ℝ)
      exact h0.congr fun n ↦ by simp only [one_div]
    have h2 := (tendsto_riemannSum_incompleteBeta_shifted_two hκ1 hκ_div hκ_log_div).sub
      (by simpa only [zero_mul] using hlam_log_div.mul_const (16 * (incompleteBeta 2 0 1) ^ 2))
    simpa only [show (1 / 4 : ℝ) * (4 / 9 - 0 : ℝ) = 1 / 9 by norm_num] using h1.mul h2
  have hev : ∀ᶠ n in atTop, L n ≤ (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n) / Real.log (n : ℝ) ∧
      (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n) / Real.log (n : ℝ) ≤ U n := by
    filter_upwards [hκ1, hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hlam_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 16] with n hκn1 hκn_q hlam_q hn16
    have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hs1 := varianceProxy_sandwich_lower hd1 hα0 hκn1 hκn_q hlam_q hn16
    have hs2 := varianceProxy_sandwich_upper hd1 hα0 hκn1 hκn_q hlam_q hn16
    rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, div_one,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at hs1 hs2
    refine ⟨le_trans ?_ (div_le_div_of_nonneg_right hs1 hlog_n.le),
      (div_le_div_of_nonneg_right hs2 hlog_n.le).trans_eq ?_⟩
    · dsimp [L, S_shift]
      rw [mul_div_assoc, sub_div, ← div_mul_eq_mul_div (1 / (n : ℝ)), div_div,
        ← div_mul_eq_mul_div ((lambdaCutoff α n : ℝ) / (n : ℝ)), div_div]
    · dsimp [U, S_zero]
      rw [mul_div_assoc, ← div_mul_eq_mul_div (1 / (n : ℝ)), div_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

end Papers.arxiv_2510_22701
