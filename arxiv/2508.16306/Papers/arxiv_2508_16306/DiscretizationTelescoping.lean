module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.Defs
public import Papers.arxiv_2508_16306.ScheduleCalculus

/-!
# Rescaled Telescoping Coefficients and Rate Absorption (`arXiv:2508.16306v1`)

This module defines the `e^{2 h'_k}`-weighted telescoping coefficients `telescopingCoeffR2` and
`telescopingCoeffR1_2` matching the corrected Lemma A.18 exponent, establishes their step-two
difference bounds `O(c^3)`, proves the discrete two-step summation-by-parts inequality, and proves
the absorption of `d^2 c^2` into `((d + m_2) e^{-2T} + d^2 c^3 K)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.telescopingCoeffR2`,
  `Papers.arxiv_2508_16306.telescopingCoeffR1_2`: rescaled telescoping weights with the
  exact `e^{2 h'_k}` exponential factor.
* `Papers.arxiv_2508_16306.telescopingCoeffR2_sub_le`,
  `Papers.arxiv_2508_16306.telescopingCoeffR1_2_sub_le`: uniform `O(c^3)` step-two difference
  bounds for `c ∈ (0, 1 / 2)`.
* `Papers.arxiv_2508_16306.sum_neg_mul_sub_two_le`: two-step summation-by-parts upper bound
  for nonnegative potential functionals.
* `Papers.arxiv_2508_16306.absorb_dim_sq_rate_sq_le`: absorption of the initial `d^2 c^2`
  boundary error into the `O((d + m_2) e^{-2T} + d^2 c^3 K)` convergence bound.

## Source correspondence

* `main.tex`, Section A.4 (,
  lines 1106–1133).

## Formalization Notes

* Lemma A.18 (, `main.tex`, lines 960–993): adjusting the
  exponential factor from `e^{h'_k}` to the exact `e^{2 h'_k}` multiplies `telescopingCoeffR` and
  `telescopingCoeffR1` by `e^{h'_k}`, adding `O(c^3)` to their step-two differences.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2508_16306

/-! ### Rescaled `e^{2 h'_k}` Telescoping Coefficients -/

/-- `e^{h'_k}`-adjusted primary telescoping coefficient matching Lemma A.18's `e^{2 h'_k}`. -/
def telescopingCoeffR2 (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  telescopingCoeffR t k * Real.exp (twoStepSize t k)

/-- `e^{h'_k}`-adjusted secondary telescoping coefficient matching Lemma A.18's `e^{2 h'_k}`. -/
def telescopingCoeffR1_2 (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  telescopingCoeffR1 t k * Real.exp (twoStepSize t k)

theorem telescopingCoeffR2_def (t : ℕ → ℝ) (k : ℕ) :
    telescopingCoeffR2 t k = telescopingCoeffR t k * Real.exp (twoStepSize t k) := by
  rfl

theorem telescopingCoeffR1_2_def (t : ℕ → ℝ) (k : ℕ) :
    telescopingCoeffR1_2 t k = telescopingCoeffR1 t k * Real.exp (twoStepSize t k) := by
  rfl

theorem telescopingCoeffR2_eq (t : ℕ → ℝ) (k : ℕ) :
    telescopingCoeffR2 t k =
      twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) /
        (Real.exp (2 * stepSize t (k - 1)) - 1) := by
  rw [telescopingCoeffR2, telescopingCoeffR_def, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add,
    show twoStepSize t k + twoStepSize t k = 2 * twoStepSize t k by ring]

theorem telescopingCoeffR1_2_eq (t : ℕ → ℝ) (k : ℕ) :
    telescopingCoeffR1_2 t k =
      twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) /
        ((Real.exp (2 * stepSize t (k - 1)) - 1) * ouVariance (t (k - 2))) := by
  rw [telescopingCoeffR1_2, telescopingCoeffR1_def, div_mul_eq_mul_div, ← telescopingCoeffR2,
    telescopingCoeffR2_eq, div_div]

theorem telescopingCoeffR2_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (ht : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    0 < telescopingCoeffR2 t k ∧ 0 < telescopingCoeffR1_2 t k := by
  have h := telescopingCoeff_pos ht hk2 hkK
  exact ⟨mul_pos h.1 (Real.exp_pos _), mul_pos h.2 (Real.exp_pos _)⟩

/-- Monotonicity of `ouVariance u = 1 - e^{-2u}`. -/
theorem ouVariance_mono {a b : ℝ} (hab : a ≤ b) : ouVariance a ≤ ouVariance b := by
  rw [ouVariance_def, ouVariance_def]
  linarith [Real.exp_le_exp.mpr (by linarith : -2 * b ≤ -2 * a)]

private lemma exp_twoStepSize_diff_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) :
    Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k) ≤ 4 * Real.exp 1 * c := by
  have hu0_pos : 0 < twoStepSize t k := by
    rw [twoStepSize_apply]
    linarith [ht.stepSize_pos (k := k) (by omega) (by omega),
      ht.stepSize_pos (k := k - 1) (by omega) (by omega)]
  have hu0_le_u1 : twoStepSize t k ≤ twoStepSize t (k + 2) := by
    simp only [twoStepSize_apply]
    exact add_le_add (stepSize_mono ht hsched (i := k) (j := k + 2) (by omega) (by omega) hkK)
      (stepSize_mono ht hsched (i := k - 1) (j := k + 2 - 1) (by omega) (by omega) (by omega))
  have hu1_le_2c : twoStepSize t (k + 2) ≤ 2 * c := by
    rw [twoStepSize_apply]
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [hidx]
    linarith [stepSize_le_rate ht hsched (k := k + 2) (by omega) hkK,
      stepSize_le_rate ht hsched (k := k + 1) (by omega) (by omega)]
  have hu1_le1 : twoStepSize t (k + 2) ≤ 1 := by linarith [hc.2]
  have hdiff_le1 : twoStepSize t (k + 2) - twoStepSize t k ≤ 1 := by linarith
  have hdiff_nn : 0 ≤ twoStepSize t (k + 2) - twoStepSize t k := sub_nonneg.mpr hu0_le_u1
  have hexp_u0 : Real.exp (twoStepSize t k) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (hu0_le_u1.trans hu1_le1)
  have hsub : Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k) =
      Real.exp (twoStepSize t k) *
        (Real.exp (twoStepSize t (k + 2) - twoStepSize t k) - 1) := by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
  have hm1 := exp_sub_one_le_two_mul hdiff_nn hdiff_le1
  have hm2 : 2 * (twoStepSize t (k + 2) - twoStepSize t k) ≤ 4 * c := by linarith
  rw [hsub]
  calc Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t (k + 2) - twoStepSize t k) - 1)
      ≤ Real.exp 1 * (4 * c) :=
        mul_le_mul hexp_u0 (hm1.trans hm2)
          (sub_nonneg.mpr (Real.one_le_exp hdiff_nn)) (Real.exp_pos 1).le
    _ = 4 * Real.exp 1 * c := by ring

theorem telescopingCoeffR2_sub_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) :
    telescopingCoeffR2 t (k + 2) - telescopingCoeffR2 t k ≤
      1792 * Real.exp 3 * c ^ 3 * ouVariance (t k) ^ 2 := by
  have hsplit : telescopingCoeffR2 t (k + 2) - telescopingCoeffR2 t k =
      (telescopingCoeffR t (k + 2) - telescopingCoeffR t k) * Real.exp (twoStepSize t (k + 2)) +
        telescopingCoeffR t k *
          (Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k)) := by
    simp only [telescopingCoeffR2]; ring
  have h2s_le1 : twoStepSize t (k + 2) ≤ 1 := by
    rw [twoStepSize_apply]
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [hidx]
    linarith [stepSize_le_rate ht hsched (k := k + 2) (by omega) hkK,
      stepSize_le_rate ht hsched (k := k + 1) (by omega) (by omega), hc.2]
  have hexp_le : Real.exp (twoStepSize t (k + 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2s_le1
  have hsubR := telescopingCoeffR_sub_le ht hsched hc hk2 hkK
  have hterm1 : (telescopingCoeffR t (k + 2) - telescopingCoeffR t k) *
      Real.exp (twoStepSize t (k + 2)) ≤
      1280 * Real.exp 3 * c ^ 3 * ouVariance (t k) ^ 2 := by
    have hrhs_nn : 0 ≤ 1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) ^ 2 := by
      have hc0 := hc.1.le; positivity
    calc (telescopingCoeffR t (k + 2) - telescopingCoeffR t k) * Real.exp (twoStepSize t (k + 2))
        ≤ (1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) ^ 2) * Real.exp 1 := by
          rcases le_total (telescopingCoeffR t (k + 2) - telescopingCoeffR t k) 0 with hle | hge
          · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans
              (mul_nonneg hrhs_nn (Real.exp_pos 1).le)
          · exact mul_le_mul hsubR hexp_le (Real.exp_pos _).le hrhs_nn
      _ = 1280 * Real.exp 3 * c ^ 3 * ouVariance (t k) ^ 2 := by
          have hexp3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
          linear_combination 1280 * c ^ 3 * ouVariance (t k) ^ 2 * hexp3
  have hR_pos := (telescopingCoeff_pos ht hk2 (by omega)).1
  have hR_le : telescopingCoeffR t k ≤ 128 * Real.exp 1 * c ^ 2 * ouVariance (t k) ^ 2 := by
    refine (telescopingCoeffR_le ht hsched hc hk2 (by omega)).2.trans ?_
    have hou0 : 0 ≤ ouVariance (t (k - 2)) := (ouVariance_pos (ht.t_pos (by omega))).le
    have hou_mono : ouVariance (t (k - 2)) ≤ ouVariance (t k) :=
      ouVariance_mono (ht.le_of_le (by omega) (by omega))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hou0 hou_mono 2) (by positivity)
  have hed := exp_twoStepSize_diff_le ht hsched hc hk2 hkK
  have hed_nn : 0 ≤ Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k) := by
    refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
    simp only [twoStepSize_apply]
    exact add_le_add (stepSize_mono ht hsched (i := k) (j := k + 2) (by omega) (by omega) hkK)
      (stepSize_mono ht hsched (i := k - 1) (j := k + 2 - 1) (by omega) (by omega) (by omega))
  have hterm2 : telescopingCoeffR t k *
      (Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k)) ≤
      512 * Real.exp 3 * c ^ 3 * ouVariance (t k) ^ 2 := by
    have hexp23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
    have hc0 : 0 ≤ c := hc.1.le
    calc telescopingCoeffR t k *
          (Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k))
        ≤ (128 * Real.exp 1 * c ^ 2 * ouVariance (t k) ^ 2) * (4 * Real.exp 1 * c) :=
          mul_le_mul hR_le hed hed_nn (by positivity)
      _ = 512 * (Real.exp 1 * Real.exp 1) * c ^ 3 * ouVariance (t k) ^ 2 := by ring
      _ = 512 * Real.exp 2 * c ^ 3 * ouVariance (t k) ^ 2 := by
          rw [← Real.exp_add]; norm_num
      _ ≤ 512 * Real.exp 3 * c ^ 3 * ouVariance (t k) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp23 (by norm_num))
            (pow_nonneg hc0 3)
  linarith

theorem telescopingCoeffR1_2_sub_le {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k + 2 ≤ K + 1) :
    telescopingCoeffR1_2 t (k + 2) - telescopingCoeffR1_2 t k ≤
      1792 * Real.exp 3 * c ^ 3 * ouVariance (t k) := by
  have hsplit : telescopingCoeffR1_2 t (k + 2) - telescopingCoeffR1_2 t k =
      (telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k) * Real.exp (twoStepSize t (k + 2)) +
        telescopingCoeffR1 t k *
          (Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k)) := by
    simp only [telescopingCoeffR1_2]; ring
  have h2s_le1 : twoStepSize t (k + 2) ≤ 1 := by
    rw [twoStepSize_apply]
    have hidx : k + 2 - 1 = k + 1 := by omega
    rw [hidx]
    linarith [stepSize_le_rate ht hsched (k := k + 2) (by omega) hkK,
      stepSize_le_rate ht hsched (k := k + 1) (by omega) (by omega), hc.2]
  have hexp_le : Real.exp (twoStepSize t (k + 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2s_le1
  have hou_k_pos : 0 < ouVariance (t k) := ouVariance_pos (ht.t_pos (by omega))
  have hou_km2_pos : 0 < ouVariance (t (k - 2)) := ouVariance_pos (ht.t_pos (by omega))
  have hsubR1 := telescopingCoeffR1_sub_le ht hsched hc hk2 hkK
  have hc0 : 0 ≤ c := hc.1.le
  have hterm1 : (telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k) *
      Real.exp (twoStepSize t (k + 2)) ≤
      1280 * Real.exp 3 * c ^ 3 * ouVariance (t k) := by
    have hrhs_nn : 0 ≤ 1280 * Real.exp 2 * c ^ 3 * ouVariance (t k) :=
      mul_nonneg (by positivity) hou_k_pos.le
    calc (telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k) * Real.exp (twoStepSize t (k + 2))
        ≤ (1280 * Real.exp 2 * c ^ 3 * ouVariance (t k)) * Real.exp 1 := by
          rcases le_total (telescopingCoeffR1 t (k + 2) - telescopingCoeffR1 t k) 0 with hle | hge
          · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans
              (mul_nonneg hrhs_nn (Real.exp_pos 1).le)
          · exact mul_le_mul hsubR1 hexp_le (Real.exp_pos _).le hrhs_nn
      _ = 1280 * Real.exp 3 * c ^ 3 * ouVariance (t k) := by
          have hexp3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
          linear_combination 1280 * c ^ 3 * ouVariance (t k) * hexp3
  have hR1_le : telescopingCoeffR1 t k ≤ 128 * Real.exp 1 * c ^ 2 * ouVariance (t k) := by
    rw [telescopingCoeffR1_def]
    have hR := (telescopingCoeffR_le ht hsched hc hk2 (by omega)).2
    have hdiv : telescopingCoeffR t k / ouVariance (t (k - 2)) ≤
        128 * Real.exp 1 * c ^ 2 * ouVariance (t (k - 2)) := by
      rw [div_le_iff₀ hou_km2_pos]
      exact hR.trans_eq (by ring)
    have hou_mono : ouVariance (t (k - 2)) ≤ ouVariance (t k) :=
      ouVariance_mono (ht.le_of_le (by omega) (by omega))
    exact hdiv.trans (mul_le_mul_of_nonneg_left hou_mono (by positivity))
  have hed := exp_twoStepSize_diff_le ht hsched hc hk2 hkK
  have hed_nn : 0 ≤ Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k) := by
    refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
    simp only [twoStepSize_apply]
    exact add_le_add (stepSize_mono ht hsched (i := k) (j := k + 2) (by omega) (by omega) hkK)
      (stepSize_mono ht hsched (i := k - 1) (j := k + 2 - 1) (by omega) (by omega) (by omega))
  have hterm2 : telescopingCoeffR1 t k *
      (Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k)) ≤
      512 * Real.exp 3 * c ^ 3 * ouVariance (t k) := by
    have hexp23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
    calc telescopingCoeffR1 t k *
          (Real.exp (twoStepSize t (k + 2)) - Real.exp (twoStepSize t k))
        ≤ (128 * Real.exp 1 * c ^ 2 * ouVariance (t k)) * (4 * Real.exp 1 * c) :=
          mul_le_mul hR1_le hed hed_nn (by positivity)
      _ = 512 * (Real.exp 1 * Real.exp 1) * c ^ 3 * ouVariance (t k) := by ring
      _ = 512 * Real.exp 2 * c ^ 3 * ouVariance (t k) := by
          rw [← Real.exp_add]; norm_num
      _ ≤ 512 * Real.exp 3 * c ^ 3 * ouVariance (t k) := by
          refine mul_le_mul_of_nonneg_right ?_ hou_k_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp23 (by norm_num))
            (pow_nonneg hc0 3)
  linarith

/-- Two-step summation-by-parts upper bound for nonnegative potential functionals. -/
theorem sum_neg_mul_sub_two_le {K : ℕ} (hK : 1 ≤ K) {a : ℕ → ℝ} {F : ℝ → ℝ}
    (ha : ∀ k, 2 ≤ k → k ≤ K + 1 → 0 ≤ a k)
    (hF : ∀ x, 0 ≤ F x) (t : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 2 (K + 1), -(a k * (F (t k) - F (t (k - 2))))) ≤
      a 2 * F (t 0) + (if 2 ≤ K then a 3 * F (t 1) else 0) +
        ∑ k ∈ Finset.Icc 2 (K - 1), (a (k + 2) - a k) * F (t k) := by
  have ha2 : 0 ≤ a 2 := ha 2 le_rfl (by omega)
  rcases eq_or_lt_of_le hK with rfl | hK2
  · have hIcc1 : Finset.Icc 2 (1 + 1) = {2} := by decide
    have hIcc0 : Finset.Icc 2 (1 - 1) = ∅ := by decide
    rw [hIcc1, hIcc0, Finset.sum_singleton, Finset.sum_empty]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, add_zero]
    linarith [mul_nonneg ha2 (hF (t 2))]
  · by_cases hK3 : 3 ≤ K
    · have hFK : 0 ≤ a K * F (t K) := mul_nonneg (ha K (by omega) (by omega)) (hF _)
      have hFK1 : 0 ≤ a (K + 1) * F (t (K + 1)) :=
        mul_nonneg (ha (K + 1) (by omega) le_rfl) (hF _)
      have hrew : (∑ k ∈ Finset.Icc 2 (K + 1), -(a k * (F (t k) - F (t (k - 2))))) =
          (∑ k ∈ Finset.Icc 2 (K + 1), a k * F (t (k - 2))) -
            ∑ k ∈ Finset.Icc 2 (K + 1), a k * F (t k) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hfirst : (∑ k ∈ Finset.Icc 2 (K + 1), a k * F (t (k - 2))) =
          a 2 * F (t 0) + a 3 * F (t 1) +
            ∑ k ∈ Finset.Icc 2 (K - 1), a (k + 2) * F (t k) := by
        have hs1 : Finset.Icc 2 (K + 1) = insert 2 (insert 3 (Finset.Icc 4 (K + 1))) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hshift : (∑ k ∈ Finset.Icc 4 (K + 1), a k * F (t (k - 2))) =
            ∑ k ∈ Finset.Icc 2 (K - 1), a (k + 2) * F (t k) := by
          refine Finset.sum_nbij (fun k ↦ k - 2) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_Icc] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ h
            rw [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
            dsimp only at h
            omega
          · intro j hj
            rw [Finset.coe_Icc, Set.mem_Icc] at hj
            exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            have hk_eq : k - 2 + 2 = k := by omega
            simp [hk_eq]
        rw [hshift, show 3 - 2 = 1 by rfl, show 2 - 2 = 0 by rfl]
        ring
      have hsecond : (∑ k ∈ Finset.Icc 2 (K + 1), a k * F (t k)) =
          (∑ k ∈ Finset.Icc 2 (K - 1), a k * F (t k)) +
            a K * F (t K) + a (K + 1) * F (t (K + 1)) := by
        have hs1 : Finset.Icc 2 (K + 1) =
            insert (K + 1) (insert K (Finset.Icc 2 (K - 1))) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs1,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
      rw [hrew, hfirst, hsecond]
      have hsub_sum : (∑ k ∈ Finset.Icc 2 (K - 1), a (k + 2) * F (t k)) -
          ∑ k ∈ Finset.Icc 2 (K - 1), a k * F (t k) =
          ∑ k ∈ Finset.Icc 2 (K - 1), (a (k + 2) - a k) * F (t k) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2K : 2 ≤ K := hK2
      simp only [h2K, ↓reduceIte]
      linarith
    · have hKeq2 : K = 2 := by omega
      subst hKeq2
      have hIcc1 : Finset.Icc 2 (2 + 1) = {2, 3} := by decide
      have hIcc0 : Finset.Icc 2 (2 - 1) = ∅ := by decide
      rw [hIcc1, hIcc0, Finset.sum_pair (by decide), Finset.sum_empty]
      simp only [le_refl, ↓reduceIte, add_zero]
      have ha3 : 0 ≤ a 3 := ha 3 (by omega) le_rfl
      linarith [mul_nonneg ha2 (hF (t 2)), mul_nonneg ha3 (hF (t 3))]

/-- Algebraic identity `e^{-2u} / (1 - e^{-2u}) = 1 / (e^{2u} - 1)` for `u > 0`. -/
theorem exp_neg_div_ouVariance_eq {u : ℝ} (hu : 0 < u) :
    Real.exp (-2 * u) / ouVariance u = 1 / (Real.exp (2 * u) - 1) := by
  rw [ouVariance_def]
  have hd1 : 0 < 1 - Real.exp (-2 * u) := by
    rw [show (-2 : ℝ) * u = -(2 * u) by ring]
    exact one_sub_exp_neg_pos (by linarith)
  have hd2 : 0 < Real.exp (2 * u) - 1 := by linarith [Real.add_one_le_exp (2 * u)]
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  have hprod : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero]
  linarith

/-- Absorbs the initial boundary term `d^2 c^2` into `((d + m_2) e^{-2T} + d^2 c^3 K)`. -/
theorem absorb_dim_sq_rate_sq_le {d K : ℕ} {δ T c m₂ : ℝ} {t : ℕ → ℝ}
    (hd : 1 ≤ d) (hm₂ : 0 ≤ m₂) (hδ1 : δ ≤ 1) (hT : 1 ≤ T)
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c)
    (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) (hKd : (d : ℝ) * (Real.log (1 / δ) + T) ≤ (K : ℝ)) :
    (d : ℝ) ^ 2 * c ^ 2 ≤
      (Real.exp 4 / 2) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) +
        6 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) := by
  have hδ : 0 < δ := ht.delta_pos
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hsum_ge1 : 1 ≤ Real.log (1 / δ) + T := by linarith
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hK_ge1_r : (1 : ℝ) ≤ (K : ℝ) :=
    hsum_ge1.trans ((le_mul_of_one_le_left (by linarith) hd_ge1).trans hKd)
  have hK1 : 1 ≤ K := by exact_mod_cast hK_ge1_r
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hupper := stepSchedule_upper_bound hT hK1 ht hsched
  have hdc_le : (d : ℝ) * c ≤ 1 := by
    have hmul : (d : ℝ) * c ≤ (d : ℝ) * ((Real.log (1 / δ) + T) / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hupper.le (Nat.cast_nonneg d)
    have hdiv : (d : ℝ) * ((Real.log (1 / δ) + T) / (K : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hK_pos]
      exact hKd
    exact hmul.trans hdiv
  have hc0 : 0 ≤ c := hc.1.le
  rcases le_or_gt T 2 with hT2 | hT2
  · have hdc_nn : 0 ≤ (d : ℝ) * c := mul_nonneg (Nat.cast_nonneg d) hc0
    have hsq_le : (d : ℝ) ^ 2 * c ^ 2 ≤ (d : ℝ) / 2 := by
      calc (d : ℝ) ^ 2 * c ^ 2 = ((d : ℝ) * c) * ((d : ℝ) * c) := by ring
        _ ≤ 1 * ((d : ℝ) * c) := mul_le_mul_of_nonneg_right hdc_le hdc_nn
        _ ≤ 1 * ((d : ℝ) * (1 / 2)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hc.2.le (Nat.cast_nonneg d)) zero_le_one
        _ = (d : ℝ) / 2 := by ring
    have hexp_ge : 1 ≤ Real.exp 4 * Real.exp (-2 * T) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    have hd_exp : (d : ℝ) / 2 ≤ (Real.exp 4 / 2) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) := by
      have hdm : (d : ℝ) ≤ (d : ℝ) + m₂ := by linarith
      calc (d : ℝ) / 2 ≤ ((d : ℝ) + m₂) / 2 * 1 := by linarith
        _ ≤ ((d : ℝ) + m₂) / 2 * (Real.exp 4 * Real.exp (-2 * T)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by linarith [Nat.cast_nonneg (α := ℝ) d])
        _ = (Real.exp 4 / 2) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) := by ring
    have htail_nn : 0 ≤ 6 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) := by positivity
    linarith
  · have hlow := stepSchedule_lower_bound hT hδ1 hc.2.le ht hsched
    have hK_le : (K : ℝ) + 2 ≤ 3 * (K : ℝ) := by linarith
    have hnum_ge : 1 ≤ Real.log (1 / δ) + T - 1 := by linarith
    have hinv : 1 ≤ 6 * c * (K : ℝ) := by
      have h1 : 1 / (6 * (K : ℝ)) ≤ (Real.log (1 / δ) + T - 1) / (2 * ((K : ℝ) + 2)) := by
        calc 1 / (6 * (K : ℝ)) ≤ 1 / (2 * ((K : ℝ) + 2)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          _ ≤ (Real.log (1 / δ) + T - 1) / (2 * ((K : ℝ) + 2)) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
      have h2 : 1 / (6 * (K : ℝ)) ≤ c := h1.trans hlow
      rw [div_le_iff₀ (by positivity)] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (d : ℝ) ^ 2 * c ^ 2)
    have hinit_nn : 0 ≤ (Real.exp 4 / 2) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      positivity
    linarith [hmul.trans_eq (by ring : (d : ℝ) ^ 2 * c ^ 2 * (6 * c * (K : ℝ)) =
      6 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ))]

end Papers.arxiv_2508_16306

end
