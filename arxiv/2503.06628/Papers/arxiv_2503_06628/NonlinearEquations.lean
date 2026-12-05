module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vasin, Valery Krivchenko, Dmitry
   Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita
   Kornilov, Alexander Gasnikov, "On Solving Minimization and Min-Max Problems by First-Order
   Methods with Relative Error in Gradients", arXiv:2503.06628,
   https://arxiv.org/abs/2503.06628. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06628.Defs

/-!
# Nonlinear Equations and Inexact ExtraGradient Method

This module formalizes Section 4 and Appendix C of Vasin et al.,
*On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in
Gradients* (`arXiv:2503.06628`), under standard Lean axioms.

## Main results

* `IsQuasiStronglyMonotoneLip.mu_le_L`: on any nontrivial inner product space,
  `IsQuasiStronglyMonotoneLip μ L g zStar` implies `μ ≤ L`.
* `eg_contraction_qsm_lip`: one-step contraction inequality for the Inexact ExtraGradient
  method (Algorithm 4) on quasi-strongly monotone Lipschitz operators under relative error
  (Lemma C.1, `lem:eg_contraction_stongly_monotone_Lipshitz`).
* `eg_alpha_upper_bound_explicit`: explicit-constants linear convergence rate for Inexact
  ExtraGradient with `b = 1 / 10`, `c = 4`, step size `η = 1 / (4 * L)`, and contraction factor
  `1 - μ / (8 * L)`.
* `eg_alpha_upper_bound`: universal-constants linear convergence guarantee for Inexact
  ExtraGradient under `α < b * √(μ / L)` (Theorem 8, `teo:eg_alpha_upper_bound`).
* `isQuasiStronglyMonotoneLip_of_saddle`, `eg_alpha_upper_bound_saddle_explicit`, and
  `eg_alpha_upper_bound_saddle`: bridge from strongly monotone Lipschitz saddle-point problems
  under partial-gradient relative error (Assumptions 3 & 4) to Inexact ExtraGradient
  convergence (Section 4).
* `nonlinearEquations_nonvacuity_witness`: explicit non-symmetric linear operator witness on
  `WithLp 2 (ℝ × ℝ)` inhabiting all hypotheses of the contraction and convergence theorems.
-/

public section

namespace Papers.arxiv_2503_06628

open scoped RealInnerProductSpace

/-! ### Auxiliary algebraic and inner-product identities -/

private theorem eg_norm_sq_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) :
    ‖a - d‖ ^ 2 =
      ‖b - d‖ ^ 2 + 2 * ⟪a - b, c - d⟫ + ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 := by
  have ha : a - d = (a - c) + (c - d) := by abel
  have hb : b - d = (b - c) + (c - d) := by abel
  have h1 : ‖a - d‖ ^ 2 = ‖a - c‖ ^ 2 + 2 * ⟪a - c, c - d⟫ + ‖c - d‖ ^ 2 := by
    rw [ha, norm_add_sq_real]
  have h2 : ‖b - d‖ ^ 2 = ‖b - c‖ ^ 2 + 2 * ⟪b - c, c - d⟫ + ‖c - d‖ ^ 2 := by
    rw [hb, norm_add_sq_real]
  have h3 : ⟪a - c, c - d⟫ - ⟪b - c, c - d⟫ = ⟪a - b, c - d⟫ := by
    rw [← inner_sub_left]
    congr 1
    abel
  linarith

private theorem add_add_sq_le_three_mul (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private theorem add_sq_le_two_mul (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private theorem norm_sq_sub_le_two_mul {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
  have htri : ‖x - z‖ ≤ ‖y - z‖ + ‖y - x‖ := by
    have heq : x - z = (y - z) - (y - x) := by abel
    rw [heq]
    exact norm_sub_le (y - z) (y - x)
  have hsq : ‖x - z‖ ^ 2 ≤ (‖y - z‖ + ‖y - x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  linarith [add_sq_le_two_mul ‖y - z‖ ‖y - x‖]

/-- Any quasi-strongly monotone Lipschitz operator on a nontrivial space satisfies `μ ≤ L`. -/
theorem IsQuasiStronglyMonotoneLip.mu_le_L {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {μ L : ℝ} {g : E → E} {zStar : E}
    (hg : IsQuasiStronglyMonotoneLip μ L g zStar) : μ ≤ L := by
  obtain ⟨x, hx⟩ := exists_ne zStar
  have hpos : (0 : ℝ) < ‖x - zStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hqsm := hg.qsm x
  have hlip := hg.lipschitz x zStar
  rw [hg.root, sub_zero] at hlip
  have hcs : ⟪g x, x - zStar⟫ ≤ ‖g x‖ * ‖x - zStar‖ := real_inner_le_norm (g x) (x - zStar)
  have hmul : ‖g x‖ * ‖x - zStar‖ ≤ L * ‖x - zStar‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hlip hpos.le
    linarith [show L * ‖x - zStar‖ * ‖x - zStar‖ = L * ‖x - zStar‖ ^ 2 by ring]
  have hsq : (0 : ℝ) < ‖x - zStar‖ ^ 2 := sq_pos_of_pos hpos
  nlinarith

/-! ### One-step contraction inequality for Inexact ExtraGradient -/

/-- One-step contraction inequality for the Inexact ExtraGradient method on a quasi-strongly
monotone Lipschitz operator under relative error. -/
theorem eg_contraction_qsm_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L α η : ℝ} {g gTilde : E → E} {zStar : E}
    (hg : IsQuasiStronglyMonotoneLip μ L g zStar) (hμ : 0 < μ)
    (hα : HasRelativeError α g gTilde) (hη : 0 < η) (z₀ : E) (k : ℕ) :
    ‖egSeq η gTilde z₀ (k + 1) - zStar‖ ^ 2 ≤
      ‖egSeq η gTilde z₀ k - zStar‖ ^ 2 - η * μ * ‖egMidSeq η gTilde z₀ k - zStar‖ ^ 2 +
        ((η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
          (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) +
          3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2 - 1) *
        ‖egMidSeq η gTilde z₀ k - egSeq η gTilde z₀ k‖ ^ 2 := by
  set zk : E := egSeq η gTilde z₀ k
  set zmk : E := egMidSeq η gTilde z₀ k
  set znext : E := egSeq η gTilde z₀ (k + 1)
  have hα0 : 0 ≤ α := hα.alpha_nonneg
  have h1ma_pos : 0 < 1 - α := sub_pos.mpr hα.alpha_lt_one
  -- Basic step differences
  have hdiff_step : znext - zk = -(η • gTilde zmk) := by
    change egSeq η gTilde z₀ (k + 1) - egSeq η gTilde z₀ k = -(η • gTilde zmk)
    rw [egSeq_succ]
    abel
  have hdiff_mid : zmk - zk = -(η • gTilde zk) := by
    change egMidSeq η gTilde z₀ k - egSeq η gTilde z₀ k = -(η • gTilde zk)
    rw [egMidSeq_apply]
    abel
  have hdiff_next_mid : znext - zmk = η • (gTilde zk - gTilde zmk) := by
    have h1 : znext - zmk = (znext - zk) - (zmk - zk) := by abel
    rw [h1, hdiff_step, hdiff_mid, smul_sub]
    abel
  have hnorm_mid : ‖zmk - zk‖ = η * ‖gTilde zk‖ := by
    rw [hdiff_mid, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
  have hnorm_mid_rev : ‖zk - zmk‖ = ‖zmk - zk‖ := norm_sub_rev zk zmk
  have hnorm_next_mid_sq : ‖znext - zmk‖ ^ 2 = η ^ 2 * ‖gTilde zmk - gTilde zk‖ ^ 2 := by
    rw [hdiff_next_mid, norm_smul, Real.norm_of_nonneg hη.le, mul_pow, norm_sub_rev]
  -- Key inner-product identity
  have hid := eg_norm_sq_identity znext zk zmk zStar
  rw [hdiff_step, inner_neg_left, inner_smul_left, RCLike.conj_to_real, hnorm_next_mid_sq,
    hnorm_mid_rev] at hid
  -- Bound the inner-product term using QSM, relative error, and Young's inequality
  have hinner_bound :
      -2 * η * ⟪gTilde zmk, zmk - zStar⟫ ≤
        -η * μ * ‖zmk - zStar‖ ^ 2 + (η * α ^ 2 / μ) * ‖g zmk‖ ^ 2 := by
    have hsplit : ⟪gTilde zmk, zmk - zStar⟫ =
        ⟪g zmk, zmk - zStar⟫ + ⟪gTilde zmk - g zmk, zmk - zStar⟫ := by
      rw [← inner_add_left]
      congr 1
      abel
    have hqsm : μ * ‖zmk - zStar‖ ^ 2 ≤ ⟪g zmk, zmk - zStar⟫ := hg.qsm zmk
    have hcs : -⟪gTilde zmk - g zmk, zmk - zStar⟫ ≤
        ‖gTilde zmk - g zmk‖ * ‖zmk - zStar‖ := by
      have h := real_inner_le_norm (-(gTilde zmk - g zmk)) (zmk - zStar)
      rw [inner_neg_left, norm_neg] at h
      exact h
    have hrel_mk : ‖gTilde zmk - g zmk‖ ≤ α * ‖g zmk‖ := hα.rel_bound zmk
    have herr : -⟪gTilde zmk - g zmk, zmk - zStar⟫ ≤ α * ‖g zmk‖ * ‖zmk - zStar‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right hrel_mk (norm_nonneg _))
    have hyoung : 2 * η * (α * ‖g zmk‖ * ‖zmk - zStar‖) ≤
        η * μ * ‖zmk - zStar‖ ^ 2 + (η * α ^ 2 / μ) * ‖g zmk‖ ^ 2 := by
      have hsq : 0 ≤ (μ * ‖zmk - zStar‖ - α * ‖g zmk‖) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ η / μ := div_nonneg hη.le hμ.le
      have hmul := mul_nonneg hdiv hsq
      have hident : η / μ * (μ * ‖zmk - zStar‖ - α * ‖g zmk‖) ^ 2 =
          η * μ * ‖zmk - zStar‖ ^ 2 + (η * α ^ 2 / μ) * ‖g zmk‖ ^ 2 -
            2 * η * (α * ‖g zmk‖ * ‖zmk - zStar‖) := by
        field_simp
        ring
      linarith
    rw [hsplit]
    nlinarith
  -- Bound ‖g zk‖ in terms of ‖gTilde zk‖ and ‖zmk - zk‖
  have hgzk_le : ‖g zk‖ ≤ ‖gTilde zk‖ / (1 - α) := by
    have hlow := (growth_condition hα zk).1
    exact (le_div_iff₀ h1ma_pos).mpr (by linarith)
  have hgzk_le_mid : ‖g zk‖ ≤ (1 / (η * (1 - α))) * ‖zmk - zk‖ := by
    rw [hnorm_mid]
    have hsimp : (1 / (η * (1 - α))) * (η * ‖gTilde zk‖) = ‖gTilde zk‖ / (1 - α) := by
      field_simp
    linarith
  -- Auxiliary bound on ‖gTilde zmk - gTilde zk‖
  have hgtilde_diff :
      ‖gTilde zmk - gTilde zk‖ ≤
        L * ‖zmk - zk‖ + (α / (1 - α)) * ‖gTilde zk‖ + α * ‖g zmk‖ := by
    have htri1 : ‖gTilde zmk - gTilde zk‖ ≤
        ‖g zmk - g zk‖ + ‖gTilde zk - g zk‖ + ‖gTilde zmk - g zmk‖ := by
      have heq : gTilde zmk - gTilde zk =
          ((g zmk - g zk) - (gTilde zk - g zk)) + (gTilde zmk - g zmk) := by abel
      rw [heq]
      calc ‖((g zmk - g zk) - (gTilde zk - g zk)) + (gTilde zmk - g zmk)‖
          ≤ ‖(g zmk - g zk) - (gTilde zk - g zk)‖ + ‖gTilde zmk - g zmk‖ := norm_add_le _ _
        _ ≤ ‖g zmk - g zk‖ + ‖gTilde zk - g zk‖ + ‖gTilde zmk - g zmk‖ := by
            linarith [norm_sub_le (g zmk - g zk) (gTilde zk - g zk)]
    have hlip : ‖g zmk - g zk‖ ≤ L * ‖zmk - zk‖ := hg.lipschitz zmk zk
    have hrel_zk : ‖gTilde zk - g zk‖ ≤ (α / (1 - α)) * ‖gTilde zk‖ := by
      calc ‖gTilde zk - g zk‖ ≤ α * ‖g zk‖ := hα.rel_bound zk
        _ ≤ α * (‖gTilde zk‖ / (1 - α)) := mul_le_mul_of_nonneg_left hgzk_le hα0
        _ = (α / (1 - α)) * ‖gTilde zk‖ := by ring
    have hrel_mk : ‖gTilde zmk - g zmk‖ ≤ α * ‖g zmk‖ := hα.rel_bound zmk
    linarith
  have hgtilde_diff_sq :
      η ^ 2 * ‖gTilde zmk - gTilde zk‖ ^ 2 ≤
        (3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2) * ‖zmk - zk‖ ^ 2 +
          3 * η ^ 2 * α ^ 2 * ‖g zmk‖ ^ 2 := by
    have hsq1 : ‖gTilde zmk - gTilde zk‖ ^ 2 ≤
        (L * ‖zmk - zk‖ + (α / (1 - α)) * ‖gTilde zk‖ + α * ‖g zmk‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgtilde_diff 2
    have hsq2 := add_add_sq_le_three_mul
      (L * ‖zmk - zk‖) ((α / (1 - α)) * ‖gTilde zk‖) (α * ‖g zmk‖)
    have hsq3 : ‖gTilde zmk - gTilde zk‖ ^ 2 ≤
        3 * ((L * ‖zmk - zk‖) ^ 2 + ((α / (1 - α)) * ‖gTilde zk‖) ^ 2 + (α * ‖g zmk‖) ^ 2) :=
      hsq1.trans hsq2
    have hmul := mul_le_mul_of_nonneg_left hsq3 (sq_nonneg η)
    have hmid_sq : η ^ 2 * ‖gTilde zk‖ ^ 2 = ‖zmk - zk‖ ^ 2 := by
      rw [hnorm_mid, mul_pow]
    have hrhs : η ^ 2 * (3 * ((L * ‖zmk - zk‖) ^ 2 +
        ((α / (1 - α)) * ‖gTilde zk‖) ^ 2 + (α * ‖g zmk‖) ^ 2)) =
        (3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2) * ‖zmk - zk‖ ^ 2 +
          3 * η ^ 2 * α ^ 2 * ‖g zmk‖ ^ 2 := by
      have hterm : η ^ 2 * (3 * ((α / (1 - α)) * ‖gTilde zk‖) ^ 2) =
          (3 * α ^ 2 / (1 - α) ^ 2) * ‖zmk - zk‖ ^ 2 := by
        rw [mul_pow, div_pow, ← hmid_sq]
        ring
      calc η ^ 2 * (3 * ((L * ‖zmk - zk‖) ^ 2 +
            ((α / (1 - α)) * ‖gTilde zk‖) ^ 2 + (α * ‖g zmk‖) ^ 2))
          = 3 * η ^ 2 * L ^ 2 * ‖zmk - zk‖ ^ 2 +
            η ^ 2 * (3 * ((α / (1 - α)) * ‖gTilde zk‖) ^ 2) +
            3 * η ^ 2 * α ^ 2 * ‖g zmk‖ ^ 2 := by ring
        _ = 3 * η ^ 2 * L ^ 2 * ‖zmk - zk‖ ^ 2 +
            (3 * α ^ 2 / (1 - α) ^ 2) * ‖zmk - zk‖ ^ 2 +
            3 * η ^ 2 * α ^ 2 * ‖g zmk‖ ^ 2 := by rw [hterm]
        _ = (3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2) * ‖zmk - zk‖ ^ 2 +
            3 * η ^ 2 * α ^ 2 * ‖g zmk‖ ^ 2 := by ring
    linarith
  -- Bound ‖g zmk‖ ^ 2 in terms of ‖zmk - zk‖ ^ 2
  have hgzmk_sq :
      ‖g zmk‖ ^ 2 ≤ (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) * ‖zmk - zk‖ ^ 2 := by
    have htri : ‖g zmk‖ ≤ ‖g zmk - g zk‖ + ‖g zk‖ := by
      simpa using norm_add_le (g zmk - g zk) (g zk)
    have hlip : ‖g zmk - g zk‖ ≤ L * ‖zmk - zk‖ := hg.lipschitz zmk zk
    have hbound : ‖g zmk‖ ≤ L * ‖zmk - zk‖ + (1 / (η * (1 - α))) * ‖zmk - zk‖ := by
      linarith
    have hsq1 : ‖g zmk‖ ^ 2 ≤ (L * ‖zmk - zk‖ + (1 / (η * (1 - α))) * ‖zmk - zk‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have hsq2 := add_sq_le_two_mul (L * ‖zmk - zk‖) ((1 / (η * (1 - α))) * ‖zmk - zk‖)
    have hrhs : 2 * ((L * ‖zmk - zk‖) ^ 2 + ((1 / (η * (1 - α))) * ‖zmk - zk‖) ^ 2) =
        (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) * ‖zmk - zk‖ ^ 2 := by
      field_simp
    linarith
  -- Combine all bounds
  have hcoef_nonneg : 0 ≤ η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2 := by positivity
  have hgzmk_term :
      (η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) * ‖g zmk‖ ^ 2 ≤
        (η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
          (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) * ‖zmk - zk‖ ^ 2 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hgzmk_sq hcoef_nonneg
  linarith

/-! ### Linear convergence of Inexact ExtraGradient -/

private theorem eg_coeff_nonpos {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα0 : 0 ≤ α) (hα_lt : α < (1 / 10 : ℝ) * Real.sqrt (μ / L)) :
    let η : ℝ := 1 / (4 * L)
    (η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
      (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) +
      3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2 + η * μ - 1 ≤ 0 := by
  intro η
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hμL_div : μ / L ≤ 1 := (div_le_one hL).mpr hμL
  have hsqrt_le : Real.sqrt (μ / L) ≤ 1 := Real.sqrt_le_one.mpr hμL_div
  have hα_lt_tenth : α < 1 / 10 := lt_of_lt_of_le hα_lt (by nlinarith)
  have h1ma_pos : 0 < 1 - α := by linarith
  have h1ma_sq_gt : (81 : ℝ) / 100 < (1 - α) ^ 2 := by nlinarith
  have hinv_1ma_sq : 1 / (1 - α) ^ 2 < 100 / 81 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos h1ma_pos) (by norm_num)]
    linarith
  have hα_sq_le : α ^ 2 ≤ (1 / 100) * (μ / L) := by
    have hsq := pow_le_pow_left₀ hα0 hα_lt.le 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hμ.le hL.le)] at hsq
    linarith
  have hα_sq_L_div_μ : α ^ 2 * L / μ ≤ 1 / 100 := by
    have hmul := mul_le_mul_of_nonneg_right hα_sq_le hL.le
    have hsimp : (1 / 100) * (μ / L) * L = (1 / 100) * μ := by field_simp
    rw [hsimp] at hmul
    exact (div_le_iff₀ hμ).mpr (by linarith)
  have hα_sq_le_100 : α ^ 2 ≤ 1 / 100 := by nlinarith
  have hrewrite :
      (η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
        (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) +
        3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2 + η * μ - 1 =
      (1 / 2) * (α ^ 2 * L / μ) +
        8 * (α ^ 2 * L / μ) * (1 / (1 - α) ^ 2) +
        (3 / 8) * α ^ 2 +
        9 * α ^ 2 * (1 / (1 - α) ^ 2) +
        3 / 16 + (1 / 4) * (μ / L) - 1 := by
    dsimp only [η]
    field_simp
    ring
  rw [hrewrite]
  have hterm1 : 8 * (α ^ 2 * L / μ) * (1 / (1 - α) ^ 2) ≤ 8 / 81 := by
    have h1 : 0 ≤ α ^ 2 * L / μ := by positivity
    have h2 : 0 ≤ 1 / (1 - α) ^ 2 := by positivity
    have hmul : (α ^ 2 * L / μ) * (1 / (1 - α) ^ 2) ≤ (1 / 100) * (100 / 81) :=
      mul_le_mul hα_sq_L_div_μ hinv_1ma_sq.le h2 (by norm_num)
    linarith
  have hterm2 : 9 * α ^ 2 * (1 / (1 - α) ^ 2) ≤ 9 / 81 := by
    have h2 : 0 ≤ 1 / (1 - α) ^ 2 := by positivity
    have hmul : α ^ 2 * (1 / (1 - α) ^ 2) ≤ (1 / 100) * (100 / 81) :=
      mul_le_mul hα_sq_le_100 hinv_1ma_sq.le h2 (by norm_num)
    linarith
  linarith

private theorem eg_one_step_contraction_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L α : ℝ} {g gTilde : E → E} {zStar : E}
    (hg : IsQuasiStronglyMonotoneLip μ L g zStar) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα : HasRelativeError α g gTilde) (hα_lt : α < (1 / 10 : ℝ) * Real.sqrt (μ / L))
    (z₀ : E) (k : ℕ) :
    ‖egSeq (1 / (4 * L)) gTilde z₀ (k + 1) - zStar‖ ^ 2 ≤
      (1 - μ / (2 * 4 * L)) * ‖egSeq (1 / (4 * L)) gTilde z₀ k - zStar‖ ^ 2 := by
  set η : ℝ := 1 / (4 * L)
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hη : 0 < η := by positivity
  have hstep := eg_contraction_qsm_lip hg hμ hα hη z₀ k
  have hmid := norm_sq_sub_le_two_mul
    (egSeq η gTilde z₀ k) (egMidSeq η gTilde z₀ k) zStar
  have hημ : 0 < η * μ := mul_pos hη hμ
  have hmid_scaled :
      -η * μ * ‖egMidSeq η gTilde z₀ k - zStar‖ ^ 2 ≤
        -(1 / 2) * (η * μ) * ‖egSeq η gTilde z₀ k - zStar‖ ^ 2 +
          η * μ * ‖egMidSeq η gTilde z₀ k - egSeq η gTilde z₀ k‖ ^ 2 := by
    nlinarith
  have hcoeff :
      (η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
        (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) +
        3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2 + η * μ - 1 ≤ 0 :=
    eg_coeff_nonpos hμ hμL hα.alpha_nonneg hα_lt
  have hdrop :
      ((η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
        (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) +
        3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2 + η * μ - 1) *
        ‖egMidSeq η gTilde z₀ k - egSeq η gTilde z₀ k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
  have hcomb :
      ‖egSeq η gTilde z₀ k - zStar‖ ^ 2 - (1 / 2) * (η * μ) * ‖egSeq η gTilde z₀ k - zStar‖ ^ 2 +
        η * μ * ‖egMidSeq η gTilde z₀ k - egSeq η gTilde z₀ k‖ ^ 2 +
        ((η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
          (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) +
          3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2 - 1) *
          ‖egMidSeq η gTilde z₀ k - egSeq η gTilde z₀ k‖ ^ 2 =
      (1 - μ / (2 * 4 * L)) * ‖egSeq η gTilde z₀ k - zStar‖ ^ 2 +
        ((η * α ^ 2 / μ + 3 * η ^ 2 * α ^ 2) *
          (2 * L ^ 2 + 2 / (η ^ 2 * (1 - α) ^ 2)) +
          3 * η ^ 2 * L ^ 2 + 3 * α ^ 2 / (1 - α) ^ 2 + η * μ - 1) *
          ‖egMidSeq η gTilde z₀ k - egSeq η gTilde z₀ k‖ ^ 2 := by
    dsimp only [η]
    ring
  linarith

/-- Explicit-constants linear convergence bound for the Inexact ExtraGradient method with
threshold constant `b = 1 / 10` and step-size constant `c = 4`. -/
theorem eg_alpha_upper_bound_explicit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L α : ℝ} {g gTilde : E → E} {zStar : E}
    (hg : IsQuasiStronglyMonotoneLip μ L g zStar) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα : HasRelativeError α g gTilde) (hα_lt : α < (1 / 10 : ℝ) * Real.sqrt (μ / L))
    (z₀ : E) (N : ℕ) :
    ‖egSeq (1 / (4 * L)) gTilde z₀ N - zStar‖ ^ 2 ≤
      ‖z₀ - zStar‖ ^ 2 * (1 - μ / (2 * 4 * L)) ^ N := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hq_nonneg : 0 ≤ 1 - μ / (2 * 4 * L) := by
    have hdiv : μ / (2 * 4 * L) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep := eg_one_step_contraction_explicit hg hμ hμL hα hα_lt z₀ n
    calc ‖egSeq (1 / (4 * L)) gTilde z₀ (n + 1) - zStar‖ ^ 2
        ≤ (1 - μ / (2 * 4 * L)) * ‖egSeq (1 / (4 * L)) gTilde z₀ n - zStar‖ ^ 2 := hstep
      _ ≤ (1 - μ / (2 * 4 * L)) * (‖z₀ - zStar‖ ^ 2 * (1 - μ / (2 * 4 * L)) ^ n) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = ‖z₀ - zStar‖ ^ 2 * (1 - μ / (2 * 4 * L)) ^ (n + 1) := by ring

/-- Universal-constants linear convergence guarantee for the Inexact ExtraGradient method on
quasi-strongly monotone Lipschitz operators under relative error `α < b * √(μ / L)`. -/
theorem eg_alpha_upper_bound.{u} :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {μ L α : ℝ} {g gTilde : E → E} {zStar : E},
        IsQuasiStronglyMonotoneLip μ L g zStar →
        0 < μ → μ ≤ L →
        HasRelativeError α g gTilde →
        α < b * Real.sqrt (μ / L) →
        ∀ (z₀ : E) (N : ℕ),
          ‖egSeq (1 / (c * L)) gTilde z₀ N - zStar‖ ^ 2 ≤
            ‖z₀ - zStar‖ ^ 2 * (1 - μ / (2 * c * L)) ^ N :=
  ⟨1 / 10, 4, by norm_num, by norm_num, fun hg hμ hμL hα hα_lt z₀ N ↦
    eg_alpha_upper_bound_explicit hg hμ hμL hα hα_lt z₀ N⟩

/-! ### Bridge from saddle-point problems to nonlinear equations -/

/-- Any strongly monotone Lipschitz saddle-point problem with a stationary point `zStar`
(`saddleOp gx gy zStar = 0`) induces a quasi-strongly monotone Lipschitz nonlinear equation
operator `saddleOp gx gy` at `zStar`. -/
theorem isQuasiStronglyMonotoneLip_of_saddle {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hs : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hroot : saddleOp gx gy zStar = 0) :
    IsQuasiStronglyMonotoneLip μ L (saddleOp gx gy) zStar where
  root := hroot
  lipschitz x y := hs.lipschitz y x
  qsm x := by
    have h := hs.stronglyMonotone zStar x
    rw [hroot, sub_zero] at h
    exact h

/-- Explicit-constants linear convergence of Inexact ExtraGradient on strongly monotone
Lipschitz saddle-point problems under partial-gradient relative error. -/
theorem eg_alpha_upper_bound_saddle_explicit {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L α : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hs : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hroot : saddleOp gx gy zStar = 0)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hα_lt : α < (1 / 10 : ℝ) * Real.sqrt (μ / L))
    (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ) :
    ‖egSeq (1 / (4 * L)) (saddleOp gxTilde gyTilde) z₀ N - zStar‖ ^ 2 ≤
      ‖z₀ - zStar‖ ^ 2 * (1 - μ / (2 * 4 * L)) ^ N :=
  eg_alpha_upper_bound_explicit
    (isQuasiStronglyMonotoneLip_of_saddle hs hroot)
    hμ hμL
    (hasPartialRelativeError_iff_hasRelativeError.mp hα)
    hα_lt z₀ N

/-- Universal-constants linear convergence of Inexact ExtraGradient on strongly monotone
Lipschitz saddle-point problems under partial-gradient relative error. -/
theorem eg_alpha_upper_bound_saddle.{u, v} :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
      ∀ {E₁ : Type u} {E₂ : Type v}
        [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
        [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
        {μ L α : ℝ} {f : E₁ → E₂ → ℝ}
        {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
        {zStar : WithLp 2 (E₁ × E₂)},
        IsStronglyMonotoneLipSaddle μ L f gx gy →
        saddleOp gx gy zStar = 0 →
        0 < μ → μ ≤ L →
        HasPartialRelativeError α gx gy gxTilde gyTilde →
        α < b * Real.sqrt (μ / L) →
        ∀ (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ),
          ‖egSeq (1 / (c * L)) (saddleOp gxTilde gyTilde) z₀ N - zStar‖ ^ 2 ≤
            ‖z₀ - zStar‖ ^ 2 * (1 - μ / (2 * c * L)) ^ N :=
  ⟨1 / 10, 4, by norm_num, by norm_num, fun hs hroot hμ hμL hα hα_lt z₀ N ↦
    eg_alpha_upper_bound_saddle_explicit hs hroot hμ hμL hα hα_lt z₀ N⟩

/-! ### Non-vacuity witness -/

/-- Explicit non-vacuity witness on `WithLp 2 (ℝ × ℝ)` with skew-symmetric linear operator
`g(x, y) = (x + 2 y, -2 x + y)`, constants `μ = 1` and `L = √5`, root `zStar = 0`, and exact
oracle `gTilde = g` (`α = 0`), jointly inhabiting all hypotheses of `eg_contraction_qsm_lip`
and `eg_alpha_upper_bound_explicit`. -/
theorem nonlinearEquations_nonvacuity_witness :
    ∃ (g gTilde : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) (zStar : WithLp 2 (ℝ × ℝ))
      (μ L α η : ℝ),
      IsQuasiStronglyMonotoneLip μ L g zStar ∧
      0 < μ ∧ μ ≤ L ∧ 0 < η ∧
      HasRelativeError α g gTilde ∧
      α < (1 / 10 : ℝ) * Real.sqrt (μ / L) ∧
      η = 1 / (4 * L) ∧
      (∃ z : WithLp 2 (ℝ × ℝ), g z ≠ 0) := by
  let g : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
    fun z ↦ WithLp.toLp 2 (z.fst + 2 * z.snd, -2 * z.fst + z.snd)
  refine ⟨g, g, 0, 1, Real.sqrt 5, 0, 1 / (4 * Real.sqrt 5), ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · apply WithLp.ofLp_injective
      ext <;> simp [g]
    · intro x y
      have hsq : ‖g x - g y‖ ^ 2 ≤ (Real.sqrt 5 * ‖x - y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        have hfst : (g x - g y).fst = (x.fst - y.fst) + 2 * (x.snd - y.snd) := by
          simp [g]; ring
        have hsnd : (g x - g y).snd = -2 * (x.fst - y.fst) + (x.snd - y.snd) := by
          simp [g]; ring
        have hxfst : (x - y).fst = x.fst - y.fst := rfl
        have hxsnd : (x - y).snd = x.snd - y.snd := rfl
        rw [hfst, hsnd, hxfst, hxsnd]
        simp only [Real.norm_eq_abs, sq_abs]
        ring_nf
        exact le_rfl
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg _))
    · intro x
      rw [sub_zero, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
      simp only [g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      have hx1 : x.ofLp.1 = x.fst := rfl
      have hx2 : x.ofLp.2 = x.snd := rfl
      rw [hx1, hx2]
      ring_nf
      exact le_rfl
  · norm_num
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · positivity
  · exact ⟨le_rfl, by norm_num, fun x ↦ by simp⟩
  · positivity
  · refine ⟨WithLp.toLp 2 (1, 0), ?_⟩
    intro h
    have h1 := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) h
    simp [g] at h1

end Papers.arxiv_2503_06628

end
