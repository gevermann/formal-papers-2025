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

public import Papers.arxiv_2508_16306.ScoreLaplacianTrace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spatial Laplacian and Score Material-Derivative Bounds (`arXiv:2508.16306v1`)

This module proves the literal spatial Laplacian score bound (`Lemma A.16`, with the exact
`(6 / 13)` fourth-moment coefficient and unified `1 ≤ d` dependence) together with both the
sharp and literal forms of the rescaled material-derivative bound (`Lemma A.17`), all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.integral_norm_vecLaplacian_rescaledScore_sq_le`: literal `Lemma A.16`
  (exact fourth-moment coefficient `6 / 13` for all `1 ≤ d` and `0 < t`).
* `Papers.arxiv_2508_16306.integral_norm_rescaledScoreMaterialDeriv_sq_le_sharp`,
  `Papers.arxiv_2508_16306.integral_norm_rescaledScoreMaterialDeriv_sq_le`: sharp and literal
  `Lemma A.17`.

## Source correspondence

* `main.tex`, Lemma A.16 (, lines
  878–931) and Lemma A.17 (, lines 936–956).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Algebraic and Derivative Helpers -/

private lemma four_mul_exp_one_lt_thirteen : 4 * Real.exp 1 < 13 := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma deriv_rescaledScore_sq_nonpos {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t ≤ 0 := by
  rw [(hasDerivAt_integral_norm_rescaledScore_sq pData ht).deriv]
  have hint_nn : 0 ≤ ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : 0 < Real.exp (2 * t) := Real.exp_pos _
  nlinarith

private lemma deriv_rescaledScore_pow_four_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    8 * Real.exp (2 * t) *
        ∫ z, ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2
          ∂rescaledMarginal pData t ≤
      -deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t := by
  have hd := hasDerivAt_integral_norm_rescaledScore_rpow pData (m := 4) (by norm_num) ht
  have heq : (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ (4 : ℝ) ∂rescaledMarginal pData τ) =
      fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ :=
    funext fun τ ↦ integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  rw [heq] at hd
  rw [hd.deriv, ← scoreCrossTerm_def, ← scoreNormSqGradTerm_def,
    scoreNormSqGradTerm_four_eq pData ht]
  have hX_nn := scoreCrossTerm_nonneg pData 4 t
  have hexp : 0 ≤ Real.exp (2 * t) := (Real.exp_pos _).le
  have hterm : -Real.exp (2 * t) *
      (-4 * scoreCrossTerm pData 4 t -
        4 * (4 - 2) / 4 *
          (4 * ∫ z, ‖(rescaledScoreJacobian pData t z).toEuclideanLin
            (rescaledScore pData t z)‖ ^ 2 ∂rescaledMarginal pData t)) =
      4 * Real.exp (2 * t) * scoreCrossTerm pData 4 t +
        8 * Real.exp (2 * t) *
          ∫ z, ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2
            ∂rescaledMarginal pData t := by ring
  nlinarith [mul_nonneg hexp hX_nn]

private theorem exp_nat_eq (n : ℕ) : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
  rw [← Real.exp_nat_mul, mul_one]

private theorem sub_le_bernoulli_pow {p : ℕ} (hp : 1 ≤ p) {W B : ℝ} (hW : 0 ≤ W) (hB : 0 < B) :
    W - B ≤ ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) * (W ^ (p + 1) / B ^ p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  let r : ℝ := (p : ℝ) * W / (((p : ℝ) + 1) * B)
  have hr_nn : 0 ≤ r := by positivity
  have hbern := one_add_mul_le_pow (a := r - 1) (by linarith) (p + 1)
  rw [show (1 : ℝ) + (r - 1) = r by ring, Nat.cast_add, Nat.cast_one] at hbern
  have hmul := mul_le_mul_of_nonneg_left (show ((p : ℝ) + 1) * r - (p : ℝ) ≤ r ^ (p + 1) by
    linarith) (div_nonneg hB.le hp_pos.le)
  have hlhs : (B / (p : ℝ)) * (((p : ℝ) + 1) * r - (p : ℝ)) = W - B := by
    dsimp only [r]; field_simp [hp_pos.ne', hp1_pos.ne', hB.ne']
  have hrhs : (B / (p : ℝ)) * r ^ (p + 1) =
      ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) * (W ^ (p + 1) / B ^ p) := by
    dsimp only [r]; rw [div_pow, mul_pow, mul_pow, pow_succ (p : ℝ), pow_succ B]
    field_simp [hp_pos.ne', hp1_pos.ne', hB.ne']
  linarith

/-! ### Bernoulli–Jensen Trace Bound and Dimension Constant Verification -/

private theorem integral_trace_cube_sub_le_of_nat {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 1 ≤ p) :
    2 * (∫ z, Matrix.trace (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
          rescaledScoreJacobian pData t z) ∂rescaledMarginal pData t) -
        (13 * (d : ℝ) / (4 * rescaledVariance t)) *
          (∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t) ≤
      (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
        (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1))) /
        rescaledVariance t ^ 3 := by
  let v := rescaledVariance t
  have hv : 0 < v := rescaledVariance_pos ht
  let H := rescaledScoreJacobian pData t
  let W : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ∫ y, ‖y - z‖ ^ 2 / v ^ 2 ∂posteriorMeasure pData t z
  let η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z y ↦ (Real.sqrt v)⁻¹ • (y - z)
  let A : ℝ := 1 + 13 * (d : ℝ) / 8
  have hA_pos : 0 < A := by positivity
  let B : ℝ := A / v
  have hB_pos : 0 < B := div_pos hA_pos hv
  let Cp : ℝ := 2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / B ^ p
  have hCp_nn : 0 ≤ Cp := by positivity
  have hW_pow_le : ∀ z (r : ℕ), 1 ≤ r →
      (W z) ^ r ≤ v⁻¹ ^ r * ∫ y, ‖η z y‖ ^ (2 * r) ∂posteriorMeasure pData t z := fun z r _ ↦ by
    have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
      isProbabilityMeasure_posteriorMeasure pData ht z
    have hW_rew : W z = v⁻¹ * ∫ y, ‖η z y‖ ^ 2 ∂posteriorMeasure pData t z := by
      dsimp only [W]; rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [η]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg v)),
          mul_pow, inv_pow, Real.sq_sqrt hv.le]
        field_simp [hv.ne'])
    have hη_int : ∀ k : ℕ, Integrable (fun y ↦ ‖η z y‖ ^ k) (posteriorMeasure pData t z) :=
        fun k ↦ by
      refine integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
        (C := (Real.sqrt v)⁻¹ ^ k) (N := k) (by positivity) fun y ↦ ?_
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
      dsimp only [η]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg v)), mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k) (by positivity)
    have hcomp_int : Integrable (fun y ↦ (‖η z y‖ ^ 2) ^ r) (posteriorMeasure pData t z) := by
      rw [show (fun y ↦ (‖η z y‖ ^ 2) ^ r) = fun y ↦ ‖η z y‖ ^ (2 * r) from
        funext fun y ↦ (pow_mul ‖η z y‖ 2 r).symm]
      exact hη_int (2 * r)
    have hjen := (convexOn_pow r).map_integral_le (continuous_pow r).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hη_int 2) hcomp_int
    rw [hW_rew, mul_pow,
      show (∫ y, ‖η z y‖ ^ (2 * r) ∂posteriorMeasure pData t z) =
        ∫ y, (‖η z y‖ ^ 2) ^ r ∂posteriorMeasure pData t z from
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ pow_mul ‖η z y‖ 2 r)]
    exact mul_le_mul_of_nonneg_left hjen (by positivity)
  have hpt : ∀ z,
      2 * Matrix.trace (H z * H z * H z) - (13 * (d : ℝ) / (4 * v)) * ‖H z‖ ^ 2 ≤
        Cp * v⁻¹ ^ (p + 3) *
          ((∫ y, ‖η z y‖ ^ (2 * (p + 3)) ∂posteriorMeasure pData t z) +
            (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * (p + 1)) ∂posteriorMeasure pData t z) := fun z ↦ by
    have hW_nn : 0 ≤ W z := integral_nonneg fun _ ↦ by positivity
    have htr := trace_rescaledScoreJacobian_cube_le pData ht z
    have h1 : 2 * Matrix.trace (H z * H z * H z) - (13 * (d : ℝ) / (4 * v)) * ‖H z‖ ^ 2 ≤
        2 * (W z - B) * ‖H z‖ ^ 2 := by
      have hB_eq : 2 * (W z - B) = 2 * (W z - v⁻¹) - 13 * (d : ℝ) / (4 * v) := by
        dsimp only [B, A]; field_simp [hv.ne']; ring
      rw [hB_eq]; linarith
    have h2 : 2 * (W z - B) * ‖H z‖ ^ 2 ≤ Cp * (W z ^ (p + 1) * ‖H z‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_bernoulli_pow hp hW_nn hB_pos) zero_le_two)
        (sq_nonneg ‖H z‖)).trans_eq (by dsimp only [Cp]; ring)
    have h3 : W z ^ (p + 1) * ‖H z‖ ^ 2 ≤ W z ^ (p + 3) + ((d : ℝ) / v ^ 2) * W z ^ (p + 1) := by
      have hm := mul_le_mul_of_nonneg_left
        (frob_rescaledScoreJacobian_sq_le_posterior_norm_sq pData ht z)
        (pow_nonneg hW_nn (p + 1))
      refine hm.trans_eq ?_
      have hp3 : W z ^ (p + 1) * W z ^ 2 = W z ^ (p + 3) := by rw [← pow_add]
      linarith
    have hj1 := hW_pow_le z (p + 3) (by omega)
    have hj2 := hW_pow_le z (p + 1) (by omega)
    have hv_comb : ((d : ℝ) / v ^ 2) * v⁻¹ ^ (p + 1) = v⁻¹ ^ (p + 3) * (d : ℝ) := by
      rw [div_eq_mul_inv, ← inv_pow, show p + 3 = 2 + (p + 1) by omega, pow_add]; ring
    have h4 : W z ^ (p + 3) + ((d : ℝ) / v ^ 2) * W z ^ (p + 1) ≤
        v⁻¹ ^ (p + 3) * ((∫ y, ‖η z y‖ ^ (2 * (p + 3)) ∂posteriorMeasure pData t z) +
          (d : ℝ) * ∫ y, ‖η z y‖ ^ (2 * (p + 1)) ∂posteriorMeasure pData t z) := by
      have hadd := add_le_add hj1 (mul_le_mul_of_nonneg_left hj2 (by positivity : 0 ≤
        (d : ℝ) / v ^ 2))
      refine hadd.trans_eq ?_
      linear_combination (∫ y, ‖η z y‖ ^ (2 * (p + 1)) ∂posteriorMeasure pData t z) * hv_comb
    exact ((h1.trans h2).trans (mul_le_mul_of_nonneg_left (h3.trans h4) hCp_nn)).trans_eq (by ring)
  have hint_tr := integrable_trace_rescaledScoreJacobian_cube pData ht
  have hint_H := integrable_frob_rescaledScoreJacobian_sq pData ht
  have hint_η1 := integrable_posterior_standardized_sub_norm_pow pData ht (2 * (p + 3))
  have hint_η2 := integrable_posterior_standardized_sub_norm_pow pData ht (2 * (p + 1))
  have hmono := integral_mono ((hint_tr.const_mul 2).sub (hint_H.const_mul _))
    ((hint_η1.add (hint_η2.const_mul _)).const_mul _) hpt
  simp only [Pi.sub_apply, Pi.add_apply] at hmono
  rw [integral_sub (hint_tr.const_mul 2) (hint_H.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hint_η1 (hint_η2.const_mul _), integral_const_mul] at hmono
  have hstd : ∀ m : ℕ,
      (∫ z, (∫ y, ‖η z y‖ ^ (2 * m) ∂posteriorMeasure pData t z) ∂rescaledMarginal pData t) =
        ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ (2 * m) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ integral_posteriorMeasure_standardized_sub pData ht
      (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (2 * m))
      ((integrable_norm_rpow_stdGaussian (r := ((2 * m : ℕ) : ℝ))
        (Nat.cast_nonneg _)).congr (Filter.Eventually.of_forall fun u ↦ Real.rpow_natCast ‖u‖ _))
  rw [hstd (p + 3), hstd (p + 1)] at hmono
  have hm1' : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ (2 * (p + 3))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ ((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) :=
    (integral_norm_pow_two_mul_stdGaussian_le_pairing hd (n := p + 3) (by omega)).trans_eq
      (by push_cast; ring)
  have hm2' : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ (2 * (p + 1))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ ((d : ℝ) + (p : ℝ)) ^ (p + 1) :=
    (integral_norm_pow_two_mul_stdGaussian_le_pairing hd (n := p + 1) (by omega)).trans_eq
      (by push_cast; ring)
  have hcomb : Cp * v⁻¹ ^ (p + 3) =
      (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / A ^ p) / v ^ 3 := by
    dsimp only [Cp, B]; rw [div_pow, inv_pow, pow_add v p 3]; field_simp [hv.ne', hA_pos.ne']
  have hsum_le := add_le_add hm1' (mul_le_mul_of_nonneg_left hm2' (Nat.cast_nonneg d))
  exact (hmono.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans_eq
    (by rw [hcomb]; ring)

private theorem coeff_le_laplacianConstant_of_interval {d a b p L2 U2 : ℕ}
    (ha : 1 ≤ a) (hda : a ≤ d) (hdb : d ≤ b) (hp : 1 ≤ p)
    (hL : ((2719 : ℝ) / 1000) ^ L2 ≤ ((a : ℝ) ^ 2))
    (hU : ((b : ℝ) ^ 2) ≤ ((2718 : ℝ) / 1000) ^ U2)
    (hmain : (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) /
        (13 / 8 + 1 / (b : ℝ)) ^ p *
        ((b : ℝ) * (1 + ((p : ℝ) + 2) / (a : ℝ)) ^ (p + 3) +
          (1 + (p : ℝ) / (a : ℝ)) ^ (p + 1))) ^ 2 ≤
      (1 + ((L2 : ℝ) + 6) / (b : ℝ)) ^ (L2 + 6) / (1 + (U2 : ℝ) / 2) ^ 2) :
    2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
        (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1)) ≤
      laplacianConstant d * (d : ℝ) ^ 2 := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hda_r : (a : ℝ) ≤ d := Nat.cast_le.mpr hda
  have hdb_r : (d : ℝ) ≤ b := Nat.cast_le.mpr hdb
  have he_lt : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_lo : (L2 : ℝ) / 2 ≤ Real.log d := by
    have h1 : Real.exp (L2 : ℝ) ≤ (a : ℝ) ^ 2 := by
      rw [exp_nat_eq]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le L2).trans hL
    have hsq : (Real.exp ((L2 : ℝ) / 2)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((L2 : ℝ) / 2) = (L2 : ℝ) by push_cast; ring]
      exact h1.trans (pow_le_pow_left₀ ha_pos.le hda_r 2)
    exact (Real.le_log_iff_exp_le hd_pos).mpr (by nlinarith [Real.exp_pos ((L2 : ℝ) / 2)])
  have hlog_hi : Real.log d ≤ (U2 : ℝ) / 2 := by
    have h1 : (b : ℝ) ^ 2 ≤ Real.exp (U2 : ℝ) := by
      rw [exp_nat_eq]; exact hU.trans (pow_le_pow_left₀ (by positivity) he_gt.le U2)
    have hsq : (d : ℝ) ^ 2 ≤ (Real.exp ((U2 : ℝ) / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((U2 : ℝ) / 2) = (U2 : ℝ) by push_cast; ring]
      exact (pow_le_pow_left₀ hd_pos.le hdb_r 2).trans h1
    exact (Real.log_le_iff_le_exp hd_pos).mpr (by nlinarith [Real.exp_pos ((U2 : ℝ) / 2)])
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hCd_lo : (1 + ((L2 : ℝ) + 6) / (b : ℝ)) ^ (((L2 : ℝ) + 6) / 2) / (1 + (U2 : ℝ) / 2) ≤
      laplacianConstant d := by
    rw [laplacianConstant_def]
    have hdiv : ((L2 : ℝ) + 6) / (b : ℝ) ≤ (2 * Real.log d + 6) / (d : ℝ) :=
      (div_le_div_of_nonneg_right (by linarith) hb_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hd_pos hdb_r)
    have hbase : 1 + ((L2 : ℝ) + 6) / (b : ℝ) ≤ 1 + 2 * Real.log d / (d : ℝ) + 6 / (d : ℝ) := by
      linarith [show (2 * Real.log d + 6) / (d : ℝ) = 2 * Real.log d / (d : ℝ) + 6 / (d : ℝ) by
        ring]
    have hnum_le : (1 + ((L2 : ℝ) + 6) / (b : ℝ)) ^ (((L2 : ℝ) + 6) / 2) ≤
        (1 + 2 * Real.log d / (d : ℝ) + 6 / (d : ℝ)) ^ (Real.log d + 3) :=
      (Real.rpow_le_rpow_of_exponent_le
        (by linarith [show (0 : ℝ) ≤ ((L2 : ℝ) + 6) / (b : ℝ) by positivity])
        (by linarith)).trans (Real.rpow_le_rpow (by positivity) hbase (by positivity))
    exact div_le_div₀ (by positivity) hnum_le (by positivity) (by linarith)
  have hLHS_div :
      (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
        (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1))) /
        (d : ℝ) ^ 2 ≤
      2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (13 / 8 + 1 / (b : ℝ)) ^ p *
        ((b : ℝ) * (1 + ((p : ℝ) + 2) / (a : ℝ)) ^ (p + 3) +
          (1 + (p : ℝ) / (a : ℝ)) ^ (p + 1)) := by
    have hrew :
        (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
          (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1))) /
          (d : ℝ) ^ 2 =
        2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (13 / 8 + 1 / (d : ℝ)) ^ p *
          ((d : ℝ) * (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) +
            (1 + (p : ℝ) / (d : ℝ)) ^ (p + 1)) := by
      have h1 : 1 + 13 * (d : ℝ) / 8 = (d : ℝ) * (13 / 8 + 1 / (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      have h2 : (d : ℝ) + (p : ℝ) + 2 = (d : ℝ) * (1 + ((p : ℝ) + 2) / (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      have h3 : (d : ℝ) + (p : ℝ) = (d : ℝ) * (1 + (p : ℝ) / (d : ℝ)) := by
        field_simp [hd_pos.ne']
      rw [h1, h2, h3, mul_pow, mul_pow, mul_pow, pow_add (d : ℝ) p 3, pow_add (d : ℝ) p 1, pow_one]
      have hfac_ne : (13 / 8 + 1 / (d : ℝ)) ^ p ≠ 0 := by positivity
      field_simp [hd_pos.ne', hfac_ne]
    rw [hrew]
    have hdiv_le : 2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (13 / 8 + 1 / (d : ℝ)) ^ p ≤
        2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (13 / 8 + 1 / (b : ℝ)) ^ p :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity)
        (by linarith [one_div_le_one_div_of_le hd_pos hdb_r]) p)
    have hp1 : (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) ≤ (1 + ((p : ℝ) + 2) / (a : ℝ)) ^ (p + 3) :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ (p : ℝ) + 2) ha_pos hda_r]) _
    have hp2 : (1 + (p : ℝ) / (d : ℝ)) ^ (p + 1) ≤ (1 + (p : ℝ) / (a : ℝ)) ^ (p + 1) :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ (p : ℝ)) ha_pos hda_r]) _
    exact mul_le_mul hdiv_le (add_le_add (mul_le_mul hdb_r hp1 (by positivity) hb_pos.le) hp2)
      (by positivity) (by positivity)
  have hmid : 2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (13 / 8 + 1 / (b : ℝ)) ^ p *
        ((b : ℝ) * (1 + ((p : ℝ) + 2) / (a : ℝ)) ^ (p + 3) +
          (1 + (p : ℝ) / (a : ℝ)) ^ (p + 1)) ≤
      (1 + ((L2 : ℝ) + 6) / (b : ℝ)) ^ (((L2 : ℝ) + 6) / 2) / (1 + (U2 : ℝ) / 2) := by
    have hrhs_sq :
        ((1 + ((L2 : ℝ) + 6) / (b : ℝ)) ^ (((L2 : ℝ) + 6) / 2) / (1 + (U2 : ℝ) / 2)) ^ 2 =
        (1 + ((L2 : ℝ) + 6) / (b : ℝ)) ^ (L2 + 6) / (1 + (U2 : ℝ) / 2) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast (_ ^ (((L2 : ℝ) + 6) / 2)) 2,
        ← Real.rpow_mul (by positivity),
        show (((L2 : ℝ) + 6) / 2) * (2 : ℕ) = ((L2 + 6 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [← hrhs_sq] at hmain
    have hnn1 : 0 ≤ 2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (13 / 8 + 1 / (b : ℝ)) ^ p *
        ((b : ℝ) * (1 + ((p : ℝ) + 2) / (a : ℝ)) ^ (p + 3) +
          (1 + (p : ℝ) / (a : ℝ)) ^ (p + 1)) := by positivity
    have hnn2 : 0 ≤ (1 + ((L2 : ℝ) + 6) / (b : ℝ)) ^ (((L2 : ℝ) + 6) / 2) /
        (1 + (U2 : ℝ) / 2) := by positivity
    nlinarith
  exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp ((hLHS_div.trans hmid).trans hCd_lo)

private theorem coeff_le_laplacianConstant_of_ge_250 {d : ℕ} (hd : 250 ≤ d) :
    ∃ p : ℕ, 1 ≤ p ∧
      2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
          (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1)) ≤
        laplacianConstant d * (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge : (250 : ℝ) ≤ d := by exact_mod_cast hd
  let x : ℝ := Real.log d
  have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (271 : ℝ) / 100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hx_ge : (11 / 2 : ℝ) ≤ x := by
    have h1 : Real.exp (11 : ℝ) ≤ (d : ℝ) ^ 2 := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, exp_nat_eq]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 11).trans
        ((by norm_num : ((272 : ℝ) / 100) ^ 11 ≤ (250 : ℝ) ^ 2).trans
          (pow_le_pow_left₀ (by positivity) hd_ge 2))
    have hsq : (Real.exp (11 / 2 : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (11 / 2 : ℝ) = 11 by norm_num]; exact h1
    exact (Real.le_log_iff_exp_le hd_pos).mpr (by nlinarith [Real.exp_pos (11 / 2 : ℝ)])
  have hx_pos : 0 < x := by linarith
  let p : ℕ := Nat.floor (3 * x) + 1
  have hp_ge1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hp_gt : 3 * x < (p : ℝ) := by
    dsimp only [p]; push_cast; exact Nat.lt_floor_add_one (3 * x)
  have hp_le : (p : ℝ) ≤ 3 * x + 1 := by
    dsimp only [p]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * x)]
  refine ⟨p, hp_ge1, ?_⟩
  have h813 : (8 / 13 : ℝ) ^ p * (13 / 8 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  have hCd_lo : 1 / (1 + x) ≤ laplacianConstant d := by
    rw [laplacianConstant_def]
    exact div_le_div_of_nonneg_right
      (Real.one_le_rpow (by linarith [show 0 ≤ 2 * x / (d : ℝ) + 6 / (d : ℝ) by positivity])
        (by positivity)) (by positivity)
  have hbern_p : 2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) ≤ 1 / ((p : ℝ) + 1) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have h1 : (2 : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ p := by
      have hb := one_add_mul_le_pow (a := 1 / (p : ℝ))
        (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]) p
      have hmul : (p : ℝ) * (1 / (p : ℝ)) = 1 := mul_one_div_cancel hp_pos.ne'
      linarith
    have h2 : 2 * (p : ℝ) ^ p ≤ ((p : ℝ) + 1) ^ p := by
      have hm := mul_le_mul_of_nonneg_right h1 (pow_nonneg hp_pos.le p)
      rwa [← mul_pow, show (1 + 1 / (p : ℝ)) * (p : ℝ) = (p : ℝ) + 1 by
        field_simp [hp_pos.ne']] at hm
    rw [pow_succ ((p : ℝ) + 1) p, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine h2.trans_eq ?_
    field_simp [show (p : ℝ) + 1 ≠ 0 by positivity]
  have hbr_le :
      (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1)) /
        ((d : ℝ) ^ 2 * (13 * (d : ℝ) / 8) ^ p) ≤
      (8 / 13 : ℝ) ^ p * ((d : ℝ) + 1) * Real.exp (((p : ℝ) + 2) * ((p : ℝ) + 3) / (d : ℝ)) := by
    have hrew :
        (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1)) /
          ((d : ℝ) ^ 2 * (13 * (d : ℝ) / 8) ^ p) =
        (8 / 13 : ℝ) ^ p * ((d : ℝ) * (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) +
          (1 + (p : ℝ) / (d : ℝ)) ^ (p + 1)) := by
      have h1 : (d : ℝ) + (p : ℝ) + 2 = (d : ℝ) * (1 + ((p : ℝ) + 2) / (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      have h2 : (d : ℝ) + (p : ℝ) = (d : ℝ) * (1 + (p : ℝ) / (d : ℝ)) := by
        field_simp [hd_pos.ne']
      rw [h1, h2, show 13 * (d : ℝ) / 8 = (13 / 8 : ℝ) * (d : ℝ) by ring,
        mul_pow, mul_pow, mul_pow, pow_add (d : ℝ) p 3, pow_add (d : ℝ) p 1, pow_one]
      have hnum : ((d : ℝ) ^ p * (d : ℝ) ^ 3) * (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) +
          (d : ℝ) * (((d : ℝ) ^ p * (d : ℝ)) * (1 + (p : ℝ) / (d : ℝ)) ^ (p + 1)) =
          ((d : ℝ) ^ 2 * (d : ℝ) ^ p) * ((d : ℝ) * (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) +
            (1 + (p : ℝ) / (d : ℝ)) ^ (p + 1)) := by ring
      rw [hnum, show (d : ℝ) ^ 2 * ((13 / 8 : ℝ) ^ p * (d : ℝ) ^ p) =
          ((d : ℝ) ^ 2 * (d : ℝ) ^ p) * (13 / 8 : ℝ) ^ p by ring,
        mul_div_mul_left _ _ (by positivity : (d : ℝ) ^ 2 * (d : ℝ) ^ p ≠ 0),
        div_eq_inv_mul, ← inv_pow, show ((13 / 8 : ℝ))⁻¹ = 8 / 13 by norm_num]
    rw [hrew, mul_assoc]
    have hterm_le : (1 + (p : ℝ) / (d : ℝ)) ^ (p + 1) ≤ (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith [div_le_div_of_nonneg_right (by linarith : (p : ℝ) ≤ (p : ℝ) + 2) hd_pos.le])
        _).trans (pow_le_pow_right₀
          (by linarith [show 0 ≤ ((p : ℝ) + 2) / (d : ℝ) by positivity]) (by omega))
    have hbase_exp : 1 + ((p : ℝ) + 2) / (d : ℝ) ≤ Real.exp (((p : ℝ) + 2) / (d : ℝ)) := by
      linarith [Real.add_one_le_exp (((p : ℝ) + 2) / (d : ℝ))]
    have hexp_le : (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) ≤
        Real.exp (((p : ℝ) + 2) * ((p : ℝ) + 3) / (d : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) hbase_exp (p + 3)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    exact mul_le_mul_of_nonneg_left
      ((by linarith : (d : ℝ) * (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3) +
        (1 + (p : ℝ) / (d : ℝ)) ^ (p + 1) ≤ ((d : ℝ) + 1) * (1 + ((p : ℝ) + 2) / (d : ℝ)) ^ (p + 3)
        ).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))) (by positivity)
  have hlog138 : (7 / 15 : ℝ) ≤ Real.log (13 / 8) := by
    have h1 : Real.exp (7 : ℝ) ≤ (13 / 8 : ℝ) ^ 15 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, exp_nat_eq]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 7).trans (by norm_num)
    have hlog := (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (13 / 8 : ℝ) ^ 15)).mpr h1
    rw [Real.log_pow] at hlog; norm_num at hlog; linarith
  have hd_lower : 146 * (1 + (x - 5) + (x - 5) ^ 2 / 2) ≤ (d : ℝ) := by
    have hexp5 : (146 : ℝ) ≤ Real.exp 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, exp_nat_eq]
      exact (by norm_num : (146 : ℝ) ≤ ((271 : ℝ) / 100) ^ 5).trans
        (pow_le_pow_left₀ (by positivity) he_gt.le 5)
    have htay : 1 + (x - 5) + (x - 5) ^ 2 / 2 ≤ Real.exp (x - 5) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg (x := x - 5) (by linarith) 3
    exact (mul_le_mul hexp5 htay (by nlinarith [hx_ge]) (Real.exp_pos 5).le).trans_eq
      (by rw [← Real.exp_add, show 5 + (x - 5) = x by ring, Real.exp_log hd_pos])
  have hpoly : 9 * x ^ 2 + 21 * x + 13 ≤ (2 / 5 : ℝ) * x * (d : ℝ) := by
    have h1 : 9 * x ^ 2 + 21 * x + 13 ≤
        (2 / 5 : ℝ) * x * (146 * (1 + (x - 5) + (x - 5) ^ 2 / 2)) := by
      set u : ℝ := x - 11 / 2
      have hx_u : x = u + 11 / 2 := by ring
      rw [hx_u]; nlinarith [sq_nonneg u, mul_nonneg (show 0 ≤ u by linarith) (sq_nonneg u)]
    exact h1.trans (mul_le_mul_of_nonneg_left hd_lower (by positivity))
  have hprod_le_one :
      (8 / 13 : ℝ) ^ p * ((d : ℝ) + 1) * Real.exp (((p : ℝ) + 2) * ((p : ℝ) + 3) / (d : ℝ)) ≤
        1 := by
    have hlog_d1 : Real.log ((d : ℝ) + 1) ≤ x + 1 / (d : ℝ) := by
      rw [show (d : ℝ) + 1 = (d : ℝ) * (1 + 1 / (d : ℝ)) by field_simp [hd_pos.ne'],
        Real.log_mul hd_pos.ne' (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (d : ℝ))]
    have hquad_p : ((p : ℝ) + 2) * ((p : ℝ) + 3) ≤ 9 * x ^ 2 + 21 * x + 12 := by nlinarith [hp_le]
    have hdiv_le : (1 + ((p : ℝ) + 2) * ((p : ℝ) + 3)) / (d : ℝ) ≤ (2 / 5 : ℝ) * x :=
      (div_le_iff₀ hd_pos).mpr (by linarith)
    have hlog_tot : Real.log ((d : ℝ) + 1) + ((p : ℝ) + 2) * ((p : ℝ) + 3) / (d : ℝ) ≤
        (p : ℝ) * Real.log (13 / 8) := by
      have hm1 := mul_le_mul hp_gt.le hlog138 (by positivity) (Nat.cast_nonneg p)
      have h2 : 1 / (d : ℝ) + ((p : ℝ) + 2) * ((p : ℝ) + 3) / (d : ℝ) =
          (1 + ((p : ℝ) + 2) * ((p : ℝ) + 3)) / (d : ℝ) := by ring
      linarith
    have hexp_mono := Real.exp_le_exp.mpr hlog_tot
    rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ) + 1),
      show Real.exp ((p : ℝ) * Real.log (13 / 8)) = (13 / 8 : ℝ) ^ p by
        rw [← Real.log_pow, Real.exp_log (by positivity)]] at hexp_mono
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hexp_mono (by positivity)).trans_eq h813
  rw [← div_le_iff₀ (sq_pos_of_pos hd_pos)]
  have hstep1 :
      (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
        (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1))) /
        (d : ℝ) ^ 2 ≤
      (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1))) *
        ((((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1)) /
          ((d : ℝ) ^ 2 * (13 * (d : ℝ) / 8) ^ p)) := by
    rw [show (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
        (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1))) /
        (d : ℝ) ^ 2 =
      (2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1))) *
        ((((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1)) /
          ((d : ℝ) ^ 2 * (1 + 13 * (d : ℝ) / 8) ^ p)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) (sq_nonneg _)))
      (by positivity)
  have hcomb := hstep1.trans
    (mul_le_mul hbern_p (hbr_le.trans hprod_le_one) (by positivity) (by positivity))
  rw [mul_one] at hcomb
  exact (hcomb.trans (one_div_le_one_div_of_le (by positivity) (by linarith))).trans hCd_lo

private theorem coeff_le_laplacianConstant {d : ℕ} (hd : 1 ≤ d) :
    ∃ p : ℕ, 1 ≤ p ∧
      2 * ((p : ℝ) ^ p / ((p : ℝ) + 1) ^ (p + 1)) / (1 + 13 * (d : ℝ) / 8) ^ p *
          (((d : ℝ) + (p : ℝ) + 2) ^ (p + 3) + (d : ℝ) * ((d : ℝ) + (p : ℝ)) ^ (p + 1)) ≤
        laplacianConstant d * (d : ℝ) ^ 2 := by
  if h250 : 250 ≤ d then exact coeff_le_laplacianConstant_of_ge_250 h250
  else if h1 : d ≤ 1 then
    exact ⟨1, le_rfl, coeff_le_laplacianConstant_of_interval (a := 1) (b := 1) (L2 := 0) (U2 := 0)
      (by omega) (by omega) (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num)⟩
  else if h2 : d ≤ 2 then
    exact ⟨1, le_rfl, coeff_le_laplacianConstant_of_interval (a := 2) (b := 2) (L2 := 1) (U2 := 2)
      (by omega) (by omega) (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num)⟩
  else if h4 : d ≤ 4 then
    exact ⟨1, le_rfl, coeff_le_laplacianConstant_of_interval (a := 3) (b := 4) (L2 := 2) (U2 := 3)
      (by omega) (by omega) (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num)⟩
  else if h7 : d ≤ 7 then
    exact ⟨1, le_rfl, coeff_le_laplacianConstant_of_interval (a := 5) (b := 7) (L2 := 3) (U2 := 4)
      (by omega) (by omega) (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num)⟩
  else if h10 : d ≤ 10 then
    exact ⟨2, by omega, coeff_le_laplacianConstant_of_interval (a := 8) (b := 10) (L2 := 4)
      (U2 := 5) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h12 : d ≤ 12 then
    exact ⟨2, by omega, coeff_le_laplacianConstant_of_interval (a := 11) (b := 12) (L2 := 4)
      (U2 := 5) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h15 : d ≤ 15 then
    exact ⟨3, by omega, coeff_le_laplacianConstant_of_interval (a := 13) (b := 15) (L2 := 5)
      (U2 := 6) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h18 : d ≤ 18 then
    exact ⟨5, by omega, coeff_le_laplacianConstant_of_interval (a := 16) (b := 18) (L2 := 5)
      (U2 := 6) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h20 : d ≤ 20 then
    exact ⟨5, by omega, coeff_le_laplacianConstant_of_interval (a := 19) (b := 20) (L2 := 5)
      (U2 := 6) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h24 : d ≤ 24 then
    exact ⟨6, by omega, coeff_le_laplacianConstant_of_interval (a := 21) (b := 24) (L2 := 6)
      (U2 := 7) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h28 : d ≤ 28 then
    exact ⟨6, by omega, coeff_le_laplacianConstant_of_interval (a := 25) (b := 28) (L2 := 6)
      (U2 := 7) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h33 : d ≤ 33 then
    exact ⟨8, by omega, coeff_le_laplacianConstant_of_interval (a := 29) (b := 33) (L2 := 6)
      (U2 := 7) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h44 : d ≤ 44 then
    exact ⟨10, by omega, coeff_le_laplacianConstant_of_interval (a := 34) (b := 44) (L2 := 7)
      (U2 := 8) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h66 : d ≤ 66 then
    exact ⟨13, by omega, coeff_le_laplacianConstant_of_interval (a := 45) (b := 66) (L2 := 7)
      (U2 := 9) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else if h150 : d ≤ 150 then
    exact ⟨17, by omega, coeff_le_laplacianConstant_of_interval (a := 67) (b := 150) (L2 := 8)
      (U2 := 11) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩
  else
    exact ⟨17, by omega, coeff_le_laplacianConstant_of_interval (a := 151) (b := 249) (L2 := 10)
      (U2 := 12) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)⟩

private theorem integral_trace_cube_le_laplacianConstant {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    2 * (∫ z, Matrix.trace (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
          rescaledScoreJacobian pData t z) ∂rescaledMarginal pData t) ≤
      laplacianConstant d * (d : ℝ) ^ 2 / rescaledVariance t ^ 3 +
        (13 * (d : ℝ) / (4 * rescaledVariance t)) *
          (∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t) := by
  obtain ⟨p, hp, hC⟩ := coeff_le_laplacianConstant hd
  have h1 := integral_trace_cube_sub_le_of_nat hd pData ht hp
  have h2 := div_le_div_of_nonneg_right hC (pow_nonneg (rescaledVariance_pos ht).le 3)
  linarith

/-! ### Literal Lemma A.16 (`Laplacian_score`) -/

/-- **Literal Lemma A.16 (, `main.tex`, lines 878–887)**:
for every `1 ≤ d` and `0 < t`,
`E_{q_t}[‖Δ s_r‖²] ≤ (8 C_d d²) / (13 (e^{2t}-1)³) - (d e^{-2t} / (e^{2t}-1)) d/dt E_{q_t}[‖s_r‖²]
- (8/13) e^{-2t} d/dt E_{q_t}[‖∇ s_r‖_F²] - (6/13) e^{-2t} d/dt E_{q_t}[‖s_r‖⁴]`. -/
theorem integral_norm_vecLaplacian_rescaledScore_sq_le {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2 ∂rescaledMarginal pData t ≤
      (8 * laplacianConstant d * (d : ℝ) ^ 2) / (13 * rescaledVariance t ^ 3) -
        ((d : ℝ) * Real.exp (-2 * t)) / rescaledVariance t *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t -
        (8 / 13 : ℝ) * Real.exp (-2 * t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2
            ∂rescaledMarginal pData τ) t -
        (6 / 13 : ℝ) * Real.exp (-2 * t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t := by
  let a := vecLaplacian (rescaledScore pData t)
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)
  let T₀ : ℝ :=
    ∫ z, scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2
  let E_a2 : ℝ := ∫ z, ‖a z‖ ^ 2 ∂rescaledMarginal pData t
  let E_b2 : ℝ := ∫ z, ‖b z‖ ^ 2 ∂rescaledMarginal pData t
  let E_ab : ℝ := ∫ z, ⟪a z, b z⟫ ∂rescaledMarginal pData t
  let E_H2 : ℝ := ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t
  let E_tr3 : ℝ := ∫ z, Matrix.trace
    (rescaledScoreJacobian pData t z * rescaledScoreJacobian pData t z *
      rescaledScoreJacobian pData t z) ∂rescaledMarginal pData t
  let X₄ : ℝ := scoreCrossTerm pData 4 t
  have ha_int : Integrable (fun z ↦ ‖a z‖ ^ 2) (rescaledMarginal pData t) :=
    (integrable_rescaledScoreMaterialDeriv_terms pData ht).1
  have hb_int : Integrable (fun z ↦ ‖b z‖ ^ 2) (rescaledMarginal pData t) :=
    (integrable_rescaledScoreMaterialDeriv_terms pData ht).2.1
  have hab_int : Integrable (fun z ↦ ⟪a z, b z⟫) (rescaledMarginal pData t) :=
    (integrable_rescaledScoreMaterialDeriv_terms pData ht).2.2.1
  have hexp_prod : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
  have hderiv_s2 : Real.exp (-2 * t) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
        -2 * E_H2 := by
    rw [(hasDerivAt_integral_norm_rescaledScore_sq pData ht).deriv]; dsimp only [E_H2]
    linear_combination -2 * E_H2 * hexp_prod
  have hderiv_J := (hasDerivAt_integral_frob_rescaledScoreJacobian_sq pData ht).deriv
  have hgrad_inner : (∫ z, ⟪a z, gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z⟫
      ∂rescaledMarginal pData t) = 2 * E_ab := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [a, b]; rw [gradient_norm_rescaledScore_sq pData ht z, real_inner_smul_right])
  have hgrad_norm : (∫ z, ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2
      ∂rescaledMarginal pData t) = 4 * E_b2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [b]; rw [gradient_norm_rescaledScore_sq pData ht z, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_pow]; ring)
  rw [hgrad_inner, hgrad_norm] at hderiv_J
  have hJ_scaled : Real.exp (-2 * t) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
      T₀ - (2 * E_a2 + 6 * E_ab + 4 * E_b2) := by
    rw [hderiv_J, ← mul_assoc, hexp_prod, one_mul]; dsimp only [T₀, E_a2, E_ab, E_b2, a, b]; ring
  have hderiv_s4 : Real.exp (-2 * t) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t =
      -(4 * X₄ + 8 * E_b2) := by
    have hd4 := hasDerivAt_integral_norm_rescaledScore_rpow pData (m := 4) (by norm_num) ht
    have heq4 : (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ (4 : ℝ) ∂rescaledMarginal pData τ) =
        fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ :=
      funext fun τ ↦ integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
    rw [heq4] at hd4
    rw [hd4.deriv, ← scoreCrossTerm_def, ← scoreNormSqGradTerm_def,
      scoreNormSqGradTerm_four_eq pData ht]
    dsimp only [X₄, E_b2, b]
    linear_combination (-4 * scoreCrossTerm pData 4 t - 8 * E_b2) * hexp_prod
  have hE_ab : E_ab = -E_b2 + (1 / 2 : ℝ) * T₀ - E_tr3 := by
    dsimp only [E_ab, E_b2, T₀, E_tr3, a, b]
    exact integral_vecLaplacian_inner_jacobian_mul_score pData ht
  have hEb2_le_X4 : E_b2 ≤ X₄ := by
    have hX4_int := integrable_norm_rescaledScore_rpow_mul_jacobian_sq pData (m := 4)
      (by norm_num) ht
    rw [show X₄ = ∫ z, ‖rescaledScore pData t z‖ ^ ((4 : ℝ) - 2) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t from
      scoreCrossTerm_def pData 4 t]
    refine integral_mono hb_int hX4_int fun z ↦ ?_
    rw [show (4 : ℝ) - 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_jacobian_mul_score_le pData t z) 2
    dsimp only [b]; linarith [show (‖rescaledScoreJacobian pData t z‖ *
      ‖rescaledScore pData t z‖) ^ 2 =
      ‖rescaledScore pData t z‖ ^ 2 * ‖rescaledScoreJacobian pData t z‖ ^ 2 by ring]
  have hsos : 0 ≤ (3 / 8 : ℝ) * E_a2 + 4 * E_ab + 11 * E_b2 := by
    have hpt : ∀ z, 0 ≤ (3 / 8 : ℝ) * ‖a z‖ ^ 2 + 4 * ⟪a z, b z⟫ + 11 * ‖b z‖ ^ 2 := fun z ↦ by
      have hsq : (0 : ℝ) ≤ (3 / 8 : ℝ) * ‖a z + (16 / 3 : ℝ) • b z‖ ^ 2 +
          (1 / 3 : ℝ) * ‖b z‖ ^ 2 := by positivity
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 16 / 3)] at hsq
      linarith
    have h1 := ha_int.const_mul (3 / 8 : ℝ)
    have h2 := hab_int.const_mul (4 : ℝ)
    have h3 := hb_int.const_mul (11 : ℝ)
    have h12 : Integrable (fun z ↦ (3 / 8 : ℝ) * ‖a z‖ ^ 2 + 4 * ⟪a z, b z⟫)
        (rescaledMarginal pData t) := h1.add h2
    have hint : (∫ z, (3 / 8 : ℝ) * ‖a z‖ ^ 2 + 4 * ⟪a z, b z⟫ + 11 * ‖b z‖ ^ 2
        ∂rescaledMarginal pData t) = (3 / 8 : ℝ) * E_a2 + 4 * E_ab + 11 * E_b2 := by
      rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_const_mul]
    rw [← hint]; exact integral_nonneg hpt
  have htr3_le : 2 * E_tr3 ≤ laplacianConstant d * (d : ℝ) ^ 2 / rescaledVariance t ^ 3 +
      (13 * (d : ℝ) / (4 * rescaledVariance t)) * E_H2 :=
    integral_trace_cube_le_laplacianConstant hd pData ht
  have hv_ne : rescaledVariance t ≠ 0 := (rescaledVariance_pos ht).ne'
  have hs2_term : ((d : ℝ) * Real.exp (-2 * t)) / rescaledVariance t *
      deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
      -(2 * (d : ℝ) / rescaledVariance t) * E_H2 := by
    rw [show ((d : ℝ) * Real.exp (-2 * t)) / rescaledVariance t *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
        ((d : ℝ) / rescaledVariance t) * (Real.exp (-2 * t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) by ring,
      hderiv_s2]; ring
  have hJ_term : (8 / 13 : ℝ) * Real.exp (-2 * t) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
      (8 / 13 : ℝ) * (T₀ - (2 * E_a2 + 6 * E_ab + 4 * E_b2)) := by rw [mul_assoc, hJ_scaled]
  have hs4_term : (6 / 13 : ℝ) * Real.exp (-2 * t) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t =
      -(6 / 13 : ℝ) * (4 * X₄ + 8 * E_b2) := by rw [mul_assoc, hderiv_s4]; ring
  change E_a2 ≤ _
  rw [hs2_term, hJ_term, hs4_term]
  have hdiv13 : (8 * laplacianConstant d * (d : ℝ) ^ 2) / (13 * rescaledVariance t ^ 3) =
      (8 / 13 : ℝ) * (laplacianConstant d * (d : ℝ) ^ 2 / rescaledVariance t ^ 3) := by ring
  have hdiv_d : -(2 * (d : ℝ) / rescaledVariance t) * E_H2 =
      -(8 / 13 : ℝ) * ((13 * (d : ℝ) / (4 * rescaledVariance t)) * E_H2) := by
    field_simp [hv_ne]; ring
  rw [hdiv13, hdiv_d]
  linarith

/-! ### Sharp and Literal Lemma A.17 (`overall_derivative_bound`) -/

/-- **Sharp Lemma A.17 (, `main.tex`, lines 940, 953)**:
`E_{q_t}[‖s'_r(t, z)‖²] ≤ (10 C_d d² e^{4t}) / (13 (e^{2t}-1)³) -
(5 e^{2t} d) / (4 (e^{2t}-1)) d/dt E_{q_t}[‖s_r‖²] - (10/13) e^{2t} d/dt E_{q_t}[‖∇ s_r‖_F²] -
e^{2t} d/dt E_{q_t}[‖s_r‖⁴]` for all `1 ≤ d` and `0 < t`.
Proved directly from Lemma A.10 and exact time-derivative identities (`(1/91)‖7a + 17b‖² ≥ 0`),
without incurring the Lemma A.16 `20 / 13` fourth-moment constant inflation. -/
theorem integral_norm_rescaledScoreMaterialDeriv_sq_le_sharp {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2 ∂rescaledMarginal pData t ≤
      (10 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * t)) /
          (13 * rescaledVariance t ^ 3) -
        (5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t -
        (10 / 13 : ℝ) * Real.exp (2 * t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2
            ∂rescaledMarginal pData τ) t -
        Real.exp (2 * t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t := by
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    vecLaplacian (rescaledScore pData t)
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)
  let T₀ : ℝ :=
    ∫ z, scalarLaplacian (rescaledDensity pData t) z * ‖rescaledScoreJacobian pData t z‖ ^ 2
  let E_a2 : ℝ := ∫ z, ‖a z‖ ^ 2 ∂rescaledMarginal pData t
  let E_b2 : ℝ := ∫ z, ‖b z‖ ^ 2 ∂rescaledMarginal pData t
  let E_ab : ℝ := ∫ z, ⟪a z, b z⟫ ∂rescaledMarginal pData t
  have ha_int : Integrable (fun z ↦ ‖a z‖ ^ 2) (rescaledMarginal pData t) :=
    (integrable_rescaledScoreMaterialDeriv_terms pData ht).1
  have hb_int : Integrable (fun z ↦ ‖b z‖ ^ 2) (rescaledMarginal pData t) :=
    (integrable_rescaledScoreMaterialDeriv_terms pData ht).2.1
  have hab_int : Integrable (fun z ↦ ⟪a z, b z⟫) (rescaledMarginal pData t) :=
    (integrable_rescaledScoreMaterialDeriv_terms pData ht).2.2.1
  have hmat := integral_norm_rescaledScoreMaterialDeriv_sq pData ht
  have hderiv_J := (hasDerivAt_integral_frob_rescaledScoreJacobian_sq pData ht).deriv
  have hgrad_inner : (∫ z, ⟪a z, gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z⟫
      ∂rescaledMarginal pData t) = 2 * E_ab := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [a, b]
    rw [gradient_norm_rescaledScore_sq pData ht z, real_inner_smul_right]
  have hgrad_norm : (∫ z, ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2
      ∂rescaledMarginal pData t) = 4 * E_b2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [b]
    rw [gradient_norm_rescaledScore_sq pData ht z, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_pow]
    ring
  rw [hgrad_inner, hgrad_norm] at hderiv_J
  have hexp4 : Real.exp (2 * t) * Real.exp (2 * t) = Real.exp (4 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hderiv_J_scaled : -(10 / 13 : ℝ) * Real.exp (2 * t) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t =
      -(10 / 13 : ℝ) * Real.exp (4 * t) * T₀ +
        Real.exp (4 * t) * ((20 / 13 : ℝ) * E_a2 + (60 / 13 : ℝ) * E_ab + (40 / 13 : ℝ) * E_b2) :=
      by
    rw [hderiv_J]
    linear_combination -(10 / 13 : ℝ) * (T₀ - 2 * E_a2 - 6 * E_ab - 4 * E_b2) * hexp4
  have hd4_le := deriv_rescaledScore_pow_four_le pData ht
  have hexp4_pos : 0 < Real.exp (4 * t) := Real.exp_pos (4 * t)
  have hds4_ge : 8 * Real.exp (4 * t) * E_b2 ≤ -Real.exp (2 * t) *
      deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t := by
    have hmul := mul_le_mul_of_nonneg_left hd4_le (Real.exp_pos (2 * t)).le
    have hlhs : Real.exp (2 * t) * (8 * Real.exp (2 * t) * E_b2) = 8 * Real.exp (4 * t) * E_b2 :=
      by linear_combination 8 * E_b2 * hexp4
    linarith
  have hpt_sos : ∀ z, ‖a z‖ ^ 2 + 2 * ⟪a z, b z⟫ + ‖b z‖ ^ 2 ≤
      (20 / 13 : ℝ) * ‖a z‖ ^ 2 + (60 / 13 : ℝ) * ⟪a z, b z⟫ + (144 / 13 : ℝ) * ‖b z‖ ^ 2 :=
      fun z ↦ by
    have hsq : (0 : ℝ) ≤ (1 / 91 : ℝ) * ‖(7 : ℝ) • a z + (17 : ℝ) • b z‖ ^ 2 +
        (628 / 91 : ℝ) * ‖b z‖ ^ 2 := by positivity
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 7),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 17)] at hsq
    linarith
  have hint_sos : E_a2 + 2 * E_ab + E_b2 ≤
      (20 / 13 : ℝ) * E_a2 + (60 / 13 : ℝ) * E_ab + (144 / 13 : ℝ) * E_b2 := by
    have hL12 : Integrable (fun z ↦ ‖a z‖ ^ 2 + 2 * ⟪a z, b z⟫) (rescaledMarginal pData t) :=
      ha_int.add (hab_int.const_mul 2)
    have hL_int : Integrable (fun z ↦ ‖a z‖ ^ 2 + 2 * ⟪a z, b z⟫ + ‖b z‖ ^ 2)
        (rescaledMarginal pData t) := hL12.add hb_int
    have hR1 := ha_int.const_mul (20 / 13 : ℝ)
    have hR2 := hab_int.const_mul (60 / 13 : ℝ)
    have hR3 := hb_int.const_mul (144 / 13 : ℝ)
    have hR12 : Integrable (fun z ↦ (20 / 13 : ℝ) * ‖a z‖ ^ 2 + (60 / 13 : ℝ) * ⟪a z, b z⟫)
        (rescaledMarginal pData t) := hR1.add hR2
    have hR123 : Integrable (fun z ↦
        (20 / 13 : ℝ) * ‖a z‖ ^ 2 + (60 / 13 : ℝ) * ⟪a z, b z⟫ + (144 / 13 : ℝ) * ‖b z‖ ^ 2)
        (rescaledMarginal pData t) := hR12.add hR3
    have hm : ∫ z, ‖a z‖ ^ 2 + 2 * ⟪a z, b z⟫ + ‖b z‖ ^ 2 ∂rescaledMarginal pData t ≤
        ∫ z, (20 / 13 : ℝ) * ‖a z‖ ^ 2 + (60 / 13 : ℝ) * ⟪a z, b z⟫ +
          (144 / 13 : ℝ) * ‖b z‖ ^ 2 ∂rescaledMarginal pData t :=
      integral_mono hL_int hR123 hpt_sos
    have hLeq : ∫ z, ‖a z‖ ^ 2 + 2 * ⟪a z, b z⟫ + ‖b z‖ ^ 2 ∂rescaledMarginal pData t =
        E_a2 + 2 * E_ab + E_b2 := by
      rw [integral_add hL12 hb_int, integral_add ha_int (hab_int.const_mul 2), integral_const_mul]
    have hReq : ∫ z, (20 / 13 : ℝ) * ‖a z‖ ^ 2 + (60 / 13 : ℝ) * ⟪a z, b z⟫ +
          (144 / 13 : ℝ) * ‖b z‖ ^ 2 ∂rescaledMarginal pData t =
        (20 / 13 : ℝ) * E_a2 + (60 / 13 : ℝ) * E_ab + (144 / 13 : ℝ) * E_b2 := by
      rw [integral_add hR12 hR3, integral_add hR1 hR2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    linarith
  have hT₀_le := integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_unified hd pData ht
  have hexp_mul_T0 : (10 / 13 : ℝ) * Real.exp (4 * t) * T₀ ≤
      (10 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * t)) /
          (13 * rescaledVariance t ^ 3) -
        (5 * Real.exp 1 * Real.exp (2 * t) * (d : ℝ)) / (13 * rescaledVariance t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
    have hmul := mul_le_mul_of_nonneg_left hT₀_le
      (by positivity : (0 : ℝ) ≤ (10 / 13 : ℝ) * Real.exp (4 * t))
    have hexp_24 : Real.exp (4 * t) * Real.exp (-2 * t) = Real.exp (2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    refine hmul.trans_eq ?_
    have hv_ne : rescaledVariance t ≠ 0 := (rescaledVariance_pos ht).ne'
    have hd_eq : (10 / 13 : ℝ) * Real.exp (4 * t) *
        (laplacianConstant d * (d : ℝ) ^ 2 / rescaledVariance t ^ 3 -
          Real.exp (-2 * t) * (d : ℝ) * Real.exp 1 / (2 * rescaledVariance t) *
            deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) =
        (10 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * t)) /
            (13 * rescaledVariance t ^ 3) -
          (5 * Real.exp 1 * (Real.exp (4 * t) * Real.exp (-2 * t)) * (d : ℝ)) /
            (13 * rescaledVariance t) *
            deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t := by
      field_simp [hv_ne]
      ring
    rw [hd_eq, hexp_24]
  have hd2_nonpos := deriv_rescaledScore_sq_nonpos pData ht
  have hv_pos : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hcoeff_le : (5 * Real.exp 1 * Real.exp (2 * t) * (d : ℝ)) / (13 * rescaledVariance t) ≤
      (5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t) := by
    have h4e : 4 * Real.exp 1 / 13 ≤ 1 := by linarith [four_mul_exp_one_lt_thirteen]
    calc (5 * Real.exp 1 * Real.exp (2 * t) * (d : ℝ)) / (13 * rescaledVariance t)
        = (4 * Real.exp 1 / 13) * ((5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t)) :=
          by ring
      _ ≤ 1 * ((5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t)) :=
          mul_le_mul_of_nonneg_right h4e (by positivity)
      _ = (5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t) := one_mul _
  have hneg_ds2 : -((5 * Real.exp 1 * Real.exp (2 * t) * (d : ℝ)) / (13 * rescaledVariance t) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) ≤
      -((5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) := by
    have hm := mul_le_mul_of_nonneg_right hcoeff_le (neg_nonneg.mpr hd2_nonpos)
    linarith
  have hmat_eq : ∫ z, ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2 ∂rescaledMarginal pData t =
      Real.exp (4 * t) * (E_a2 + 2 * E_ab + E_b2) := by
    rw [hmat]; dsimp only [E_a2, E_ab, E_b2, a, b]; ring
  rw [hmat_eq]
  have hsos_scaled : Real.exp (4 * t) * (E_a2 + 2 * E_ab + E_b2) ≤
      Real.exp (4 * t) * ((20 / 13 : ℝ) * E_a2 + (60 / 13 : ℝ) * E_ab + (40 / 13 : ℝ) * E_b2) +
        8 * Real.exp (4 * t) * E_b2 := by
    have h1 := mul_le_mul_of_nonneg_left hint_sos hexp4_pos.le
    linarith
  linarith

/-- **Literal Lemma A.17 (, `main.tex`, line 940)**:
verbatim inequality matching line 940 of `main.tex` for every `1 ≤ d` and `0 < t`. -/
theorem integral_norm_rescaledScoreMaterialDeriv_sq_le {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScoreMaterialDeriv pData t z‖ ^ 2 ∂rescaledMarginal pData t ≤
      (40 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * t)) /
          (13 * rescaledVariance t ^ 3) -
        (5 * Real.exp (2 * t) * (d : ℝ) * Real.exp 1) / (4 * rescaledVariance t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t -
        (10 / 13 : ℝ) * Real.exp (2 * t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2
            ∂rescaledMarginal pData τ) t -
        Real.exp (2 * t) *
          deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t := by
  have hsharp := integral_norm_rescaledScoreMaterialDeriv_sq_le_sharp hd pData ht
  have hv_pos : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hCd_pos : 0 < laplacianConstant d := laplacianConstant_pos hd
  have hterm1 : (10 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * t)) /
      (13 * rescaledVariance t ^ 3) ≤
      (40 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * t)) /
        (13 * rescaledVariance t ^ 3) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpos : 0 ≤ laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * t) := by positivity
    nlinarith
  have hd2_nonpos := deriv_rescaledScore_sq_nonpos pData ht
  have h1e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hcoeff : (5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t) ≤
      (5 * Real.exp (2 * t) * (d : ℝ) * Real.exp 1) / (4 * rescaledVariance t) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpos : 0 ≤ 5 * Real.exp (2 * t) * (d : ℝ) := by positivity
    nlinarith
  have hterm2 : -((5 * Real.exp (2 * t) * (d : ℝ)) / (4 * rescaledVariance t) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) ≤
      -((5 * Real.exp (2 * t) * (d : ℝ) * Real.exp 1) / (4 * rescaledVariance t) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t) := by
    have hm := mul_le_mul_of_nonneg_right hcoeff (neg_nonneg.mpr hd2_nonpos)
    linarith
  linarith

end Papers.arxiv_2508_16306

end
