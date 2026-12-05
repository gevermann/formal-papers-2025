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


public import Papers.arxiv_2508_16306.PosteriorTweedie

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian and Score Moment Bounds and Integration by Parts (`arXiv:2508.16306v1`)

This module establishes the chi-squared / standard Gaussian moment bounds (`Lemma A.7`), the
rescaled score and Jacobian moment bounds (`Lemma A.8`), the sharp combined Jacobian–quartic
moment bound, and Gaussian-smoothed integration-by-parts identities under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.frobenius_norm_outer_self`,
  `Papers.arxiv_2508_16306.integral_norm_rpow_two_mul_stdGaussian_le`,
  `Papers.arxiv_2508_16306.integral_frob_outer_rpow_stdGaussian_le`: `Lemma A.7` Gaussian and
  chi-squared moment bounds.
* `Papers.arxiv_2508_16306.integral_norm_rescaledScore_sq_le`,
  `Papers.arxiv_2508_16306.integral_norm_rescaledScore_rpow_le`,
  `Papers.arxiv_2508_16306.integral_frob_rescaledScoreJacobian_sq_le_two_mul`,
  `Papers.arxiv_2508_16306.combined_integral_frob_rescaledScoreJacobian_sq_add_pow_four_le`:
  `Lemma A.8` and sharp fourth-moment / Jacobian bounds.
* `Papers.arxiv_2508_16306.integral_coordDeriv_eq_zero`,
  `Papers.arxiv_2508_16306.integral_rescaledDensity_coordDeriv_eq_neg`,
  `Papers.arxiv_2508_16306.integral_sum_coordDeriv_rescaledDensity_mul_eq_zero`: reusable
  Gaussian-smoothed integration-by-parts identities.

## Source correspondence

* `main.tex`, Lemma A.7 (, lines 605–626)
  and Lemma A.8 (, lines 628–657).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Section 4: Gaussian & Score Moment Bounds (`Lemma A.7` and `Lemma A.8`) -/

/-- Frobenius norm of a rank-1 outer product `η ηᵀ` equals `‖η‖^2`. -/
theorem frobenius_norm_outer_self {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.of (fun i j : Fin d ↦ η i * η j)‖ = ‖η‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, ‖Matrix.of (fun a b ↦ η a * η b) i j‖ ^ (2 : ℝ)) =
      (‖η‖ ^ 2) ^ (2 : ℝ) := by
    have hnsq : ‖η‖ ^ 2 = ∑ i : Fin d, (η i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    simp_rw [Real.rpow_two]
    simp only [Matrix.of_apply, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum, ← Finset.sum_mul, ← hnsq]
    ring
  rw [hsum, ← Real.rpow_mul (sq_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]

private theorem gamma_add_le_rpow_mul_gamma {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) :
    Real.Gamma (x + p) ≤ (x + p) ^ p * Real.Gamma x := by
  let k : ℕ := ⌊p⌋₊
  let θ : ℝ := p - k
  have hk_le : (k : ℝ) ≤ p := Nat.floor_le hp
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hk_le
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one p]
  have hfrac : Real.Gamma (x + θ) ≤ x ^ θ * Real.Gamma x := by
    have hconv := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr (by linarith : 0 < x + 1))
      (sub_nonneg.mpr hθ1) hθ0 (by ring)
    simp only [Function.comp_apply, smul_eq_mul,
      show (1 - θ) * x + θ * (x + 1) = x + θ by ring] at hconv
    rw [Real.Gamma_add_one hx.ne',
      Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hconv
    have hrhs : (1 - θ) * Real.log (Real.Gamma x) +
        θ * (Real.log x + Real.log (Real.Gamma x)) =
        Real.log (x ^ θ * Real.Gamma x) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hx θ).ne' (Real.Gamma_pos_of_pos hx).ne',
        Real.log_rpow hx]
      ring
    rw [hrhs, Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos hx θ) (Real.Gamma_pos_of_pos hx))] at hconv
    exact hconv
  have hstep : ∀ m : ℕ, ∀ a : ℝ, 0 < a →
      Real.Gamma (a + m) = (∏ j ∈ Finset.range m, (a + j)) * Real.Gamma a := by
    intro m
    induction m with
    | zero => intro a _; simp
    | succ m ih =>
      intro a ha
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih a ha,
        Finset.prod_range_succ]
      ring
  have hdecomp : x + p = (x + θ) + k := by simp [θ]; ring
  conv_lhs => rw [hdecomp]
  rw [hstep k (x + θ) (by linarith)]
  have hprod_le : (∏ j ∈ Finset.range k, (x + θ + j)) ≤ (x + p) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    have hgen : ∀ m ≤ k, ∏ j ∈ Finset.range m, (x + θ + j) ≤ (x + p) ^ m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, pow_succ]
        refine mul_le_mul (ih (Nat.le_of_succ_le hm)) ?_ (by positivity) (by positivity)
        have hmk : (m : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt hm)
        dsimp only [θ]; linarith
    exact hgen k le_rfl
  have hx_le : x ^ θ ≤ (x + p) ^ θ := Real.rpow_le_rpow hx.le (by linarith) hθ0
  calc
    (∏ j ∈ Finset.range k, (x + θ + j)) * Real.Gamma (x + θ)
      ≤ (x + p) ^ (k : ℝ) * ((x + p) ^ θ * Real.Gamma x) :=
        mul_le_mul hprod_le
          (hfrac.trans (mul_le_mul_of_nonneg_right hx_le (Real.Gamma_pos_of_pos hx).le))
          (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
    _ = (x + p) ^ p * Real.Gamma x := by
        rw [← mul_assoc, ← Real.rpow_add (by linarith), show (k : ℝ) + θ = p by simp [θ]]

/-- Integrability of `η ↦ ‖η‖ ^ r` under `stdGaussian` for all `0 ≤ r`. -/
theorem integrable_norm_rpow_stdGaussian {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖η‖ ^ r)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hconst : (fun η : EuclideanSpace ℝ (Fin 0) ↦ ‖η‖ ^ r) = fun _ ↦ (0 : ℝ) ^ r := by
      ext η; simp [Subsingleton.elim η 0]
    rw [hconst]; exact integrable_const _
  · have hmap := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d))
    rw [finrank_euclideanSpace_fin] at hmap
    have hchi : Integrable (fun x : ℝ ↦ x ^ (r / 2))
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
      rw [TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff (Nat.cast_pos.mpr hd_pos)]
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      linarith
    rw [← hmap, integrable_map_measure hchi.aestronglyMeasurable (by fun_prop)] at hchi
    refine hchi.congr (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η)]
    congr 1; ring

private theorem integral_norm_rpow_two_mul_stdGaussian_eq {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : 0 ≤ p) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * p) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      2 ^ p * Real.Gamma ((d : ℝ) / 2 + p) / Real.Gamma ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hmap := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at hmap
  have hchi := TauCeti.Probability.integral_rpow_chiSquaredMeasure (k := (d : ℝ)) (q := p)
    hd_pos (by linarith)
  have hchi_int : Integrable (fun x : ℝ ↦ x ^ p)
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
    (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos p).mpr (by linarith)
  rw [← hmap] at hchi_int
  rw [← hmap, integral_map (by fun_prop) hchi_int.aestronglyMeasurable] at hchi
  rw [← hchi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η), Nat.cast_ofNat]

/-- Exact second moment `E_{η ~ N(0, I_d)}[‖η‖^2] = d`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]
  · have h := integral_norm_rpow_two_mul_stdGaussian_eq (d := d) hd_pos (p := 1) zero_le_one
    have hd2 : ((d : ℝ) / 2) ≠ 0 := by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos; positivity
    have hgamma_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [mul_one, Real.rpow_one, Real.Gamma_add_one hd2] at h
    have h2 : (∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ 2 ∂stdGaussian _) =
        ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 : ℝ) ∂stdGaussian _ :=
      integral_congr_ae (Filter.Eventually.of_forall fun η ↦ (Real.rpow_two ‖η‖).symm)
    rw [h2, h]; field_simp

/-- Exact fourth moment `E_{η ~ N(0, I_d)}[‖η‖^4] = d (d + 2)`. -/
theorem integral_norm_pow_four_stdGaussian (d : ℕ) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) * ((d : ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]
  · have h := integral_norm_rpow_two_mul_stdGaussian_eq (d := d) hd_pos (p := 2) (by positivity)
    have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hgamma_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hg2 : Real.Gamma ((d : ℝ) / 2 + 2) =
        ((d : ℝ) / 2 + 1) * ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
      rw [show (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 by ring,
        Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity), mul_assoc]
    have h4 : (∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ 4 ∂stdGaussian _) =
        ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * (2 : ℝ)) ∂stdGaussian _ :=
      integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
        dsimp only
        rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast])
    rw [h4, h, hg2, Real.rpow_two]; field_simp

/-- **Lemma A.7** (, `main.tex`, lines 605–626): standard Gaussian moment
bound `E_{η ~ N(0, I_d)}[‖η‖^{2p}] ≤ (d + 2p)^p` for `1 ≤ d` and `0 ≤ p`. -/
theorem integral_norm_rpow_two_mul_stdGaussian_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) :
    ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * p) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ((d : ℝ) + 2 * p) ^ p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hg_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [integral_norm_rpow_two_mul_stdGaussian_eq hd hp, div_le_iff₀ hg_pos]
  calc
    (2 : ℝ) ^ p * Real.Gamma ((d : ℝ) / 2 + p)
      ≤ (2 : ℝ) ^ p * (((d : ℝ) / 2 + p) ^ p * Real.Gamma ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (gamma_add_le_rpow_mul_gamma (by positivity) hp) (by positivity)
    _ = ((d : ℝ) + 2 * p) ^ p * Real.Gamma ((d : ℝ) / 2) := by
        rw [← mul_assoc, ← Real.mul_rpow zero_le_two (by positivity)]
        congr 2; ring

/-- Frobenius-norm form of **Lemma A.7**:
`E[‖η ηᵀ‖_F^p] = E[‖η‖^{2p}] ≤ (d + 2p)^p`. -/
theorem integral_frob_outer_rpow_stdGaussian_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) :
    ∫ η : EuclideanSpace ℝ (Fin d),
      ‖Matrix.of (fun i j : Fin d ↦ η i * η j)‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ((d : ℝ) + 2 * p) ^ p := by
  have heq : (∫ η : EuclideanSpace ℝ (Fin d),
      ‖Matrix.of (fun i j : Fin d ↦ η i * η j)‖ ^ p ∂stdGaussian _) =
      ∫ η : EuclideanSpace ℝ (Fin d), ‖η‖ ^ (2 * p) ∂stdGaussian _ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [frobenius_norm_outer_self, ← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η),
      Nat.cast_ofNat]
  rw [heq]
  exact integral_norm_rpow_two_mul_stdGaussian_le hd hp

private theorem norm_rescaledScore_rpow_le_posterior {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 1 ≤ p) (z : EuclideanSpace ℝ (Fin d)) :
    ‖rescaledScore pData t z‖ ^ p ≤
      (rescaledVariance t) ^ (-p / 2) *
        ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ p ∂posteriorMeasure pData t z := by
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht z
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hsv : 0 < Real.sqrt (rescaledVariance t) := Real.sqrt_pos.mpr hv
  have hint_norm : Integrable (fun y ↦ ‖(rescaledVariance t)⁻¹ • (y - z)‖)
      (posteriorMeasure pData t z) :=
    integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
      (C := (rescaledVariance t)⁻¹) (N := 1) (inv_nonneg.mpr hv.le) fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv.le), pow_one]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hv.le)
  have hint_rpow : Integrable (fun y ↦ ‖(rescaledVariance t)⁻¹ • (y - z)‖ ^ p)
      (posteriorMeasure pData t z) := by
    let N : ℕ := ⌈p⌉₊
    refine integrable_posteriorMeasure_of_poly_growth pData ht z
      ((continuous_norm.comp (by fun_prop)).rpow_const fun _ ↦ Or.inr (by linarith))
      (C := (rescaledVariance t)⁻¹ ^ p) (N := N) (by positivity) fun y ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
      Real.mul_rpow (inv_nonneg.mpr hv.le) (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖y - z‖ ^ p ≤ (1 + ‖y - z‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)
      _ ≤ (1 + ‖y - z‖) ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (y - z)]) (Nat.le_ceil p)
      _ = (1 + ‖y - z‖) ^ N := Real.rpow_natCast _ N
  have hnorm_le : ‖rescaledScore pData t z‖ ≤
      ∫ y, ‖(rescaledVariance t)⁻¹ • (y - z)‖ ∂posteriorMeasure pData t z := by
    rw [rescaledScore_eq_posterior_expectation pData ht z]
    exact norm_integral_le_integral_norm _
  have hjensen := (convexOn_rpow hp).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
    isClosed_Ici (Filter.Eventually.of_forall fun y ↦ norm_nonneg _) hint_norm hint_rpow
  refine (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)).trans (hjensen.trans_eq ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hsv.le),
    Real.mul_rpow (inv_nonneg.mpr hv.le) (norm_nonneg _),
    Real.mul_rpow (inv_nonneg.mpr hsv.le) (norm_nonneg _), ← mul_assoc]
  congr 1
  rw [Real.inv_rpow hv.le, Real.inv_rpow hsv.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hv.le, ← Real.rpow_neg hv.le, ← Real.rpow_neg hv.le,
    ← Real.rpow_add hv]
  congr 1; ring

private theorem integrable_posterior_standardized_sub_norm_rpow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z ↦
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ p ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) := by
  let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (q.1 - q.2)
  have hmap_ker : Measurable (fun z ↦
      (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) := by
    have hfn : (fun z ↦ (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) =
        fun z ↦ ((posteriorMeasure pData t z).map (fun y ↦ (y, z))).map ψ := by
      ext z s _; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hfn]
    exact (Measure.measurable_map ψ (by fun_prop)).comp (measurable_posteriorMeasure_pair pData ht)
  have hstd := integrable_norm_rpow_stdGaussian (d := d) hp
  rw [← bind_posteriorMeasure_map_sub_eq_stdGaussian pData ht] at hstd
  have hbind := (Measure.integrable_bind_iff hmap_ker hstd.aestronglyMeasurable).mp hstd
  refine hbind.2.congr ?_
  filter_upwards [hbind.1] with z hz
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact integral_map (by fun_prop) hz.aestronglyMeasurable

private theorem integrable_posterior_standardized_sub_norm_pow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun z ↦
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ k ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) := by
  refine (integrable_posterior_standardized_sub_norm_rpow pData ht (p := k)
    (Nat.cast_nonneg k)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ Real.rpow_natCast _ k)

private theorem integrable_norm_rescaledScore_rpow_of_one_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp1 : 1 ≤ p) :
    Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ p) (rescaledMarginal pData t) := by
  have hp : 0 ≤ p := by linarith
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖rescaledScore pData t z‖ ^ p)
      (rescaledMarginal pData t) :=
    ((continuous_norm.comp (contDiff_rescaledScore pData ht).continuous).rpow_const
      fun _ ↦ Or.inr hp).aestronglyMeasurable
  have hdom : Integrable (fun z ↦ (rescaledVariance t) ^ (-p / 2) *
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ p ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) :=
    (integrable_posterior_standardized_sub_norm_rpow pData ht hp).const_mul _
  exact hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_rescaledScore_rpow_le_posterior pData ht hp1 z)

/-- Integrability of `z ↦ ‖rescaledScore pData t z‖ ^ p` under `rescaledMarginal pData t` for
`0 ≤ p` and `0 < t`. -/
theorem integrable_norm_rescaledScore_rpow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ p) (rescaledMarginal pData t) := by
  by_cases hp1 : 1 ≤ p
  · exact integrable_norm_rescaledScore_rpow_of_one_le pData ht hp1
  · push Not at hp1
    have hmeas : AEStronglyMeasurable (fun z ↦ ‖rescaledScore pData t z‖ ^ p)
        (rescaledMarginal pData t) :=
      ((continuous_norm.comp (contDiff_rescaledScore pData ht).continuous).rpow_const
        fun _ ↦ Or.inr hp).aestronglyMeasurable
    have h1 := integrable_norm_rescaledScore_rpow_of_one_le pData ht (p := 1) le_rfl
    refine ((integrable_const (1 : ℝ)).add h1).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_one]
    by_cases hle : ‖rescaledScore pData t z‖ ≤ 1
    · rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp [norm_nonneg]
      · have : ‖rescaledScore pData t z‖ ^ p ≤ 1 ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le
        linarith [Real.one_rpow p, norm_nonneg (rescaledScore pData t z)]
    · push Not at hle
      have : ‖rescaledScore pData t z‖ ^ p ≤ ‖rescaledScore pData t z‖ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hle.le hp1.le
      rw [Real.rpow_one] at this; linarith

/-- **Lemma A.8 (`p = 2`)** (, `main.tex`, line 632):
`E_{q_t}[‖s_r(t, z)‖^2] ≤ d / (e^{2t} - 1)`. -/
theorem integral_norm_rescaledScore_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScore pData t z‖ ^ 2 ∂rescaledMarginal pData t ≤
      (d : ℝ) / rescaledVariance t := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hle_pt : ∀ z, ‖rescaledScore pData t z‖ ^ 2 ≤
      (rescaledVariance t)⁻¹ *
        ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 2 ∂posteriorMeasure pData t z := by
    intro z
    have h := norm_rescaledScore_rpow_le_posterior pData ht (p := 2) (by norm_num) z
    simp only [Real.rpow_two, show (-2 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one] at h
    exact h
  have hstd_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖η‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [Real.rpow_two] using integrable_norm_rpow_stdGaussian (d := d) (r := 2) (by positivity)
  have hrhs_eq : (∫ z, (rescaledVariance t)⁻¹ *
      (∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 2 ∂posteriorMeasure pData t z)
      ∂rescaledMarginal pData t) = (d : ℝ) / rescaledVariance t := by
    rw [integral_const_mul, integral_posteriorMeasure_standardized_sub pData ht hstd_int,
      integral_norm_sq_stdGaussian, inv_mul_eq_div]
  have hint_lhs : Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ 2)
      (rescaledMarginal pData t) := by
    simpa [Real.rpow_two] using integrable_norm_rescaledScore_rpow pData ht (p := 2) (by positivity)
  have hint_rhs : Integrable (fun z ↦ (rescaledVariance t)⁻¹ *
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 2 ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) :=
    (integrable_posterior_standardized_sub_norm_pow pData ht 2).const_mul _
  exact (integral_mono hint_lhs hint_rhs hle_pt).trans_eq hrhs_eq

/-- **Lemma A.8 (general `p`)** (, `main.tex`, line 632):
`E_{q_t}[‖s_r(t, z)‖^p] ≤ (d + p)^{p/2} / (e^{2t} - 1)^{p/2}` for `1 ≤ d`, `0 ≤ p`, and `0 < t`. -/
theorem integral_norm_rescaledScore_rpow_le {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p) :
    ∫ z, ‖rescaledScore pData t z‖ ^ p ∂rescaledMarginal pData t ≤
      ((d : ℝ) + p) ^ (p / 2) / (rescaledVariance t) ^ (p / 2) := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  by_cases hp1 : 1 ≤ p
  · have hstd_int := integrable_norm_rpow_stdGaussian (d := d) hp
    have hint_rhs : Integrable (fun z ↦ (rescaledVariance t) ^ (-p / 2) *
        ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ p ∂posteriorMeasure pData t z)
        (rescaledMarginal pData t) :=
      (integrable_posterior_standardized_sub_norm_rpow pData ht hp).const_mul _
    calc
      ∫ z, ‖rescaledScore pData t z‖ ^ p ∂rescaledMarginal pData t
        ≤ ∫ z, (rescaledVariance t) ^ (-p / 2) *
            (∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ p
              ∂posteriorMeasure pData t z) ∂rescaledMarginal pData t :=
          integral_mono (integrable_norm_rescaledScore_rpow pData ht hp) hint_rhs
            (norm_rescaledScore_rpow_le_posterior pData ht hp1)
      _ = (rescaledVariance t) ^ (-p / 2) *
            ∫ η, ‖η‖ ^ (2 * (p / 2)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
          rw [integral_const_mul, integral_posteriorMeasure_standardized_sub pData ht hstd_int]
          congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by ring_nf)
      _ ≤ (rescaledVariance t) ^ (-p / 2) * ((d : ℝ) + 2 * (p / 2)) ^ (p / 2) :=
          mul_le_mul_of_nonneg_left
            (integral_norm_rpow_two_mul_stdGaussian_le hd (by positivity)) (by positivity)
      _ = ((d : ℝ) + p) ^ (p / 2) / (rescaledVariance t) ^ (p / 2) := by
          rw [neg_div, Real.rpow_neg hv.le, inv_mul_eq_div, show 2 * (p / 2) = p by ring]
  · push Not at hp1
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    · -- Concave / Hölder reduction to `p = 2` via `ConvexOn.map_integral_le` with `q = 2 / p > 1`.
      let q : ℝ := 2 / p
      have hq1 : 1 ≤ q := by rw [le_div_iff₀ hp_pos]; linarith
      have hint_p := integrable_norm_rescaledScore_rpow pData ht hp
      have hint_2 : Integrable ((fun r : ℝ ↦ r ^ q) ∘ fun z ↦ ‖rescaledScore pData t z‖ ^ p)
          (rescaledMarginal pData t) := by
        refine (by simpa [Real.rpow_two] using
          integrable_norm_rescaledScore_rpow pData ht (p := 2) (by positivity) :
          Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ 2) _).congr
          (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_mul (norm_nonneg _), show p * q = (2 : ℕ) by dsimp [q]; field_simp,
          Real.rpow_natCast]
      have hj := (convexOn_rpow hq1).map_integral_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)) isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_Ici.mpr (by positivity)) hint_p hint_2
      have h_int_nn : 0 ≤ ∫ z, ‖rescaledScore pData t z‖ ^ p ∂rescaledMarginal pData t :=
        integral_nonneg fun _ ↦ by positivity
      have hrhs_2 : (∫ z, ((fun r : ℝ ↦ r ^ q) (‖rescaledScore pData t z‖ ^ p))
          ∂rescaledMarginal pData t) ≤ (d : ℝ) / rescaledVariance t := by
        refine (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).le.trans
          (integral_norm_rescaledScore_sq_le pData ht)
        dsimp only
        rw [← Real.rpow_mul (norm_nonneg _),
          show p * q = (2 : ℕ) by dsimp [q]; field_simp, Real.rpow_natCast]
      have hpow := Real.rpow_le_rpow (by positivity) (hj.trans hrhs_2) (by positivity : 0 ≤ p / 2)
      rw [← Real.rpow_mul h_int_nn, show q * (p / 2) = 1 by dsimp [q]; field_simp,
        Real.rpow_one, Real.div_rpow (Nat.cast_nonneg d) hv.le] at hpow
      refine hpow.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact Real.rpow_le_rpow (Nat.cast_nonneg d) (by linarith) (by positivity)

/-- Sharp `p = 4` score bound: `E_{q_t}[‖s_r(t, z)‖^4] ≤ d (d + 2) / (e^{2t} - 1)^2`. -/
theorem integral_norm_rescaledScore_pow_four_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t ≤
      ((d : ℝ) * (d + 2)) / (rescaledVariance t) ^ 2 := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hle_pt : ∀ z, ‖rescaledScore pData t z‖ ^ 4 ≤
      (rescaledVariance t)⁻¹ ^ 2 *
        ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 4 ∂posteriorMeasure pData t z := by
    intro z
    have h := norm_rescaledScore_rpow_le_posterior pData ht (p := 4) (by norm_num) z
    have h4 : ∀ a : ℝ, 0 ≤ a → a ^ (4 : ℝ) = a ^ (4 : ℕ) := fun a _ ↦
      by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4 _ (norm_nonneg _), show (-4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hv.le, Real.rpow_natCast, ← inv_pow] at h
    refine h.trans_eq (congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
    exact h4 _ (norm_nonneg _)
  have hstd_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖η‖ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine (integrable_norm_rpow_stdGaussian (d := d) (r := 4) (by positivity)).congr
      (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint_lhs :
      Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ 4) (rescaledMarginal pData t) := by
    refine (integrable_norm_rescaledScore_rpow pData ht (p := 4) (by positivity)).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint_rhs : Integrable (fun z ↦ (rescaledVariance t)⁻¹ ^ 2 *
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 4 ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) :=
    (integrable_posterior_standardized_sub_norm_pow pData ht 4).const_mul _
  refine (integral_mono hint_lhs hint_rhs hle_pt).trans_eq ?_
  rw [integral_const_mul, integral_posteriorMeasure_standardized_sub pData ht hstd_int,
    integral_norm_pow_four_stdGaussian, inv_pow, div_eq_inv_mul, mul_comm]

/-- Relaxed `p = 4` score bound `(2 d^2 + 4 d) / (e^{2t} - 1)^2` matching the paper's algebra. -/
theorem integral_norm_rescaledScore_pow_four_le_two_mul {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t ≤
      (2 * (d : ℝ) ^ 2 + 4 * d) / (rescaledVariance t) ^ 2 := by
  refine (integral_norm_rescaledScore_pow_four_le pData ht).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

private theorem frob_rescaledScoreJacobian_sq_add_norm_pow_four_le_posterior {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    ‖rescaledScoreJacobian pData t z‖ ^ 2 + ‖rescaledScore pData t z‖ ^ 4 ≤
      (rescaledVariance t)⁻¹ ^ 2 *
        (∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 4 ∂posteriorMeasure pData t z) +
      (d : ℝ) / (rescaledVariance t) ^ 2 := by
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht z
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  let v := rescaledVariance t
  let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ v⁻¹ • (y - z)
  let V := TauCeti.covMatrix ((posteriorMeasure pData t z).map U)
  let s := rescaledScore pData t z
  have hU_memLp : ∀ k : Fin d, MemLp (fun y ↦ U y k) 2 (posteriorMeasure pData t z) := fun k ↦ by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun y ↦ U y k).aestronglyMeasurable).mpr ?_
    refine integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
      (C := v⁻¹ ^ 2) (N := 2) (sq_nonneg _) fun y ↦ ?_
    simp only [U, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_pow]
    have hk : |y k - z k| ≤ 1 + ‖y - z‖ := by
      have hpk := PiLp.norm_apply_le (y - z) k
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at hpk
      linarith
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le), mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hk 2) (sq_nonneg _)
  have hU_mean : ∀ k : Fin d, (∫ y, U y k ∂posteriorMeasure pData t z) = s k := fun k ↦ by
    have hint_U : Integrable U (posteriorMeasure pData t z) :=
      integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
        (C := v⁻¹) (N := 1) (inv_nonneg.mpr hv.le) fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), pow_one]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hv.le)
    change _ = rescaledScore pData t z k
    rw [rescaledScore_eq_posterior_expectation pData ht z]
    simpa [EuclideanSpace.proj, U, v] using
      ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hint_U
  have hV_entry : ∀ i j : Fin d,
      V i j = (∫ y, U y i * U y j ∂posteriorMeasure pData t z) - s i * s j := fun i j ↦ by
    rw [show V i j = cov[fun u : EuclideanSpace ℝ (Fin d) ↦ u i, fun u ↦ u j;
        (posteriorMeasure pData t z).map U] from TauCeti.covMatrix_apply _ i j,
      ProbabilityTheory.covariance_map
        (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i).aestronglyMeasurable
        (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u j).aestronglyMeasurable
        (by fun_prop : Measurable U).aemeasurable]
    dsimp only [Function.comp_def]
    rw [ProbabilityTheory.covariance_eq_sub (hU_memLp i) (hU_memLp j)]
    simp only [Pi.mul_apply, hU_mean i, hU_mean j]
  have hfrob_sq : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
    intro A
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  -- Nonnegativity of posterior variance trace and quadratic form `sᵀ V s`.
  have hV_diag_nn : ∀ i : Fin d, 0 ≤ V i i := fun i ↦ by
    have hvar : V i i = Var[fun y ↦ U y i; posteriorMeasure pData t z] := by
      rw [show V i i = cov[fun u : EuclideanSpace ℝ (Fin d) ↦ u i, fun u ↦ u i;
          (posteriorMeasure pData t z).map U] from TauCeti.covMatrix_apply _ i i,
        ProbabilityTheory.covariance_map
          (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i).aestronglyMeasurable
          (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i).aestronglyMeasurable
          (by fun_prop : Measurable U).aemeasurable]
      dsimp only [Function.comp_def]
      rw [ProbabilityTheory.covariance_self (hU_memLp i).aestronglyMeasurable.aemeasurable]
    rw [hvar]; exact ProbabilityTheory.variance_nonneg _ _
  have hV_quad_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, s i * V i j * s j := by
    have hlin_memLp : MemLp (fun y ↦ ∑ i : Fin d, s i * U y i) 2 (posteriorMeasure pData t z) :=
      memLp_finsetSum Finset.univ fun i _ ↦ (hU_memLp i).const_mul (s i)
    have hvar_lin : 0 ≤ Var[fun y ↦ ∑ i : Fin d, s i * U y i; posteriorMeasure pData t z] :=
      ProbabilityTheory.variance_nonneg _ _
    rw [← ProbabilityTheory.covariance_self hlin_memLp.aestronglyMeasurable.aemeasurable,
      ProbabilityTheory.covariance_eq_sub hlin_memLp hlin_memLp] at hvar_lin
    have hmean_lin : (∫ y, (∑ i : Fin d, s i * U y i) ∂posteriorMeasure pData t z) =
        ∑ i : Fin d, s i * s i := by
      rw [integral_finsetSum _ fun i _ ↦ (hU_memLp i).integrable one_le_two |>.const_mul (s i)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hU_mean i]
    have hsq_lin : (∫ y, ((fun y ↦ ∑ i : Fin d, s i * U y i) *
        (fun y ↦ ∑ j : Fin d, s j * U y j)) y ∂posteriorMeasure pData t z) =
        ∑ i : Fin d, ∑ j : Fin d, s i * s j * ∫ y, U y i * U y j ∂posteriorMeasure pData t z := by
      simp only [Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
        have hmul := (hU_memLp i).integrable_mul (hU_memLp j)
        simpa [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hmul.const_mul (s i * s j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ by
        have hmul := (hU_memLp i).integrable_mul (hU_memLp j)
        simpa [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hmul.const_mul (s i * s j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq_ij : (fun y ↦ s j * U y j * (s i * U y i)) =
          fun y ↦ (s i * s j) * (U y i * U y j) := by ext y; ring
      rw [heq_ij, integral_const_mul]
    rw [hsq_lin, hmean_lin] at hvar_lin
    have hident : (∑ i : Fin d, ∑ j : Fin d, s i * V i j * s j) =
        (∑ i : Fin d, ∑ j : Fin d, s i * s j * ∫ y, U y i * U y j ∂posteriorMeasure pData t z) -
          (∑ i : Fin d, s i * s i) * (∑ j : Fin d, s j * s j) := by
      simp only [hV_entry, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  -- Step 1: `‖J‖^2 ≤ ‖V‖^2 + d / v^2`.
  have hJ_le : ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤ ‖V‖ ^ 2 + (d : ℝ) / v ^ 2 := by
    rw [rescaledScoreJacobian_eq_posterior_covMatrix_sub pData ht z, hfrob_sq, hfrob_sq]
    have hexp_sum : (∑ i : Fin d, ∑ j : Fin d,
        ((V - v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2) =
        (∑ i : Fin d, ∑ j : Fin d, (V i j) ^ 2) - 2 * v⁻¹ * (∑ i : Fin d, V i i) +
          (d : ℝ) / v ^ 2 := by
      have hterm : ∀ i : Fin d, (∑ j : Fin d,
          (V i j - v⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2) =
          (∑ j : Fin d, (V i j) ^ 2) - 2 * v⁻¹ * V i i + v⁻¹ ^ 2 := fun i ↦ by
        have hsub : ∀ j : Fin d, (V i j - v⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 =
            (V i j) ^ 2 + (if i = j then -2 * v⁻¹ * V i i + v⁻¹ ^ 2 else 0) := fun j ↦ by
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hexp_sum]
    have htr_nn : 0 ≤ ∑ i : Fin d, V i i := Finset.sum_nonneg fun i _ ↦ hV_diag_nn i
    have : 0 ≤ 2 * v⁻¹ * ∑ i : Fin d, V i i := by positivity
    linarith
  -- Step 2: `‖V‖^2 + ‖s‖^4 ≤ ∑_{i,j} (E[U_i U_j])^2`.
  have hs4_eq : ‖s‖ ^ 4 = ∑ i : Fin d, ∑ j : Fin d, (s i * s j) ^ 2 := by
    have hs2 : ‖s‖ ^ 2 = ∑ i : Fin d, (s i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    calc ‖s‖ ^ 4 = (‖s‖ ^ 2) * (‖s‖ ^ 2) := by ring
      _ = ∑ i : Fin d, ∑ j : Fin d, (s i * s j) ^ 2 := by
          rw [hs2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hM_id : (∑ i : Fin d, ∑ j : Fin d, (∫ y, U y i * U y j ∂posteriorMeasure pData t z) ^ 2) =
      ‖V‖ ^ 2 + 2 * (∑ i : Fin d, ∑ j : Fin d, s i * V i j * s j) + ‖s‖ ^ 4 := by
    rw [hfrob_sq, hs4_eq]
    have hpt : ∀ i j : Fin d, (∫ y, U y i * U y j ∂posteriorMeasure pData t z) ^ 2 =
        (V i j) ^ 2 + 2 * (s i * V i j * s j) + (s i * s j) ^ 2 := fun i j ↦ by
      have hvij := hV_entry i j; rw [hvij]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Step 3: By Jensen on `(i, j)`, `∑_{i,j} (E[U_i U_j])^2 ≤ E[‖U‖^4]`.
  have hM_le : (∑ i : Fin d, ∑ j : Fin d, (∫ y, U y i * U y j ∂posteriorMeasure pData t z) ^ 2) ≤
      v⁻¹ ^ 2 * ∫ y, ‖(Real.sqrt v)⁻¹ • (y - z)‖ ^ 4 ∂posteriorMeasure pData t z := by
    have hint_sq_all : ∀ i j : Fin d,
        Integrable (fun y ↦ (U y i * U y j) ^ 2) (posteriorMeasure pData t z) := fun i j ↦ by
      refine integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
        (C := v⁻¹ ^ 4) (N := 4) (by positivity) fun y ↦ ?_
      simp only [Real.norm_of_nonneg (sq_nonneg _), U, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      have hi : |y i - z i| ≤ 1 + ‖y - z‖ := by
        have hpi := PiLp.norm_apply_le (y - z) i
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at hpi
        linarith
      have hj : |y j - z j| ≤ 1 + ‖y - z‖ := by
        have hpj := PiLp.norm_apply_le (y - z) j
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at hpj
        linarith
      calc
        (v⁻¹ * (y i - z i) * (v⁻¹ * (y j - z j))) ^ 2
          = v⁻¹ ^ 4 * (|y i - z i| ^ 2 * |y j - z j| ^ 2) := by rw [sq_abs, sq_abs]; ring
        _ ≤ v⁻¹ ^ 4 * ((1 + ‖y - z‖) ^ 2 * (1 + ‖y - z‖) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi 2)
                (pow_le_pow_left₀ (abs_nonneg _) hj 2) (sq_nonneg _) (sq_nonneg _))
              (by positivity)
        _ = v⁻¹ ^ 4 * (1 + ‖y - z‖) ^ 4 := by ring
    have hij_le : ∀ i j : Fin d, (∫ y, U y i * U y j ∂posteriorMeasure pData t z) ^ 2 ≤
        ∫ y, (U y i * U y j) ^ 2 ∂posteriorMeasure pData t z := fun i j ↦ by
      have hint_ij : Integrable (fun y ↦ U y i * U y j) (posteriorMeasure pData t z) :=
        (hU_memLp i).integrable_mul (hU_memLp j)
      have hconv_sq : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) :=
        ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
          have hb' : b = 1 - a := by linarith
          subst hb'
          simp only [smul_eq_mul]
          nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]⟩
      exact hconv_sq.map_integral_le (by fun_prop) isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ trivial) hint_ij (hint_sq_all i j)
    calc
      ∑ i : Fin d, ∑ j : Fin d, (∫ y, U y i * U y j ∂posteriorMeasure pData t z) ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, ∫ y, (U y i * U y j) ^ 2 ∂posteriorMeasure pData t z :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij_le i j
      _ = ∫ y, (∑ i : Fin d, ∑ j : Fin d, (U y i * U y j) ^ 2) ∂posteriorMeasure pData t z := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
            hint_sq_all i j]
          exact Finset.sum_congr rfl fun i _ ↦
            (integral_finsetSum _ fun j _ ↦ hint_sq_all i j).symm
      _ = v⁻¹ ^ 2 * ∫ y, ‖(Real.sqrt v)⁻¹ • (y - z)‖ ^ 4 ∂posteriorMeasure pData t z := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hu4 : (∑ i : Fin d, ∑ j : Fin d, (U y i * U y j) ^ 2) = ‖U y‖ ^ 4 := by
            have hu2 : ‖U y‖ ^ 2 = ∑ i : Fin d, (U y i) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
            calc ∑ i : Fin d, ∑ j : Fin d, (U y i * U y j) ^ 2
                = (∑ i : Fin d, (U y i) ^ 2) * (∑ j : Fin d, (U y j) ^ 2) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
              _ = ‖U y‖ ^ 4 := by rw [← hu2]; ring
          rw [hu4]
          have hv_pos : 0 < v := hv
          simp only [U, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_pos.mpr hv_pos).le),
            mul_pow, inv_pow]
          have hsq_v : Real.sqrt v ^ 4 = v ^ 2 := by
            calc Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 := by ring
              _ = v ^ 2 := by rw [Real.sq_sqrt hv_pos.le]
          rw [hsq_v]; ring
  linarith

/-- Integrability of `z ↦ ‖rescaledScoreJacobian pData t z‖ ^ 2` under
`rescaledMarginal pData t`. -/
theorem integrable_frob_rescaledScoreJacobian_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ ‖rescaledScoreJacobian pData t z‖ ^ 2) (rescaledMarginal pData t) := by
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖rescaledScoreJacobian pData t z‖ ^ 2)
      (rescaledMarginal pData t) := by
    have hcont : Continuous (rescaledScoreJacobian pData t) := by
      have hdef : rescaledScoreJacobian pData t = fun z ↦
          Matrix.of fun i j ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z :=
        funext (rescaledScoreJacobian_def pData t)
      rw [hdef]
      refine continuous_matrix fun i j ↦ ?_
      have hsmooth_proj : ContDiff ℝ ∞
          (fun z ↦ (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
            (rescaledScore pData t z)) :=
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).contDiff.comp
          (contDiff_rescaledScore pData ht)
      have hsmooth : ContDiff ℝ ∞ (fun z ↦ rescaledScore pData t z i) := by
        simpa [EuclideanSpace.proj] using hsmooth_proj
      have hcd : ContDiff ℝ ∞ (fun z ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z) := by
        simp_rw [coordDeriv_def]
        exact (hsmooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact hcd.continuous
    exact (hcont.norm.pow 2).aestronglyMeasurable
  have hdom : Integrable (fun z ↦ (rescaledVariance t)⁻¹ ^ 2 *
      (∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 4 ∂posteriorMeasure pData t z) +
        (d : ℝ) / (rescaledVariance t) ^ 2) (rescaledMarginal pData t) :=
    ((integrable_posterior_standardized_sub_norm_pow pData ht 4).const_mul _).add
      (integrable_const _)
  exact hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpt := frob_rescaledScoreJacobian_sq_add_norm_pow_four_le_posterior pData ht z
    linarith [pow_nonneg (norm_nonneg (rescaledScore pData t z)) 4])

/-- Joint sharp bound `E_{q_t}[‖∇ s_r‖_F^2] + E_{q_t}[‖s_r‖^4] ≤ (d^2 + 3 d) / (e^{2t} - 1)^2`. -/
theorem integral_frob_rescaledScoreJacobian_sq_add_norm_pow_four_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t +
      ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t ≤
      ((d : ℝ) ^ 2 + 3 * d) / (rescaledVariance t) ^ 2 := by
  have hJ_int := integrable_frob_rescaledScoreJacobian_sq pData ht
  have hs4_int : Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ 4) (rescaledMarginal pData t) :=
    (integrable_norm_rescaledScore_rpow pData ht (p := 4) (by positivity)).congr
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hstd_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖η‖ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_norm_rpow_stdGaussian (d := d) (r := 4) (by positivity)).congr
      (Filter.Eventually.of_forall fun η ↦ by
        dsimp only
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hpart1 : Integrable (fun z ↦ (rescaledVariance t)⁻¹ ^ 2 *
      ∫ y, ‖(Real.sqrt (rescaledVariance t))⁻¹ • (y - z)‖ ^ 4 ∂posteriorMeasure pData t z)
      (rescaledMarginal pData t) :=
    (integrable_posterior_standardized_sub_norm_pow pData ht 4).const_mul _
  rw [← integral_add hJ_int hs4_int]
  refine (integral_mono (hJ_int.add hs4_int) (hpart1.add (integrable_const _))
    (frob_rescaledScoreJacobian_sq_add_norm_pow_four_le_posterior pData ht)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hpart1 (integrable_const _), integral_const_mul,
    integral_posteriorMeasure_standardized_sub pData ht hstd_int,
    integral_norm_pow_four_stdGaussian, integral_const, probReal_univ, one_smul]
  have hv_ne : (rescaledVariance t) ^ 2 ≠ 0 := pow_ne_zero 2 (rescaledVariance_pos ht).ne'
  field_simp; ring

/-- Sharp Jacobian Frobenius bound:
`E_{q_t}[‖∇ s_r(t, z)‖_F^2] ≤ (d^2 + 3 d) / (e^{2t} - 1)^2`. -/
theorem integral_frob_rescaledScoreJacobian_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t ≤
      ((d : ℝ) ^ 2 + 3 * d) / (rescaledVariance t) ^ 2 := by
  have h := integral_frob_rescaledScoreJacobian_sq_add_norm_pow_four_le pData ht
  have hs4_nn : 0 ≤ ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t :=
    integral_nonneg fun _ ↦ by positivity
  linarith

/-- Verbatim **Lemma A.8** Jacobian Frobenius bound (, `main.tex`, line 632):
`E_{q_t}[‖∇ s_r(t, z)‖_F^2] ≤ (2 d^2 + 6 d) / (e^{2t} - 1)^2`. -/
theorem integral_frob_rescaledScoreJacobian_sq_le_two_mul {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t ≤
      (2 * (d : ℝ) ^ 2 + 6 * d) / (rescaledVariance t) ^ 2 := by
  refine (integral_frob_rescaledScoreJacobian_sq_le pData ht).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- Sharp combined Jacobian–quartic moment bound:
`(10/13) E_{q_t}[‖∇ s_r‖_F^2] + E_{q_t}[‖s_r‖^4] ≤ (d^2 + (36/13) d) / (e^{2t} - 1)^2`. -/
theorem combined_integral_frob_rescaledScoreJacobian_sq_add_pow_four_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    (10 / 13 : ℝ) * ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t +
      ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t ≤
      ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / (rescaledVariance t) ^ 2 := by
  have h1 := integral_frob_rescaledScoreJacobian_sq_add_norm_pow_four_le pData ht
  have h2 := integral_norm_rescaledScore_pow_four_le pData ht
  calc
    (10 / 13 : ℝ) * ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t +
        ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t
      = (10 / 13 : ℝ) * (∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t +
          ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t) +
        (3 / 13 : ℝ) * ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t := by ring
    _ ≤ (10 / 13 : ℝ) * (((d : ℝ) ^ 2 + 3 * d) / (rescaledVariance t) ^ 2) +
          (3 / 13 : ℝ) * (((d : ℝ) * (d + 2)) / (rescaledVariance t) ^ 2) := by linarith
    _ = ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / (rescaledVariance t) ^ 2 := by ring

/-! ### Section 5: Gaussian-Smoothed Integration by Parts -/

/-- The Lebesgue integral of `coordDeriv i u` vanishes when `u` and `coordDeriv i u` are integrable
and `u` is differentiable. -/
theorem integral_coordDeriv_eq_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (i : Fin d) (hu_diff : Differentiable ℝ u) (hu_int : Integrable u volume)
    (hdu_int : Integrable (coordDeriv i u) volume) :
    ∫ z, coordDeriv i u z = 0 := by
  have hdu' : Integrable (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i 1) * (1 : ℝ)) volume := by
    have hfun : (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i 1)) = coordDeriv i u :=
      (funext (coordDeriv_def i u)).symm
    simpa only [mul_one, hfun] using hdu_int
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := u) (g := fun _ ↦ (1 : ℝ)) (v := EuclideanSpace.single i 1)
    hdu'
    (by simp [fderiv_const_apply])
    (by simpa only [mul_one] using hu_int)
    (fun z _ ↦ hu_diff z)
    (fun z _ ↦ differentiableAt_const 1)
  simp only [fderiv_const_apply, zero_apply, mul_zero,
    integral_zero, mul_one, ← coordDeriv_def] at h
  linarith

/-- Reusable integration-by-parts formula against `rescaledDensity pData t`:
`∫ q_t(z) F(z) ∂_i G(z) dz = - ∫ ∂_i (q_t F)(z) G(z) dz`. -/
theorem integral_rescaledDensity_coordDeriv_eq_neg {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {t : ℝ} (ht : 0 < t) (i : Fin d)
    {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFG : Integrable (fun z ↦ rescaledDensity pData t z * F z * G z) volume)
    (hdFG : Integrable
      (fun z ↦ coordDeriv i (fun w ↦ rescaledDensity pData t w * F w) z * G z) volume)
    (hFdG : Integrable
      (fun z ↦ rescaledDensity pData t z * F z * coordDeriv i G z) volume) :
    ∫ z, rescaledDensity pData t z * F z * coordDeriv i G z =
      - ∫ z, coordDeriv i (fun w ↦ rescaledDensity pData t w * F w) z * G z := by
  have hq_diff : Differentiable ℝ (rescaledDensity pData t) :=
    (contDiff_rescaledDensity pData ht).differentiable (by simp)
  have hdFG' : Integrable
      (fun z ↦ fderiv ℝ (fun w ↦ rescaledDensity pData t w * F w) z
        (EuclideanSpace.single i 1) * G z) volume := by
    simpa only [coordDeriv_def] using hdFG
  have hFdG' : Integrable
      (fun z ↦ (rescaledDensity pData t z * F z) *
        fderiv ℝ G z (EuclideanSpace.single i 1)) volume := by
    simpa only [coordDeriv_def] using hFdG
  simpa only [coordDeriv_def] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun w ↦ rescaledDensity pData t w * F w) (g := G)
    (v := EuclideanSpace.single i 1)
    hdFG' hFdG' hFG (fun z _ ↦ (hq_diff z).mul (hF z)) (fun z _ ↦ hG z)

/-- Zero-divergence identity against `rescaledDensity pData t`:
`∫ ∑_i ∂_i (q_t W_i)(z) dz = 0` when each `q_t W_i` and `∂_i (q_t W_i)` are integrable. -/
theorem integral_sum_coordDeriv_rescaledDensity_mul_eq_zero {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {t : ℝ} (ht : 0 < t)
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i : Fin d, Differentiable ℝ (fun w ↦ W w i))
    (hW_int : ∀ i : Fin d, Integrable (fun z ↦ rescaledDensity pData t z * W z i) volume)
    (hdW_int : ∀ i : Fin d,
      Integrable (coordDeriv i (fun w ↦ rescaledDensity pData t w * W w i)) volume) :
    ∫ z, (∑ i : Fin d, coordDeriv i (fun w ↦ rescaledDensity pData t w * W w i) z) = 0 := by
  have hq_diff : Differentiable ℝ (rescaledDensity pData t) :=
    (contDiff_rescaledDensity pData ht).differentiable (by simp)
  rw [integral_finsetSum _ fun i _ ↦ hdW_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact integral_coordDeriv_eq_zero i (hq_diff.mul (hW i)) (hW_int i) (hdW_int i)

end Papers.arxiv_2508_16306

