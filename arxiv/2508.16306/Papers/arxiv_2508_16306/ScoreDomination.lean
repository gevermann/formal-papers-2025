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

public import Papers.arxiv_2508_16306.ScoreEnvelope

/-!
# Pointwise Cube-Moment Bounds and Uniform `L¹` Domination (`arXiv:2508.16306v1`)

This module proves uniform `[a, b] ⊂ (0, ∞)` pointwise polynomial-envelope bounds in terms of
`posteriorCubeMoment` and uniform `convGaussPDF` domination for `q_t`, its spatial and time
derivatives, `s_r`, and `∇ s_r`.

## Main declarations

* `Papers.arxiv_2508_16306.norm_jacobian_mul_score_le`: Frobenius submultiplicativity
  `‖(∇ s_r(t, z)) s_r(t, z)‖ ≤ ‖∇ s_r(t, z)‖_F ‖s_r(t, z)‖`.
* `Papers.arxiv_2508_16306.pointwise_bounds_posteriorCubeMoment`: uniform `[a, b]` bounds for
  `s_r`, `∇ s_r`, second spatial partials of `s_r`, `Δ s_r`, `∂_t s_r`, and `∂_t q_t / q_t`.
* `Papers.arxiv_2508_16306.norm_rescaledDensity_derivs_le_convGaussPDF`: uniform `L¹(volume)`
  domination of `q_t`, `∂_i q_t`, `∂_j ∂_i q_t`, `Δ q_t`, and `∂_t q_t`.
* `Papers.arxiv_2508_16306.rescaledDensity_mul_score_rpow_le_convGaussPDF`: uniform `L¹(volume)`
  domination of `q_t(z) ‖s_r(t, z)‖^p` and `q_t(z) ‖∇ s_r(t, z)‖_F^p`.

## Source correspondence

* `main.tex`, regularity domination supporting Appendix A
  (`Lemma A.10`–`Lemma A.18`, lines 702–1018).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-- Frobenius norm submultiplicativity for the matrix-vector product `(∇ s_r(t, z)) s_r(t, z)`. -/
theorem norm_jacobian_mul_score_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ≤
      ‖rescaledScoreJacobian pData t z‖ * ‖rescaledScore pData t z‖ := by
  have hsq : ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2 ≤
      (‖rescaledScoreJacobian pData t z‖ * ‖rescaledScore pData t z‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      mul_pow, Matrix.frobenius_norm_def,
      ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, toEuclideanLin_apply_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ rescaledScoreJacobian pData t z i j) (fun j ↦ rescaledScore pData t z j)
  nlinarith [norm_nonneg
    ((rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)),
    mul_nonneg (norm_nonneg (rescaledScoreJacobian pData t z))
      (norm_nonneg (rescaledScore pData t z))]

private theorem norm_le_sum_coord {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, ‖v i‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, ‖v i‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  nlinarith [norm_nonneg v, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (v i)]

private theorem abs_integral_posterior_le_cube {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ y, |g y| ≤ C * (1 + ‖y - z‖) ^ 3) :
    |∫ y, g y ∂posteriorMeasure pData t z| ≤ C * posteriorCubeMoment pData t z := by
  rw [posteriorCubeMoment_def, ← integral_const_mul]
  have hint_g : Integrable g (posteriorMeasure pData t z) :=
    integrable_posteriorMeasure_of_poly_growth pData ht z hg_cont hC fun y ↦ by
      simpa [Real.norm_eq_abs] using hg_bdd y
  have hint_c : Integrable (fun y ↦ C * (1 + ‖y - z‖) ^ 3) (posteriorMeasure pData t z) :=
    (integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop) zero_le_one
      fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]).const_mul C
  exact (abs_integral_le_integral_abs).trans (integral_mono hint_g.abs hint_c hg_bdd)

/-- Pointwise uniform polynomial-envelope bounds on `[a, b] ⊂ (0, ∞)` for `s_r`, `∇ s_r`,
second spatial partials of `s_r`, `Δ s_r`, `∂_t s_r`, and `∂_t q_t / q_t` in terms of
`posteriorCubeMoment pData t z`. -/
theorem pointwise_bounds_posteriorCubeMoment {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ C ≥ 0, ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖rescaledScore pData t z‖ ≤ C * posteriorCubeMoment pData t z ∧
      ‖rescaledScoreJacobian pData t z‖ ≤ C * (posteriorCubeMoment pData t z) ^ 2 ∧
      (∀ i j k : Fin d,
        |coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z| ≤
          C * (posteriorCubeMoment pData t z) ^ 3) ∧
      ‖vecLaplacian (rescaledScore pData t) z‖ ≤ C * (posteriorCubeMoment pData t z) ^ 3 ∧
      ‖deriv (fun τ ↦ rescaledScore pData τ z) t‖ ≤ C * (posteriorCubeMoment pData t z) ^ 3 ∧
      |deriv (fun τ ↦ rescaledDensity pData τ z) t / rescaledDensity pData t z| ≤
        C * posteriorCubeMoment pData t z := by
  have hva : 0 < rescaledVariance a := rescaledVariance_pos ha
  let L : ℝ := (rescaledVariance a)⁻¹
  have hL0 : 0 < L := inv_pos.mpr hva
  have hinv_le : ∀ t ∈ Icc a b, (rescaledVariance t)⁻¹ ≤ L := fun t ht ↦
    inv_anti₀ hva (rescaledVariance_mono ht.1)
  have hq1_bound : ∀ t ∈ Icc a b, ∀ z (i : Fin d),
      |rescaledScore pData t z i| ≤ L * posteriorCubeMoment pData t z := by
    intro t ht z i
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hq_pos := rescaledDensity_pos pData ht_pos z
    have hsr : rescaledScore pData t z i =
        ∫ y, (rescaledVariance t)⁻¹ * (y i - z i) ∂posteriorMeasure pData t z := by
      rw [integral_posteriorMeasure_eq pData ht_pos z, smul_eq_mul]
      have hcd := (rescaledDensity_partials_eq_integral pData ht_pos z).2.1 i
      rw [coordDeriv_rescaledDensity pData ht_pos i z] at hcd
      have hmul : rescaledDensity pData t z * rescaledScore pData t z i =
          ∫ y, gaussPDF d (rescaledVariance t) y z •
            ((rescaledVariance t)⁻¹ * (y i - z i)) ∂pData := by
        simpa [smul_eq_mul] using hcd
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
    rw [hsr]
    refine abs_integral_posterior_le_cube pData ht_pos z (by fun_prop) hL0.le fun y ↦ ?_
    have hcoord : |y i - z i| ≤ 1 + ‖y - z‖ := by
      calc |y i - z i| = ‖(y - z) i‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - z‖ := PiLp.norm_apply_le (y - z) i
        _ ≤ 1 + ‖y - z‖ := by linarith
    have h1 : 1 ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
    have hpow : 1 + ‖y - z‖ ≤ (1 + ‖y - z‖) ^ 3 := le_self_pow₀ h1 (by norm_num : 3 ≠ 0)
    rw [abs_mul, abs_of_pos (inv_pos.mpr (rescaledVariance_pos ht_pos))]
    exact mul_le_mul (hinv_le t ht) (hcoord.trans hpow) (abs_nonneg _) hL0.le
  have hq2_bound : ∀ t ∈ Icc a b, ∀ z (i j : Fin d),
      |coordDeriv j (coordDeriv i (rescaledDensity pData t)) z / rescaledDensity pData t z| ≤
        (L ^ 2 + L) * posteriorCubeMoment pData t z := by
    intro t ht z i j
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hv_pos := rescaledVariance_pos ht_pos
    have heq : coordDeriv j (coordDeriv i (rescaledDensity pData t)) z /
        rescaledDensity pData t z =
        ∫ y, (((rescaledVariance t)⁻¹ * (y i - z i)) *
          ((rescaledVariance t)⁻¹ * (y j - z j)) -
          (rescaledVariance t)⁻¹ * (if j = i then (1 : ℝ) else 0))
          ∂posteriorMeasure pData t z := by
      rw [integral_posteriorMeasure_eq pData ht_pos z, smul_eq_mul, div_eq_inv_mul]
      congr 1
      simpa [smul_eq_mul] using (rescaledDensity_partials_eq_integral pData ht_pos z).2.2 i j
    rw [heq]
    refine abs_integral_posterior_le_cube pData ht_pos z (by fun_prop) (by positivity) fun y ↦ ?_
    have hcoord : ∀ m : Fin d, |y m - z m| ≤ 1 + ‖y - z‖ := fun m ↦ by
      calc |y m - z m| = ‖(y - z) m‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - z‖ := PiLp.norm_apply_le (y - z) m
        _ ≤ 1 + ‖y - z‖ := by linarith
    have h1 : 1 ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
    have hdel : |(if j = i then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hvi : (rescaledVariance t)⁻¹ ≤ L := hinv_le t ht
    have ht1 : |((rescaledVariance t)⁻¹ * (y i - z i)) *
        ((rescaledVariance t)⁻¹ * (y j - z j))| ≤ L ^ 2 * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      have hm1 : (rescaledVariance t)⁻¹ * |y i - z i| ≤ L * (1 + ‖y - z‖) :=
        mul_le_mul hvi (hcoord i) (abs_nonneg _) hL0.le
      have hm2 : (rescaledVariance t)⁻¹ * |y j - z j| ≤ L * (1 + ‖y - z‖) :=
        mul_le_mul hvi (hcoord j) (abs_nonneg _) hL0.le
      have hsq := mul_le_mul hm1 hm2 (by positivity) (by positivity)
      nlinarith
    have ht2 : |(rescaledVariance t)⁻¹ * (if j = i then (1 : ℝ) else 0)| ≤
        L * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      have hle : (rescaledVariance t)⁻¹ * |(if j = i then (1 : ℝ) else 0)| ≤ L * 1 :=
        mul_le_mul hvi hdel (abs_nonneg _) hL0.le
      nlinarith [one_le_pow₀ (n := 3) h1]
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ L ^ 2 * (1 + ‖y - z‖) ^ 3 + L * (1 + ‖y - z‖) ^ 3 := add_le_add ht1 ht2
      _ = (L ^ 2 + L) * (1 + ‖y - z‖) ^ 3 := by ring
  have hq3_bound : ∀ t ∈ Icc a b, ∀ z (i j k : Fin d),
      |coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
          rescaledDensity pData t z| ≤
        (L ^ 3 + 3 * L ^ 2) * posteriorCubeMoment pData t z := by
    intro t ht z i j k
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hv_pos := rescaledVariance_pos ht_pos
    have heq : coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
        rescaledDensity pData t z =
        ∫ y, (((rescaledVariance t)⁻¹ * (y i - z i)) *
          ((rescaledVariance t)⁻¹ * (y j - z j)) *
          ((rescaledVariance t)⁻¹ * (y k - z k)) -
          (rescaledVariance t)⁻¹ *
            ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y k - z k)) +
              (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y j - z j)) +
              (if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y i - z i))))
          ∂posteriorMeasure pData t z := by
      rw [integral_posteriorMeasure_eq pData ht_pos z, smul_eq_mul, div_eq_inv_mul]
      congr 1
      simpa [smul_eq_mul] using
        coordDeriv_three_rescaledDensity_eq_integral pData ht_pos i j k z
    rw [heq]
    refine abs_integral_posterior_le_cube pData ht_pos z (by fun_prop) (by positivity) fun y ↦ ?_
    have h1 : 1 ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
    have hvi : (rescaledVariance t)⁻¹ ≤ L := hinv_le t ht
    have hu : ∀ m : Fin d, |(rescaledVariance t)⁻¹ * (y m - z m)| ≤ L * (1 + ‖y - z‖) := fun m ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      refine mul_le_mul hvi ?_ (abs_nonneg _) hL0.le
      calc |y m - z m| = ‖(y - z) m‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - z‖ := PiLp.norm_apply_le (y - z) m
        _ ≤ 1 + ‖y - z‖ := by linarith
    have hdel : ∀ p q : Fin d, |(if p = q then (1 : ℝ) else 0)| ≤ 1 := fun p q ↦ by
      split_ifs <;> norm_num
    have ht1 : |((rescaledVariance t)⁻¹ * (y i - z i)) *
        ((rescaledVariance t)⁻¹ * (y j - z j)) *
        ((rescaledVariance t)⁻¹ * (y k - z k))| ≤ L ^ 3 * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_mul, abs_mul]
      have h12 := mul_le_mul (hu i) (hu j) (abs_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 (hu k) (abs_nonneg _) (by positivity)
      linarith [show L * (1 + ‖y - z‖) * (L * (1 + ‖y - z‖)) * (L * (1 + ‖y - z‖)) =
        L ^ 3 * (1 + ‖y - z‖) ^ 3 by ring]
    have hpair : ∀ p q m : Fin d,
        |(if p = q then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y m - z m))| ≤
          L * (1 + ‖y - z‖) ^ 3 := fun p q m ↦ by
      rw [abs_mul]
      have hpow : 1 + ‖y - z‖ ≤ (1 + ‖y - z‖) ^ 3 := le_self_pow₀ h1 (by norm_num : 3 ≠ 0)
      calc
        |(if p = q then (1 : ℝ) else 0)| * |(rescaledVariance t)⁻¹ * (y m - z m)|
          ≤ 1 * (L * (1 + ‖y - z‖)) := mul_le_mul (hdel p q) (hu m) (abs_nonneg _) zero_le_one
        _ = L * (1 + ‖y - z‖) := one_mul _
        _ ≤ L * (1 + ‖y - z‖) ^ 3 := mul_le_mul_of_nonneg_left hpow hL0.le
    have ht2 : |(rescaledVariance t)⁻¹ *
        ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y k - z k)) +
          (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y j - z j)) +
          (if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y i - z i)))| ≤
        3 * L ^ 2 * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      have hsum : |(if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y k - z k)) +
          (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y j - z j)) +
          (if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y i - z i))| ≤
          3 * L * (1 + ‖y - z‖) ^ 3 := by
        have hab1 := abs_add_le
          ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y k - z k)) +
            (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y j - z j)))
          ((if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y i - z i)))
        have hab2 := abs_add_le
          ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y k - z k)))
          ((if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y j - z j)))
        linarith [hab1, hab2, hpair j i k, hpair k i j, hpair k j i]
      have hmul := mul_le_mul hvi hsum (abs_nonneg _) hL0.le
      linarith [show L * (3 * L * (1 + ‖y - z‖) ^ 3) = 3 * L ^ 2 * (1 + ‖y - z‖) ^ 3 by ring]
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ L ^ 3 * (1 + ‖y - z‖) ^ 3 + 3 * L ^ 2 * (1 + ‖y - z‖) ^ 3 := add_le_add ht1 ht2
      _ = (L ^ 3 + 3 * L ^ 2) * (1 + ‖y - z‖) ^ 3 := by ring
  let C_j : ℝ := 2 * L ^ 2 + L
  let C_2 : ℝ := 6 * L ^ 3 + 6 * L ^ 2
  let C_lap : ℝ := (d : ℝ) * (d : ℝ) * C_2
  let C_dt : ℝ := Real.exp (2 * b) * (C_lap + 2 * (d : ℝ) * C_j * (d : ℝ) * L)
  let C_dq : ℝ := Real.exp (2 * b) * (L ^ 2 + (d : ℝ) * L)
  let C : ℝ := max (max ((d : ℝ) * L) ((d : ℝ) * C_j)) (max (max C_2 C_lap) (max C_dt C_dq))
  refine ⟨C, by positivity, fun t ht z ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hB1 : 1 ≤ posteriorCubeMoment pData t z := one_le_posteriorCubeMoment pData ht_pos z
  have hB_le2 : posteriorCubeMoment pData t z ≤ (posteriorCubeMoment pData t z) ^ 2 := by nlinarith
  have hB_le3 : posteriorCubeMoment pData t z ≤ (posteriorCubeMoment pData t z) ^ 3 := by nlinarith
  have hB2_le3 : (posteriorCubeMoment pData t z) ^ 2 ≤ (posteriorCubeMoment pData t z) ^ 3 := by
    nlinarith
  have hsr_norm : ‖rescaledScore pData t z‖ ≤ (d : ℝ) * L * posteriorCubeMoment pData t z := by
    calc
      ‖rescaledScore pData t z‖
        ≤ ∑ i : Fin d, ‖rescaledScore pData t z i‖ :=
          norm_le_sum_coord _
      _ ≤ ∑ _i : Fin d, L * posteriorCubeMoment pData t z :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using hq1_bound t ht z i
      _ = (d : ℝ) * L * posteriorCubeMoment pData t z := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hjac_entry : ∀ i j : Fin d,
      |rescaledScoreJacobian pData t z i j| ≤ C_j * (posteriorCubeMoment pData t z) ^ 2 := by
    intro i j
    rw [rescaledScoreJacobian_eq_coordDeriv_div_sub pData ht_pos i j z]
    have h1 := hq2_bound t ht z i j
    have h2 : |rescaledScore pData t z i * rescaledScore pData t z j| ≤
        L ^ 2 * (posteriorCubeMoment pData t z) ^ 2 := by
      rw [abs_mul]
      have hm := mul_le_mul (hq1_bound t ht z i) (hq1_bound t ht z j) (abs_nonneg _) (by positivity)
      linarith [show L * posteriorCubeMoment pData t z * (L * posteriorCubeMoment pData t z) =
        L ^ 2 * (posteriorCubeMoment pData t z) ^ 2 by ring]
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ (L ^ 2 + L) * (posteriorCubeMoment pData t z) ^ 2 +
            L ^ 2 * (posteriorCubeMoment pData t z) ^ 2 := by
          have : (L ^ 2 + L) * posteriorCubeMoment pData t z ≤
              (L ^ 2 + L) * (posteriorCubeMoment pData t z) ^ 2 :=
            mul_le_mul_of_nonneg_left hB_le2 (by positivity)
          linarith
      _ = C_j * (posteriorCubeMoment pData t z) ^ 2 := by simp [C_j]; ring
  have hjac_frob : ‖rescaledScoreJacobian pData t z‖ ≤
      (d : ℝ) * C_j * (posteriorCubeMoment pData t z) ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hsum : (∑ i : Fin d, ∑ j : Fin d, ‖rescaledScoreJacobian pData t z i j‖ ^ (2 : ℝ)) ≤
        ((d : ℝ) * C_j * (posteriorCubeMoment pData t z) ^ 2) ^ (2 : ℝ) := by
      simp_rw [Real.rpow_two, Real.norm_eq_abs]
      calc
        ∑ i : Fin d, ∑ j : Fin d, |rescaledScoreJacobian pData t z i j| ^ 2
          ≤ ∑ _i : Fin d, ∑ _j : Fin d, (C_j * (posteriorCubeMoment pData t z) ^ 2) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hjac_entry i j) 2
        _ = ((d : ℝ) * C_j * (posteriorCubeMoment pData t z) ^ 2) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc
      (∑ i : Fin d, ∑ j : Fin d, ‖rescaledScoreJacobian pData t z i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (((d : ℝ) * C_j * (posteriorCubeMoment pData t z) ^ 2) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            hsum (by norm_num)
      _ = (d : ℝ) * C_j * (posteriorCubeMoment pData t z) ^ 2 := by
          rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
  have hcd2_bound : ∀ i j k : Fin d,
      |coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z| ≤
        C_2 * (posteriorCubeMoment pData t z) ^ 3 := by
    intro i j k
    rw [coordDeriv_two_rescaledScore_eq pData ht_pos i j k z]
    have hterm1 := (hq3_bound t ht z i j k).trans
      (mul_le_mul_of_nonneg_left hB_le3 (by positivity))
    have hterm2 : |rescaledScore pData t z k *
        (coordDeriv j (coordDeriv i (rescaledDensity pData t)) z /
          rescaledDensity pData t z)| ≤
        (L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 3 := by
      rw [abs_mul]
      have hm := mul_le_mul (hq1_bound t ht z k) (hq2_bound t ht z i j)
        (abs_nonneg _) (by positivity)
      have h2 : (L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 2 ≤
          (L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 3 :=
        mul_le_mul_of_nonneg_left hB2_le3 (by positivity)
      linarith [show L * posteriorCubeMoment pData t z *
        ((L ^ 2 + L) * posteriorCubeMoment pData t z) =
        (L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 2 by ring]
    have hterm3 : |rescaledScoreJacobian pData t z i k * rescaledScore pData t z j| ≤
        (2 * L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 3 := by
      rw [abs_mul]
      have hm := mul_le_mul (hjac_entry i k) (hq1_bound t ht z j) (abs_nonneg _) (by positivity)
      linarith [show C_j * (posteriorCubeMoment pData t z) ^ 2 *
        (L * posteriorCubeMoment pData t z) =
        (2 * L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 3 by simp [C_j]; ring]
    have hterm4 : |rescaledScore pData t z i * rescaledScoreJacobian pData t z j k| ≤
        (2 * L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 3 := by
      rw [abs_mul]
      have hm := mul_le_mul (hq1_bound t ht z i) (hjac_entry j k) (abs_nonneg _) (by positivity)
      linarith [show L * posteriorCubeMoment pData t z *
        (C_j * (posteriorCubeMoment pData t z) ^ 2) =
        (2 * L ^ 3 + L ^ 2) * (posteriorCubeMoment pData t z) ^ 3 by simp [C_j]; ring]
    set a₁ := coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
      rescaledDensity pData t z
    set a₂ := rescaledScore pData t z k *
      (coordDeriv j (coordDeriv i (rescaledDensity pData t)) z / rescaledDensity pData t z)
    set a₃ := rescaledScoreJacobian pData t z i k * rescaledScore pData t z j
    set a₄ := rescaledScore pData t z i * rescaledScoreJacobian pData t z j k
    have htri : |a₁ - a₂ - a₃ - a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| := by
      have h1 := abs_sub (a₁ - a₂ - a₃) a₄
      have h2 := abs_sub (a₁ - a₂) a₃
      have h3 := abs_sub a₁ a₂
      linarith
    exact htri.trans (by simp [C_2]; linarith)
  have hlap_bound : ‖vecLaplacian (rescaledScore pData t) z‖ ≤
      C_lap * (posteriorCubeMoment pData t z) ^ 3 := by
    calc
      ‖vecLaplacian (rescaledScore pData t) z‖
        ≤ ∑ i : Fin d, ‖vecLaplacian (rescaledScore pData t) z i‖ :=
          norm_le_sum_coord _
      _ ≤ ∑ _i : Fin d, (d : ℝ) * C_2 * (posteriorCubeMoment pData t z) ^ 3 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [vecLaplacian_apply, scalarLaplacian_def, Real.norm_eq_abs]
          calc
            |∑ j : Fin d, coordDeriv j (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z|
              ≤ ∑ j : Fin d,
                  |coordDeriv j (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin d, C_2 * (posteriorCubeMoment pData t z) ^ 3 :=
                Finset.sum_le_sum fun j _ ↦ hcd2_bound i j j
            _ = (d : ℝ) * C_2 * (posteriorCubeMoment pData t z) ^ 3 := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = C_lap * (posteriorCubeMoment pData t z) ^ 3 := by
          simp [C_lap, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hdt_bound : ‖deriv (fun τ ↦ rescaledScore pData τ z) t‖ ≤
      C_dt * (posteriorCubeMoment pData t z) ^ 3 := by
    rw [rescaledScore_fpe_jacobian pData ht_pos z]
    have hjs : ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ≤
        (d : ℝ) * C_j * (d : ℝ) * L * (posteriorCubeMoment pData t z) ^ 3 := by
      calc
        _ ≤ ‖rescaledScoreJacobian pData t z‖ * ‖rescaledScore pData t z‖ :=
          norm_jacobian_mul_score_le pData t z
        _ ≤ ((d : ℝ) * C_j * (posteriorCubeMoment pData t z) ^ 2) *
              ((d : ℝ) * L * posteriorCubeMoment pData t z) :=
            mul_le_mul hjac_frob hsr_norm (norm_nonneg _) (by positivity)
        _ = (d : ℝ) * C_j * (d : ℝ) * L * (posteriorCubeMoment pData t z) ^ 3 := by ring
    have hexp : Real.exp (2 * t) ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith [ht.2])
    calc
      ‖Real.exp (2 * t) • vecLaplacian (rescaledScore pData t) z +
          (2 * Real.exp (2 * t)) •
            (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖
        ≤ Real.exp (2 * t) * ‖vecLaplacian (rescaledScore pData t) z‖ +
            (2 * Real.exp (2 * t)) *
              ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (by positivity)]
      _ ≤ Real.exp (2 * b) * (C_lap * (posteriorCubeMoment pData t z) ^ 3) +
            (2 * Real.exp (2 * b)) *
              ((d : ℝ) * C_j * (d : ℝ) * L * (posteriorCubeMoment pData t z) ^ 3) := by
          refine add_le_add
            (mul_le_mul hexp hlap_bound (norm_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul (by linarith) hjs (norm_nonneg _) (by positivity))
      _ = C_dt * (posteriorCubeMoment pData t z) ^ 3 := by simp [C_dt]; ring
  have hdq_bound : |deriv (fun τ ↦ rescaledDensity pData τ z) t / rescaledDensity pData t z| ≤
      C_dq * posteriorCubeMoment pData t z := by
    have hv_pos := rescaledVariance_pos ht_pos
    have heq : deriv (fun τ ↦ rescaledDensity pData τ z) t / rescaledDensity pData t z =
        ∫ y, Real.exp (2 * t) * (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 -
          (d : ℝ) / rescaledVariance t) ∂posteriorMeasure pData t z := by
      rw [integral_posteriorMeasure_eq pData ht_pos z, smul_eq_mul, div_eq_inv_mul]
      congr 1
      rw [(rescaledDensity_partials_eq_integral pData ht_pos z).1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp only [smul_eq_mul]; ring)
    rw [heq]
    refine abs_integral_posterior_le_cube pData ht_pos z (by fun_prop) (by positivity) fun y ↦ ?_
    have h1 : 1 ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
    have hvi : (rescaledVariance t)⁻¹ ≤ L := hinv_le t ht
    have hexp : Real.exp (2 * t) ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have ht1 : |‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2| ≤ L ^ 2 * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_inv, ← inv_pow]
      have hsq : ‖y - z‖ ^ 2 ≤ (1 + ‖y - z‖) ^ 3 := by nlinarith [norm_nonneg (y - z)]
      have hpow : (rescaledVariance t)⁻¹ ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (by positivity) hvi 2
      nlinarith [mul_le_mul hsq hpow (by positivity) (by positivity)]
    have ht2 : |(d : ℝ) / rescaledVariance t| ≤ (d : ℝ) * L * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
      have hle : (d : ℝ) * (rescaledVariance t)⁻¹ ≤ (d : ℝ) * L :=
        mul_le_mul_of_nonneg_left hvi (Nat.cast_nonneg _)
      exact hle.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 3) h1))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (2 * t) * |‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 - (d : ℝ) / rescaledVariance t|
        ≤ Real.exp (2 * b) * (L ^ 2 * (1 + ‖y - z‖) ^ 3 + (d : ℝ) * L * (1 + ‖y - z‖) ^ 3) :=
          mul_le_mul hexp ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _)
            (Real.exp_pos _).le
      _ = C_dq * (1 + ‖y - z‖) ^ 3 := by simp [C_dq]; ring
  have hC1 : (d : ℝ) * L ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : (d : ℝ) * C_j ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : C_2 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC4 : C_lap ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC5 : C_dt ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC6 : C_dq ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨hsr_norm.trans (mul_le_mul_of_nonneg_right hC1 (by linarith)),
    hjac_frob.trans (mul_le_mul_of_nonneg_right hC2 (by positivity)),
    fun i j k ↦ (hcd2_bound i j k).trans (mul_le_mul_of_nonneg_right hC3 (by positivity)),
    hlap_bound.trans (mul_le_mul_of_nonneg_right hC4 (by positivity)),
    hdt_bound.trans (mul_le_mul_of_nonneg_right hC5 (by positivity)),
    hdq_bound.trans (mul_le_mul_of_nonneg_right hC6 (by linarith))⟩

/-- Uniform `[a, b]` `convGaussPDF` domination of `q_t` and its spatial/time derivatives. -/
theorem norm_rescaledDensity_derivs_le_convGaussPDF {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      rescaledDensity pData t z ≤ M * convGaussPDF pData (2 * rescaledVariance b) z ∧
      (∀ i : Fin d, ‖coordDeriv i (rescaledDensity pData t) z‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z) ∧
      (∀ i j : Fin d, ‖coordDeriv j (coordDeriv i (rescaledDensity pData t)) z‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z) ∧
      ‖scalarLaplacian (rescaledDensity pData t) z‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z ∧
      ‖deriv (fun τ ↦ rescaledDensity pData τ z) t‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z := by
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨M₂, hM₂0, hM₂⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 2
  let K : ℝ := max (max 1 C) (max (C + C ^ 2) ((d : ℝ) * (C + C ^ 2)))
  refine ⟨K * M₂, by positivity, fun t ht z ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hq0 : 0 ≤ rescaledDensity pData t z := rescaledDensity_nonneg pData t z
  have hB1 : 1 ≤ posteriorCubeMoment pData t z := one_le_posteriorCubeMoment pData ht_pos z
  have hB2 : 1 ≤ (posteriorCubeMoment pData t z) ^ 2 := by nlinarith
  have hB_le2 : posteriorCubeMoment pData t z ≤ (posteriorCubeMoment pData t z) ^ 2 := by nlinarith
  have hM₂z : rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2 ≤
      M₂ * convGaussPDF pData (2 * rescaledVariance b) z := by
    simpa [posteriorCubeMoment_def] using hM₂ t ht z
  obtain ⟨hsr, hjac, _, _, _, hdq⟩ := hC t ht z
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKC : C ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK2 : C + C ^ 2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKd : (d : ℝ) * (C + C ^ 2) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq_le : rescaledDensity pData t z ≤
      K * M₂ * convGaussPDF pData (2 * rescaledVariance b) z := by
    calc
      rescaledDensity pData t z ≤ 1 * (rescaledDensity pData t z *
          (posteriorCubeMoment pData t z) ^ 2) := by
        rw [one_mul]; exact le_mul_of_one_le_right hq0 hB2
      _ ≤ K * (M₂ * convGaussPDF pData (2 * rescaledVariance b) z) :=
        mul_le_mul hK1 hM₂z (by positivity) (by positivity)
      _ = K * M₂ * convGaussPDF pData (2 * rescaledVariance b) z := by ring
  have hcd2 : ∀ i j : Fin d, ‖coordDeriv j (coordDeriv i (rescaledDensity pData t)) z‖ ≤
      (C + C ^ 2) * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2) := by
    intro i j
    have hrel : coordDeriv j (coordDeriv i (rescaledDensity pData t)) z =
        rescaledDensity pData t z *
          (rescaledScoreJacobian pData t z i j +
            rescaledScore pData t z i * rescaledScore pData t z j) := by
      rw [rescaledScoreJacobian_eq_coordDeriv_div_sub pData ht_pos i j z]
      have hq_ne := (rescaledDensity_pos pData ht_pos z).ne'
      field_simp; ring
    have hij_le : |rescaledScoreJacobian pData t z i j| ≤ ‖rescaledScoreJacobian pData t z‖ := by
      have hsq : |rescaledScoreJacobian pData t z i j| ^ 2 ≤
          ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        simp_rw [Real.rpow_two, Real.norm_eq_abs]
        have h1 : |rescaledScoreJacobian pData t z i j| ^ 2 ≤
            ∑ b : Fin d, |rescaledScoreJacobian pData t z i b| ^ 2 :=
          Finset.single_le_sum (f := fun b : Fin d ↦ |rescaledScoreJacobian pData t z i b| ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        exact h1.trans (Finset.single_le_sum
          (f := fun a : Fin d ↦ ∑ b : Fin d, |rescaledScoreJacobian pData t z a b| ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      nlinarith [abs_nonneg (rescaledScoreJacobian pData t z i j),
        norm_nonneg (rescaledScoreJacobian pData t z)]
    have hsi : |rescaledScore pData t z i| ≤ ‖rescaledScore pData t z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rescaledScore pData t z) i
    have hsj : |rescaledScore pData t z j| ≤ ‖rescaledScore pData t z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rescaledScore pData t z) j
    rw [hrel, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have hprod : |rescaledScore pData t z i * rescaledScore pData t z j| ≤
        C ^ 2 * (posteriorCubeMoment pData t z) ^ 2 := by
      rw [abs_mul]
      have hm := mul_le_mul (hsi.trans hsr) (hsj.trans hsr) (abs_nonneg _) (by positivity)
      linarith [show C * posteriorCubeMoment pData t z * (C * posteriorCubeMoment pData t z) =
        C ^ 2 * (posteriorCubeMoment pData t z) ^ 2 by ring]
    have hsum : |rescaledScoreJacobian pData t z i j +
        rescaledScore pData t z i * rescaledScore pData t z j| ≤
        (C + C ^ 2) * (posteriorCubeMoment pData t z) ^ 2 := by
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ C * (posteriorCubeMoment pData t z) ^ 2 +
            C ^ 2 * (posteriorCubeMoment pData t z) ^ 2 := add_le_add (hij_le.trans hjac) hprod
        _ = (C + C ^ 2) * (posteriorCubeMoment pData t z) ^ 2 := by ring
    calc
      rescaledDensity pData t z * |_ + _|
        ≤ rescaledDensity pData t z * ((C + C ^ 2) * (posteriorCubeMoment pData t z) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hq0
      _ = (C + C ^ 2) * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2) := by
          ring
  refine ⟨hq_le, fun i ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
  · rw [coordDeriv_rescaledDensity pData ht_pos i z, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have hsi : |rescaledScore pData t z i| ≤ ‖rescaledScore pData t z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rescaledScore pData t z) i
    calc
      rescaledDensity pData t z * |rescaledScore pData t z i|
        ≤ rescaledDensity pData t z * (C * (posteriorCubeMoment pData t z) ^ 2) :=
          mul_le_mul_of_nonneg_left ((hsi.trans hsr).trans
            (mul_le_mul_of_nonneg_left hB_le2 hC0)) hq0
      _ = C * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2) := by ring
      _ ≤ K * (M₂ * convGaussPDF pData (2 * rescaledVariance b) z) :=
          mul_le_mul hKC hM₂z (by positivity) (by positivity)
      _ = K * M₂ * convGaussPDF pData (2 * rescaledVariance b) z := by ring
  · calc
      ‖coordDeriv j (coordDeriv i (rescaledDensity pData t)) z‖
        ≤ (C + C ^ 2) * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2) :=
          hcd2 i j
      _ ≤ K * (M₂ * convGaussPDF pData (2 * rescaledVariance b) z) :=
          mul_le_mul hK2 hM₂z (by positivity) (by positivity)
      _ = K * M₂ * convGaussPDF pData (2 * rescaledVariance b) z := by ring
  · rw [scalarLaplacian_def, Real.norm_eq_abs]
    calc
      |∑ i : Fin d, coordDeriv i (coordDeriv i (rescaledDensity pData t)) z|
        ≤ ∑ i : Fin d, ‖coordDeriv i (coordDeriv i (rescaledDensity pData t)) z‖ := by
          simpa [Real.norm_eq_abs] using Finset.abs_sum_le_sum_abs
            (fun i : Fin d ↦ coordDeriv i (coordDeriv i (rescaledDensity pData t)) z) Finset.univ
      _ ≤ ∑ _i : Fin d,
            (C + C ^ 2) * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcd2 i i
      _ = ((d : ℝ) * (C + C ^ 2)) *
            (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ K * (M₂ * convGaussPDF pData (2 * rescaledVariance b) z) :=
          mul_le_mul hKd hM₂z (by positivity) (by positivity)
      _ = K * M₂ * convGaussPDF pData (2 * rescaledVariance b) z := by ring
  · have hdt : deriv (fun τ ↦ rescaledDensity pData τ z) t =
        rescaledDensity pData t z *
          (deriv (fun τ ↦ rescaledDensity pData τ z) t / rescaledDensity pData t z) := by
      rw [mul_div_cancel₀ _ (rescaledDensity_pos pData ht_pos z).ne']
    rw [hdt, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    calc
      rescaledDensity pData t z *
          |deriv (fun τ ↦ rescaledDensity pData τ z) t / rescaledDensity pData t z|
        ≤ rescaledDensity pData t z * (C * (posteriorCubeMoment pData t z) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdq.trans (mul_le_mul_of_nonneg_left hB_le2 hC0)) hq0
      _ = C * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ 2) := by ring
      _ ≤ K * (M₂ * convGaussPDF pData (2 * rescaledVariance b) z) :=
          mul_le_mul hKC hM₂z (by positivity) (by positivity)
      _ = K * M₂ * convGaussPDF pData (2 * rescaledVariance b) z := by ring

/-- Uniform `[a, b]` `convGaussPDF` domination of `q_t(z) * ‖s_r(t, z)‖^p` and
`q_t(z) * ‖∇ s_r(t, z)‖^p` for any `p ≥ 0`. -/
theorem rescaledDensity_mul_score_rpow_le_convGaussPDF {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {p : ℝ} (hp : 0 ≤ p) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      rescaledDensity pData t z * ‖rescaledScore pData t z‖ ^ p ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z ∧
      rescaledDensity pData t z * ‖rescaledScoreJacobian pData t z‖ ^ p ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z := by
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    rescaledDensity_mul_posteriorCubeMoment_rpow_le pData ha hab (p := 2 * p) (by positivity)
  refine ⟨C ^ p * M₀, by positivity, fun t ht z ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hB1 : 1 ≤ posteriorCubeMoment pData t z := one_le_posteriorCubeMoment pData ht_pos z
  obtain ⟨hsr, hjac, _, _, _, _⟩ := hC t ht z
  have hq0 : 0 ≤ rescaledDensity pData t z := rescaledDensity_nonneg pData t z
  have h1 : ‖rescaledScore pData t z‖ ^ p ≤
      C ^ p * (posteriorCubeMoment pData t z) ^ (2 * p) := by
    calc
      ‖rescaledScore pData t z‖ ^ p
        ≤ (C * posteriorCubeMoment pData t z) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hsr hp
      _ = C ^ p * (posteriorCubeMoment pData t z) ^ p :=
          Real.mul_rpow hC0 (by linarith)
      _ ≤ C ^ p * (posteriorCubeMoment pData t z) ^ (2 * p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith))
            (by positivity)
  have h2 : ‖rescaledScoreJacobian pData t z‖ ^ p ≤
      C ^ p * (posteriorCubeMoment pData t z) ^ (2 * p) := by
    calc
      ‖rescaledScoreJacobian pData t z‖ ^ p
        ≤ (C * (posteriorCubeMoment pData t z) ^ 2) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hjac hp
      _ = C ^ p * ((posteriorCubeMoment pData t z) ^ (2 : ℝ)) ^ p := by
          rw [Real.mul_rpow hC0 (by positivity), Real.rpow_two]
      _ = C ^ p * (posteriorCubeMoment pData t z) ^ (2 * p) := by
          rw [← Real.rpow_mul (by linarith)]
  refine ⟨?_, ?_⟩
  · calc
      rescaledDensity pData t z * ‖rescaledScore pData t z‖ ^ p
        ≤ C ^ p * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ (2 * p)) := by
          nlinarith [mul_le_mul_of_nonneg_left h1 hq0]
      _ ≤ C ^ p * (M₀ * convGaussPDF pData (2 * rescaledVariance b) z) :=
          mul_le_mul_of_nonneg_left (hM₀ t ht z) (by positivity)
      _ = C ^ p * M₀ * convGaussPDF pData (2 * rescaledVariance b) z := by ring
  · calc
      rescaledDensity pData t z * ‖rescaledScoreJacobian pData t z‖ ^ p
        ≤ C ^ p * (rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ (2 * p)) := by
          nlinarith [mul_le_mul_of_nonneg_left h2 hq0]
      _ ≤ C ^ p * (M₀ * convGaussPDF pData (2 * rescaledVariance b) z) :=
          mul_le_mul_of_nonneg_left (hM₀ t ht z) (by positivity)
      _ = C ^ p * M₀ * convGaussPDF pData (2 * rescaledVariance b) z := by ring

end Papers.arxiv_2508_16306
