module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Marcel T. Dje, Eyram A. K. Schwinger, and Benoit F.
Sehba, "Some inequalities for the beta function and its ratios", arXiv:2508.02327,
https://arxiv.org/abs/2508.02327. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_02327/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.BetaDeriv

/-!
# Difference Bounds and Lower Estimates for the Beta Function

Upper and lower bounds on differences `ProbabilityTheory.beta (b + 1) y -
ProbabilityTheory.beta (a + 1) y` and a resulting lower bound on `ProbabilityTheory.beta a y`
from Dje–Schwinger–Sehba (*Some inequalities for the beta function and its ratios*,
`arXiv:2508.02327`, `1_Revision_2_bis_final.tex`).

Writing `g(x, y) = B(x + 1, y) = ∫_0^1 t^x (1 - t)^(y - 1) dt`, its `x`-derivative takes the form
`∂_x g(x, y) = -(1 / 4) ∫_0^1 Φ_{x,y}(t) (-4 t log t) dt`, where `Φ_{x,y}(t) = t^(x - 1) *
(1 - t)^(y - 1)` and `(-4 t log t) dt` is a probability density on `(0, 1)` with barycenter
`∫_0^1 (-4 t^2 log t) dt = 4 / 9`. Concavity of `Φ_{x,y}` for `(x, y) ∈ [1, 2] × [1, 2]` and
convexity for `x ≤ 1, 2 ≤ y` or `2 ≤ x, y ≤ 1` yield tangent-line Jensen bounds on `∂_x g(x, y)`
at `t = 4 / 9`, which integrate to exponential-base `(4 / 9)` difference estimates.

## Main declarations

- `Papers.arxiv_2508_02327.concaveOn_beta_integrand`,
  `Papers.arxiv_2508_02327.convexOn_beta_integrand_left`,
  `Papers.arxiv_2508_02327.convexOn_beta_integrand_right`: concavity and convexity regimes of the
  beta integrand `t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)` on `(0, 1)`.
- `Papers.arxiv_2508_02327.integral_neg_four_mul_log`,
  `Papers.arxiv_2508_02327.integral_neg_four_sq_mul_log`: unit total mass and `4 / 9` first
  moment of `(-4 t log t) dt` on `[0, 1]`.
- `Papers.arxiv_2508_02327.beta_diff_lower`, `Papers.arxiv_2508_02327.beta_diff_upper`: lower
  and upper bounds for `beta (b + 1) y - beta (a + 1) y`.
- `Papers.arxiv_2508_02327.beta_lower_of_two_le`: lower bound on `beta a y` for `0 < y < 1` and
  `2 ≤ a`.

## Source correspondence

Coverage of `1_Revision_2_bis_final.tex`:
- `\label{thm:main5}` (lines 736–766):
  - Proof convexity/concavity regimes (line 751):
    `Papers.arxiv_2508_02327.concaveOn_beta_integrand`,
    `Papers.arxiv_2508_02327.convexOn_beta_integrand_left`,
    `Papers.arxiv_2508_02327.convexOn_beta_integrand_right`.
  - Proof density moments (lines 755–758):
    `Papers.arxiv_2508_02327.integral_neg_four_mul_log`,
    `Papers.arxiv_2508_02327.integral_neg_four_sq_mul_log`.
  - `\label{eq:main51}` (item (1), lines 739–742): `Papers.arxiv_2508_02327.beta_diff_lower`.
  - `\label{eq:main52}` (item (2), lines 743–746): `Papers.arxiv_2508_02327.beta_diff_upper`.
- `\label{cor:main4}` (`\label{eq:main52cor}`, lines 768–781):
  `Papers.arxiv_2508_02327.beta_lower_of_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02327

open MeasureTheory Set

/-! ### Section 1: Convexity and Concavity of the Beta Integrand on `(0, 1)` -/

private noncomputable def betaIntegrand (p q t : ℝ) : ℝ :=
  t ^ p * (1 - t) ^ q

private noncomputable def dBetaIntegrand (p q t : ℝ) : ℝ :=
  p * (t ^ (p - 1) * (1 - t) ^ q) - q * (t ^ p * (1 - t) ^ (q - 1))

private noncomputable def ddBetaIntegrand (p q t : ℝ) : ℝ :=
  p * (p - 1) * (t ^ (p - 2) * (1 - t) ^ q) -
    2 * p * q * (t ^ (p - 1) * (1 - t) ^ (q - 1)) +
    q * (q - 1) * (t ^ p * (1 - t) ^ (q - 2))

private lemma hasDerivAt_betaIntegrand (p q : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (betaIntegrand p q) (dBetaIntegrand p q t) t :=
  TauCeti.hasDerivAt_rpow_mul_one_sub_rpow p q (Or.inl ht.1.ne') (Or.inl ht.2.ne)

private lemma hasDerivAt_dBetaIntegrand (p q : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (dBetaIntegrand p q) (ddBetaIntegrand p q t) t := by
  have hd1 := (TauCeti.hasDerivAt_rpow_mul_one_sub_rpow (p - 1) q
    (Or.inl ht.1.ne') (Or.inl ht.2.ne)).const_mul p
  have hd2 := (TauCeti.hasDerivAt_rpow_mul_one_sub_rpow p (q - 1)
    (Or.inl ht.1.ne') (Or.inl ht.2.ne)).const_mul q
  refine (hd1.sub hd2).congr_deriv ?_
  dsimp [ddBetaIntegrand]
  rw [show p - 1 - 1 = p - 2 by ring, show q - 1 - 1 = q - 2 by ring]
  ring

private lemma continuousOn_betaIntegrand (p q : ℝ) :
    ContinuousOn (betaIntegrand p q) (Ioo (0 : ℝ) 1) :=
  fun _ ht ↦ (hasDerivAt_betaIntegrand p q ht).continuousAt.continuousWithinAt

private lemma convexOn_betaIntegrand_of_dd_nonneg {p q : ℝ}
    (hc1 : 0 ≤ p * (p - 1)) (hc2 : 2 * p * q ≤ 0) (hc3 : 0 ≤ q * (q - 1)) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ t ^ p * (1 - t) ^ q) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 1)
    (continuousOn_betaIntegrand p q)
    (fun t ht ↦ (hasDerivAt_betaIntegrand p q (by simpa [interior_Ioo] using ht)).hasDerivWithinAt)
    (fun t ht ↦ (hasDerivAt_dBetaIntegrand p q (by simpa [interior_Ioo] using ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using ht
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht'.2.le
  have hker1 : 0 ≤ t ^ (p - 2) * (1 - t) ^ q :=
    mul_nonneg (Real.rpow_nonneg ht'.1.le _) (Real.rpow_nonneg h1t _)
  have hker2 : 0 ≤ t ^ (p - 1) * (1 - t) ^ (q - 1) :=
    mul_nonneg (Real.rpow_nonneg ht'.1.le _) (Real.rpow_nonneg h1t _)
  have hker3 : 0 ≤ t ^ p * (1 - t) ^ (q - 2) :=
    mul_nonneg (Real.rpow_nonneg ht'.1.le _) (Real.rpow_nonneg h1t _)
  dsimp [ddBetaIntegrand]
  nlinarith [mul_nonneg hc1 hker1, mul_nonpos_of_nonpos_of_nonneg hc2 hker2,
    mul_nonneg hc3 hker3]

/-- For `1 ≤ x ≤ 2` and `1 ≤ y ≤ 2`, the beta integrand `t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)` is
concave on `(0, 1)`. -/
theorem concaveOn_beta_integrand {x y : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (hy1 : 1 ≤ y)
    (hy2 : y ≤ 2) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioo 0 1)
    (continuousOn_betaIntegrand (x - 1) (y - 1))
    (fun t ht ↦ (hasDerivAt_betaIntegrand (x - 1) (y - 1)
      (by simpa [interior_Ioo] using ht)).hasDerivWithinAt)
    (fun t ht ↦ (hasDerivAt_dBetaIntegrand (x - 1) (y - 1)
      (by simpa [interior_Ioo] using ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using ht
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht'.2.le
  have hker1 : 0 ≤ t ^ (x - 1 - 2) * (1 - t) ^ (y - 1) :=
    mul_nonneg (Real.rpow_nonneg ht'.1.le _) (Real.rpow_nonneg h1t _)
  have hker2 : 0 ≤ t ^ (x - 1 - 1) * (1 - t) ^ (y - 1 - 1) :=
    mul_nonneg (Real.rpow_nonneg ht'.1.le _) (Real.rpow_nonneg h1t _)
  have hker3 : 0 ≤ t ^ (x - 1) * (1 - t) ^ (y - 1 - 2) :=
    mul_nonneg (Real.rpow_nonneg ht'.1.le _) (Real.rpow_nonneg h1t _)
  have hc1 : (x - 1) * (x - 1 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hc2 : 0 ≤ 2 * (x - 1) * (y - 1) :=
    mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)
  have hc3 : (y - 1) * (y - 1 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  dsimp [ddBetaIntegrand]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hc1 hker1, mul_nonneg hc2 hker2,
    mul_nonpos_of_nonpos_of_nonneg hc3 hker3]

/-- For `x ≤ 1` and `2 ≤ y`, the beta integrand `t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)` is convex on
`(0, 1)`. -/
theorem convexOn_beta_integrand_left {x y : ℝ} (hx1 : x ≤ 1) (hy : 2 ≤ y) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)) :=
  convexOn_betaIntegrand_of_dd_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (by linarith)) (by linarith))
    (mul_nonneg (by linarith) (by linarith))

/-- For `2 ≤ x` and `y ≤ 1`, the beta integrand `t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)` is convex on
`(0, 1)`. -/
theorem convexOn_beta_integrand_right {x y : ℝ} (hx : 2 ≤ x) (hy1 : y ≤ 1) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)) :=
  convexOn_betaIntegrand_of_dd_nonneg
    (mul_nonneg (by linarith) (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (by linarith)) (by linarith))
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

/-! ### Section 2: Normalization and First Moment of `(-4 t log t) dt` -/

private lemma nonpole_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The density `-4 * t * Real.log t` has unit integral on `[0, 1]`. -/
theorem integral_neg_four_mul_log :
    ∫ t in (0 : ℝ)..1, (-4 : ℝ) * t * Real.log t = 1 := by
  have hbase := MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log (a := 2) (b := 1)
    (by norm_num) zero_lt_one
  have hcongr : ∫ t in (0 : ℝ)..1, t * Real.log t =
      ∫ t in (0 : ℝ)..1, t ^ ((2 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1) * Real.log t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    norm_num
  have hdig : Real.digamma (2 + 1) = Real.digamma 2 + 1 / 2 :=
    Real.digamma_apply_add_one (nonpole_of_pos two_pos)
  rw [ProbabilityTheory.beta_one_right two_pos, hdig] at hbase
  have htlog : ∫ t in (0 : ℝ)..1, t * Real.log t = -1 / 4 := by
    rw [hcongr, hbase]
    ring
  calc
    ∫ t in (0 : ℝ)..1, (-4 : ℝ) * t * Real.log t
        = ∫ t in (0 : ℝ)..1, (-4 : ℝ) * (t * Real.log t) := by
          refine intervalIntegral.integral_congr fun t _ ↦ by ring
    _ = (-4 : ℝ) * ∫ t in (0 : ℝ)..1, t * Real.log t := intervalIntegral.integral_const_mul _ _
    _ = 1 := by rw [htlog]; norm_num

/-- The probability density `-4 * t * Real.log t` on `[0, 1]` has mean `4 / 9`. -/
theorem integral_neg_four_sq_mul_log :
    ∫ t in (0 : ℝ)..1, (-4 : ℝ) * t ^ 2 * Real.log t = 4 / 9 := by
  have hbase := MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log (a := 3) (b := 1)
    (by norm_num) zero_lt_one
  have hcongr : ∫ t in (0 : ℝ)..1, t ^ 2 * Real.log t =
      ∫ t in (0 : ℝ)..1, t ^ ((3 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1) * Real.log t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    norm_num [Real.rpow_two]
  have hdig : Real.digamma (3 + 1) = Real.digamma 3 + 1 / 3 :=
    Real.digamma_apply_add_one (nonpole_of_pos (by norm_num))
  rw [ProbabilityTheory.beta_one_right (by norm_num), hdig] at hbase
  have ht2log : ∫ t in (0 : ℝ)..1, t ^ 2 * Real.log t = -1 / 9 := by
    rw [hcongr, hbase]
    ring
  calc
    ∫ t in (0 : ℝ)..1, (-4 : ℝ) * t ^ 2 * Real.log t
        = ∫ t in (0 : ℝ)..1, (-4 : ℝ) * (t ^ 2 * Real.log t) := by
          refine intervalIntegral.integral_congr fun t _ ↦ by ring
    _ = (-4 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ 2 * Real.log t := intervalIntegral.integral_const_mul _ _
    _ = 4 / 9 := by rw [ht2log]; norm_num

/-! ### Section 3: Tangent-Line Jensen Inequalities for `∂_x B(x + 1, y)` -/

private lemma tangent_le_of_convexOn {Φ : ℝ → ℝ} {d x₀ t : ℝ}
    (hconv : ConvexOn ℝ (Ioo (0 : ℝ) 1) Φ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hd : HasDerivAt Φ d x₀) :
    Φ x₀ + d * (t - x₀) ≤ Φ t := by
  rcases lt_trichotomy t x₀ with hlt | rfl | hgt
  · have hsl := hconv.slope_le_of_hasDerivAt ht hx₀ hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · simp
  · have hsl := hconv.le_slope_of_hasDerivAt hx₀ ht hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

private lemma le_tangent_of_concaveOn {Φ : ℝ → ℝ} {d x₀ t : ℝ}
    (hconc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) Φ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hd : HasDerivAt Φ d x₀) :
    Φ t ≤ Φ x₀ + d * (t - x₀) := by
  have hneg := tangent_le_of_convexOn hconc.neg hx₀ ht hd.neg
  simp only [Pi.neg_apply] at hneg
  linarith

private lemma integrableOn_neg_four_mul_log :
    IntegrableOn (fun t : ℝ ↦ (-4 : ℝ) * t * Real.log t) (Ioo (0 : ℝ) 1) volume := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (MeasureTheory.intervalIntegrable_rpow_mul_one_sub_rpow_mul_log (a := 2) (b := 1)
      two_pos zero_lt_one)
  refine IntegrableOn.congr_fun (h.const_mul (-4)) (fun t _ ↦ ?_) measurableSet_Ioo
  norm_num
  ring

private lemma integrableOn_neg_four_sq_mul_log :
    IntegrableOn (fun t : ℝ ↦ (-4 : ℝ) * t ^ 2 * Real.log t) (Ioo (0 : ℝ) 1) volume := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (MeasureTheory.intervalIntegrable_rpow_mul_one_sub_rpow_mul_log (a := 3) (b := 1)
      (by norm_num) zero_lt_one)
  refine IntegrableOn.congr_fun (h.const_mul (-4)) (fun t _ ↦ ?_) measurableSet_Ioo
  norm_num [Real.rpow_two]
  ring

private lemma integral_tangent_neg_four_mul_log (c d : ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, (c + d * (t - 4 / 9)) * ((-4 : ℝ) * t * Real.log t) = c := by
  have hrew : ∀ t : ℝ, (c + d * (t - 4 / 9)) * ((-4 : ℝ) * t * Real.log t) =
      (c - d * (4 / 9)) * ((-4 : ℝ) * t * Real.log t) +
        d * ((-4 : ℝ) * t ^ 2 * Real.log t) := fun t ↦ by ring
  have h1 : ∫ t in Ioo (0 : ℝ) 1, (-4 : ℝ) * t * Real.log t = 1 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_neg_four_mul_log
  have h2 : ∫ t in Ioo (0 : ℝ) 1, (-4 : ℝ) * t ^ 2 * Real.log t = 4 / 9 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_neg_four_sq_mul_log
  simp_rw [hrew]
  rw [integral_add (integrableOn_neg_four_mul_log.const_mul _)
      (integrableOn_neg_four_sq_mul_log.const_mul _),
    integral_const_mul, integral_const_mul, h1, h2]
  ring

private lemma deriv_beta_shift_eq_jensen_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ProbabilityTheory.beta (x + 1) y * (Real.digamma (x + 1) - Real.digamma (x + 1 + y)) =
      -(1 / 4 : ℝ) * ∫ t in Ioo (0 : ℝ) 1,
        betaIntegrand (x - 1) (y - 1) t * ((-4 : ℝ) * t * Real.log t) := by
  have hx1 : 0 < x + 1 := by linarith
  have hlog := MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log hx1 hy
  rw [add_sub_cancel_right, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hlog
  have hcongr : ∫ t in Ioo (0 : ℝ) 1,
      betaIntegrand (x - 1) (y - 1) t * ((-4 : ℝ) * t * Real.log t) =
      (-4 : ℝ) * ∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1) * Real.log t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp [betaIntegrand]
    have hpow : t ^ (x - 1) * t = t ^ x := by
      simpa using (Real.rpow_add_one ht.1.ne' (x - 1)).symm
    calc
      t ^ (x - 1) * (1 - t) ^ (y - 1) * ((-4 : ℝ) * t * Real.log t)
          = (-4 : ℝ) * ((t ^ (x - 1) * t) * (1 - t) ^ (y - 1) * Real.log t) := by ring
      _ = (-4 : ℝ) * (t ^ x * (1 - t) ^ (y - 1) * Real.log t) := by rw [hpow]
  rw [hcongr, hlog]
  ring

private lemma integrableOn_betaIntegrand_mul_density {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ betaIntegrand (x - 1) (y - 1) t * ((-4 : ℝ) * t * Real.log t))
      (Ioo (0 : ℝ) 1) volume := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (MeasureTheory.intervalIntegrable_rpow_mul_rpow_sub_one_mul_log hx (by linarith : -1 < y))
  refine IntegrableOn.congr_fun (hint.const_mul (-4)) (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp [betaIntegrand]
  have hpow : t ^ (x - 1) * t = t ^ x := by
    simpa using (Real.rpow_add_one ht.1.ne' (x - 1)).symm
  calc
    (-4 : ℝ) * (t ^ x * (1 - t) ^ (y - 1) * Real.log t)
        = (-4 : ℝ) * ((t ^ (x - 1) * t) * (1 - t) ^ (y - 1) * Real.log t) := by rw [hpow]
    _ = t ^ (x - 1) * (1 - t) ^ (y - 1) * ((-4 : ℝ) * t * Real.log t) := by ring

private lemma integrableOn_tangent_neg_four_mul_log (c d : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (c + d * (t - 4 / 9)) * ((-4 : ℝ) * t * Real.log t))
      (Ioo (0 : ℝ) 1) volume := by
  refine IntegrableOn.congr_fun
    ((integrableOn_neg_four_mul_log.const_mul (c - d * (4 / 9))).add
      (integrableOn_neg_four_sq_mul_log.const_mul d))
    (fun t _ ↦ ?_) measurableSet_Ioo
  simp only [Pi.add_apply]
  ring

private lemma deriv_beta_shift_ge_of_concave {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hconc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (betaIntegrand (x - 1) (y - 1))) :
    -(1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (x - 1) ≤
      ProbabilityTheory.beta (x + 1) y * (Real.digamma (x + 1) - Real.digamma (x + 1 + y)) := by
  have hm : (4 / 9 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  let d : ℝ := dBetaIntegrand (x - 1) (y - 1) (4 / 9)
  have hd : HasDerivAt (betaIntegrand (x - 1) (y - 1)) d (4 / 9) :=
    hasDerivAt_betaIntegrand (x - 1) (y - 1) hm
  have hmono : ∫ t in Ioo (0 : ℝ) 1,
        betaIntegrand (x - 1) (y - 1) t * ((-4 : ℝ) * t * Real.log t) ≤
      ∫ t in Ioo (0 : ℝ) 1,
        (betaIntegrand (x - 1) (y - 1) (4 / 9) + d * (t - 4 / 9)) *
          ((-4 : ℝ) * t * Real.log t) := by
    refine setIntegral_mono_on (integrableOn_betaIntegrand_mul_density hx hy)
      (integrableOn_tangent_neg_four_mul_log _ d) measurableSet_Ioo fun t ht ↦ ?_
    have hw : 0 ≤ (-4 : ℝ) * t * Real.log t := by
      have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
      nlinarith [ht.1]
    exact mul_le_mul_of_nonneg_right (le_tangent_of_concaveOn hconc hm ht hd) hw
  rw [integral_tangent_neg_four_mul_log] at hmono
  rw [deriv_beta_shift_eq_jensen_integral hx hy]
  have hval : betaIntegrand (x - 1) (y - 1) (4 / 9) =
      (4 / 9 : ℝ) ^ (x - 1) * (5 / 9 : ℝ) ^ (y - 1) := by
    dsimp [betaIntegrand]
    norm_num
  rw [hval] at hmono
  linarith

private lemma deriv_beta_shift_le_of_convex {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hconv : ConvexOn ℝ (Ioo (0 : ℝ) 1) (betaIntegrand (x - 1) (y - 1))) :
    ProbabilityTheory.beta (x + 1) y * (Real.digamma (x + 1) - Real.digamma (x + 1 + y)) ≤
      -(1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (x - 1) := by
  have hm : (4 / 9 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  let d : ℝ := dBetaIntegrand (x - 1) (y - 1) (4 / 9)
  have hd : HasDerivAt (betaIntegrand (x - 1) (y - 1)) d (4 / 9) :=
    hasDerivAt_betaIntegrand (x - 1) (y - 1) hm
  have hmono : ∫ t in Ioo (0 : ℝ) 1,
        (betaIntegrand (x - 1) (y - 1) (4 / 9) + d * (t - 4 / 9)) *
          ((-4 : ℝ) * t * Real.log t) ≤
      ∫ t in Ioo (0 : ℝ) 1,
        betaIntegrand (x - 1) (y - 1) t * ((-4 : ℝ) * t * Real.log t) := by
    refine setIntegral_mono_on (integrableOn_tangent_neg_four_mul_log _ d)
      (integrableOn_betaIntegrand_mul_density hx hy) measurableSet_Ioo fun t ht ↦ ?_
    have hw : 0 ≤ (-4 : ℝ) * t * Real.log t := by
      have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
      nlinarith [ht.1]
    exact mul_le_mul_of_nonneg_right (tangent_le_of_convexOn hconv hm ht hd) hw
  rw [integral_tangent_neg_four_mul_log] at hmono
  rw [deriv_beta_shift_eq_jensen_integral hx hy]
  have hval : betaIntegrand (x - 1) (y - 1) (4 / 9) =
      (4 / 9 : ℝ) ^ (x - 1) * (5 / 9 : ℝ) ^ (y - 1) := by
    dsimp [betaIntegrand]
    norm_num
  rw [hval] at hmono
  linarith

/-! ### Section 4: Difference Bounds and Beta Lower Bound -/

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hf'

private lemma hasDerivAt_exp_four_ninths (y x : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ 1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (u - 1))
      (-(1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (x - 1)) x := by
  have hlog32 : Real.log (3 / 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog49 : Real.log (4 / 9) = -2 * Real.log (3 / 2) := by
    rw [show (4 / 9 : ℝ) = ((3 / 2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have hrpow : HasDerivAt (fun u : ℝ ↦ (4 / 9 : ℝ) ^ (u - 1))
      (Real.log (4 / 9) * (4 / 9 : ℝ) ^ (x - 1)) x := by
    simpa [Function.comp_def] using
      ((hasDerivAt_id' x).sub_const 1).const_rpow (by norm_num : (0 : ℝ) < 4 / 9)
  refine (hrpow.const_mul (1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1))).congr_deriv ?_
  rw [hlog49]
  field_simp [hlog32]
  ring

private lemma hasDerivAt_beta_shift_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.beta (u + 1) y)
      (ProbabilityTheory.beta (x + 1) y * (Real.digamma (x + 1) - Real.digamma (x + 1 + y))) x := by
  simpa [Function.comp_def] using
    (ProbabilityTheory.hasDerivAt_beta_left (by linarith : 0 < x + 1) hy).comp x
      ((hasDerivAt_id' x).add_const 1)

/-- Lower bound on `ProbabilityTheory.beta (b + 1) y - ProbabilityTheory.beta (a + 1) y` for
`1 ≤ y ≤ 2` and `1 ≤ a < b ≤ 2`. -/
theorem beta_diff_lower {a b y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) (ha1 : 1 ≤ a) (hab : a < b)
    (hb2 : b ≤ 2) :
    ProbabilityTheory.beta (a + 1) y +
        1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) *
          ((4 / 9 : ℝ) ^ (b - 1) - (4 / 9 : ℝ) ^ (a - 1)) ≤
      ProbabilityTheory.beta (b + 1) y := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  let G : ℝ → ℝ := fun x ↦
    ProbabilityTheory.beta (x + 1) y -
      1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (x - 1)
  have hG_deriv : ∀ x ∈ Icc a b, HasDerivAt G
      (ProbabilityTheory.beta (x + 1) y * (Real.digamma (x + 1) - Real.digamma (x + 1 + y)) -
        (-(1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (x - 1))) x := fun x hx ↦
    (hasDerivAt_beta_shift_one (lt_of_lt_of_le zero_lt_one (le_trans ha1 hx.1)) hy0).sub
      (hasDerivAt_exp_four_ninths y x)
  have hmono : MonotoneOn G (Icc a b) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc a b) hG_deriv fun x hx ↦ by
      have hx_Ioo : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      have hx1 : 1 ≤ x := le_trans ha1 hx_Ioo.1.le
      have hx2 : x ≤ 2 := le_trans hx_Ioo.2.le hb2
      have hge := deriv_beta_shift_ge_of_concave (lt_of_lt_of_le zero_lt_one hx1) hy0
        (concaveOn_beta_integrand hx1 hx2 hy1 hy2)
      linarith
  have hGab : G a ≤ G b := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  dsimp [G] at hGab
  linarith

private lemma beta_diff_upper_of_convex {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y)
    (hconv : ∀ x ∈ Ioo a b, ConvexOn ℝ (Ioo (0 : ℝ) 1) (betaIntegrand (x - 1) (y - 1))) :
    ProbabilityTheory.beta (b + 1) y ≤
      ProbabilityTheory.beta (a + 1) y +
        1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) *
          ((4 / 9 : ℝ) ^ (b - 1) - (4 / 9 : ℝ) ^ (a - 1)) := by
  let G : ℝ → ℝ := fun x ↦
    1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (x - 1) -
      ProbabilityTheory.beta (x + 1) y
  have hG_deriv : ∀ x ∈ Icc a b, HasDerivAt G
      (-(1 / 4 : ℝ) * (5 / 9 : ℝ) ^ (y - 1) * (4 / 9 : ℝ) ^ (x - 1) -
        ProbabilityTheory.beta (x + 1) y * (Real.digamma (x + 1) - Real.digamma (x + 1 + y))) x :=
    fun x hx ↦ (hasDerivAt_exp_four_ninths y x).sub
      (hasDerivAt_beta_shift_one (lt_of_lt_of_le ha hx.1) hy)
  have hmono : MonotoneOn G (Icc a b) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc a b) hG_deriv fun x hx ↦ by
      have hx_Ioo : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      have hle := deriv_beta_shift_le_of_convex (lt_trans ha hx_Ioo.1) hy (hconv x hx_Ioo)
      linarith
  have hGab : G a ≤ G b := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  dsimp [G] at hGab
  linarith

/-- Upper bound on `ProbabilityTheory.beta (b + 1) y` in terms of
`ProbabilityTheory.beta (a + 1) y` when `(2 < y ∧ 0 < a < b ≤ 1)` or `(0 < y < 1 ∧ 2 ≤ a < b)`. -/
theorem beta_diff_upper {a b y : ℝ}
    (h : (2 < y ∧ 0 < a ∧ a < b ∧ b ≤ 1) ∨ (0 < y ∧ y < 1 ∧ 2 ≤ a ∧ a < b)) :
    ProbabilityTheory.beta (b + 1) y ≤
      ProbabilityTheory.beta (a + 1) y +
        1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) *
          ((4 / 9 : ℝ) ^ (b - 1) - (4 / 9 : ℝ) ^ (a - 1)) := by
  rcases h with ⟨hy2, ha0, hab, hb1⟩ | ⟨hy0, hy1, ha2, hab⟩
  · exact beta_diff_upper_of_convex ha0 hab (lt_trans zero_lt_two hy2) fun x hx ↦
      convexOn_beta_integrand_left (le_trans hx.2.le hb1) hy2.le
  · exact beta_diff_upper_of_convex (lt_of_lt_of_le zero_lt_two ha2) hab hy0 fun x hx ↦
      convexOn_beta_integrand_right (le_trans ha2 hx.1.le) hy1.le

/-- Lower bound on `ProbabilityTheory.beta a y` for `0 < y < 1` and `2 ≤ a`, deduced from
`beta_diff_upper` at `b = a + 1`. -/
theorem beta_lower_of_two_le {a y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (ha : 2 ≤ a) :
    1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ y * (4 / 9 : ℝ) ^ (a - 1) *
        ((a + y) * (a + y + 1) / (a * y)) ≤
      ProbabilityTheory.beta a y := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_two ha
  have hay : 0 < a + y := add_pos ha0 hy0
  have hay1 : 0 < a + y + 1 := by linarith
  have hdiff := beta_diff_upper (a := a) (b := a + 1) (y := y)
    (Or.inr ⟨hy0, hy1, ha, lt_add_one a⟩)
  have hstep1 : ProbabilityTheory.beta ((a + 1) + 1) y =
      (a + 1) / (a + 1 + y) * ProbabilityTheory.beta (a + 1) y :=
    ProbabilityTheory.beta_add_one_left (by linarith) (by linarith)
  have hstep0 : ProbabilityTheory.beta (a + 1) y = a / (a + y) * ProbabilityTheory.beta a y :=
    ProbabilityTheory.beta_add_one_left ha0.ne' hay.ne'
  have hrpow49 : (4 / 9 : ℝ) ^ (a + 1 - 1) - (4 / 9 : ℝ) ^ (a - 1) =
      -(5 / 9 : ℝ) * (4 / 9 : ℝ) ^ (a - 1) := by
    have h1 : a + 1 - 1 = (a - 1) + 1 := by ring
    rw [h1, Real.rpow_add_one (by norm_num : (4 / 9 : ℝ) ≠ 0) (a - 1)]
    ring
  have hrpow59 : (5 / 9 : ℝ) ^ (y - 1) * (-(5 / 9 : ℝ) * (4 / 9 : ℝ) ^ (a - 1)) =
      -((5 / 9 : ℝ) ^ y * (4 / 9 : ℝ) ^ (a - 1)) := by
    have h1 := Real.rpow_add_one (by norm_num : (5 / 9 : ℝ) ≠ 0) (y - 1)
    rw [sub_add_cancel] at h1
    linear_combination (4 / 9 : ℝ) ^ (a - 1) * h1
  rw [hstep1, hstep0, hrpow49] at hdiff
  have hcomb : 1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) *
      (-(5 / 9 : ℝ) * (4 / 9 : ℝ) ^ (a - 1)) =
      -(1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ y * (4 / 9 : ℝ) ^ (a - 1)) := by
    calc
      1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ (y - 1) *
          (-(5 / 9 : ℝ) * (4 / 9 : ℝ) ^ (a - 1))
          = 1 / (8 * Real.log (3 / 2)) *
              ((5 / 9 : ℝ) ^ (y - 1) * (-(5 / 9 : ℝ) * (4 / 9 : ℝ) ^ (a - 1))) := by ring
      _ = -(1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ y * (4 / 9 : ℝ) ^ (a - 1)) := by
          rw [hrpow59]; ring
  rw [hcomb] at hdiff
  have hbeta_diff : a / (a + y) * ProbabilityTheory.beta a y -
      (a + 1) / (a + 1 + y) * (a / (a + y) * ProbabilityTheory.beta a y) =
      a * y / ((a + y) * (a + y + 1)) * ProbabilityTheory.beta a y := by
    field_simp [hay.ne', hay1.ne', (show a + 1 + y = a + y + 1 by ring)]
    ring
  have hineq : 1 / (8 * Real.log (3 / 2)) * (5 / 9 : ℝ) ^ y * (4 / 9 : ℝ) ^ (a - 1) ≤
      a * y / ((a + y) * (a + y + 1)) * ProbabilityTheory.beta a y := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hineq
    (show 0 ≤ (a + y) * (a + y + 1) / (a * y) by positivity)
  have hrhs_cancel : a * y / ((a + y) * (a + y + 1)) * ProbabilityTheory.beta a y *
      ((a + y) * (a + y + 1) / (a * y)) = ProbabilityTheory.beta a y := by
    field_simp [ha0.ne', hy0.ne', hay.ne', hay1.ne']
  rwa [hrhs_cancel] at hmul

end Papers.arxiv_2508_02327
