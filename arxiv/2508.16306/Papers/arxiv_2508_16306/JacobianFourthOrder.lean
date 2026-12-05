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

public import Papers.arxiv_2508_16306.SpatialChiSquared

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fourth-Order Gaussian Derivatives and Third-Order Score Bounds (`arXiv:2508.16306v1`)

This module establishes the fourth-order spatial Gaussian derivative formula for `q_t(z)`,
the third-order spatial partial quotient rule for `s_r(t, z)`, and uniform `[a, b] ⊂ (0, ∞)`
pointwise bounds in terms of `posteriorQuarticMoment`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.posteriorQuarticMoment`: posterior fourth polynomial moment
  `∫ y, (1 + ‖y - z‖)^4 ∂P(dy | z)`.
* `Papers.arxiv_2508_16306.one_le_posteriorQuarticMoment`,
  `Papers.arxiv_2508_16306.posteriorCubeMoment_le_quartic`: lower and comparison bounds.
* `Papers.arxiv_2508_16306.integrable_volume_of_density_mul_quartic_bound`,
  `Papers.arxiv_2508_16306.integral_rescaledMarginal_eq`: Lebesgue integrability and marginal
  expectation bridge.
* `Papers.arxiv_2508_16306.coordDeriv_three_rescaledScore_eq`,
  `Papers.arxiv_2508_16306.pointwise_quartic_bounds`: third-order spatial score partial identity
  and uniform polynomial-envelope bounds on `[a, b] ⊂ (0, ∞)`.

## Source correspondence

* `main.tex`, supporting regularity infrastructure for Lemma A.16
  (, lines 894–907).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff Filter
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Algebraic and Continuity Helpers -/

private theorem frob_norm_sq_eq_sum_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem mul_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x * y| ≤ (a * b) * B ^ (k + l) := by
  rw [abs_mul, pow_add]
  have hm := mul_le_mul hx hy (abs_nonneg _) (mul_nonneg ha (pow_nonneg (by linarith) k))
  linarith [show a * B ^ k * (b * B ^ l) = a * b * (B ^ k * B ^ l) by ring]

private theorem add_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x + y| ≤ (a + b) * B ^ (max k l) := by
  have hx' := hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left k l)) ha)
  have hy' := hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right k l)) hb)
  exact (abs_add_le x y).trans (by linarith)

private theorem sub_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x - y| ≤ (a + b) * B ^ (max k l) := by
  rw [sub_eq_add_neg]
  exact add_pow_bound hB ha hb hx (by rwa [abs_neg])

private theorem coordDeriv_mul_local {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun w ↦ f w * g w) z =
      coordDeriv i f z * g z + f z * coordDeriv i g z := by
  rw [coordDeriv_def, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_def]
  ring

private lemma hasFDerivAt_fun_div_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasFDerivAt (fun w ↦ (g w)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul := hf.fun_mul hinv
  have hfn : (fun w ↦ f w * (g w)⁻¹) = fun w ↦ f w / g w :=
    funext fun w ↦ (div_eq_mul_inv _ _).symm
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  field_simp; ring

private theorem coordDeriv_div_pos {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hg0 : g z ≠ 0) :
    coordDeriv i (fun w ↦ f w / g w) z =
      coordDeriv i f z / g z - (f z / g z) * (coordDeriv i g z / g z) := by
  rw [coordDeriv_def, (hasFDerivAt_fun_div_local hf.hasFDerivAt hg.hasFDerivAt hg0).fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul, ← coordDeriv_def]
  field_simp [hg0]

/-! ### Posterior Quartic Moment and Integrability Bridges -/

/-- Posterior fourth polynomial moment `∫ y, (1 + ‖y - z‖)^4 ∂P(dy | z)`. -/
def posteriorQuarticMoment {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, (1 + ‖y - z‖) ^ 4 ∂posteriorMeasure pData t z

/-- Definitional unfolding of `posteriorQuarticMoment`. -/
theorem posteriorQuarticMoment_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    posteriorQuarticMoment pData t z = ∫ y, (1 + ‖y - z‖) ^ 4 ∂posteriorMeasure pData t z := by
  rfl

/-- Lower bound `1 ≤ posteriorQuarticMoment pData t z` for `t > 0`. -/
theorem one_le_posteriorQuarticMoment {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    1 ≤ posteriorQuarticMoment pData t z := by
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht z
  rw [posteriorQuarticMoment_def]
  have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂posteriorMeasure pData t z := by
    simp
  nth_rw 1 [h1]
  refine integral_mono (integrable_const 1)
    (integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop) (C := 1) (N := 4)
      zero_le_one fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]) fun y ↦ ?_
  have : (1 : ℝ) ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
  exact one_le_pow₀ this

/-- Monotonicity comparison `posteriorCubeMoment pData t z ≤ posteriorQuarticMoment pData t z`. -/
theorem posteriorCubeMoment_le_quartic {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    posteriorCubeMoment pData t z ≤ posteriorQuarticMoment pData t z := by
  rw [posteriorCubeMoment_def, posteriorQuarticMoment_def]
  refine integral_mono
    (integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop) (C := 1) (N := 3)
      zero_le_one fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul])
    (integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop) (C := 1) (N := 4)
      zero_le_one fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]) fun y ↦ ?_
  have h1 : 1 ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
  exact pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 4)

/-- Lebesgue integrability of `f` from a polynomial bound in `rescaledDensity * quartic^k`. -/
theorem integrable_volume_of_density_mul_quartic_bound {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf_bdd : ∀ z,
      ‖f z‖ ≤ C * rescaledDensity pData t z * (posteriorQuarticMoment pData t z) ^ k) :
    Integrable f volume := by
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ht le_rfl 4 k
  refine ((integrable_convGaussPDF pData
    (mul_pos two_pos (rescaledVariance_pos ht))).const_mul (C * M)).mono' hf_meas
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hMz : rescaledDensity pData t z * (posteriorQuarticMoment pData t z) ^ k ≤
      M * convGaussPDF pData (2 * rescaledVariance t) z := by
    simpa [posteriorQuarticMoment] using hM t ⟨le_rfl, le_rfl⟩ z
  linarith [hf_bdd z, mul_le_mul_of_nonneg_left hMz hC]

/-- Density integration bridge `∫ z, f z ∂rescaledMarginal pData t = ∫ z, q_t(z) * f z`. -/
theorem integral_rescaledMarginal_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z, f z ∂rescaledMarginal pData t = ∫ z, rescaledDensity pData t z * f z := by
  have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
  rw [rescaledMarginal_eq_withDensity pData ht,
    integral_withDensity_eq_integral_toReal_smul hq_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z)]

/-! ### Fourth-Order Gaussian Spatial Derivatives and Third-Order Score Partials -/

private theorem hasFDerivAt_gaussPDF_local {d : ℕ} {v : ℝ} (hv : 0 < v)
    (y z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussPDF d v y)
      (innerSL ℝ ((gaussPDF d v y z * v⁻¹) • (y - z))) z := by
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w - y‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (z - y))) z := by
    refine (hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub y z)).congr_fderiv
      ?_
    ext h; simp
  have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w - y‖ ^ 2 / (2 * v))
      (innerSL ℝ (v⁻¹ • (y - z))) z := by
    have hfn : (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w - y‖ ^ 2 / (2 * v)) =
        fun w ↦ (2 * v)⁻¹ * (-(‖w - y‖ ^ 2)) := by
      ext w; ring
    rw [hfn]
    refine ((hnorm.neg).const_mul (2 * v)⁻¹).congr_fderiv ?_
    ext h
    simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_smul_left,
      inner_sub_left, smul_eq_mul]
    have hv_ne : v ≠ 0 := hv.ne'
    field_simp; ring
  have hfn : gaussPDF d v y =
      fun w ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖w - y‖ ^ 2 / (2 * v)) :=
    funext fun w ↦ gaussPDF_def d v y w
  rw [hfn]
  refine ((((Real.hasDerivAt_exp _).comp_hasFDerivAt z harg).const_mul
    ((2 * Real.pi * v) ^ (-(d : ℝ) / 2)))).congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private def gaussPoly3 {d : ℕ} (v : ℝ) (y : EuclideanSpace ℝ (Fin d)) (i j k : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (v⁻¹ * (y i - z i)) * (v⁻¹ * (y j - z j)) * (v⁻¹ * (y k - z k)) -
    v⁻¹ *
      ((if j = i then (1 : ℝ) else 0) * (v⁻¹ * (y k - z k)) +
        (if k = i then (1 : ℝ) else 0) * (v⁻¹ * (y j - z j)) +
        (if k = j then (1 : ℝ) else 0) * (v⁻¹ * (y i - z i)))

private def gaussPoly3Deriv {d : ℕ} (v : ℝ) (y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(v⁻¹ * (if l = i then (1 : ℝ) else 0)) * (v⁻¹ * (y j - z j)) * (v⁻¹ * (y k - z k)) -
    (v⁻¹ * (y i - z i)) * (v⁻¹ * (if l = j then (1 : ℝ) else 0)) * (v⁻¹ * (y k - z k)) -
    (v⁻¹ * (y i - z i)) * (v⁻¹ * (y j - z j)) * (v⁻¹ * (if l = k then (1 : ℝ) else 0)) +
    v⁻¹ *
      ((if j = i then (1 : ℝ) else 0) * (v⁻¹ * (if l = k then (1 : ℝ) else 0)) +
        (if k = i then (1 : ℝ) else 0) * (v⁻¹ * (if l = j then (1 : ℝ) else 0)) +
        (if k = j then (1 : ℝ) else 0) * (v⁻¹ * (if l = i then (1 : ℝ) else 0)))

private theorem coordDeriv_three_gaussPDF_local {d : ℕ} {v : ℝ} (hv : 0 < v) (i j k : Fin d)
    (y z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv k (coordDeriv j (coordDeriv i (gaussPDF d v y))) z =
      gaussPDF d v y z * gaussPoly3 v y i j k z := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun m ↦ innerSL ℝ (EuclideanSpace.single m (1 : ℝ))
  have hlin : ∀ m : Fin d, ∀ w : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y m - u m))
        (-v⁻¹ • proj m) w := fun m w ↦ by
    have hfn : (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y m - u m)) =
        fun u ↦ v⁻¹ * y m - v⁻¹ * proj m u :=
      funext fun u ↦ by simp [proj, EuclideanSpace.inner_single_left, mul_sub]
    rw [hfn]
    convert (hasFDerivAt_const (v⁻¹ * y m) w).sub ((proj m).hasFDerivAt.const_mul v⁻¹) using 1
    ext h; simp [proj, EuclideanSpace.inner_single_left]
  have h1 : coordDeriv i (gaussPDF d v y) =
      fun u ↦ gaussPDF d v y u * (v⁻¹ * (y i - u i)) := funext fun u ↦ by
    rw [coordDeriv_def, (hasFDerivAt_gaussPDF_local hv y u).fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, mul_assoc]
  have h2 : coordDeriv j (coordDeriv i (gaussPDF d v y)) =
      fun w ↦ gaussPDF d v y w *
        ((v⁻¹ * (y i - w i)) * (v⁻¹ * (y j - w j)) -
          v⁻¹ * (if j = i then (1 : ℝ) else 0)) := funext fun w ↦ by
    rw [h1, coordDeriv_def, ((hasFDerivAt_gaussPDF_local hv y w).fun_mul (hlin i w)).fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, proj,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul,
      PiLp.smul_apply, PiLp.sub_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp; ring
    · simp [hij.symm]; ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (v⁻¹ * (y i - w i)) * (v⁻¹ * (y j - w j)) - v⁻¹ * (if j = i then (1 : ℝ) else 0))
      ((v⁻¹ * (y i - z i)) • (-v⁻¹ • proj j) +
        (v⁻¹ * (y j - z j)) • (-v⁻¹ • proj i)) z := by
    simpa [add_comm] using
      ((hlin i z).fun_mul (hlin j z)).sub_const (v⁻¹ * (if j = i then (1 : ℝ) else 0))
  rw [h2, coordDeriv_def, ((hasFDerivAt_gaussPDF_local hv y z).fun_mul hP).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, proj,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul,
    PiLp.smul_apply, PiLp.sub_apply, gaussPoly3]
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i k with rfl | hik
    · simp; ring
    · simp [hik.symm]; ring
  · rcases eq_or_ne i k with rfl | hik
    · simp [hij, hij.symm]; ring
    · rcases eq_or_ne j k with rfl | hjk
      · simp [hij.symm]; ring
      · simp [hij.symm, hik.symm, hjk.symm]; ring

private theorem coordDeriv_four_gaussPDF {d : ℕ} {v : ℝ} (hv : 0 < v) (i j k l : Fin d)
    (y z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv l (coordDeriv k (coordDeriv j (coordDeriv i (gaussPDF d v y)))) z =
      gaussPDF d v y z * ((v⁻¹ * (y l - z l)) * gaussPoly3 v y i j k z +
        gaussPoly3Deriv v y i j k l z) := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun m ↦ innerSL ℝ (EuclideanSpace.single m (1 : ℝ))
  have hlin : ∀ m : Fin d,
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y m - u m))
        (-v⁻¹ • proj m) z := fun m ↦ by
    have hfn : (fun u : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y m - u m)) =
        fun u ↦ v⁻¹ * y m - v⁻¹ * proj m u :=
      funext fun u ↦ by simp [proj, EuclideanSpace.inner_single_left, mul_sub]
    rw [hfn]
    convert (hasFDerivAt_const (v⁻¹ * y m) z).sub ((proj m).hasFDerivAt.const_mul v⁻¹) using 1
    ext h; simp [proj, EuclideanSpace.inner_single_left]
  have hprod12 := (hlin i).fun_mul (hlin j)
  have hprod123 := hprod12.fun_mul (hlin k)
  have hc1 := (hlin k).const_mul (if j = i then (1 : ℝ) else 0)
  have hc2 := (hlin j).const_mul (if k = i then (1 : ℝ) else 0)
  have hc3 := (hlin i).const_mul (if k = j then (1 : ℝ) else 0)
  have htail := ((hc1.fun_add hc2).fun_add hc3).const_mul v⁻¹
  have hP3 : HasFDerivAt (gaussPoly3 v y i j k) _ z := hprod123.fun_sub htail
  have hcd3 : coordDeriv k (coordDeriv j (coordDeriv i (gaussPDF d v y))) =
      fun w ↦ gaussPDF d v y w * gaussPoly3 v y i j k w :=
    funext (coordDeriv_three_gaussPDF_local hv i j k y)
  rw [hcd3, coordDeriv_def, ((hasFDerivAt_gaussPDF_local hv y z).fun_mul hP3).fderiv]
  simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, proj,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul,
    PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
    gaussPoly3Deriv]
  ring

private theorem coordDeriv_four_rescaledDensity_eq_integral {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {t : ℝ} (ht : 0 < t) (i j k l : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv l (coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t)))) z =
      ∫ y, gaussPDF d (rescaledVariance t) y z *
        ((rescaledVariance t)⁻¹ * (y l - z l) * gaussPoly3 (rescaledVariance t) y i j k z +
          gaussPoly3Deriv (rescaledVariance t) y i j k l z) ∂pData := by
  obtain ⟨G, hG, hG_eq, hG_bdd⟩ :=
    exists_norm_iteratedFDeriv_clamped_le (d := d) (a := t / 2) (b := t + 1)
      (by linarith) (by linarith)
  choose C hC using hG_bdd
  have ht_mem : t ∈ Ioo (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  let ei : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
  let ej : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j 1)
  let ek : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single k 1)
  let K1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ fderiv ℝ G q ei
  let K2 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ fderiv ℝ K1 q ej
  let K3 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ fderiv ℝ K2 q ek
  have hK1_sm : ContDiff ℝ ∞ K1 :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hK2_sm : ContDiff ℝ ∞ K2 :=
    (hK1_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hK3_sm : ContDiff ℝ ∞ K3 :=
    (hK2_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdir_bound : ∀ (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin d))
      (m : ℕ), ContDiff ℝ ∞ F → ‖v‖ = 1 →
      ∀ q, ‖iteratedFDeriv ℝ m (fun r ↦ fderiv ℝ F r v) q‖ ≤
        ‖iteratedFDeriv ℝ (m + 1) F q‖ := by
    intro F v m hF hv1 q
    let ev : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have hev : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simpa [ev, hv1] using L.le_opNorm v
    have hcomp : iteratedFDeriv ℝ m (ev ∘ fderiv ℝ F) q =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ F) q) :=
      ev.iteratedFDeriv_comp_left (hF.fderiv_right (m := ∞) (by simp)).contDiffAt
        (by simp)
    change ‖iteratedFDeriv ℝ m (ev ∘ fderiv ℝ F) q‖ ≤ _
    rw [hcomp]
    calc
      ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ F) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ F) q‖ :=
          ev.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (m + 1) F q‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (m + 1) F q‖ := one_mul _
  have hei1 : ‖ei‖ = 1 := by simp [ei, Prod.norm_def]
  have hej1 : ‖ej‖ = 1 := by simp [ej, Prod.norm_def]
  have hek1 : ‖ek‖ = 1 := by simp [ek, Prod.norm_def]
  have hK3_0 : ∀ q, ‖K3 q‖ ≤ C 3 := fun q ↦ by
    have h0 := hdir_bound K2 ek 0 hK2_sm hek1 q
    have h1 := hdir_bound K1 ej 1 hK1_sm hej1 q
    have h2 := hdir_bound G ei 2 hG hei1 q
    simpa [K3, norm_iteratedFDeriv_zero] using h0.trans (h1.trans (h2.trans (hC 3 q)))
  have hK3_1 : ∀ q, ‖fderiv ℝ K3 q‖ ≤ C 4 := fun q ↦ by
    have h0 := hdir_bound K2 ek 1 hK2_sm hek1 q
    have h1 := hdir_bound K1 ej 2 hK1_sm hej1 q
    have h2 := hdir_bound G ei 3 hG hei1 q
    have hfd : ‖fderiv ℝ K3 q‖ = ‖iteratedFDeriv ℝ 1 K3 q‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ K3), norm_iteratedFDeriv_fderiv]
    rw [hfd]
    exact h0.trans (h1.trans (h2.trans (hC 4 q)))
  obtain ⟨hQ3_fd, hK3_int⟩ := fderiv_clamped_integral pData (hK3_sm.of_le (by simp)) hK3_0 hK3_1
    (t, z)
  let inr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hG_gauss : ∀ y w, G ((t, w) + (0, -y)) = gaussPDF d (rescaledVariance t) y w := fun y w ↦ by
    have hadd : (t, w) + (0, -y) = (t, w - y) := by ext <;> simp [sub_eq_add_neg]
    rw [hadd, hG_eq t ht_mem (w - y), gaussPDF_def, gaussPDF_def, sub_zero]
  have hK1_gauss : ∀ y w, K1 ((t, w) + (0, -y)) =
      coordDeriv i (gaussPDF d (rescaledVariance t) y) w := fun y w ↦ by
    have hfd : HasFDerivAt (fun u ↦ G ((t, u) + (0, -y)))
        ((fderiv ℝ G ((t, w) + (0, -y))).comp inr) w := by
      have h1 : HasFDerivAt G (fderiv ℝ G ((t, w) + (0, -y))) ((t, -y) + inr w) := by
        convert (hG.differentiable (by simp) _).hasFDerivAt using 1
        ext <;> simp [inr, add_comm]
      have hfn : (fun u ↦ G ((t, u) + (0, -y))) = fun u ↦ G ((t, -y) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr, add_comm]
      rw [hfn]; exact h1.comp w (inr.hasFDerivAt.const_add (t, -y))
    rw [show gaussPDF d (rescaledVariance t) y = fun u ↦ G ((t, u) + (0, -y)) from
      (funext (hG_gauss y)).symm, coordDeriv_def, hfd.fderiv]
    simp [K1, ei, inr]
  have hK2_gauss : ∀ y w, K2 ((t, w) + (0, -y)) =
      coordDeriv j (coordDeriv i (gaussPDF d (rescaledVariance t) y)) w := fun y w ↦ by
    have hfd : HasFDerivAt (fun u ↦ K1 ((t, u) + (0, -y)))
        ((fderiv ℝ K1 ((t, w) + (0, -y))).comp inr) w := by
      have h1 : HasFDerivAt K1 (fderiv ℝ K1 ((t, w) + (0, -y))) ((t, -y) + inr w) := by
        convert (hK1_sm.differentiable (by simp) _).hasFDerivAt using 1
        ext <;> simp [inr, add_comm]
      have hfn : (fun u ↦ K1 ((t, u) + (0, -y))) = fun u ↦ K1 ((t, -y) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr, add_comm]
      rw [hfn]; exact h1.comp w (inr.hasFDerivAt.const_add (t, -y))
    rw [show coordDeriv i (gaussPDF d (rescaledVariance t) y) = fun u ↦ K1 ((t, u) + (0, -y)) from
      (funext (hK1_gauss y)).symm, coordDeriv_def, hfd.fderiv]
    simp [K2, ej, inr]
  have hK3_gauss : ∀ y w, K3 ((t, w) + (0, -y)) =
      coordDeriv k (coordDeriv j (coordDeriv i (gaussPDF d (rescaledVariance t) y))) w :=
      fun y w ↦ by
    have hfd : HasFDerivAt (fun u ↦ K2 ((t, u) + (0, -y)))
        ((fderiv ℝ K2 ((t, w) + (0, -y))).comp inr) w := by
      have h1 : HasFDerivAt K2 (fderiv ℝ K2 ((t, w) + (0, -y))) ((t, -y) + inr w) := by
        convert (hK2_sm.differentiable (by simp) _).hasFDerivAt using 1
        ext <;> simp [inr, add_comm]
      have hfn : (fun u ↦ K2 ((t, u) + (0, -y))) = fun u ↦ K2 ((t, -y) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr, add_comm]
      rw [hfn]; exact h1.comp w (inr.hasFDerivAt.const_add (t, -y))
    rw [show coordDeriv j (coordDeriv i (gaussPDF d (rescaledVariance t) y)) =
        fun u ↦ K2 ((t, u) + (0, -y)) from (funext (hK2_gauss y)).symm,
      coordDeriv_def, hfd.fderiv]
    simp [K3, ek, inr]
  have hcd3_eq : coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) =
      fun w ↦ ∫ y, K3 ((t, w) + (0, -y)) ∂pData := funext fun w ↦ by
    rw [coordDeriv_three_rescaledDensity_eq_integral pData ht i j k w]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hK3_gauss y w, coordDeriv_three_gaussPDF_local hv i j k y w, gaussPoly3]
  have hQ3_spatial : HasFDerivAt (fun w ↦ ∫ y, K3 ((t, w) + (0, -y)) ∂pData)
      ((∫ y, fderiv ℝ (fun r ↦ K3 (r + (0, -y))) (t, z) ∂pData).comp inr) z := by
    have heq_tz : (t, z) = (t, 0) + inr z := Prod.ext (by simp [inr]) (by simp [inr])
    have h1 : HasFDerivAt (fun q ↦ ∫ y, K3 (q + (0, -y)) ∂pData)
        (∫ y, fderiv ℝ (fun r ↦ K3 (r + (0, -y))) (t, z) ∂pData) ((t, 0) + inr z) :=
      heq_tz ▸ hQ3_fd
    have hfn : (fun w ↦ ∫ y, K3 ((t, w) + (0, -y)) ∂pData) =
        fun w ↦ (fun q ↦ ∫ y, K3 (q + (0, -y)) ∂pData) ((t, 0) + inr w) :=
      funext fun w ↦ congrArg (fun q ↦ ∫ y, K3 (q + (0, -y)) ∂pData)
        (Prod.ext (by simp [inr]) (by simp [inr]))
    rw [hfn]; exact h1.comp z (inr.hasFDerivAt.const_add (t, 0))
  rw [hcd3_eq, coordDeriv_def, hQ3_spatial.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply hK3_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hfd_y : HasFDerivAt (fun w ↦ K3 ((t, w) + (0, -y)))
      ((fderiv ℝ (fun r ↦ K3 (r + (0, -y))) (t, z)).comp inr) z := by
    have hdiff_y : DifferentiableAt ℝ (fun r ↦ K3 (r + (0, -y))) (t, z) :=
      ((hK3_sm.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) (t, z)
    have heq_tz : (t, z) = (t, 0) + inr z := Prod.ext (by simp [inr]) (by simp [inr])
    have h1 : HasFDerivAt (fun r ↦ K3 (r + (0, -y)))
        (fderiv ℝ (fun r ↦ K3 (r + (0, -y))) (t, z)) ((t, 0) + inr z) :=
      heq_tz ▸ hdiff_y.hasFDerivAt
    have hfn : (fun w ↦ K3 ((t, w) + (0, -y))) =
        fun w ↦ (fun r ↦ K3 (r + (0, -y))) ((t, 0) + inr w) :=
      funext fun w ↦ congrArg (fun r ↦ K3 (r + (0, -y)))
        (Prod.ext (by simp [inr]) (by simp [inr]))
    rw [hfn]
    exact h1.comp (g := fun r ↦ K3 (r + (0, -y))) z (inr.hasFDerivAt.const_add (t, 0))
  rw [← coordDeriv_four_gaussPDF hv i j k l y z,
    show coordDeriv k (coordDeriv j (coordDeriv i (gaussPDF d (rescaledVariance t) y))) =
      fun w ↦ K3 ((t, w) + (0, -y)) from (funext (hK3_gauss y)).symm,
    coordDeriv_def, hfd_y.fderiv, ContinuousLinearMap.comp_apply]

private theorem abs_integral_posterior_le_quartic {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ y, |g y| ≤ C * (1 + ‖y - z‖) ^ 4) :
    |∫ y, g y ∂posteriorMeasure pData t z| ≤ C * posteriorQuarticMoment pData t z := by
  rw [posteriorQuarticMoment, ← integral_const_mul]
  have hint_g : Integrable g (posteriorMeasure pData t z) :=
    integrable_posteriorMeasure_of_poly_growth pData ht z hg_cont hC fun y ↦ by
      simpa [Real.norm_eq_abs] using hg_bdd y
  have hint_c : Integrable (fun y ↦ C * (1 + ‖y - z‖) ^ 4) (posteriorMeasure pData t z) :=
    (integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop) zero_le_one
      fun y ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]).const_mul C
  exact (abs_integral_le_integral_abs).trans (integral_mono hint_g.abs hint_c hg_bdd)

private theorem fourth_rescaledDensity_div_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ C ≥ 0, ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d), ∀ i j k l : Fin d,
      |coordDeriv l (coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t)))) z /
          rescaledDensity pData t z| ≤
        C * posteriorQuarticMoment pData t z := by
  have hva : 0 < rescaledVariance a := rescaledVariance_pos ha
  let L : ℝ := (rescaledVariance a)⁻¹
  have hL0 : 0 < L := inv_pos.mpr hva
  refine ⟨L ^ 4 + 6 * L ^ 3 + 3 * L ^ 2, by positivity, fun t ht z i j k l ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hv_pos := rescaledVariance_pos ht_pos
  have hvi : (rescaledVariance t)⁻¹ ≤ L := inv_anti₀ hva (rescaledVariance_mono ht.1)
  have heq : coordDeriv l (coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t)))) z /
      rescaledDensity pData t z =
      ∫ y, ((rescaledVariance t)⁻¹ * (y l - z l) * gaussPoly3 (rescaledVariance t) y i j k z +
        gaussPoly3Deriv (rescaledVariance t) y i j k l z) ∂posteriorMeasure pData t z := by
    rw [integral_posteriorMeasure_eq pData ht_pos z, smul_eq_mul, div_eq_inv_mul]
    congr 1
    simpa [smul_eq_mul] using coordDeriv_four_rescaledDensity_eq_integral pData ht_pos i j k l z
  rw [heq]
  refine abs_integral_posterior_le_quartic pData ht_pos z (by
    simp only [gaussPoly3, gaussPoly3Deriv]; fun_prop) (by positivity) fun y ↦ ?_
  have h1 : 1 ≤ 1 + ‖y - z‖ := by linarith [norm_nonneg (y - z)]
  have h14 : 1 ≤ (1 + ‖y - z‖) ^ 4 := one_le_pow₀ h1
  have h24 : (1 + ‖y - z‖) ^ 2 ≤ (1 + ‖y - z‖) ^ 4 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 4)
  have hu : ∀ m : Fin d, |(rescaledVariance t)⁻¹ * (y m - z m)| ≤ L * (1 + ‖y - z‖) := fun m ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
    refine mul_le_mul hvi ?_ (abs_nonneg _) hL0.le
    calc |y m - z m| = ‖(y - z) m‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - z‖ := PiLp.norm_apply_le (y - z) m
      _ ≤ 1 + ‖y - z‖ := by linarith
  have hdel : ∀ p q : Fin d, |(rescaledVariance t)⁻¹ * (if p = q then (1 : ℝ) else 0)| ≤ L :=
    fun p q ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      have hite : |(if p = q then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have hmul := mul_le_mul hvi hite (abs_nonneg _) hL0.le
      linarith
  have hdel1 : ∀ p q : Fin d, |(if p = q then (1 : ℝ) else 0)| ≤ (1 : ℝ) := fun p q ↦ by
    split_ifs <;> norm_num
  have hP3 : |gaussPoly3 (rescaledVariance t) y i j k z| ≤
      (L ^ 3 + 3 * L ^ 2) * (1 + ‖y - z‖) ^ 3 := by
    rw [gaussPoly3]
    have ht1 : |((rescaledVariance t)⁻¹ * (y i - z i)) *
        ((rescaledVariance t)⁻¹ * (y j - z j)) *
        ((rescaledVariance t)⁻¹ * (y k - z k))| ≤ L ^ 3 * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_mul, abs_mul]
      have h12' := mul_le_mul (hu i) (hu j) (abs_nonneg _) (by positivity)
      have h123 := mul_le_mul h12' (hu k) (abs_nonneg _) (by positivity)
      linarith [show L * (1 + ‖y - z‖) * (L * (1 + ‖y - z‖)) * (L * (1 + ‖y - z‖)) =
        L ^ 3 * (1 + ‖y - z‖) ^ 3 by ring]
    have hpair : ∀ p q m : Fin d,
        |(if p = q then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y m - z m))| ≤
          L * (1 + ‖y - z‖) ^ 3 := fun p q m ↦ by
      rw [abs_mul]
      calc |(if p = q then (1 : ℝ) else 0)| * |(rescaledVariance t)⁻¹ * (y m - z m)|
          ≤ 1 * (L * (1 + ‖y - z‖)) := mul_le_mul (hdel1 p q) (hu m) (abs_nonneg _) zero_le_one
        _ ≤ L * (1 + ‖y - z‖) ^ 3 := by nlinarith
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
    have ht2 : |(rescaledVariance t)⁻¹ * ((if j = i then (1 : ℝ) else 0) *
        ((rescaledVariance t)⁻¹ * (y k - z k)) +
        (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y j - z j)) +
        (if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (y i - z i)))| ≤
        3 * L ^ 2 * (1 + ‖y - z‖) ^ 3 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      nlinarith [mul_le_mul hvi hsum (abs_nonneg _) hL0.le]
    exact (abs_sub _ _).trans (by linarith)
  have hhead : |(rescaledVariance t)⁻¹ * (y l - z l) * gaussPoly3 (rescaledVariance t) y i j k z| ≤
      (L ^ 4 + 3 * L ^ 3) * (1 + ‖y - z‖) ^ 4 := by
    rw [abs_mul]
    have hm := mul_le_mul (hu l) hP3 (abs_nonneg _) (by positivity)
    nlinarith [show L * (1 + ‖y - z‖) * ((L ^ 3 + 3 * L ^ 2) * (1 + ‖y - z‖) ^ 3) =
      (L ^ 4 + 3 * L ^ 3) * (1 + ‖y - z‖) ^ 4 by ring]
  have hd3_term : ∀ p a b : Fin d,
      |((rescaledVariance t)⁻¹ * (if l = p then (1 : ℝ) else 0)) *
        ((rescaledVariance t)⁻¹ * (y a - z a)) *
        ((rescaledVariance t)⁻¹ * (y b - z b))| ≤ L ^ 3 * (1 + ‖y - z‖) ^ 4 := fun p a b ↦ by
    rw [abs_mul, abs_mul]
    have h12' := mul_le_mul (hdel l p) (hu a) (abs_nonneg _) hL0.le
    have h123 := mul_le_mul h12' (hu b) (abs_nonneg _) (by positivity)
    calc _ ≤ L * (L * (1 + ‖y - z‖)) * (L * (1 + ‖y - z‖)) := h123
      _ = L ^ 3 * (1 + ‖y - z‖) ^ 2 := by ring
      _ ≤ L ^ 3 * (1 + ‖y - z‖) ^ 4 := mul_le_mul_of_nonneg_left h24 (by positivity)
  have hdpair : ∀ a b c : Fin d,
      |(if a = b then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = c then (1 : ℝ) else 0))| ≤
        L := fun a b c ↦ by
    rw [abs_mul]
    have hm := mul_le_mul (hdel1 a b) (hdel l c) (abs_nonneg _) zero_le_one
    linarith
  have hd_tail : |(rescaledVariance t)⁻¹ *
      ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = k then (1 : ℝ) else 0)) +
        (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = j then (1 : ℝ) else 0)) +
        (if k = j then (1 : ℝ) else 0) *
          ((rescaledVariance t)⁻¹ * (if l = i then (1 : ℝ) else 0)))| ≤
      3 * L ^ 2 * (1 + ‖y - z‖) ^ 4 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
    have hab1 := abs_add_le
      ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = k then (1 : ℝ) else 0)) +
        (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = j then (1 : ℝ) else 0)))
      ((if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = i then (1 : ℝ) else 0)))
    have hab2 := abs_add_le
      ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = k then (1 : ℝ) else 0)))
      ((if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = j then (1 : ℝ) else 0)))
    have hsum : |(if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ *
          (if l = k then (1 : ℝ) else 0)) +
        (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = j then (1 : ℝ) else 0)) +
        (if k = j then (1 : ℝ) else 0) *
          ((rescaledVariance t)⁻¹ * (if l = i then (1 : ℝ) else 0))| ≤ 3 * L := by
      linarith [hab1, hab2, hdpair j i k, hdpair k i j, hdpair k j i]
    have hm := mul_le_mul hvi hsum (abs_nonneg _) hL0.le
    calc _ ≤ L * (3 * L) := hm
      _ = 3 * L ^ 2 * 1 := by ring
      _ ≤ 3 * L ^ 2 * (1 + ‖y - z‖) ^ 4 := mul_le_mul_of_nonneg_left h14 (by positivity)
  have hderivP3 : |gaussPoly3Deriv (rescaledVariance t) y i j k l z| ≤
      (3 * L ^ 3 + 3 * L ^ 2) * (1 + ‖y - z‖) ^ 4 := by
    rw [gaussPoly3Deriv]
    set t1 := -((rescaledVariance t)⁻¹ * (if l = i then (1 : ℝ) else 0)) *
      ((rescaledVariance t)⁻¹ * (y j - z j)) * ((rescaledVariance t)⁻¹ * (y k - z k))
    set t2 := ((rescaledVariance t)⁻¹ * (y i - z i)) *
      ((rescaledVariance t)⁻¹ * (if l = j then (1 : ℝ) else 0)) *
      ((rescaledVariance t)⁻¹ * (y k - z k))
    set t3 := ((rescaledVariance t)⁻¹ * (y i - z i)) *
      ((rescaledVariance t)⁻¹ * (y j - z j)) *
      ((rescaledVariance t)⁻¹ * (if l = k then (1 : ℝ) else 0))
    set t4 := (rescaledVariance t)⁻¹ *
      ((if j = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = k then (1 : ℝ) else 0)) +
        (if k = i then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = j then (1 : ℝ) else 0)) +
        (if k = j then (1 : ℝ) else 0) * ((rescaledVariance t)⁻¹ * (if l = i then (1 : ℝ) else 0)))
    have ht1 : |t1| ≤ L ^ 3 * (1 + ‖y - z‖) ^ 4 := by
      have heq1 : |t1| = |((rescaledVariance t)⁻¹ * (if l = i then (1 : ℝ) else 0)) *
          ((rescaledVariance t)⁻¹ * (y j - z j)) * ((rescaledVariance t)⁻¹ * (y k - z k))| := by
        simp only [t1, neg_mul, abs_neg]
      rw [heq1]; exact hd3_term i j k
    have ht2 : |t2| ≤ L ^ 3 * (1 + ‖y - z‖) ^ 4 := by
      have heq2 : |t2| = |((rescaledVariance t)⁻¹ * (if l = j then (1 : ℝ) else 0)) *
          ((rescaledVariance t)⁻¹ * (y i - z i)) * ((rescaledVariance t)⁻¹ * (y k - z k))| := by
        simp only [t2]; ring_nf
      rw [heq2]; exact hd3_term j i k
    have ht3 : |t3| ≤ L ^ 3 * (1 + ‖y - z‖) ^ 4 := by
      have heq3 : |t3| = |((rescaledVariance t)⁻¹ * (if l = k then (1 : ℝ) else 0)) *
          ((rescaledVariance t)⁻¹ * (y i - z i)) * ((rescaledVariance t)⁻¹ * (y j - z j))| := by
        simp only [t3]; ring_nf
      rw [heq3]; exact hd3_term k i j
    have htri : |t1 - t2 - t3 + t4| ≤ |t1| + |t2| + |t3| + |t4| := by
      have h_a := abs_add_le (t1 - t2 - t3) t4
      have h_b := abs_sub (t1 - t2) t3
      have h_c := abs_sub t1 t2
      linarith
    linarith [ht1, ht2, ht3, hd_tail]
  exact (abs_add_le _ _).trans (by linarith)

/-- Third-order spatial partial of `s_r(t, ·)_i` expressed via `∂^α q_t / q_t` (`|α| ≤ 4`). -/
theorem coordDeriv_three_rescaledScore_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i j k l : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    let q := rescaledDensity pData t
    let s := rescaledScore pData t
    let D2 := fun w ↦ coordDeriv j (coordDeriv i q) w
    let D3 := fun w ↦ coordDeriv k D2 w
    let J := fun a b w ↦ rescaledScoreJacobian pData t w a b
    let S2 := fun a b c w ↦ coordDeriv c (coordDeriv b (fun y ↦ s y a)) w
    coordDeriv l (coordDeriv k (coordDeriv j (fun w ↦ s w i))) z =
      (coordDeriv l D3 z / q z - s z l * (D3 z / q z)) -
        (J k l z * (D2 z / q z) + s z k * (coordDeriv l D2 z / q z - s z l * (D2 z / q z))) -
        (S2 i k l z * s z j + J i k z * J j l z) -
        (J i l z * J j k z + s z i * S2 j k l z) := by
  intro q s D2 D3 J S2
  have hq_sm := contDiff_rescaledDensity pData ht
  have hq1_sm := contDiff_coordDeriv_of_contDiff hq_sm i
  have hq2_sm : ContDiff ℝ ∞ D2 := contDiff_coordDeriv_of_contDiff hq1_sm j
  have hq3_sm : ContDiff ℝ ∞ D3 := contDiff_coordDeriv_of_contDiff hq2_sm k
  have hq_diff : DifferentiableAt ℝ q z := hq_sm.differentiable (by simp) z
  have hq_ne : q z ≠ 0 := (rescaledDensity_pos pData ht z).ne'
  have hD2_diff : DifferentiableAt ℝ D2 z := hq2_sm.differentiable (by simp) z
  have hD3_diff : DifferentiableAt ℝ D3 z := hq3_sm.differentiable (by simp) z
  have hs_diff : ∀ m : Fin d, DifferentiableAt ℝ (fun w ↦ s w m) z := fun m ↦
    (contDiff_rescaledScore_coord pData ht m).differentiable (by simp) z
  have hJ_diff : ∀ a b : Fin d, DifferentiableAt ℝ (J a b) z := fun a b ↦ by
    dsimp [J]
    simp_rw [rescaledScoreJacobian_apply]
    exact (contDiff_coordDeriv_of_contDiff
      (contDiff_rescaledScore_coord pData ht a) b).differentiable (by simp) z
  have hD3_div_diff : DifferentiableAt ℝ (fun w ↦ D3 w / q w) z :=
    (hasFDerivAt_fun_div_local hD3_diff.hasFDerivAt hq_diff.hasFDerivAt hq_ne).differentiableAt
  have hD2_div_diff : DifferentiableAt ℝ (fun w ↦ D2 w / q w) z :=
    (hasFDerivAt_fun_div_local hD2_diff.hasFDerivAt hq_diff.hasFDerivAt hq_ne).differentiableAt
  have hcd_eq : coordDeriv k (coordDeriv j (fun w ↦ s w i)) = fun w ↦
      D3 w / q w - s w k * (D2 w / q w) - J i k w * s w j - s w i * J j k w := funext fun w ↦ by
    simpa [q, s, D2, D3, J] using coordDeriv_two_rescaledScore_eq pData ht i j k w
  have ht1 : coordDeriv l (fun w ↦ D3 w / q w) z =
      coordDeriv l D3 z / q z - s z l * (D3 z / q z) := by
    rw [coordDeriv_div_pos l hD3_diff hq_diff hq_ne, coordDeriv_rescaledDensity pData ht l z,
      mul_div_cancel_left₀ _ hq_ne]
    ring
  have ht2 : coordDeriv l (fun w ↦ s w k * (D2 w / q w)) z =
      J k l z * (D2 z / q z) + s z k * (coordDeriv l D2 z / q z - s z l * (D2 z / q z)) := by
    rw [coordDeriv_mul_local l (hs_diff k) hD2_div_diff,
      coordDeriv_div_pos l hD2_diff hq_diff hq_ne,
      coordDeriv_rescaledDensity pData ht l z, mul_div_cancel_left₀ _ hq_ne]
    have hJkl : coordDeriv l (fun w ↦ s w k) z = J k l z :=
      (rescaledScoreJacobian_apply pData t z k l).symm
    rw [hJkl]; ring
  have ht3 : coordDeriv l (fun w ↦ J i k w * s w j) z =
      S2 i k l z * s z j + J i k z * J j l z := by
    rw [coordDeriv_mul_local l (hJ_diff i k) (hs_diff j)]
    simp only [s, S2, J, rescaledScoreJacobian_apply]
  have ht4 : coordDeriv l (fun w ↦ s w i * J j k w) z =
      J i l z * J j k z + s z i * S2 j k l z := by
    rw [coordDeriv_mul_local l (hs_diff i) (hJ_diff j k)]
    simp only [s, S2, J, rescaledScoreJacobian_apply]
  rw [hcd_eq]
  have hf1 : DifferentiableAt ℝ (fun w ↦ D3 w / q w - s w k * (D2 w / q w) - J i k w * s w j) z :=
    (hD3_div_diff.sub ((hs_diff k).mul hD2_div_diff)).sub ((hJ_diff i k).mul (hs_diff j))
  have hf2 : DifferentiableAt ℝ (fun w ↦ D3 w / q w - s w k * (D2 w / q w)) z :=
    hD3_div_diff.sub ((hs_diff k).mul hD2_div_diff)
  have hf3 : DifferentiableAt ℝ (fun w ↦ s w k * (D2 w / q w)) z :=
    (hs_diff k).mul hD2_div_diff
  have hf4 : DifferentiableAt ℝ (fun w ↦ J i k w * s w j) z := (hJ_diff i k).mul (hs_diff j)
  have hf5 : DifferentiableAt ℝ (fun w ↦ s w i * J j k w) z := (hs_diff i).mul (hJ_diff j k)
  have hsub1 : coordDeriv l (fun w ↦
      (D3 w / q w - s w k * (D2 w / q w) - J i k w * s w j) - s w i * J j k w) z =
      coordDeriv l (fun w ↦ D3 w / q w - s w k * (D2 w / q w) - J i k w * s w j) z -
        coordDeriv l (fun w ↦ s w i * J j k w) z := by
    rw [coordDeriv_def, (hf1.hasFDerivAt.fun_sub hf5.hasFDerivAt).fderiv]
    simp only [sub_apply, ← coordDeriv_def]
  have hsub2 : coordDeriv l (fun w ↦ D3 w / q w - s w k * (D2 w / q w) - J i k w * s w j) z =
      coordDeriv l (fun w ↦ D3 w / q w - s w k * (D2 w / q w)) z -
        coordDeriv l (fun w ↦ J i k w * s w j) z := by
    rw [coordDeriv_def, (hf2.hasFDerivAt.fun_sub hf4.hasFDerivAt).fderiv]
    simp only [sub_apply, ← coordDeriv_def]
  have hsub3 : coordDeriv l (fun w ↦ D3 w / q w - s w k * (D2 w / q w)) z =
      coordDeriv l (fun w ↦ D3 w / q w) z - coordDeriv l (fun w ↦ s w k * (D2 w / q w)) z := by
    rw [coordDeriv_def, (hD3_div_diff.hasFDerivAt.fun_sub hf3.hasFDerivAt).fderiv]
    simp only [sub_apply, ← coordDeriv_def]
  rw [hsub1, hsub2, hsub3, ht1, ht2, ht3, ht4]

/-- Uniform `[a, b] ⊂ (0, ∞)` pointwise polynomial-envelope bounds in terms of
`posteriorQuarticMoment pData t z` for `s_r`, `∇ s_r`, second and third spatial partials of
`s_r`, `Δ s_r`, `∇ ‖s_r‖^2`, and `∂_t q_t / q_t`. -/
theorem pointwise_quartic_bounds {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ≥ 0, ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖rescaledScore pData t z‖ ≤ C * posteriorQuarticMoment pData t z ∧
      ‖rescaledScoreJacobian pData t z‖ ≤ C * (posteriorQuarticMoment pData t z) ^ 2 ∧
      (∀ i j k : Fin d,
        |coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z| ≤
          C * (posteriorQuarticMoment pData t z) ^ 3) ∧
      (∀ i j k l : Fin d,
        |coordDeriv l (coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i))) z| ≤
          C * (posteriorQuarticMoment pData t z) ^ 4) ∧
      ‖vecLaplacian (rescaledScore pData t) z‖ ≤ C * (posteriorQuarticMoment pData t z) ^ 3 ∧
      ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ≤
        C * (posteriorQuarticMoment pData t z) ^ 3 ∧
      |deriv (fun τ ↦ rescaledDensity pData τ z) t / rescaledDensity pData t z| ≤
        C * posteriorQuarticMoment pData t z := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨C₄, hC₄0, hC₄⟩ := fourth_rescaledDensity_div_le pData ha hab
  have hC₂_bound : ∀ t ∈ Icc a b, ∀ z (i j : Fin d),
      |coordDeriv j (coordDeriv i (rescaledDensity pData t)) z / rescaledDensity pData t z| ≤
        C₃ * (posteriorQuarticMoment pData t z) ^ 2 +
          C₃ ^ 2 * (posteriorQuarticMoment pData t z) ^ 2 := by
    intro t ht z i j
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hM1 : 1 ≤ posteriorQuarticMoment pData t z := one_le_posteriorQuarticMoment pData ht_pos z
    have hM34 : posteriorCubeMoment pData t z ≤ posteriorQuarticMoment pData t z :=
      posteriorCubeMoment_le_quartic pData ht_pos z
    rw [show coordDeriv j (coordDeriv i (rescaledDensity pData t)) z / rescaledDensity pData t z =
        rescaledScoreJacobian pData t z i j +
          rescaledScore pData t z i * rescaledScore pData t z j by
      rw [rescaledScoreJacobian_eq_coordDeriv_div_sub pData ht_pos i j z]; ring]
    obtain ⟨hs, hjac, _, _, _, _⟩ := hC₃ t ht z
    have hsi : |rescaledScore pData t z i| ≤ C₃ * (posteriorQuarticMoment pData t z) ^ 1 := by
      rw [pow_one]
      exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rescaledScore pData t z) i :
        |rescaledScore pData t z i| ≤ ‖rescaledScore pData t z‖).trans
        (hs.trans (mul_le_mul_of_nonneg_left hM34 hC₃0))
    have hsj : |rescaledScore pData t z j| ≤ C₃ * (posteriorQuarticMoment pData t z) ^ 1 := by
      rw [pow_one]
      exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rescaledScore pData t z) j :
        |rescaledScore pData t z j| ≤ ‖rescaledScore pData t z‖).trans
        (hs.trans (mul_le_mul_of_nonneg_left hM34 hC₃0))
    have hij : |rescaledScoreJacobian pData t z i j| ≤
        C₃ * (posteriorQuarticMoment pData t z) ^ 2 := by
      have hsq : |rescaledScoreJacobian pData t z i j| ^ 2 ≤
          ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
        rw [frob_norm_sq_eq_sum_sq, sq_abs]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i))
      have hle : |rescaledScoreJacobian pData t z i j| ≤ ‖rescaledScoreJacobian pData t z‖ := by
        nlinarith [abs_nonneg (rescaledScoreJacobian pData t z i j),
          norm_nonneg (rescaledScoreJacobian pData t z)]
      exact hle.trans (hjac.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 2) hC₃0))
    have hprod := mul_pow_bound hM1 hC₃0 hsi hsj
    rw [show (1 : ℕ) + 1 = 2 by norm_num] at hprod
    exact (abs_add_le _ _).trans (by linarith)
  have hC₃_bound : ∀ t ∈ Icc a b, ∀ z (i j k : Fin d),
      |coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
          rescaledDensity pData t z| ≤
        (C₃ + 3 * C₃ * (C₃ + C₃ ^ 2)) * (posteriorQuarticMoment pData t z) ^ 3 := by
    intro t ht z i j k
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hM1 : 1 ≤ posteriorQuarticMoment pData t z := one_le_posteriorQuarticMoment pData ht_pos z
    have hM34 : posteriorCubeMoment pData t z ≤ posteriorQuarticMoment pData t z :=
      posteriorCubeMoment_le_quartic pData ht_pos z
    obtain ⟨hs, hjac, hcd2, _, _, _⟩ := hC₃ t ht z
    have heq : coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
        rescaledDensity pData t z =
        coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z +
          rescaledScore pData t z k *
            (coordDeriv j (coordDeriv i (rescaledDensity pData t)) z /
              rescaledDensity pData t z) +
          rescaledScoreJacobian pData t z i k * rescaledScore pData t z j +
          rescaledScore pData t z i * rescaledScoreJacobian pData t z j k := by
      rw [coordDeriv_two_rescaledScore_eq pData ht_pos i j k z]; ring
    have hs_e : ∀ m, |rescaledScore pData t z m| ≤ C₃ * (posteriorQuarticMoment pData t z) ^ 1 :=
      fun m ↦ by
        rw [pow_one]
        exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rescaledScore pData t z) m :
          |rescaledScore pData t z m| ≤ ‖rescaledScore pData t z‖).trans
          (hs.trans (mul_le_mul_of_nonneg_left hM34 hC₃0))
    have hJ_e : ∀ a' b', |rescaledScoreJacobian pData t z a' b'| ≤
        C₃ * (posteriorQuarticMoment pData t z) ^ 2 := fun a' b' ↦ by
      have hsq : |rescaledScoreJacobian pData t z a' b'| ^ 2 ≤
          ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
        rw [frob_norm_sq_eq_sum_sq, sq_abs]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b')).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ a'))
      have hle : |rescaledScoreJacobian pData t z a' b'| ≤ ‖rescaledScoreJacobian pData t z‖ := by
        nlinarith [abs_nonneg (rescaledScoreJacobian pData t z a' b'),
          norm_nonneg (rescaledScoreJacobian pData t z)]
      exact hle.trans (hjac.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 2) hC₃0))
    have ha1 : |coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z| ≤
        C₃ * (posteriorQuarticMoment pData t z) ^ 3 :=
      (hcd2 i j k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 3) hC₃0)
    have ha2 := mul_pow_bound hM1 hC₃0 (hs_e k) (by
      have h2 := hC₂_bound t ht z i j
      linarith : |coordDeriv j (coordDeriv i (rescaledDensity pData t)) z /
        rescaledDensity pData t z| ≤ (C₃ + C₃ ^ 2) * (posteriorQuarticMoment pData t z) ^ 2)
    have ha3 := mul_pow_bound hM1 hC₃0 (hJ_e i k) (hs_e j)
    have ha4 := mul_pow_bound hM1 hC₃0 (hs_e i) (hJ_e j k)
    have hsum1 := add_pow_bound hM1 hC₃0 (by positivity) ha1 ha2
    have hsum2 := add_pow_bound hM1 (by positivity) (by positivity) hsum1 ha3
    have hsum3 := add_pow_bound hM1 (by positivity) (by positivity) hsum2 ha4
    have hmax : max (max (max 3 (1 + 2)) (2 + 1)) (1 + 2) = 3 := by norm_num
    rw [hmax] at hsum3
    rw [heq]
    refine hsum3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith [sq_nonneg C₃]
  let D₂ : ℝ := C₃ + C₃ ^ 2
  let D₃ : ℝ := C₃ + 3 * C₃ * D₂
  let K₄ : ℝ := C₄ + C₃ * D₃ + C₃ * D₂ + C₃ * (D₃ + C₃ * D₂) + C₃ * C₃ + C₃ * C₃ +
    (C₃ * C₃ + C₃ * C₃)
  let K : ℝ := max (max C₃ (2 * C₃ ^ 2)) K₄
  refine ⟨K, by positivity, fun t ht z ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hM1 : 1 ≤ posteriorQuarticMoment pData t z := one_le_posteriorQuarticMoment pData ht_pos z
  have hM34 : posteriorCubeMoment pData t z ≤ posteriorQuarticMoment pData t z :=
    posteriorCubeMoment_le_quartic pData ht_pos z
  obtain ⟨hs, hjac, hcd2, hlap, _, hdq⟩ := hC₃ t ht z
  have hC₃_le_K : C₃ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK0 : 0 ≤ K := le_trans hC₃0 hC₃_le_K
  have h2C_le_K : 2 * C₃ ^ 2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK₄_le_K : K₄ ≤ K := le_max_right _ _
  have hs_q : ‖rescaledScore pData t z‖ ≤ K * posteriorQuarticMoment pData t z :=
    hs.trans ((mul_le_mul_of_nonneg_left hM34 hC₃0).trans
      (mul_le_mul_of_nonneg_right hC₃_le_K (by positivity)))
  have hjac_q : ‖rescaledScoreJacobian pData t z‖ ≤ K * (posteriorQuarticMoment pData t z) ^ 2 :=
    hjac.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 2)
      hC₃0).trans (mul_le_mul_of_nonneg_right hC₃_le_K (by positivity)))
  have hcd2_q : ∀ i j k : Fin d,
      |coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i)) z| ≤
        K * (posteriorQuarticMoment pData t z) ^ 3 := fun i j k ↦
    (hcd2 i j k).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 3)
      hC₃0).trans (mul_le_mul_of_nonneg_right hC₃_le_K (by positivity)))
  have hlap_q : ‖vecLaplacian (rescaledScore pData t) z‖ ≤
      K * (posteriorQuarticMoment pData t z) ^ 3 :=
    hlap.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 3)
      hC₃0).trans (mul_le_mul_of_nonneg_right hC₃_le_K (by positivity)))
  have hgrad_q : ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ≤
      K * (posteriorQuarticMoment pData t z) ^ 3 := by
    rw [gradient_norm_rescaledScore_sq pData ht_pos z, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have hprod := (norm_jacobian_mul_score_le pData t z).trans (mul_le_mul hjac hs (norm_nonneg _)
      (by positivity))
    have hcub : (posteriorCubeMoment pData t z) ^ 2 * posteriorCubeMoment pData t z ≤
        (posteriorQuarticMoment pData t z) ^ 3 := by
      calc (posteriorCubeMoment pData t z) ^ 2 * posteriorCubeMoment pData t z
          = (posteriorCubeMoment pData t z) ^ 3 := by ring
        _ ≤ (posteriorQuarticMoment pData t z) ^ 3 :=
            pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 3
    have hcube_nn : 0 ≤ posteriorCubeMoment pData t z := by
      linarith [one_le_posteriorCubeMoment pData ht_pos z]
    calc 2 * ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖
        ≤ 2 * (C₃ * (posteriorCubeMoment pData t z) ^ 2 * (C₃ * posteriorCubeMoment pData t z)) :=
          by linarith
      _ = (2 * C₃ ^ 2) * ((posteriorCubeMoment pData t z) ^ 2 * posteriorCubeMoment pData t z) := by
          ring
      _ ≤ K * (posteriorQuarticMoment pData t z) ^ 3 :=
          mul_le_mul h2C_le_K hcub (mul_nonneg (sq_nonneg _) hcube_nn) hK0
  have hdq_q : |deriv (fun τ ↦ rescaledDensity pData τ z) t / rescaledDensity pData t z| ≤
      K * posteriorQuarticMoment pData t z :=
    hdq.trans ((mul_le_mul_of_nonneg_left hM34 hC₃0).trans
      (mul_le_mul_of_nonneg_right hC₃_le_K (by positivity)))
  have hcd3_q : ∀ i j k l : Fin d,
      |coordDeriv l (coordDeriv k (coordDeriv j (fun w ↦ rescaledScore pData t w i))) z| ≤
        K * (posteriorQuarticMoment pData t z) ^ 4 := fun i j k l ↦ by
    have hs_e : ∀ m, |rescaledScore pData t z m| ≤ C₃ * (posteriorQuarticMoment pData t z) ^ 1 :=
      fun m ↦ by
        rw [pow_one]
        exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rescaledScore pData t z) m :
          |rescaledScore pData t z m| ≤ ‖rescaledScore pData t z‖).trans
          (hs.trans (mul_le_mul_of_nonneg_left hM34 hC₃0))
    have hJ_e : ∀ a' b', |rescaledScoreJacobian pData t z a' b'| ≤
        C₃ * (posteriorQuarticMoment pData t z) ^ 2 := fun a' b' ↦ by
      have hsq : |rescaledScoreJacobian pData t z a' b'| ^ 2 ≤
          ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
        rw [frob_norm_sq_eq_sum_sq, sq_abs]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b')).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ a'))
      have hle : |rescaledScoreJacobian pData t z a' b'| ≤ ‖rescaledScoreJacobian pData t z‖ := by
        nlinarith [abs_nonneg (rescaledScoreJacobian pData t z a' b'),
          norm_nonneg (rescaledScoreJacobian pData t z)]
      exact hle.trans (hjac.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 2) hC₃0))
    have hS2_e : ∀ a' b' c',
        |coordDeriv c' (coordDeriv b' (fun w ↦ rescaledScore pData t w a')) z| ≤
          C₃ * (posteriorQuarticMoment pData t z) ^ 3 := fun a' b' c' ↦
      (hcd2 a' b' c').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [one_le_posteriorCubeMoment pData ht_pos z]) hM34 3) hC₃0)
    have hD4_e : |coordDeriv l (coordDeriv k (coordDeriv j (coordDeriv i
        (rescaledDensity pData t)))) z / rescaledDensity pData t z| ≤
        C₄ * (posteriorQuarticMoment pData t z) ^ 1 := by
      rw [pow_one]
      exact hC₄ t ht z i j k l
    have hD3_e : |coordDeriv k (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
        rescaledDensity pData t z| ≤ D₃ * (posteriorQuarticMoment pData t z) ^ 3 := by
      simpa [D₃, D₂] using hC₃_bound t ht z i j k
    have hD3_l_e : |coordDeriv l (coordDeriv j (coordDeriv i (rescaledDensity pData t))) z /
        rescaledDensity pData t z| ≤ D₃ * (posteriorQuarticMoment pData t z) ^ 3 := by
      simpa [D₃, D₂] using hC₃_bound t ht z i j l
    have hD2_e : |coordDeriv j (coordDeriv i (rescaledDensity pData t)) z /
        rescaledDensity pData t z| ≤ D₂ * (posteriorQuarticMoment pData t z) ^ 2 := by
      have := hC₂_bound t ht z i j
      linarith
    have hp1 := sub_pow_bound hM1 hC₄0 (by positivity) hD4_e
      (mul_pow_bound hM1 hC₃0 (hs_e l) hD3_e)
    have hp2 := add_pow_bound hM1 (by positivity) (by positivity)
      (mul_pow_bound hM1 hC₃0 (hJ_e k l) hD2_e)
      (mul_pow_bound hM1 hC₃0 (hs_e k)
        (sub_pow_bound hM1 (by positivity) (by positivity) hD3_l_e
          (mul_pow_bound hM1 hC₃0 (hs_e l) hD2_e)))
    have hp3 := add_pow_bound hM1 (by positivity) (by positivity)
      (mul_pow_bound hM1 hC₃0 (hS2_e i k l) (hs_e j))
      (mul_pow_bound hM1 hC₃0 (hJ_e i k) (hJ_e j l))
    have hp4 := add_pow_bound hM1 (by positivity) (by positivity)
      (mul_pow_bound hM1 hC₃0 (hJ_e i l) (hJ_e j k))
      (mul_pow_bound hM1 hC₃0 (hs_e i) (hS2_e j k l))
    have hs1 := sub_pow_bound hM1 (by positivity) (by positivity) hp1 hp2
    have hs2 := sub_pow_bound hM1 (by positivity) (by positivity) hs1 hp3
    have hs3 := sub_pow_bound hM1 (by positivity) (by positivity) hs2 hp4
    have hmax4 : max (max (max (max 1 (1 + 3)) (max (2 + 2) (1 + max 3 (1 + 2))))
        (max (3 + 1) (2 + 2))) (max (2 + 2) (1 + 3)) = 4 := by norm_num
    rw [hmax4] at hs3
    have hK₄_eq :
        ((C₄ + C₃ * D₃ + (C₃ * D₂ + C₃ * (D₃ + C₃ * D₂))) +
          (C₃ * C₃ + C₃ * C₃)) + (C₃ * C₃ + C₃ * C₃) = K₄ := by
      dsimp only [K₄]; ring
    rw [hK₄_eq] at hs3
    rw [coordDeriv_three_rescaledScore_eq pData ht_pos i j k l z]
    exact hs3.trans (mul_le_mul_of_nonneg_right hK₄_le_K (by positivity))
  exact ⟨hs_q, hjac_q, hcd2_q, hcd3_q, hlap_q, hgrad_q, hdq_q⟩

end Papers.arxiv_2508_16306
