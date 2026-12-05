module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.LocalChartEntropy
public import PaperLib.Probability.Concentration.AndersonSidak

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Great-Circle Midpoint Variance and Dyadic Chart Gaussian Bounds

Establishes great-circle and local spherical chart midpoint variance bounds, one-dimensional
and Šidák product Gaussian small-ball estimates, and dyadic geometric/exponential sum bounds
used in the 2D Faber--Schauder critical-regime small-ball lower bound.

## Main declarations

* `Papers.arxiv_2508_08562.chart_midpoint_var_le`: local spherical chart midpoint variance
  bound under critical $\ell^{-4}$ spectrum decay.
* `Papers.arxiv_2508_08562.closedGeodesicBall_subset_chart`: local chart coverage of small
  geodesic balls.
* `Papers.arxiv_2508_08562.sidak_linear_gaussian_fintype`: Šidák rectangular product lower
  bound for finite families of linear Gaussian functionals.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Great-Circle Midpoint and Local Chart Midpoint Variance Bounds -/

theorem smul_so3_coe (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Sphere2) :
    ((g • x : Sphere2) : EuclideanSpace ℝ (Fin 3)) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ x.1 := by
  change ((Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ • x : Sphere2) :
      EuclideanSpace ℝ (Fin 3)) = _
  simp

private lemma inv_smul_so3 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Sphere2) :
    g • (g⁻¹ • x) = x := by
  apply Subtype.ext; rw [smul_so3_coe, smul_so3_coe]
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec,
    ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, Matrix.one_mulVec, WithLp.toLp_ofLp]

private lemma geodesicDist_le_two_norm_sub (a b : Sphere2) :
    geodesicDist a b ≤ 2 * ‖a.1 - b.1‖ := by
  have h := mul_le_mul_of_nonneg_left (two_div_pi_mul_geodesicDist_le_norm_sub a b)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  rw [show Real.pi / 2 * (2 / Real.pi * geodesicDist a b) = geodesicDist a b by
    field_simp [Real.pi_ne_zero]] at h
  nlinarith only [h, Real.pi_lt_four, Real.pi_pos, norm_nonneg (a.1 - b.1)]

private lemma abs_one_sub_legendrePoly_sub_linear_le {ℓ : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (-1) 1) :
    |1 - (Polynomial.legendre ℓ).eval t - ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - t)| ≤
      (ℓ : ℝ) ^ 4 * (1 - t) ^ 2 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt; · rw [Polynomial.legendre_eval_one]; simp
  have hderiv1 : deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) 1 =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
    have hode := Polynomial.legendre_eval_ode ℓ 1
    simp only [one_pow, sub_self, zero_mul, mul_one, zero_sub,
      Polynomial.legendre_eval_one] at hode; linarith
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)
    (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) hlt
    (Polynomial.legendre ℓ).differentiable.continuous.continuousOn
    fun s _ ↦ by
      rw [Polynomial.deriv_legendre_eval_eq]
      exact (Polynomial.legendre ℓ).hasDerivAt s
  have hdiff_d : Differentiable ℝ (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) := by
    rw [show deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) =
        fun s : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval s from
      funext (Polynomial.deriv_legendre_eval_eq ℓ)]
    exact (Polynomial.derivative (Polynomial.legendre ℓ)).differentiable
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope
    (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s))
    (deriv (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)))
    hξ.2 hdiff_d.continuous.continuousOn
    fun s _ ↦ (hdiff_d s).hasDerivAt
  have hd2 :=
    Polynomial.abs_secondDeriv_legendre_eval_le (ℓ := ℓ)
      ⟨by linarith [ht.1, hξ.1, hη.1], hη.2.le⟩
  rw [Polynomial.legendre_eval_one] at hslope1
  have h1 := (div_eq_iff (by linarith)).mp hslope1.symm
  have h2 := (div_eq_iff (by linarith [hξ.2])).mp hslope2.symm
  rw [show 1 - (Polynomial.legendre ℓ).eval t - ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - t) =
      -(deriv (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) η * (1 - ξ) * (1 - t)) by
      rw [← hderiv1]; linear_combination h1 - (1 - t) * h2,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith [hξ.2] : 0 ≤ 1 - ξ),
    abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  nlinarith [mul_le_mul hd2 (by linarith [hξ.1] : 1 - ξ ≤ 1 - t) (by linarith [hξ.2])
    (by positivity), (by linarith : 0 ≤ 1 - t)]

private lemma Q_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (δ : ℝ) :
    let Q := 3 / 2 - 2 * (Polynomial.legendre ℓ).eval (Real.cos δ) +
      (1 / 2) * (Polynomial.legendre ℓ).eval (Real.cos (2 * δ))
    |Q| ≤ 3 * (ℓ : ℝ) ^ 4 * δ ^ 4 ∧ |Q| ≤ 4 := by
  intro Q
  have hc1 : Real.cos δ ∈ Set.Icc (-1) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hc2 : Real.cos (2 * δ) ∈ Set.Icc (-1) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  refine ⟨?_, ?_⟩
  · have hcos_le (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
        linarith [Real.cos_sq_add_sin_sq (θ / 2)]
      have hsin := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
      rw [sq_abs, sq_abs] at hsin; linarith
    let r1 := 1 - (Polynomial.legendre ℓ).eval (Real.cos δ) -
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - Real.cos δ)
    let r2 := 1 - (Polynomial.legendre ℓ).eval (Real.cos (2 * δ)) -
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - Real.cos (2 * δ))
    have hQ_eq : Q = ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - Real.cos δ) ^ 2 +
        (2 * r1 + -(1 / 2) * r2) := by
      have : 2 * (1 - Real.cos δ) - (1 / 2) * (1 - Real.cos (2 * δ)) = (1 - Real.cos δ) ^ 2 := by
        rw [Real.cos_two_mul]; ring
      rw [← this]; dsimp [Q, r1, r2]; ring
    have hc1_le : (1 - Real.cos δ) ^ 2 ≤ δ ^ 4 / 4 := by
      nlinarith [hcos_le δ, sub_nonneg.mpr (Real.cos_le_one δ)]
    have hc2_le : (1 - Real.cos (2 * δ)) ^ 2 ≤ 4 * δ ^ 4 := by
      nlinarith [hcos_le (2 * δ), sub_nonneg.mpr (Real.cos_le_one (2 * δ))]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hℓ4 : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 ≤ (ℓ : ℝ) ^ 4 := by
      have : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 ≤ (ℓ : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (ℓ : ℝ)]
    have hr1 := (abs_one_sub_legendrePoly_sub_linear_le hc1).trans
      (mul_le_mul_of_nonneg_left hc1_le (by positivity))
    have hr2 := (abs_one_sub_legendrePoly_sub_linear_le hc2).trans
      (mul_le_mul_of_nonneg_left hc2_le (by positivity))
    have htri := (hQ_eq ▸ abs_add_le _ _).trans (add_le_add
      (by rw [abs_of_nonneg (by positivity)])
      ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos zero_lt_two])
        (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]))))
    nlinarith [mul_le_mul hℓ4 hc1_le (sq_nonneg _) (by positivity),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) 4, pow_nonneg (sq_nonneg δ) 2]
  · have h1 := abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hc1)
    have h2 := abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hc2)
    exact abs_le.mpr ⟨by dsimp [Q]; linarith, by dsimp [Q]; linarith⟩

private lemma summable_succ_rpow_neg_three :
    Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ)) :=
  (summable_nat_add_iff 1).mpr (((Real.summable_nat_rpow_inv (p := 3)).mpr (by norm_num)).congr
    fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) 3).symm)

private lemma tsum_tail_rpow_neg_three_le {N : ℕ} (hN : 3 ≤ N) :
    (∑' m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) ≤ (N : ℝ) ^ (-2 : ℝ) := by
  let f : ℕ → ℝ := fun m ↦ ((N + m : ℕ) : ℝ) ^ (-2 : ℝ) - ((N + 1 + m : ℕ) : ℝ) ^ (-2 : ℝ)
  have hf_nn (m : ℕ) : 0 ≤ f m := sub_nonneg.mpr <| Real.rpow_le_rpow_of_nonpos
    (by positivity) (by exact_mod_cast (by omega : N + m ≤ N + 1 + m)) (by norm_num)
  have htend : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, f m) atTop
      (𝓝 ((N : ℝ) ^ (-2 : ℝ))) := by
    simp_rw [fun M ↦ show ∑ m ∈ Finset.range M, f m =
        (N : ℝ) ^ (-2 : ℝ) - ((N + M : ℕ) : ℝ) ^ (-2 : ℝ) by
      simpa [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Finset.sum_range_sub' (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) ^ (-2 : ℝ)) M]
    have h1 : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (N : ℝ)
        tendsto_natCast_atTop_atTop)).congr fun M ↦ by simp [Nat.cast_add]
    simpa [Real.rpow_neg (Nat.cast_nonneg _), inv_pow] using tendsto_const_nhds.sub (h1.pow 2)
  have hsum_f := (hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mpr htend
  have hle_pt (m : ℕ) : ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ) ≤ f m := by
    set a : ℝ := ((N + m : ℕ) : ℝ); set b : ℝ := ((N + 1 + m : ℕ) : ℝ)
    have ha3 : (3 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (by omega : 3 ≤ N + m)
    have hb_eq : b = a + 1 := by simp only [a, b]; push_cast; ring
    have hnum_pos : 0 < (a + 1) ^ 2 - a ^ 2 := by nlinarith
    simp only [f]
    rw [show b ^ (-3 : ℝ) = (b ^ 3)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num,
      show a ^ (-2 : ℝ) = (a ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num,
      show b ^ (-2 : ℝ) = (b ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num, hb_eq,
      inv_sub_inv (by positivity) (by positivity),
      inv_le_comm₀ (by positivity) (div_pos hnum_pos (by positivity)), inv_div,
      div_le_iff₀ hnum_pos]
    nlinarith [sq_nonneg a]
  exact ((((summable_nat_add_iff N).mpr summable_succ_rpow_neg_three).congr
    fun m ↦ by congr 2; omega).tsum_le_tsum hle_pt hsum_f.summable).trans_eq hsum_f.tsum_eq

private lemma integral_sub_midpoint_sq_eq_of_inner
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {x₀ x₁ x₂ : Sphere2} {δ : ℝ} (h01 : @inner ℝ _ _ x₀.1 x₁.1 = Real.cos δ)
    (h02 : @inner ℝ _ _ x₀.1 x₂.1 = Real.cos δ)
    (h12 : @inner ℝ _ _ x₁.1 x₂.1 = Real.cos (2 * δ)) :
    ∫ ω, (T x₀ ω - (1 / 2 : ℝ) * (T x₁ ω + T x₂ ω)) ^ 2 ∂P =
      ∑' ℓ : ℕ, C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) *
        (3 / 2 - 2 * (Polynomial.legendre (ℓ + 1)).eval (Real.cos δ) +
          (1 / 2) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos (2 * δ))) := by
  have isq (a b : Sphere2) : Integrable (fun ω ↦ (T a ω - T b ω) ^ 2) P :=
    ((hT.memLp_two a).sub (hT.memLp_two b)).integrable_sq
  have hexp : ∫ ω, (T x₀ ω - (1 / 2 : ℝ) * (T x₁ ω + T x₂ ω)) ^ 2 ∂P =
      (1 / 2 : ℝ) * canonicalMetric P T x₀ x₁ ^ 2 +
        (1 / 2 : ℝ) * canonicalMetric P T x₀ x₂ ^ 2 -
        (1 / 4 : ℝ) * canonicalMetric P T x₁ x₂ ^ 2 := by
    rw [show (fun ω ↦ (T x₀ ω - (1 / 2 : ℝ) * (T x₁ ω + T x₂ ω)) ^ 2) = fun ω ↦
        ((1 / 2 : ℝ) * (T x₀ ω - T x₁ ω) ^ 2 + (1 / 2 : ℝ) * (T x₀ ω - T x₂ ω) ^ 2) -
          (1 / 4 : ℝ) * (T x₁ ω - T x₂ ω) ^ 2 from funext fun _ ↦ by ring,
      integral_sub (μ := P)
        (f := fun ω ↦ (1 / 2 : ℝ) * (T x₀ ω - T x₁ ω) ^ 2 + (1 / 2 : ℝ) * (T x₀ ω - T x₂ ω) ^ 2)
        (g := fun ω ↦ (1 / 4 : ℝ) * (T x₁ ω - T x₂ ω) ^ 2)
        (((isq x₀ x₁).const_mul (1 / 2 : ℝ)).add ((isq x₀ x₂).const_mul (1 / 2 : ℝ)))
        ((isq x₁ x₂).const_mul (1 / 4 : ℝ)),
      integral_add (μ := P)
        (f := fun ω ↦ (1 / 2 : ℝ) * (T x₀ ω - T x₁ ω) ^ 2)
        (g := fun ω ↦ (1 / 2 : ℝ) * (T x₀ ω - T x₂ ω) ^ 2)
        ((isq x₀ x₁).const_mul (1 / 2 : ℝ)) ((isq x₀ x₂).const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← canonicalMetric_sq, ← canonicalMetric_sq, ← canonicalMetric_sq]
  have hs (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Summable (fun ℓ : ℕ ↦
      C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
        (1 - (Polynomial.legendre (ℓ + 1)).eval t)) := by
    refine Summable.of_norm_bounded ((hT.spectrum_summable.const_smul (4 : ℝ)).comp_injective
      Nat.succ_injective) fun ℓ ↦ ?_
    have hw2 : 0 ≤ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) :=
      mul_nonneg (hT.spectrum_nonneg _) (by positivity)
    have hp := abs_le.mp (Polynomial.abs_legendre_eval_le_one (ℓ + 1) ht)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw2]
    refine (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩ :
      |1 - (Polynomial.legendre (ℓ + 1)).eval t| ≤ 2) hw2).trans_eq ?_
    dsimp [Function.comp_def]; ring
  have hc1 := (hs (Real.cos δ) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).hasSum
  have hc2 := (hs (Real.cos (2 * δ)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).hasSum
  have hsum := ((hc1.mul_left (1 / 2)).add (hc1.mul_left (1 / 2))).sub (hc2.mul_left (1 / 4))
  rw [hexp, hT.canonicalMetric_sq_eq x₀ x₁, hT.canonicalMetric_sq_eq x₀ x₂,
    hT.canonicalMetric_sq_eq x₁ x₂, cos_geodesicDist, cos_geodesicDist, cos_geodesicDist,
    h01, h02, h12, ← hc1.tsum_eq, ← hc2.tsum_eq, ← hsum.tsum_eq]
  exact tsum_congr fun ℓ ↦ by have hcos := Real.cos_two_mul δ; ring

private def sphereMidpoint (y₁ y₂ : Sphere2) (hinner : 0 ≤ @inner ℝ _ _ y₁.1 y₂.1) :
    Sphere2 :=
  ⟨‖y₁.1 + y₂.1‖⁻¹ • (y₁.1 + y₂.1), by
    have hsq : 2 ≤ ‖y₁.1 + y₂.1‖ ^ 2 := by
      rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp y₁.2, mem_sphere_zero_iff_norm.mp y₂.2]
      linarith
    have hpos : 0 < ‖y₁.1 + y₂.1‖ := by nlinarith [norm_nonneg (y₁.1 + y₂.1)]
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']⟩

private lemma greatCircleMidpoint_var_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {c : ℝ} (hc_pos : 0 < c) (hC_ub : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ))
    {y₁ y₂ : Sphere2} (hinner : 0 ≤ @inner ℝ _ _ y₁.1 y₂.1)
    (hdist_lt : geodesicDist y₁ y₂ < 1 / 2) :
    let m := sphereMidpoint y₁ y₂ hinner
    ∫ ω, (T m ω - (1 / 2 : ℝ) * (T y₁ ω + T y₂ ω)) ^ 2 ∂P ≤
      19 * c * (geodesicDist y₁ y₂ / 2) ^ 2 := by
  intro m; set δ : ℝ := geodesicDist y₁ y₂ / 2
  rcases eq_or_lt_of_le (geodesicDist_nonneg y₁ y₂) with h0 | hpos
  · have hy_eq : y₁ = y₂ := geodesicDist_eq_zero.mp h0.symm
    have hm_eq : m = y₁ := Subtype.ext (by
      dsimp [m, sphereMidpoint]; rw [← hy_eq, ← two_smul ℝ y₁.1, norm_smul,
        Real.norm_of_nonneg zero_le_two, mem_sphere_zero_iff_norm.mp y₁.2, mul_one, smul_smul]
      norm_num)
    rw [hm_eq, ← hy_eq]
    simp only [show ∀ ω, T y₁ ω - (1 / 2 : ℝ) * (T y₁ ω + T y₁ ω) = 0 from fun _ ↦ by ring,
      zero_pow two_ne_zero, integral_zero]; positivity
  · have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_q : δ < 1 / 4 := by dsimp [δ]; linarith
    have hcos_pos : 0 < Real.cos δ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
    have h12 : @inner ℝ _ _ y₁.1 y₂.1 = Real.cos (2 * δ) := by
      rw [show 2 * δ = geodesicDist y₁ y₂ by dsimp [δ]; ring, cos_geodesicDist]
    have h1 := mem_sphere_zero_iff_norm.mp y₁.2; have h2 := mem_sphere_zero_iff_norm.mp y₂.2
    have hnorm_sum : ‖y₁.1 + y₂.1‖ = 2 * Real.cos δ := by
      have hsq : ‖y₁.1 + y₂.1‖ ^ 2 = (2 * Real.cos δ) ^ 2 := by
        rw [norm_add_sq_real, h1, h2, h12, Real.cos_two_mul]; ring
      nlinarith [norm_nonneg (y₁.1 + y₂.1), hcos_pos]
    have hm1 : @inner ℝ _ _ m.1 y₁.1 = Real.cos δ := by
      dsimp [m, sphereMidpoint]; rw [real_inner_smul_left, inner_add_left,
        real_inner_self_eq_norm_sq, h1, real_inner_comm, h12, hnorm_sum, Real.cos_two_mul]
      field_simp [hcos_pos.ne']; ring
    have hm2 : @inner ℝ _ _ m.1 y₂.1 = Real.cos δ := by
      dsimp [m, sphereMidpoint]; rw [real_inner_smul_left, inner_add_left, h12,
        real_inner_self_eq_norm_sq, h2, hnorm_sum, Real.cos_two_mul]
      field_simp [hcos_pos.ne']; ring
    rw [integral_sub_midpoint_sq_eq_of_inner hT hm1 hm2 h12]
    let Q : ℕ → ℝ := fun ℓ ↦ 3 / 2 - 2 * (Polynomial.legendre ℓ).eval (Real.cos δ) +
      (1 / 2) * (Polynomial.legendre ℓ).eval (Real.cos (2 * δ))
    let term : ℕ → ℝ :=
      fun ℓ ↦ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) * Q (ℓ + 1)
    have hw_le (ℓ : ℕ) : C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) ≤
        c * ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
      set k : ℝ := ((ℓ + 1 : ℕ) : ℝ)
      have hk1 : (1 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le ℓ)
      have hfac : (2 * k + 1) / (4 * Real.pi) ≤ k := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
      calc C (ℓ + 1) * ((2 * k + 1) / (4 * Real.pi)) ≤ (c * k ^ (-4 : ℝ)) * k :=
            mul_le_mul (hC_ub (ℓ + 1) (by omega)) hfac (by positivity) (by positivity)
        _ = c * (k ^ (-4 : ℝ) * k ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = c * k ^ (-3 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hterm_norm (ℓ : ℕ) : ‖term ℓ‖ ≤ 4 * c * ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
      have hw0 : 0 ≤ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) :=
        mul_nonneg (hT.spectrum_nonneg _) (by positivity)
      rw [Real.norm_eq_abs]; dsimp [term]; rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_mul (hw_le ℓ) (Q_bounds (by omega : 1 ≤ ℓ + 1) δ).2 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hsumm_term : Summable term :=
      Summable.of_norm_bounded (summable_succ_rpow_neg_three.const_smul (4 * c)) hterm_norm
    set N : ℕ := ⌊δ⁻¹⌋₊
    have hN_le : (N : ℝ) ≤ δ⁻¹ := Nat.floor_le (inv_nonneg.mpr hδ_pos.le)
    have hlt_N1 : δ⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one δ⁻¹
    have hN_ge4 : 4 ≤ N := Nat.le_floor ((by norm_num : (4 : ℝ) ≤ (1 / 4)⁻¹).trans
      ((inv_le_inv₀ (by norm_num) hδ_pos).mpr hδ_q.le))
    have hhead_le : ∑ ℓ ∈ Finset.range N, term ℓ ≤ 3 * c * δ ^ 2 := by
      have hterm_h : ∀ ℓ ∈ Finset.range N, term ℓ ≤ 3 * c * (N : ℝ) * δ ^ 4 := fun ℓ hℓ ↦ by
        have hw0 : 0 ≤ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) :=
          mul_nonneg (hT.spectrum_nonneg _) (by positivity)
        set k : ℝ := ((ℓ + 1 : ℕ) : ℝ)
        have hk_le : k ≤ (N : ℝ) := by
          dsimp [k]; exact_mod_cast (by have := Finset.mem_range.mp hℓ; omega : ℓ + 1 ≤ N)
        have hpow : k ^ (-3 : ℝ) * k ^ 4 = k := by
          rw [show k ^ (4 : ℕ) = k ^ (4 : ℝ) by norm_cast, ← Real.rpow_add (by positivity)]
          norm_num
        calc term ℓ ≤ |term ℓ| := le_abs_self _
          _ = C (ℓ + 1) * ((2 * k + 1) / (4 * Real.pi)) * |Q (ℓ + 1)| := by
              dsimp [term]; rw [abs_mul, abs_of_nonneg hw0]
          _ ≤ (c * k ^ (-3 : ℝ)) * (3 * k ^ 4 * δ ^ 4) := mul_le_mul (hw_le ℓ)
              (Q_bounds (by omega : 1 ≤ ℓ + 1) δ).1 (abs_nonneg _) (by positivity)
          _ ≤ 3 * c * (N : ℝ) * δ ^ 4 := by
              rw [show c * k ^ (-3 : ℝ) * (3 * k ^ 4 * δ ^ 4) =
                3 * c * (k ^ (-3 : ℝ) * k ^ 4) * δ ^ 4 by ring, hpow]; gcongr
      have hNδ : (N : ℝ) * δ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hN_le hδ_pos.le).trans_eq (inv_mul_cancel₀ hδ_pos.ne')
      have hsq : ((N : ℝ) * δ) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hδ_pos.le]
      exact (Finset.sum_le_sum hterm_h).trans (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (N : ℝ) * (3 * c * (N : ℝ) * δ ^ 4)
            = 3 * c * ((N : ℝ) * δ) ^ 2 * δ ^ 2 := by ring
          _ ≤ 3 * c * 1 * δ ^ 2 := by gcongr
          _ = 3 * c * δ ^ 2 := by ring)
    have htail_le : ∑' m : ℕ, term (m + N) ≤ 16 * c * δ ^ 2 := by
      have hrhs_s : Summable (fun m : ℕ ↦ 4 * c * ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) :=
        ((summable_nat_add_iff N).mpr summable_succ_rpow_neg_three).const_smul (4 * c) |>.congr
          fun m ↦ by simp only [smul_eq_mul]; rw [show m + N + 1 = N + 1 + m by omega]
      have h1 := ((summable_nat_add_iff N).mpr hsumm_term).tsum_le_tsum (fun m ↦ by
        have h := (le_abs_self (term (m + N))).trans (hterm_norm (m + N))
        simpa [show m + N + 1 = N + 1 + m by omega] using h) hrhs_s
      rw [tsum_mul_left] at h1
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
      have hN_inv : (N : ℝ)⁻¹ ≤ 2 * δ := inv_le_of_inv_le₀ (by positivity)
        (by linarith [show (2 * δ)⁻¹ = δ⁻¹ / 2 by ring])
      have hN_rpow : (N : ℝ) ^ (-2 : ℝ) ≤ 4 * δ ^ 2 := by
        rw [Real.rpow_neg (Nat.cast_nonneg N), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← inv_pow]; nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
      nlinarith [mul_le_mul_of_nonneg_left
        ((tsum_tail_rpow_neg_three_le (by omega)).trans hN_rpow) (by positivity : 0 ≤ 4 * c)]
    rw [← hsumm_term.sum_add_tsum_nat_add N]
    exact (add_le_add hhead_le htail_le).trans_eq (by ring)

private lemma northChart_small_box_coord {r : ℝ} (hr0 : 0 < r) (hr16 : r < 1 / 16)
    {p : ℝ × ℝ} (hp1 : p.1 ∈ Set.Icc (-4 * r) (4 * r)) (hp2 : p.2 ∈ Set.Icc (-4 * r) (4 * r)) :
    (northChart p).1.ofLp 0 = p.1 / 4 ∧ (northChart p).1.ofLp 1 = p.2 / 4 ∧
    (northChart p).1.ofLp 2 = Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2)) ∧
    (1 / 2 : ℝ) ≤ (northChart p).1.ofLp 2 := by
  have h1 : (p.1 / 4) ^ 2 ≤ r ^ 2 := by nlinarith [hp1.1, hp1.2, hr0]
  have h2 : (p.2 / 4) ^ 2 ≤ r ^ 2 := by nlinarith [hp2.1, hp2.2, hr0]
  have hsum1 : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1 := by nlinarith
  refine ⟨northChart_ofLp_zero hsum1, northChart_ofLp_one hsum1,
    northChart_ofLp_two hsum1, ?_⟩
  rw [northChart_ofLp_two hsum1]; exact Real.le_sqrt_of_sq_le (by nlinarith)

private lemma northChart_midpoint_geom {r : ℝ} (hr0 : 0 < r) (hr16 : r < 1 / 16)
    {p q : ℝ × ℝ} (hp1 : p.1 ∈ Set.Icc (-4 * r) (4 * r))
    (hp2 : p.2 ∈ Set.Icc (-4 * r) (4 * r)) (hq1 : q.1 ∈ Set.Icc (-4 * r) (4 * r))
    (hq2 : q.2 ∈ Set.Icc (-4 * r) (4 * r)) :
    let z₁ := northChart p; let z₂ := northChart q
    let z₀ := northChart ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
    let dSq := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
    0 ≤ @inner ℝ _ _ z₁.1 z₂.1 ∧ geodesicDist z₁ z₂ < 1 / 2 ∧
      (geodesicDist z₁ z₂ / 2) ^ 2 ≤ dSq / 8 ∧
      ∀ (hinner : 0 ≤ @inner ℝ _ _ z₁.1 z₂.1),
        geodesicDist z₀ (sphereMidpoint z₁ z₂ hinner) ≤ dSq / 8 := by
  intro z₁ z₂ z₀ dSq
  have hm1 : ((p.1 + q.1) / 2, (p.2 + q.2) / 2).1 ∈ Set.Icc (-4 * r) (4 * r) :=
    ⟨by linarith [hp1.1, hq1.1], by linarith [hp1.2, hq1.2]⟩
  have hm2 : ((p.1 + q.1) / 2, (p.2 + q.2) / 2).2 ∈ Set.Icc (-4 * r) (4 * r) :=
    ⟨by linarith [hp2.1, hq2.1], by linarith [hp2.2, hq2.2]⟩
  obtain ⟨hp0, hp1c, hp2c, hp_ge⟩ := northChart_small_box_coord hr0 hr16 hp1 hp2
  obtain ⟨hq0, hq1c, hq2c, hq_ge⟩ := northChart_small_box_coord hr0 hr16 hq1 hq2
  obtain ⟨hm0, hm1c, hm2c, hm_ge⟩ :=
    northChart_small_box_coord (p := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)) hr0 hr16 hm1 hm2
  set α : ℝ := z₁.1.ofLp 2; set β : ℝ := z₂.1.ofLp 2; set γ : ℝ := z₀.1.ofLp 2
  have hα_sq : α ^ 2 = 1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2) := by
    rw [hp2c, Real.sq_sqrt (by nlinarith only [hp1.1, hp1.2, hp2.1, hp2.2, hr0, hr16])]
  have hβ_sq : β ^ 2 = 1 - ((q.1 / 4) ^ 2 + (q.2 / 4) ^ 2) := by
    rw [hq2c, Real.sq_sqrt (by nlinarith only [hq1.1, hq1.2, hq2.1, hq2.2, hr0, hr16])]
  have hγ_sq : γ ^ 2 = 1 - ((((p.1 + q.1) / 2) / 4) ^ 2 + (((p.2 + q.2) / 2) / 4) ^ 2) := by
    rw [hm2c, Real.sq_sqrt (by nlinarith only [hm1.1, hm1.2, hm2.1, hm2.2, hr0, hr16])]
  have hαβ_diff : (α - β) ^ 2 ≤ (p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2 := by
    have hprod_eq : (α - β) * (α + β) = (q.1 / 4 - p.1 / 4) * (q.1 / 4 + p.1 / 4) +
        (q.2 / 4 - p.2 / 4) * (q.2 / 4 + p.2 / 4) := by linear_combination hα_sq - hβ_sq
    have h1 : |q.1 / 4 + p.1 / 4| ≤ 1 / 8 :=
      abs_le.mpr ⟨by linarith only [hq1.1, hp1.1, hr16], by linarith only [hq1.2, hp1.2, hr16]⟩
    have h2 : |q.2 / 4 + p.2 / 4| ≤ 1 / 8 :=
      abs_le.mpr ⟨by linarith only [hq2.1, hp2.1, hr16], by linarith only [hq2.2, hp2.2, hr16]⟩
    have hαβ_abs : |α - β| ≤ (1 / 8 : ℝ) * (|p.1 / 4 - q.1 / 4| + |p.2 / 4 - q.2 / 4|) := by
      have hab : |(α - β) * (α + β)| ≤
          (1 / 8 : ℝ) * (|p.1 / 4 - q.1 / 4| + |p.2 / 4 - q.2 / 4|) := by
        rw [hprod_eq]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_sub_comm (q.1 / 4), abs_sub_comm (q.2 / 4)]
        linarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (p.1 / 4 - q.1 / 4)),
          mul_le_mul_of_nonneg_left h2 (abs_nonneg (p.2 / 4 - q.2 / 4))]
      exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hp_ge, hq_ge])).trans
        ((by rw [abs_mul, abs_of_pos (by linarith only [hp_ge, hq_ge] : 0 < α + β)] :
          |α - β| * (α + β) = |(α - β) * (α + β)|) ▸ hab)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hαβ_abs 2
    rw [sq_abs, mul_pow] at hsq
    nlinarith only [hsq, sq_nonneg (|p.1 / 4 - q.1 / 4| - |p.2 / 4 - q.2 / 4|),
      sq_abs (p.1 / 4 - q.1 / 4), sq_abs (p.2 / 4 - q.2 / 4),
      sq_nonneg (p.1 / 4 - q.1 / 4), sq_nonneg (p.2 / 4 - q.2 / 4)]
  have hnorm_sub_sq_eq : ‖z₁.1 - z₂.1‖ ^ 2 =
      (p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2 + (α - β) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, z₁, z₂, hp0, hp1c, hq0, hq1c, α, β]
  have hnorm_sub_sq_le : ‖z₁.1 - z₂.1‖ ^ 2 ≤ dSq / 8 := by
    rw [hnorm_sub_sq_eq]; linarith only [show (p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2 =
      dSq / 16 by dsimp [dSq]; ring, hαβ_diff]
  have hdSq_le : dSq ≤ 128 * r ^ 2 := by
    have h1 : (p.1 - q.1) ^ 2 ≤ (8 * r) ^ 2 := by nlinarith only [hp1.1, hp1.2, hq1.1, hq1.2]
    have h2 : (p.2 - q.2) ^ 2 ≤ (8 * r) ^ 2 := by nlinarith only [hp2.1, hp2.2, hq2.1, hq2.2]
    dsimp [dSq]; linarith only [h1, h2]
  have hnorm_sub_lt : ‖z₁.1 - z₂.1‖ < 1 / 4 := by
    have hsq : ‖z₁.1 - z₂.1‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      nlinarith only [hnorm_sub_sq_le, hdSq_le, hr0, hr16]
    nlinarith only [hsq, norm_nonneg (z₁.1 - z₂.1)]
  have hinner : 0 ≤ @inner ℝ _ _ z₁.1 z₂.1 := by
    have hsq := norm_sub_sq_real z₁.1 z₂.1
    rw [mem_sphere_zero_iff_norm.mp z₁.2, mem_sphere_zero_iff_norm.mp z₂.2] at hsq
    nlinarith only [hsq, hnorm_sub_lt, norm_nonneg (z₁.1 - z₂.1)]
  have hgeod_le_norm := geodesicDist_le_two_norm_sub z₁ z₂
  refine ⟨hinner, by linarith only [hgeod_le_norm, hnorm_sub_lt], ?_, fun hinner' ↦ ?_⟩
  · have h1 : geodesicDist z₁ z₂ / 2 ≤ ‖z₁.1 - z₂.1‖ := by linarith only [hgeod_le_norm]
    exact (pow_le_pow_left₀ (by linarith only [geodesicDist_nonneg z₁ z₂]) h1 2).trans
      hnorm_sub_sq_le
  set m := sphereMidpoint z₁ z₂ hinner'
  have hz0_mid : ‖z₀.1 - (1 / 2 : ℝ) • (z₁.1 + z₂.1)‖ ≤ ‖z₁.1 - z₂.1‖ ^ 2 / 4 := by
    have hnorm_eq : ‖z₀.1 - (1 / 2 : ℝ) • (z₁.1 + z₂.1)‖ = |γ - (α + β) / 2| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, z₀, z₁, z₂, hm0, hp0, hq0, hm1c, hp1c, hq1c, α, β, γ]
      rw [show ((p.1 + q.1) / 2 / 4 - 1 / 2 * (p.1 / 4 + q.1 / 4)) = 0 by ring,
        show ((p.2 + q.2) / 2 / 4 - 1 / 2 * (p.2 / 4 + q.2 / 4)) = 0 by ring,
        show 1 / 2 * (α + β) = (α + β) / 2 by ring, zero_pow two_ne_zero, zero_add, zero_add,
        Real.sqrt_sq_eq_abs]
    have hprod_eq : (γ - (α + β) / 2) * (γ + (α + β) / 2) = ‖z₁.1 - z₂.1‖ ^ 2 / 4 := by
      rw [hnorm_sub_sq_eq]; linear_combination hγ_sq - (1 / 2 : ℝ) * hα_sq - (1 / 2 : ℝ) * hβ_sq
    rw [hnorm_eq, abs_of_nonneg (by
      nlinarith only [hprod_eq, hm_ge, hp_ge, hq_ge, sq_nonneg ‖z₁.1 - z₂.1‖])]
    nlinarith only [hprod_eq, hm_ge, hp_ge, hq_ge, sq_nonneg ‖z₁.1 - z₂.1‖]
  have hm_mid : ‖m.1 - (1 / 2 : ℝ) • (z₁.1 + z₂.1)‖ ≤ ‖z₁.1 - z₂.1‖ ^ 2 / 4 := by
    set s : ℝ := ‖z₁.1 + z₂.1‖
    have h1 := mem_sphere_zero_iff_norm.mp z₁.2; have h2 := mem_sphere_zero_iff_norm.mp z₂.2
    have hs_ge1 : 1 ≤ s := by
      have hs2 : 2 ≤ s ^ 2 := by rw [norm_add_sq_real, h1, h2]; linarith only [hinner]
      nlinarith only [hs2, norm_nonneg (z₁.1 + z₂.1)]
    have hpar : s ^ 2 + ‖z₁.1 - z₂.1‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, h1, h2]; ring
    have hs_le2 : s ≤ 2 := by
      nlinarith only [hpar, sq_nonneg ‖z₁.1 - z₂.1‖, norm_nonneg (z₁.1 + z₂.1)]
    have hdiff_vec : m.1 - (1 / 2 : ℝ) • (z₁.1 + z₂.1) = (1 - s / 2) • m.1 := by
      dsimp [m, sphereMidpoint]; rw [smul_smul,
        show (1 - s / 2) * s⁻¹ = s⁻¹ - 1 / 2 by field_simp [show s ≠ 0 by linarith only [hs_ge1]],
        sub_smul]
    rw [hdiff_vec, norm_smul, mem_sphere_zero_iff_norm.mp m.2, mul_one,
      Real.norm_of_nonneg (by linarith only [hs_le2])]
    nlinarith only [hpar, hs_ge1, hs_le2, sq_nonneg ‖z₁.1 - z₂.1‖]
  have hnorm_z0m : ‖z₀.1 - m.1‖ ≤ dSq / 16 := by
    have htri : ‖z₀.1 - m.1‖ ≤
        ‖z₀.1 - (1 / 2 : ℝ) • (z₁.1 + z₂.1)‖ + ‖m.1 - (1 / 2 : ℝ) • (z₁.1 + z₂.1)‖ := by
      rw [norm_sub_rev m.1 _]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith only [htri, hz0_mid, hm_mid, hnorm_sub_sq_le]
  exact (geodesicDist_le_two_norm_sub z₀ m).trans (by linarith only [hnorm_z0m])

theorem t_sq_mul_abs_log_le_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 * |Real.log t| ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos; · simp
  rcases eq_or_lt_of_le ht1 with rfl | hlt1; · simp
  have hlog : |Real.log t| ≤ t⁻¹ := by
    rw [abs_of_neg (Real.log_neg hpos hlt1), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans (by linarith)
  calc t ^ 2 * |Real.log t| ≤ t ^ 2 * t⁻¹ := mul_le_mul_of_nonneg_left hlog (sq_nonneg t)
    _ = t := by field_simp [hpos.ne']

theorem chart_midpoint_var_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {D ε₁ c : ℝ} (hD : 0 < D) (hc_pos : 0 < c)
    (hC_ub : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ))
    (h_ub : ∀ y z : Sphere2, geodesicDist y z ≤ ε₁ →
      canonicalMetric P T y z ^ 2 ≤ D * rho (geodesicDist y z) ^ 2)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr16 : r < 1 / 16) (h16r : 16 * r ^ 2 ≤ ε₁) {p q : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (-4 * r) (4 * r)) (hp2 : p.2 ∈ Set.Icc (-4 * r) (4 * r))
    (hq1 : q.1 ∈ Set.Icc (-4 * r) (4 * r)) (hq2 : q.2 ∈ Set.Icc (-4 * r) (4 * r)) :
    let y₁ := g • northChart p; let y₂ := g • northChart q
    let y₀ := g • northChart ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
    ∫ ω, (T y₀ ω - (1 / 2 : ℝ) * (T y₁ ω + T y₂ ω)) ^ 2 ∂P ≤
      ((D + 19 * c) / 4) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  intro y₁ y₂ y₀; set z₁ := northChart p; set z₂ := northChart q
  set z₀ := northChart ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  set dSq : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
  obtain ⟨hinner, _, hgeod_sq, hmid_dist⟩ := northChart_midpoint_geom hr0 hr16 hp1 hp2 hq1 hq2
  set m := sphereMidpoint z₁ z₂ hinner
  have hdSq_le : dSq ≤ 128 * r ^ 2 := by
    have h1 : (p.1 - q.1) ^ 2 ≤ (8 * r) ^ 2 := by nlinarith [hp1.1, hp1.2, hq1.1, hq1.2]
    have h2 : (p.2 - q.2) ^ 2 ≤ (8 * r) ^ 2 := by nlinarith [hp2.1, hp2.2, hq2.1, hq2.2]
    dsimp [dSq]; linarith
  have hdist_z0m_le : geodesicDist z₀ m ≤ dSq / 8 := hmid_dist hinner
  have hinner_g : 0 ≤ @inner ℝ _ _ y₁.1 y₂.1 := by
    rw [show y₁.1 = _ from smul_so3_coe g z₁, show y₂.1 = _ from smul_so3_coe g z₂,
      LinearIsometryEquiv.inner_map_map]; exact hinner
  have hm_g_eq : sphereMidpoint y₁ y₂ hinner_g = g • m := by
    apply Subtype.ext; let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
    rw [smul_so3_coe g m]; dsimp [sphereMidpoint, m]
    rw [smul_so3_coe g z₁, smul_so3_coe g z₂, ← map_add, U.norm_map, map_smul]
  have hvar_m : ∫ ω, (T (g • m) ω - (1 / 2 : ℝ) * (T y₁ ω + T y₂ ω)) ^ 2 ∂P ≤
      (19 * c / 8) * dSq := by
    have h1 := greatCircleMidpoint_var_le hT hc_pos hC_ub hinner_g
      (by change geodesicDist (g • z₁) (g • z₂) < 1 / 2; rwa [geodesicDist_so3])
    rw [hm_g_eq, show geodesicDist y₁ y₂ = geodesicDist z₁ z₂ from geodesicDist_so3 g z₁ z₂] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hgeod_sq (by positivity)).trans_eq (by ring))
  have hvar_z0m : ∫ ω, (T y₀ ω - T (g • m) ω) ^ 2 ∂P ≤ (D / 8) * dSq := by
    have hub := h_ub y₀ (g • m) (by
      change geodesicDist (g • z₀) (g • m) ≤ ε₁; rw [geodesicDist_so3]; nlinarith)
    rw [canonicalMetric_sq, show geodesicDist y₀ (g • m) = geodesicDist z₀ m from
      geodesicDist_so3 g z₀ m] at hub
    have hrho_le : rho (geodesicDist z₀ m) ^ 2 ≤ dSq / 8 := by
      rcases eq_or_lt_of_le (geodesicDist_nonneg z₀ m) with h0 | hpos
      · rw [← h0, rho_zero, zero_pow two_ne_zero]; positivity
      · rw [rho_of_pos hpos, mul_pow, Real.sq_sqrt (abs_nonneg _)]
        exact (t_sq_mul_abs_log_le_self hpos.le (by nlinarith)).trans hdist_z0m_le
    exact hub.trans ((mul_le_mul_of_nonneg_left hrho_le hD.le).trans_eq (by ring))
  have ha : Integrable (fun ω ↦ (T y₀ ω - T (g • m) ω) ^ 2) P :=
    ((hT.memLp_two y₀).sub (hT.memLp_two (g • m))).integrable_sq
  have hb : Integrable (fun ω ↦ (T (g • m) ω - (1 / 2 : ℝ) * (T y₁ ω + T y₂ ω)) ^ 2) P := by
    simpa only [Pi.sub_apply, Pi.add_apply] using ((hT.memLp_two (g • m)).sub
      (((hT.memLp_two y₁).add (hT.memLp_two y₂)).const_mul (1 / 2 : ℝ))).integrable_sq
  have hl : Integrable (fun ω ↦ (T y₀ ω - (1 / 2 : ℝ) * (T y₁ ω + T y₂ ω)) ^ 2) P := by
    simpa only [Pi.sub_apply, Pi.add_apply] using ((hT.memLp_two y₀).sub
      (((hT.memLp_two y₁).add (hT.memLp_two y₂)).const_mul (1 / 2 : ℝ))).integrable_sq
  have hsum : Integrable (fun ω ↦ 2 * (T y₀ ω - T (g • m) ω) ^ 2 +
      2 * (T (g • m) ω - (1 / 2 : ℝ) * (T y₁ ω + T y₂ ω)) ^ 2) P :=
    (ha.const_mul 2).add (hb.const_mul 2)
  have hmono := integral_mono hl hsum fun ω ↦ by
    have := sq_nonneg ((T y₀ ω - T (g • m) ω) - (T (g • m) ω - (1 / 2 : ℝ) * (T y₁ ω + T y₂ ω)))
    linarith
  rw [integral_add (ha.const_mul 2) (hb.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono
  linarith

theorem closedGeodesicBall_subset_chart
    (x : Sphere2) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hg : g • northPole = x)
    {r : ℝ} (hr0 : 0 < r) (hr16 : r < 1 / 16) :
    let Φ : ℝ × ℝ → Sphere2 :=
      fun p ↦ g • northChart (-4 * r + 8 * r * p.1, -4 * r + 8 * r * p.2)
    closedGeodesicBall x r ⊆ Φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro Φ y hy; set z : Sphere2 := g⁻¹ • y
  have hnorm_z : ‖northPole.1 - z.1‖ ≤ r := (norm_sub_le_geodesicDist northPole z).trans <| by
    rw [← geodesicDist_so3 g northPole z, hg, inv_smul_so3]; exact mem_closedGeodesicBall.mp hy
  have hsq_z : (z.1.ofLp 0) ^ 2 + (z.1.ofLp 1) ^ 2 + (1 - z.1.ofLp 2) ^ 2 ≤ r ^ 2 := by
    have h1 : ‖northPole.1 - z.1‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (northPole.1 - z.1)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using h1
  have hz0_bd : |z.1.ofLp 0| ≤ r := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (z.1.ofLp 1), sq_nonneg (1 - z.1.ofLp 2)],
     by nlinarith [sq_nonneg (z.1.ofLp 1), sq_nonneg (1 - z.1.ofLp 2)]⟩
  have hz1_bd : |z.1.ofLp 1| ≤ r := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (z.1.ofLp 0), sq_nonneg (1 - z.1.ofLp 2)],
     by nlinarith [sq_nonneg (z.1.ofLp 0), sq_nonneg (1 - z.1.ofLp 2)]⟩
  have hz2_pos : 0 ≤ z.1.ofLp 2 := by
    nlinarith [sq_nonneg (z.1.ofLp 0), sq_nonneg (z.1.ofLp 1)]
  have hz_norm : (z.1.ofLp 0) ^ 2 + (z.1.ofLp 1) ^ 2 + (z.1.ofLp 2) ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hz2_eq : z.1.ofLp 2 = Real.sqrt (1 - ((z.1.ofLp 0) ^ 2 + (z.1.ofLp 1) ^ 2)) := by
    rw [show 1 - ((z.1.ofLp 0) ^ 2 + (z.1.ofLp 1) ^ 2) = (z.1.ofLp 2) ^ 2 by linarith,
      Real.sqrt_sq hz2_pos]
  refine ⟨((4 * z.1.ofLp 0 + 4 * r) / (8 * r), (4 * z.1.ofLp 1 + 4 * r) / (8 * r)),
    ⟨⟨div_nonneg (by linarith [abs_le.mp hz0_bd]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [abs_le.mp hz0_bd])⟩,
     ⟨div_nonneg (by linarith [abs_le.mp hz1_bd]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [abs_le.mp hz1_bd])⟩⟩, ?_⟩
  dsimp [Φ]
  rw [show -4 * r + 8 * r * ((4 * z.1.ofLp 0 + 4 * r) / (8 * r)) = 4 * z.1.ofLp 0 by
      field_simp [hr0.ne']; ring,
    show -4 * r + 8 * r * ((4 * z.1.ofLp 1 + 4 * r) / (8 * r)) = 4 * z.1.ofLp 1 by
      field_simp [hr0.ne']; ring]
  have hchart_eq : northChart (4 * z.1.ofLp 0, 4 * z.1.ofLp 1) = z := by
    have hsum1 : (4 * z.1.ofLp 0 / 4) ^ 2 + (4 * z.1.ofLp 1 / 4) ^ 2 ≤ 1 := by
      ring_nf; nlinarith [sq_nonneg (z.1.ofLp 2)]
    apply Subtype.ext; ext i; fin_cases i
    · change (northChart (4 * z.1.ofLp 0, 4 * z.1.ofLp 1)).1.ofLp 0 = z.1.ofLp 0
      rw [northChart_ofLp_zero (p := (4 * z.1.ofLp 0, 4 * z.1.ofLp 1)) hsum1]; ring
    · change (northChart (4 * z.1.ofLp 0, 4 * z.1.ofLp 1)).1.ofLp 1 = z.1.ofLp 1
      rw [northChart_ofLp_one (p := (4 * z.1.ofLp 0, 4 * z.1.ofLp 1)) hsum1]; ring
    · change (northChart (4 * z.1.ofLp 0, 4 * z.1.ofLp 1)).1.ofLp 2 = z.1.ofLp 2
      rw [northChart_ofLp_two (p := (4 * z.1.ofLp 0, 4 * z.1.ofLp 1)) hsum1, hz2_eq]
      congr 2; ring
  rw [hchart_eq, inv_smul_so3]

theorem corner_geodesicDist_le {x : Sphere2}
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hg : g • northPole = x)
    {r : ℝ} (hr0 : 0 < r) (hr16 : r < 1 / 16) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (-4 * r) (4 * r)) (hp2 : p.2 ∈ Set.Icc (-4 * r) (4 * r)) :
    geodesicDist (g • northChart p) x ≤ 4 * r := by
  rw [← hg, geodesicDist_so3]
  obtain ⟨hp0, hp1c, hp2c, hp_ge⟩ := northChart_small_box_coord hr0 hr16 hp1 hp2
  set α := (northChart p).1.ofLp 2
  have hα_sq : α ^ 2 = 1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2) := by
    rw [hp2c, Real.sq_sqrt (by nlinarith [hp1.1, hp1.2, hp2.1, hp2.2, hr0])]
  have hsum_r : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 2 * r ^ 2 := by
    nlinarith [hp1.1, hp1.2, hp2.1, hp2.2, hr0]
  have hnorm_sq : ‖(northChart p).1 - northPole.1‖ ^ 2 ≤ 4 * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hp0, hp1c,
      northPole_ofLp_zero, northPole_ofLp_one, northPole_ofLp_two, sub_zero]
    have h1mα : 1 - α ≤ 2 * r ^ 2 := by
      have h1 : (1 - α) * (1 + α) = (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 := by linarith
      nlinarith [hp_ge]
    change (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 + (α - 1) ^ 2 ≤ 4 * r ^ 2; nlinarith
  exact (geodesicDist_le_two_norm_sub (northChart p) northPole).trans
    (by nlinarith [norm_nonneg ((northChart p).1 - northPole.1)])


/-! ### 2. Gaussian Bounds, Šidák Product, and Sum Estimates -/

theorem small_ball_gaussianReal_zero_one_lower_all {t : ℝ} (ht0 : 0 ≤ t) :
    (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 / 2) * min 1 t ≤
      (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  have hbd {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
      (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 / 2) * u ≤
        (gaussianReal 0 1).real {x : ℝ | |x| ≤ u} := by
    rw [show {x : ℝ | |x| ≤ u} = Set.Icc (-u) u by ext x; simp [abs_le],
      Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun x _ ↦ gaussianPDFReal_nonneg 0 1 x),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
      show (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 / 2) * u =
        ∫ _ in (-u)..u, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 / 2) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (integrable_gaussianPDFReal 0 1).intervalIntegrable fun x hx ↦ ?_
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, hu1]))
      (by positivity)
  rcases le_or_gt t 1 with ht1 | ht1
  · simpa [min_eq_right ht1] using hbd ht0 ht1
  · rw [min_eq_left ht1.le]
    exact (hbd zero_le_one le_rfl).trans (measureReal_mono fun x hx ↦ hx.trans ht1.le)

/-- Standard Gaussian small-ball lower constant $(2 / \sqrt{2\pi}) e^{-1/2}$. -/
@[expose] def dyadicCg : ℝ := (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 / 2)

/-- Explicit formula for `dyadicCg`. -/
theorem dyadicCg_eq : dyadicCg = (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-1 / 2) := rfl

theorem dyadicCg_bounds : 0 < dyadicCg ∧ dyadicCg < 1 := by
  have hs : 2 < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have h1 : 2 / Real.sqrt (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hs
  have h2 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨by dsimp [dyadicCg]; positivity,
    by dsimp [dyadicCg]; exact (mul_lt_mul_of_pos_right h1 (Real.exp_pos _)).trans (by linarith)⟩

theorem smallBall_gaussianReal_neg_log_le {ε d σ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlog_ε : 1 ≤ |Real.log ε|) (hd1 : 1 ≤ d) (hσ1 : 1 ≤ σ) :
    0 < (gaussianReal 0 1).real {z : ℝ | |z| ≤ (ε / d) / σ} ∧
      -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ (ε / d) / σ}) ≤
        (-Real.log (dyadicCg / (d * σ)) + 1) * |Real.log ε| := by
  obtain ⟨hcg_pos, _⟩ := dyadicCg_bounds
  have hrat_le1 : (ε / d) / σ ≤ 1 := by
    rw [div_le_one (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  have hsb := small_ball_gaussianReal_zero_one_lower_all (by positivity : 0 ≤ (ε / d) / σ)
  rw [min_eq_right hrat_le1] at hsb
  have hsb' : (dyadicCg / (d * σ)) * ε ≤
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ (ε / d) / σ} := by
    simpa [dyadicCg, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsb
  have hc_pos : 0 < dyadicCg / (d * σ) := by positivity
  have hc_le1 : dyadicCg / (d * σ) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  refine ⟨lt_of_lt_of_le (mul_pos hc_pos hε0) hsb', ?_⟩
  have hlog := Real.log_le_log (mul_pos hc_pos hε0) hsb'
  rw [Real.log_mul hc_pos.ne' hε0.ne',
    show Real.log ε = -|Real.log ε| by rw [abs_of_neg (Real.log_neg hε0 hε1), neg_neg]] at hlog
  have hneg : 0 ≤ -Real.log (dyadicCg / (d * σ)) :=
    neg_nonneg.mpr (Real.log_nonpos hc_pos.le hc_le1)
  nlinarith

private lemma large_ball_gaussianReal_zero_one_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤ (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  have hsubg : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    ⟨fun s ↦ integrable_exp_mul_gaussianReal s, fun s ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have htail : (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) :=
    (measureReal_mono (s₁ := {x : ℝ | t < |x|})
      (s₂ := {x : ℝ | t ≤ id x} ∪ {x : ℝ | t ≤ (-id) x})
      fun x hx ↦ (lt_abs.mp hx).imp (fun h : t < x ↦ h.le)
        fun h : t < -x ↦ by change t ≤ -x; linarith).trans
      ((measureReal_union_le _ _).trans (by
        have h1 : (gaussianReal 0 1).real {x : ℝ | t ≤ id x} ≤ Real.exp (-t ^ 2 / 2) := by
          simpa using hsubg.measure_ge_le ht
        have h2 : (gaussianReal 0 1).real {x : ℝ | t ≤ (-id) x} ≤ Real.exp (-t ^ 2 / 2) := by
          simpa using hsubg.neg.measure_ge_le ht
        linarith))
  have hsum := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (s := {x : ℝ | |x| ≤ t}) (measurableSet_le continuous_abs.measurable measurable_const)
  rw [probReal_univ, show {x : ℝ | |x| ≤ t}ᶜ = {x : ℝ | t < |x|} by ext x; simp [not_le]] at hsum
  linarith

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
  rw [neg_le]
  exact ((by linarith : -(2 * x) ≤ 1 - (1 - x)⁻¹)).trans (Real.one_sub_inv_le_log_of_pos hpos)

private lemma gaussianReal_abs_le_of_var_le {v : ℝ≥0} {σ c : ℝ} (hσ : 0 < σ)
    (hv : (v : ℝ) ≤ σ ^ 2) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ c / σ} ≤
      (gaussianReal 0 v).real {x : ℝ | |x| ≤ c} := by
  by_cases hv0 : v = 0
  · subst hv0; rw [gaussianReal_zero_var, Measure.real_def, Measure.real_def,
      Measure.dirac_apply' (0 : ℝ)
        (measurableSet_le (continuous_abs (G := ℝ)).measurable measurable_const)]
    simp only [Set.mem_ofPred_eq, abs_zero, hc, Set.indicator_of_mem, Pi.one_apply,
      ENNReal.toReal_one]
    simpa [Measure.real_def] using (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let s := Real.sqrt (v : ℝ)
    have hsp : 0 < s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0))
    have hmp : (gaussianReal 0 1).map (fun x ↦ s * x) = gaussianReal 0 v := by
      simpa [s, Real.sq_sqrt (NNReal.coe_nonneg v)] using
        gaussianReal_map_const_mul (μ := 0) (v := 1) s
    rw [← hmp, Measure.real_def, Measure.real_def,
      Measure.map_apply (measurable_const_mul s)
        (measurableSet_le (continuous_abs (G := ℝ)).measurable measurable_const)]
    refine ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun x (hx : |x| ≤ c / σ) ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hsp]
    exact (le_div_iff₀' hsp).mp (hx.trans
      (div_le_div_of_nonneg_left hc hsp (Real.sqrt_le_iff.mpr ⟨hσ.le, hv⟩)))

theorem sidak_linear_gaussian_fintype
    {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (V : Finset Sphere2) (A : ι → V → ℝ)
    {Y : ι → Ω → ℝ} (hY : ∀ i ω, Y i ω = ∑ v : V, A i v * T v.1 ω)
    (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) (hvar : ∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ σ i ^ 2)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∏ i : ι, (gaussianReal 0 1).real {z : ℝ | |z| ≤ c i / σ i} ≤
      P.real {ω | ∀ i : ι, |Y i ω| ≤ c i} := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι; set m : ℕ := Fintype.card ι
  obtain ⟨SV, hSV⟩ := hT.centered_gaussian V
  let L : Matrix (Fin m) V ℝ := Matrix.of fun k v ↦ A (e.symm k) v
  let ΦV : Ω → EuclideanSpace ℝ V := fun ω ↦ WithLp.toLp 2 (fun v : V ↦ T v.1 ω)
  let Φm : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ WithLp.toLp 2 (fun k : Fin m ↦ Y (e.symm k) ω)
  have hY_meas (i : ι) : Measurable (Y i) := by
    rw [show Y i = fun ω ↦ ∑ v : V, A i v * T v.1 ω from funext (hY i)]
    exact Finset.measurable_sum _ fun v _ ↦ (hT.measurable v.1).const_mul (A i v)
  have hΦV_meas : Measurable ΦV :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun v ↦ hT.measurable v.1)
  have hΦm_meas : Measurable Φm :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ hY_meas (e.symm k))
  have hL_meas : Measurable L.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable
  have hcomp : Φm = L.toEuclideanLin ∘ ΦV := funext fun ω ↦ by
    ext k; change Y (e.symm k) ω = Matrix.mulVec L (fun v : V ↦ T v.1 ω) k
    simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, hY]
  let K : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ k : Fin m, |x k| ≤ c (e.symm k)}
  have hK_meas : MeasurableSet K :=
    (show K = ⋂ k : Fin m, {x : EuclideanSpace ℝ (Fin m) | |x k| ≤ c (e.symm k)} by
      ext x; simp [K]) ▸ MeasurableSet.iInter fun k ↦
        measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).measurable.norm
          measurable_const
  have hpre_eq : P.real {ω | ∀ i : ι, |Y i ω| ≤ c i} = (P.map Φm).real K := by
    rw [show {ω | ∀ i : ι, |Y i ω| ≤ c i} = Φm ⁻¹' K by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, K, Φm]
        exact ⟨fun h k ↦ h (e.symm k), fun h i ↦ by simpa using h (e i)⟩,
      Measure.real, Measure.real, Measure.map_apply hΦm_meas hK_meas]
  rw [hpre_eq]
  by_cases hSV_psd : SV.PosSemidef; swap
  · rw [multivariateGaussian_of_not_posSemidef 0 hSV_psd] at hSV
    rw [show P.map Φm = Measure.dirac 0 by
        rw [hcomp, ← Measure.map_map hL_meas hΦV_meas, hSV, Measure.map_dirac' hL_meas, map_zero],
      Measure.real, Measure.dirac_apply' 0 hK_meas]
    simp only [K, Set.mem_ofPred_eq, PiLp.zero_apply, abs_zero, hc, implies_true,
      Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one]
    exact Finset.prod_le_one₀ (fun _ _ ↦ measureReal_nonneg)
      fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let S : Matrix (Fin m) (Fin m) ℝ := L * SV * L.transpose
    have hS_psd : S.PosSemidef := by
      simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSV_psd.mul_mul_conjTranspose_same L
    have hmap_S : P.map Φm = multivariateGaussian 0 S := by
      have haff := TauCeti.Probability.map_affine_multivariateGaussian 0 hSV_psd L 0
      simp only [add_zero, map_zero] at haff
      rw [hcomp, ← Measure.map_map hL_meas hΦV_meas, hSV, haff]
    rw [hmap_S,
      ← e.symm.prod_comp (fun i : ι ↦ (gaussianReal 0 1).real {z | |z| ≤ c i / σ i})]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun k _ ↦ ?_).trans
      (sidak_multivariateGaussian S hS_psd (fun k ↦ c (e.symm k)) (fun k ↦ hc (e.symm k)))
    have heval : P.map (fun ω ↦ Y (e.symm k) ω) = gaussianReal 0 (S k k).toNNReal := by
      have hmp := (measurePreserving_eval_multivariateGaussian (μ := 0) hS_psd (i := k)).map_eq
      change Measure.map (fun x : EuclideanSpace ℝ (Fin m) ↦ x k)
        (multivariateGaussian 0 S) = _ at hmp
      simp only [PiLp.zero_apply] at hmp
      rw [← hmp, ← hmap_S, Measure.map_map
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).measurable hΦm_meas]; rfl
    have hvar_g : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (S k k).toNNReal = (S k k).toNNReal := by
      have hv := variance_id_gaussianReal (μ := 0) (v := (S k k).toNNReal)
      rw [variance_eq_integral aemeasurable_id] at hv; simpa [integral_id_gaussianReal] using hv
    have hvar_le : ((S k k).toNNReal : ℝ) ≤ σ (e.symm k) ^ 2 := by
      rw [← hvar_g, ← heval]
      exact (integral_map (μ := P) (hY_meas (e.symm k)).aemeasurable (f := fun y : ℝ ↦ y ^ 2)
        (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable).le.trans
        (hvar (e.symm k))
    exact gaussianReal_abs_le_of_var_le (hσ (e.symm k)) hvar_le (hc (e.symm k))

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    rw [← neg_div_neg_eq]; ring, inv_eq_one_div, div_le_div_iff_of_pos_right h1r]
  linarith [pow_nonneg hr0 N]

private lemma arith_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * r ^ j ≤ r * ((1 - r)⁻¹) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff_eq : (1 - r) * (∑ j ∈ Finset.range N, (j : ℝ) * r ^ j) =
      r * (∑ j ∈ Finset.range N, r ^ j) - (N : ℝ) * r ^ N := by
    induction N with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, mul_add, mul_add, ih,
      pow_succ]; ring
  rw [show r * ((1 - r)⁻¹) ^ 2 = (1 - r)⁻¹ * (r * (1 - r)⁻¹) by ring,
    ← div_eq_inv_mul, le_div_iff₀ h1r, mul_comm]
  exact (by linarith [mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 N)] :
    (1 - r) * ∑ j ∈ Finset.range N, (j : ℝ) * r ^ j ≤ r * ∑ j ∈ Finset.range N, r ^ j).trans
    (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 N) hr0)

private lemma sum_subset_range_of_inj (s : Finset ℕ) (N : ℕ) (g : ℕ → ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hmem : ∀ k ∈ s, g k < N)
    (hinj : ∀ k₁ ∈ s, ∀ k₂ ∈ s, g k₁ = g k₂ → k₁ = k₂) :
    ∑ k ∈ s, f (g k) ≤ ∑ j ∈ Finset.range N, f j := by
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩; exact Finset.mem_range.mpr (hmem k hk))
    fun j _ _ ↦ hf j

private lemma sum_Icc_le_range (k₀ K : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ k ≤ k₀), f (k₀ - k) ≤
      ∑ j ∈ Finset.range (k₀ + 1), f j :=
  sum_subset_range_of_inj _ (k₀ + 1) (fun k ↦ k₀ - k) f hf
    (fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; omega)
    fun k₁ hk₁ k₂ hk₂ _ ↦ by
      have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega

private lemma sum_Icc_gt_range (k₀ K : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ ¬ k ≤ k₀), f (k - k₀) ≤
      ∑ j ∈ Finset.range (K + 1), f (j + 1) := by
  rw [Finset.sum_congr rfl fun k hk ↦ by
    have : k₀ < k := not_le.mp (Finset.mem_filter.mp hk).2
    rw [show k - k₀ = (k - k₀ - 1) + 1 by omega]]
  exact sum_subset_range_of_inj _ (K + 1) (fun k ↦ k - k₀ - 1) (fun j ↦ f (j + 1))
    (fun j ↦ hf _) (fun k hk ↦ by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega)
    fun k₁ hk₁ k₂ hk₂ _ ↦ by
      have := not_le.mp (Finset.mem_filter.mp hk₁).2
      have := not_le.mp (Finset.mem_filter.mp hk₂).2; omega

theorem sum_abs_diff_two_thirds_le (k₀ K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (2 / 3 : ℝ) ^ Int.natAbs ((k : ℤ) - (k₀ : ℤ)) ≤ 5 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun k : ℕ ↦ k ≤ k₀)]
  have hlow : ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ k ≤ k₀),
      (2 / 3 : ℝ) ^ Int.natAbs ((k : ℤ) - (k₀ : ℤ)) ≤ 3 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      have := (Finset.mem_filter.mp hk).2
      rw [show Int.natAbs ((k : ℤ) - (k₀ : ℤ)) = k₀ - k by omega]]
    exact (sum_Icc_le_range k₀ K (fun j ↦ (2 / 3 : ℝ) ^ j) (fun _ ↦ by positivity)).trans
      ((geom_sum_le_inv_one_sub (by norm_num) (by norm_num) (k₀ + 1)).trans (by norm_num))
  have hhi : ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ ¬ k ≤ k₀),
      (2 / 3 : ℝ) ^ Int.natAbs ((k : ℤ) - (k₀ : ℤ)) ≤ 2 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      have := not_le.mp (Finset.mem_filter.mp hk).2
      rw [show Int.natAbs ((k : ℤ) - (k₀ : ℤ)) = k - k₀ by omega]]
    have hs := sum_Icc_gt_range k₀ K (fun j ↦ (2 / 3 : ℝ) ^ j) (fun _ ↦ by positivity)
    simp_rw [pow_succ', ← Finset.mul_sum] at hs
    have hg := geom_sum_le_inv_one_sub (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num) (K + 1)
    nlinarith
  linarith

theorem sum_dyadic_low_le (k₀ K : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ k ≤ k₀),
      (4 : ℝ) ^ k * (a + ((k₀ - k : ℕ) : ℝ) * b) ≤ (4 : ℝ) ^ k₀ * (2 * a + b) := by
  have hsum_eq : ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ k ≤ k₀),
      (4 : ℝ) ^ k * (a + ((k₀ - k : ℕ) : ℝ) * b) =
      (4 : ℝ) ^ k₀ * ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ k ≤ k₀),
        (1 / 4 : ℝ) ^ (k₀ - k) * (a + ((k₀ - k : ℕ) : ℝ) * b) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ k₀ := (Finset.mem_filter.mp hk).2
    have h4pow : (4 : ℝ) ^ k = (4 : ℝ) ^ k₀ * (1 / 4 : ℝ) ^ (k₀ - k) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity),
        ← pow_add, Nat.add_sub_of_le hk_le]
    rw [← mul_assoc, ← h4pow]
  rw [hsum_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_Icc_le_range k₀ K (fun j ↦ (1 / 4 : ℝ) ^ j * (a + (j : ℝ) * b))
    (fun _ ↦ by positivity)).trans ?_
  have hsplit : ∑ j ∈ Finset.range (k₀ + 1), (1 / 4 : ℝ) ^ j * (a + (j : ℝ) * b) =
      a * ∑ j ∈ Finset.range (k₀ + 1), (1 / 4 : ℝ) ^ j +
      b * ∑ j ∈ Finset.range (k₀ + 1), (j : ℝ) * (1 / 4 : ℝ) ^ j := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  have hg := geom_sum_le_inv_one_sub (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (k₀ + 1)
  have hag := arith_geom_sum_le (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (k₀ + 1)
  norm_num at hg hag; nlinarith

theorem tail_gaussian_neg_log_le {m : ℕ} {t : ℝ}
    (ht : 10 * (4 / 3 : ℝ) ^ m ≤ t) :
    0 < (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} ∧
      -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t}) ≤ (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ m := by
  have ht_nn : 0 ≤ t := (by positivity : (0 : ℝ) ≤ 10 * (4 / 3 : ℝ) ^ m).trans ht
  have hbern : (1 : ℝ) + (m : ℝ) * (7 / 9) ≤ (16 / 9 : ℝ) ^ m := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 7 / 9) m; norm_num at h1; exact h1
  have htsq : 4 + 3 * (m : ℝ) ≤ t ^ 2 / 2 := by
    have hpow : ((4 / 3 : ℝ) ^ m) ^ 2 = (16 / 9 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 10 * (4 / 3 : ℝ) ^ m) ht 2
    rw [mul_pow, hpow, show (10 : ℝ) ^ 2 = 100 by norm_num] at hsq; linarith
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
    rw [Real.exp_neg, show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by simpa using pow_le_pow_left₀ zero_le_two hexp_ge2 k)
  have hexp_t : Real.exp (-t ^ 2 / 2) ≤ (1 / 16 : ℝ) * (1 / 8 : ℝ) ^ m := by
    calc Real.exp (-t ^ 2 / 2)
        ≤ Real.exp (-(4 + 3 * (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-((4 : ℕ) : ℝ)) * (Real.exp (-((3 : ℕ) : ℝ))) ^ m := by
          rw [← Real.exp_nat_mul]; push_cast; rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 16 : ℝ) * (1 / 8 : ℝ) ^ m := mul_le_mul
          (by have := hexp_neg 4; norm_num at this; exact this)
          (pow_le_pow_left₀ (Real.exp_nonneg _)
            (by have := hexp_neg 3; norm_num at this; exact this) m)
          (by positivity) (by norm_num)
  have hx_half : 2 * Real.exp (-t ^ 2 / 2) ≤ 1 / 2 := by
    have hpow1 : (1 / 8 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
  have hp_ge := large_ball_gaussianReal_zero_one_lower ht_nn
  refine ⟨by linarith, (neg_le_neg (Real.log_le_log (by linarith) hp_ge)).trans
    ((neg_log_one_sub_le_two_mul (by positivity) hx_half).trans (by nlinarith))⟩

theorem sum_dyadic_high_le (k₀ K : ℕ) {t : ℕ → ℝ}
    (ht : ∀ k, k₀ < k → 10 * (4 / 3 : ℝ) ^ (k - k₀) ≤ t k) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ ¬ k ≤ k₀),
      4 * (4 : ℝ) ^ k * (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t k})) ≤
      (4 : ℝ) ^ k₀ := by
  have hterm : ∀ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ ¬ k ≤ k₀),
      4 * (4 : ℝ) ^ k * (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t k})) ≤
      (4 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ (k - k₀) := fun k hk ↦ by
    have hk_gt : k₀ < k := not_le.mp (Finset.mem_filter.mp hk).2
    have hpow_k : (4 : ℝ) ^ k = (4 : ℝ) ^ k₀ * (4 : ℝ) ^ (k - k₀) := by
      rw [← pow_add, Nat.add_sub_of_le hk_gt.le]
    have h48 : (4 : ℝ) ^ (k - k₀) * (1 / 8 : ℝ) ^ (k - k₀) = (1 / 2 : ℝ) ^ (k - k₀) := by
      rw [← mul_pow]; congr 1; norm_num
    calc 4 * (4 : ℝ) ^ k * (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t k}))
        ≤ 4 * (4 : ℝ) ^ k * ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ (k - k₀)) :=
          mul_le_mul_of_nonneg_left (tail_gaussian_neg_log_le (ht k hk_gt)).2 (by positivity)
      _ = (4 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ (k - k₀) := by rw [← h48, hpow_k]; ring
  have hs := sum_Icc_gt_range k₀ K (fun j ↦ (1 / 2 : ℝ) ^ j) (fun _ ↦ by positivity)
  simp_rw [pow_succ', ← Finset.mul_sum] at hs
  have hg := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (K + 1)
  norm_num at hg
  exact (Finset.sum_le_sum hterm).trans
    (by rw [← Finset.mul_sum]; nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k₀ by positivity])


end Papers.arxiv_2508_08562
