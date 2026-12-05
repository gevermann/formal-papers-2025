module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2501_15315.Defs

import Papers.arxiv_2501_15315.KhavinsonBall
import Papers.arxiv_2501_15315.SchwarzInterior
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Kresin–Maz'ya Sharp Khavinson Gradient Estimates on the Euclidean Upper Half-Space

This module resolves the Khavinson problem on the Euclidean upper half-space `upperHalfSpace n`:

1. **One-dimensional bounded harmonic constancy (`n = 1`)**: every bounded harmonic function `U`
   on the open half-line `upperHalfSpace 1` has identically zero gradient and is constant on
   `upperHalfSpace 1`.
2. **Boundary radial limit of Liu's unit-ball gradient factor (`n ≥ 2`)**: for every unit vector
   `u ∈ ℝⁿ`, `liuGradientFactor n (r • u)` converges as `r → 1⁻` to
   `((n - 1) / n) * khavinsonHalfSpaceConst n`.
3. **Sharp and paper-form Kresin–Maz'ya half-space Khavinson estimates**: by exhausting
   `upperHalfSpace n` (`n ≥ 2`) by tangent Euclidean balls `ball (halfSpacePoint x' R) R` as
   `R → ∞` and transferring `liu_unitBall_gradient_estimate`, we obtain the sharp pointwise
   gradient, directional-derivative, and vertical-derivative bounds with constant
   `((n - 1) / n) * khavinsonHalfSpaceConst n` (reflecting Kresin–Maz'ya's unit-sphere surface-area
   ratio `ω_{n-1} / ω_n = ((n - 1) / n) * (m_{n-1}(𝔹^{n-1}) / m_n(𝔹^n))`), and deduce the
   `khavinsonHalfSpaceConst n` bounds uniformly across all dimensions `n ≥ 1` since
   `(n - 1) / n ≤ 1`.

## Main declarations

* `Papers.arxiv_2501_15315.gradient_eq_zero_of_harmonicOnNhd_upperHalfSpace_one`,
  `Papers.arxiv_2501_15315.eq_of_harmonicOnNhd_upperHalfSpace_one`: constancy and vanishing
  gradient of
  bounded harmonic functions on `upperHalfSpace 1`.
* `Papers.arxiv_2501_15315.tendsto_liuGradientFactor_smul`: boundary radial limit of
  `liuGradientFactor n (r • u)` as `r → 1⁻` for `2 ≤ n` and `‖u‖ = 1`.
* `Papers.arxiv_2501_15315.kresin_mazya_sharp_halfSpace_gradient_estimate`,
  `Papers.arxiv_2501_15315.kresin_mazya_sharp_halfSpace_directional_estimate`,
  `Papers.arxiv_2501_15315.kresin_mazya_sharp_halfSpace_vertical_estimate`: sharp Kresin–Maz'ya
  gradient, directional, and vertical derivative bounds on `upperHalfSpace n` for `2 ≤ n`.
* `Papers.arxiv_2501_15315.kresin_mazya_halfSpace_gradient_estimate`,
  `Papers.arxiv_2501_15315.kresin_mazya_halfSpace_directional_estimate`,
  `Papers.arxiv_2501_15315.kresin_mazya_halfSpace_vertical_estimate`,
  `Papers.arxiv_2501_15315.kresin_mazya_halfSpace_estimates`: Kresin–Maz'ya half-space gradient,
  directional, and vertical derivative bounds with `khavinsonHalfSpaceConst n` for all `1 ≤ n`.

## Source correspondence

* Section 2 of `arXiv:2501.15315v1`: `\label{PROP.KHAVINSON}` (Kresin–Maz'ya pointwise gradient and
  vertical partial derivative estimate for bounded harmonic functions on `ℝⁿ₊`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### Shared convexity, boundedness, and positivity helpers -/

private theorem convex_upperHalfSpace (n : ℕ) : Convex ℝ (upperHalfSpace n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_upperHalfSpace_iff] at hx hy ⊢
  rw [lastCoord_add, lastCoord_smul, lastCoord_smul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)

private theorem bddAbove_abs_image_upperHalfSpace {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    BddAbove ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa [mem_closedBall_zero_iff] using hR ⟨y, hy, rfl⟩

private theorem sSup_abs_image_upperHalfSpace_nonneg {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    0 ≤ sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  have hmem : halfSpacePoint 0 1 ∈ upperHalfSpace n :=
    (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr one_pos
  exact (abs_nonneg (U (halfSpacePoint 0 1))).trans
    (le_csSup (bddAbove_abs_image_upperHalfSpace hbdd) ⟨halfSpacePoint 0 1, hmem, rfl⟩)

private theorem khavinsonHalfSpaceConst_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ khavinsonHalfSpaceConst n := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := mod_cast hn
    linarith
  rw [khavinsonHalfSpaceConst_def]
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn1 _))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (div_nonneg measureReal_nonneg measureReal_nonneg)

/-! ### 1D bounded harmonic constancy (`n = 1`) -/

private theorem eq_lastCoord_smul_lastBasisVec_one (v : EuclideanSpace ℝ (Fin 1)) :
    v = lastCoord v • lastBasisVec 1 := by
  ext i
  fin_cases i
  simp [lastCoord_of_one_le le_rfl, lastBasisVec_def]

/-- Every real-valued bounded harmonic function `U` on the one-dimensional upper half-space
`upperHalfSpace 1` has vanishing gradient throughout `upperHalfSpace 1`. -/
theorem gradient_eq_zero_of_harmonicOnNhd_upperHalfSpace_one
    {U : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace 1))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace 1))
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ upperHalfSpace 1) :
    gradient U x = 0 := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := lastBasisVec 1
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ fderiv ℝ U z e₁
  have hw_harm : HarmonicOnNhd w (upperHalfSpace 1) := hU.fderiv_apply e₁
  let b : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.basisFun (Fin 1) ℝ
  have hb0 : b 0 = e₁ := by
    ext i
    fin_cases i
    simp [b, e₁, lastBasisVec_def]
  have hw_fderiv_zero : ∀ z ∈ upperHalfSpace 1, fderiv ℝ w z = 0 := by
    intro z hz
    have hdf : DifferentiableAt ℝ (fderiv ℝ U) z :=
      ((hU z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hlap : Δ U z = fderiv ℝ w z e₁ := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf, Fin.sum_univ_one, hb0]
    have hze₁ : fderiv ℝ w z e₁ = 0 := by
      rw [← hlap]
      exact (hU z hz).2.self_of_nhds
    ext v
    rw [eq_lastCoord_smul_lastBasisVec_one v, map_smul, show lastBasisVec 1 = e₁ from rfl, hze₁,
      smul_zero, zero_apply]
  have hw_diff : ∀ z ∈ upperHalfSpace 1, DifferentiableAt ℝ w z := fun z hz ↦
    (hw_harm z hz).1.differentiableAt (by norm_num)
  have hw_const : ∀ y ∈ upperHalfSpace 1, w x = w y := fun y hy ↦ by
    have hle := (convex_upperHalfSpace 1).norm_image_sub_le_of_norm_fderiv_le (C := 0) hw_diff
      (fun z hz ↦ by rw [hw_fderiv_zero z hz, norm_zero]) hy hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  set M : ℝ := max R 0
  have hM_bdd : ∀ y ∈ upperHalfSpace 1, |U y| ≤ M := fun y hy ↦
    (by simpa [mem_closedBall_zero_iff] using hR ⟨y, hy, rfl⟩ : |U y| ≤ R).trans (le_max_left R 0)
  have hw_bound : ∀ t : ℝ, 0 < t → |w x| ≤ (2 * harmonicSchwarzConst 1 * M) * t⁻¹ := by
    intro t ht
    have ht_mem : halfSpacePoint 0 t ∈ upperHalfSpace 1 :=
      (halfSpacePoint_mem_upperHalfSpace_iff le_rfl).mpr ht
    have hball_sub : ball (halfSpacePoint 0 t) (t / 2) ⊆ upperHalfSpace 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have hle := abs_lastCoord_le_norm (z - halfSpacePoint 0 t)
      rw [lastCoord_sub, lastCoord_halfSpacePoint le_rfl] at hle
      have hlt := hle.trans_lt hz
      exact mem_upperHalfSpace_iff.mpr (by linarith [(abs_lt.mp hlt).1])
    have hgrad := norm_gradient_le_of_harmonicOnNhd_ball (le_rfl : 1 ≤ 1) (half_pos ht)
      (hU.mono hball_sub) fun y hy ↦ hM_bdd y (hball_sub hy)
    rw [hw_const _ ht_mem]
    have hinner : |w (halfSpacePoint 0 t)| ≤ ‖gradient U (halfSpacePoint 0 t)‖ := by
      dsimp [w]
      rw [← inner_gradient_left]
      simpa [e₁, norm_lastBasisVec le_rfl] using
        abs_real_inner_le_norm (gradient U (halfSpacePoint 0 t)) e₁
    refine hinner.trans (hgrad.trans_eq ?_)
    field_simp [ht.ne']
  have htend : Tendsto (fun t : ℝ ↦ (2 * harmonicSchwarzConst 1 * M) * t⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using
      Tendsto.const_mul (2 * harmonicSchwarzConst 1 * M) tendsto_inv_atTop_zero
  have hwx_zero : w x = 0 := by
    have hle : |w x| ≤ 0 :=
      ge_of_tendsto htend ((eventually_gt_atTop (0 : ℝ)).mono hw_bound)
    exact abs_nonpos_iff.mp hle
  apply ext_inner_right ℝ
  intro v
  rw [inner_zero_left, inner_gradient_left, eq_lastCoord_smul_lastBasisVec_one v, map_smul,
    show fderiv ℝ U x (lastBasisVec 1) = w x from rfl, hwx_zero, smul_zero]

/-- Every real-valued bounded harmonic function `U` on `upperHalfSpace 1` is constant on
`upperHalfSpace 1`. -/
theorem eq_of_harmonicOnNhd_upperHalfSpace_one
    {U : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace 1))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace 1))
    {x y : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ upperHalfSpace 1)
    (hy : y ∈ upperHalfSpace 1) :
    U x = U y := by
  have hdiff : ∀ z ∈ upperHalfSpace 1, DifferentiableAt ℝ U z := fun z hz ↦
    (hU z hz).1.differentiableAt (by norm_num)
  have hfderiv_le : ∀ z ∈ upperHalfSpace 1, ‖fderiv ℝ U z‖ ≤ 0 := fun z hz ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map,
      gradient_eq_zero_of_harmonicOnNhd_upperHalfSpace_one hU hbdd hz, norm_zero]
  have hle := (convex_upperHalfSpace 1).norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_le hy hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))

/-! ### Boundary radial limit of Liu's unit-ball gradient factor (`2 ≤ n`) -/

private theorem intervalIntegrable_khavinsonWeight {n : ℕ} (hn : 2 ≤ n) :
    IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (((n : ℝ) - 3) / 2))
      volume (-1) 1 := by
  have hn_cast : (2 : ℝ) ≤ n := mod_cast hn
  set p : ℝ := ((n : ℝ) - 3) / 2
  have hp : -1 < p := by dsimp [p]; linarith
  have h_left : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ p) volume (-1) 0 := by
    have hrp : IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ p) volume (-1) 0 := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hp)
        |>.comp_add_left 1 eNorm_ne_top
      norm_num at h0
      exact h0
    refine hrp.continuousOn_mul ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.2])
  have h_right : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ p) volume 0 1 := by
    have hrp : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).comp_sub_left 1 eNorm_ne_top
      norm_num at h0
      simpa [neg_div] using h0.symm
    refine hrp.mul_continuousOn ?_
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.1])
  exact h_left.trans h_right

private theorem integral_khavinsonBoundaryKernel {n : ℕ} (hn : 2 ≤ n) :
    ∫ t in Ioo (-1 : ℝ) 1,
      |t - ((n : ℝ) - 2) / (n : ℝ)| * (1 - t) ^ (-(1 : ℝ) / 2) *
        (1 + t) ^ (((n : ℝ) - 3) / 2) =
      4 / (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) *
        ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hn_cast : (2 : ℝ) ≤ n := mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set p : ℝ := ((n : ℝ) - 3) / 2
  set t₀ : ℝ := ((n : ℝ) - 2) / (n : ℝ)
  have ht₀_gt : -1 < t₀ := by
    have h0 : 0 ≤ t₀ := div_nonneg (by linarith) hn_pos.le
    linarith
  have ht₀_lt : t₀ < 1 := (div_lt_one hn_pos).mpr (by linarith)
  let w : ℝ → ℝ := fun t ↦ (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ p
  let G : ℝ → ℝ := fun t ↦
    -(2 / (n : ℝ)) * ((1 - t) ^ ((1 : ℝ) / 2) * (1 + t) ^ (((n : ℝ) - 1) / 2))
  have hG_cont : Continuous G := by
    refine continuous_const.mul ?_
    exact ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)).mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by positivity))
  have hG_neg1 : G (-1) = 0 := by
    dsimp [G]
    rw [add_neg_cancel, Real.zero_rpow (by positivity), mul_zero, mul_zero]
  have hG_one : G 1 = 0 := by
    dsimp [G]
    rw [sub_self, Real.zero_rpow (by norm_num), zero_mul, mul_zero]
  have hG_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G ((t - t₀) * w t) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have ht2 : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ ((1 : ℝ) / 2))
        ((0 - 1) * ((1 : ℝ) / 2) * (1 - t) ^ ((1 : ℝ) / 2 - 1)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const
        (p := (1 : ℝ) / 2) (Or.inl ht1.ne')
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (((n : ℝ) - 1) / 2))
        ((0 + 1) * (((n : ℝ) - 1) / 2) * (1 + t) ^ (((n : ℝ) - 1) / 2 - 1)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const
        (p := ((n : ℝ) - 1) / 2) (Or.inl ht2.ne')
    refine ((hd1.mul hd2).const_mul (-(2 / (n : ℝ)))).congr_deriv ?_
    have hexp1 : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
    have hexp2 : ((n : ℝ) - 1) / 2 - 1 = p := by dsimp [p]; ring
    have hr1 : (1 - t) ^ ((1 : ℝ) / 2) = (1 - t) ^ (-(1 : ℝ) / 2) * (1 - t) := by
      rw [← Real.rpow_add_one ht1.ne']
      congr 1
      norm_num
    have hr2 : (1 + t) ^ (((n : ℝ) - 1) / 2) = (1 + t) ^ p * (1 + t) := by
      rw [← Real.rpow_add_one ht2.ne']
      congr 1
      dsimp [p]
      ring
    rw [hexp1, hexp2, hr1, hr2]
    dsimp [w, t₀]
    field_simp [hn_pos.ne']
    ring
  have hw_int : IntervalIntegrable w volume (-1) 1 := intervalIntegrable_khavinsonWeight hn
  have hw_left : IntervalIntegrable w volume (-1) t₀ := by
    refine hw_int.mono_set ?_
    rw [uIcc_of_le ht₀_gt.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right ht₀_lt.le
  have hw_right : IntervalIntegrable w volume t₀ 1 := by
    refine hw_int.mono_set ?_
    rw [uIcc_of_le ht₀_lt.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left ht₀_gt.le
  have hint_abs_left : IntervalIntegrable (fun t ↦ |t - t₀| * w t) volume (-1) t₀ :=
    hw_left.continuousOn_mul (by fun_prop)
  have hint_abs_right : IntervalIntegrable (fun t ↦ |t - t₀| * w t) volume t₀ 1 :=
    hw_right.continuousOn_mul (by fun_prop)
  have hI_left : ∫ t in (-1 : ℝ)..t₀, |t - t₀| * w t = -G t₀ := by
    have hcongr : ∫ t in (-1 : ℝ)..t₀, |t - t₀| * w t =
        ∫ t in (-1 : ℝ)..t₀, -(t - t₀) * w t := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le ht₀_gt.le] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t ↦ -G t)
      (f' := fun t ↦ -(t - t₀) * w t) ht₀_gt.le hG_cont.neg.continuousOn
      (fun t ht ↦ ((hG_deriv t ⟨ht.1, ht.2.trans ht₀_lt⟩).neg).congr_deriv (by ring))
      (hw_left.continuousOn_mul (by fun_prop))
    rw [hftc, hG_neg1, neg_zero, sub_zero]
  have hI_right : ∫ t in t₀..1, |t - t₀| * w t = -G t₀ := by
    have hcongr : ∫ t in t₀..1, |t - t₀| * w t = ∫ t in t₀..1, (t - t₀) * w t := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le ht₀_lt.le] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G)
      (f' := fun t ↦ (t - t₀) * w t) ht₀_lt.le hG_cont.continuousOn
      (fun t ht ↦ hG_deriv t ⟨ht₀_gt.trans ht.1, ht.2⟩)
      (hw_right.continuousOn_mul (by fun_prop))
    rw [hftc, hG_one, zero_sub]
  have hsplit : ∫ t in Ioo (-1 : ℝ) 1, |t - t₀| * w t = -2 * G t₀ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hint_abs_left hint_abs_right,
      hI_left, hI_right]
    ring
  have h_assoc : (∫ t in Ioo (-1 : ℝ) 1,
      |t - t₀| * (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ p) =
        ∫ t in Ioo (-1 : ℝ) 1, |t - t₀| * w t :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_assoc _ _ _
  rw [h_assoc, hsplit]
  have h1_sub : 1 - t₀ = 2 / (n : ℝ) := by dsimp [t₀]; field_simp [hn_pos.ne']; ring
  have h1_add : 1 + t₀ = 2 * ((n : ℝ) - 1) / (n : ℝ) := by
    dsimp [t₀]; field_simp [hn_pos.ne']; ring
  dsimp only [G]
  rw [h1_sub, h1_add, Real.div_rpow zero_le_two hn_pos.le,
    Real.div_rpow (mul_nonneg zero_le_two hn1_pos.le) hn_pos.le,
    Real.mul_rpow zero_le_two hn1_pos.le]
  have h2_prod : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hn_prod : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (((n : ℝ) - 1) / 2) =
      (n : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hn_rpow_ne : (n : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hn1_ne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hn2_ne : (n : ℝ) ^ (((n : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hn_pos.ne', hn_rpow_ne, hn1_ne, hn2_ne]
  linear_combination
    4 * (n : ℝ) ^ ((n : ℝ) / 2) * h2_prod - 4 * (2 : ℝ) ^ ((n : ℝ) / 2) * hn_prod

/-- **Boundary radial limit of Liu's unit-ball gradient factor.** For `2 ≤ n` and any unit vector
`u ∈ ℝⁿ` (`‖u‖ = 1`), `liuGradientFactor n (r • u)` converges as `r → 1⁻` to
`((n - 1) / n) * khavinsonHalfSpaceConst n`. -/
theorem tendsto_liuGradientFactor_smul {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ ↦ liuGradientFactor n (r • u)) (𝓝[<] 1)
      (𝓝 (((n : ℝ) - 1) / (n : ℝ) * khavinsonHalfSpaceConst n)) := by
  have hn_cast : (2 : ℝ) ≤ n := mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  set p : ℝ := (n : ℝ) / 2 - 3 / 2
  set q : ℝ := (n : ℝ) / 2 - 1
  set t₀ : ℝ := ((n : ℝ) - 2) / (n : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hp_eq : p = ((n : ℝ) - 3) / 2 := by dsimp [p]; ring
  let F : ℝ → ℝ → ℝ := fun r t ↦
    |t - t₀ * r| * (1 - t ^ 2) ^ p / (1 - 2 * t * r + r ^ 2) ^ q
  let f : ℝ → ℝ := fun t ↦
    (2 : ℝ) ^ (-q) * (|t - t₀| * (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (((n : ℝ) - 3) / 2))
  let bound : ℝ → ℝ := fun t ↦
    2 * ((1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (((n : ℝ) - 3) / 2))
  have hden_lb : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      1 - t ≤ 1 - 2 * t * r + r ^ 2 := by
    intro r hr t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hid : 1 - 2 * t * r + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - t) := by ring
    nlinarith [sq_nonneg (1 - r), hr.1]
  have hnum_ub : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      |t - t₀ * r| ≤ 2 := by
    intro r hr t ht
    have ht₀0 : 0 ≤ t₀ := div_nonneg (by linarith) hn_pos.le
    have ht₀1 : t₀ ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    have htr0 : 0 ≤ t₀ * r := mul_nonneg ht₀0 (by linarith [hr.1])
    have htr1 : t₀ * r ≤ 1 := (mul_le_mul ht₀1 hr.2.le (by linarith [hr.1]) zero_le_one).trans_eq
      (one_mul 1)
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbound_int : IntegrableOn bound (Ioo (-1 : ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      ((intervalIntegrable_khavinsonWeight hn).const_mul 2)).mono_set Ioo_subset_Ioc_self
  have hF_meas : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (F r) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r _
    exact (by fun_prop : Measurable (F r)).aestronglyMeasurable
  have hF_dom : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), ‖F r t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1tp : 0 < 1 + t := by linarith [ht.1]
    have h1tsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hden_pos : 0 < 1 - 2 * t * r + r ^ 2 := h1t.trans_le (hden_lb r hr t ht)
    have hF_nn : 0 ≤ F r t := div_nonneg
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg h1tsq.le p))
      (Real.rpow_nonneg hden_pos.le q)
    rw [Real.norm_of_nonneg hF_nn]
    calc
      F r t ≤ 2 * (1 - t ^ 2) ^ p / (1 - t) ^ q := by
        exact div_le_div₀ (mul_nonneg zero_le_two (Real.rpow_nonneg h1tsq.le p))
          (mul_le_mul_of_nonneg_right (hnum_ub r hr t ht) (Real.rpow_nonneg h1tsq.le p))
          (Real.rpow_pos_of_pos h1t q) (Real.rpow_le_rpow h1t.le (hden_lb r hr t ht) hq)
      _ = bound t := by
        have hfact : (1 - t ^ 2) ^ p = (1 - t) ^ p * (1 + t) ^ p := by
          rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1t.le h1tp.le]
        have hdiv : (1 - t) ^ p / (1 - t) ^ q = (1 - t) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_sub h1t]
          congr 1
          dsimp [p, q]
          ring
        dsimp [bound]
        rw [hfact, ← hp_eq, ← hdiv]
        ring
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      Tendsto (fun r ↦ F r t) (𝓝[<] 1) (𝓝 (f t)) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1tp : 0 < 1 + t := by linarith [ht.1]
    have h2_1t : (1 : ℝ) - 2 * t * 1 + 1 ^ 2 = 2 * (1 - t) := by ring
    have hden_ne : (1 : ℝ) - 2 * t * 1 + 1 ^ 2 ≠ 0 := by rw [h2_1t]; positivity
    have hcont_at : ContinuousAt (fun r : ℝ ↦ F r t) 1 := by
      dsimp [F]
      refine ContinuousAt.div (by fun_prop) ?_ (Real.rpow_pos_of_pos (by linarith) q).ne'
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl hden_ne)
    have hval : F 1 t = f t := by
      dsimp [F, f]
      rw [mul_one, h2_1t, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
        Real.mul_rpow h1t.le h1tp.le, Real.mul_rpow zero_le_two h1t.le,
        Real.rpow_neg zero_le_two, ← hp_eq]
      have hdiv : (1 - t) ^ p / (1 - t) ^ q = (1 - t) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_sub h1t]
        congr 1
        dsimp [p, q]
        ring
      have h2q_ne : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos two_pos q).ne'
      have h1tq_ne : (1 - t) ^ q ≠ 0 := (Real.rpow_pos_of_pos h1t q).ne'
      rw [← hdiv]
      field_simp [h2q_ne, h1tq_ne]
    rw [← hval]
    exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have htend_int : Tendsto (fun r ↦ ∫ t in Ioo (-1 : ℝ) 1, F r t) (𝓝[<] 1)
      (𝓝 (∫ t in Ioo (-1 : ℝ) 1, f t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas hF_dom hbound_int hF_lim
  set V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have htend_pre : Tendsto (fun r : ℝ ↦ V * (((n : ℝ) - 1) / (r + 1))) (𝓝[<] 1)
      (𝓝 (V * (((n : ℝ) - 1) / (1 + 1)))) := by
    have hc : ContinuousAt (fun r : ℝ ↦ V * (((n : ℝ) - 1) / (r + 1))) 1 :=
      continuousAt_const.mul (continuousAt_const.div (continuousAt_id.add continuousAt_const)
        (by norm_num))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have htend_prod := htend_pre.mul htend_int
  have hlim_eq : V * (((n : ℝ) - 1) / (1 + 1)) * (∫ t in Ioo (-1 : ℝ) 1, f t) =
      ((n : ℝ) - 1) / (n : ℝ) * khavinsonHalfSpaceConst n := by
    dsimp only [f]
    rw [integral_const_mul, integral_khavinsonBoundaryKernel hn, khavinsonHalfSpaceConst_def]
    have h2_cancel : (2 : ℝ) ^ (-q) * (2 : ℝ) ^ ((n : ℝ) / 2) = 2 := by
      rw [← Real.rpow_add two_pos, show -q + (n : ℝ) / 2 = 1 by dsimp [q]; ring, Real.rpow_one]
    have hn_rpow_ne : (n : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    calc
      V * (((n : ℝ) - 1) / (1 + 1)) *
          ((2 : ℝ) ^ (-q) * (4 / (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) *
            ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((n : ℝ) / 2)))
        = V * (((n : ℝ) - 1) / 2) *
            (((2 : ℝ) ^ (-q) * (2 : ℝ) ^ ((n : ℝ) / 2)) * 4 / (n : ℝ) *
              ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((n : ℝ) / 2)) := by ring
      _ = ((n : ℝ) - 1) / (n : ℝ) *
            (4 * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((n : ℝ) / 2) * V) := by
          rw [h2_cancel]
          field_simp [hn_pos.ne', hn_rpow_ne]
  rw [hlim_eq] at htend_prod
  refine htend_prod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  have hnorm : ‖r • u‖ = r := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.1.le]
  rw [liuGradientFactor_def, hnorm]

/-! ### Sharp and paper-form Kresin–Maz'ya half-space Khavinson estimates -/

/-- **Sharp Kresin–Maz'ya half-space gradient estimate (`2 ≤ n`).** For `2 ≤ n`, any real-valued
bounded harmonic function `U` on `upperHalfSpace n`, any `x' ∈ ℝⁿ⁻¹`, and any `0 < xn`,
`‖gradient U (halfSpacePoint x' xn)‖ ≤ ((n - 1) / n) * khavinsonHalfSpaceConst n * xn⁻¹ *
  sSup ((fun y ↦ |U y|) '' upperHalfSpace n)`. -/
theorem kresin_mazya_sharp_halfSpace_gradient_estimate {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ‖gradient U (halfSpacePoint x' xn)‖ ≤
      ((n : ℝ) - 1) / (n : ℝ) * khavinsonHalfSpaceConst n * xn⁻¹ *
        sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  have hn1 : 1 ≤ n := by omega
  set M : ℝ := sSup ((fun y ↦ |U y|) '' upperHalfSpace n)
  have hM_nn : 0 ≤ M := sSup_abs_image_upperHalfSpace_nonneg hn1 hbdd
  have hba := bddAbove_abs_image_upperHalfSpace hbdd
  let u : EuclideanSpace ℝ (Fin n) := -lastBasisVec n
  have hu : ‖u‖ = 1 := by rw [norm_neg, norm_lastBasisVec hn1]
  have hr_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖gradient U (halfSpacePoint x' xn)‖ ≤ liuGradientFactor n (r • u) * xn⁻¹ * M := by
    rintro r ⟨hr0, hr1⟩
    have h1r : 0 < 1 - r := by linarith
    let R : ℝ := xn / (1 - r)
    have hR_pos : 0 < R := div_pos hxn h1r
    let cR : EuclideanSpace ℝ (Fin n) := halfSpacePoint x' R
    have hball_sub : ball cR R ⊆ upperHalfSpace n := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hle := abs_lastCoord_le_norm (y - cR)
      rw [lastCoord_sub, lastCoord_halfSpacePoint hn1] at hle
      have hlt := hle.trans_lt hy
      exact mem_upperHalfSpace_iff.mpr (by linarith [(abs_lt.mp hlt).1])
    let VR : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ U (cR + R • w)
    have hVR_harm : HarmonicOnNhd VR (ball 0 1) :=
      (TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff cR hR_pos).mpr (hU.mono hball_sub)
    have hmem_ballR : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, cR + R • w ∈ ball cR R := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hR_pos.le]
      exact (mul_lt_mul_of_pos_left hw hR_pos).trans_eq (mul_one R)
    have hVR_bdd : Bornology.IsBounded (VR '' ball 0 1) := by
      refine hbdd.subset ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨cR + R • w, hball_sub (hmem_ballR w hw), rfl⟩
    have hVR_sup : sSup ((fun w ↦ |VR w|) '' ball 0 1) ≤ M := by
      refine csSup_le ⟨|VR 0|, 0, mem_ball_self one_pos, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact le_csSup hba ⟨cR + R • w, hball_sub (hmem_ballR w hw), rfl⟩
    have hnorm_ru : ‖r • u‖ = r := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr0.le]
    have hru_mem : r • u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_ball_zero_iff, hnorm_ru]
      exact hr1
    have hpt_eq : cR + R • (r • u) = halfSpacePoint x' xn := by
      have hRr : R - R * r = xn := by
        dsimp [R]
        field_simp [h1r.ne']
      dsimp [cR, u]
      rw [smul_smul, lastBasisVec_def, ← halfSpacePoint_neg, ← halfSpacePoint_smul,
        ← halfSpacePoint_add]
      simp only [neg_zero, smul_zero, add_zero, mul_neg, mul_one]
      rw [← sub_eq_add_neg, hRr]
    have hx_mem : halfSpacePoint x' xn ∈ upperHalfSpace n :=
      (halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr hxn
    have hdU : DifferentiableAt ℝ U (halfSpacePoint x' xn) :=
      (hU _ hx_mem).1.differentiableAt (by norm_num)
    have hgrad_VR : gradient VR (r • u) = R • gradient U (halfSpacePoint x' xn) := by
      have hd_aff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ cR + R • w)
          (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (r • u) := by
        simpa using ((hasFDerivAt_id (r • u)).const_smul R).const_add cR
      have hdU_pt : HasFDerivAt U (fderiv ℝ U (halfSpacePoint x' xn)) (cR + R • (r • u)) := by
        rw [hpt_eq]
        exact hdU.hasFDerivAt
      have hdVR : HasFDerivAt VR
          ((fderiv ℝ U (halfSpacePoint x' xn)).comp (R • ContinuousLinearMap.id ℝ _)) (r • u) :=
        hdU_pt.comp (r • u) hd_aff
      apply ext_inner_right ℝ
      intro z
      rw [inner_gradient_left, hdVR.fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, real_inner_smul_left,
        inner_gradient_left]
    have hliu := liu_unitBall_gradient_estimate hn hVR_harm hVR_bdd hru_mem
    rw [hgrad_VR, norm_smul, Real.norm_of_nonneg hR_pos.le, hnorm_ru] at hliu
    have hN_nn : 0 ≤ liuGradientFactor n (r • u) := by
      rw [liuGradientFactor_def, hnorm_ru]
      refine mul_nonneg (mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
        (div_nonneg (by have : (2 : ℝ) ≤ n := mod_cast hn; linarith) (by linarith))) ?_
      exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _))
          (Real.rpow_nonneg (by nlinarith [ht.2, sq_nonneg (1 - r)]) _)
    have hliu_M : R * ‖gradient U (halfSpacePoint x' xn)‖ ≤
        liuGradientFactor n (r • u) * (1 - r)⁻¹ * M :=
      hliu.trans (mul_le_mul_of_nonneg_left hVR_sup (mul_nonneg hN_nn (inv_nonneg.mpr h1r.le)))
    have hrhs_eq : liuGradientFactor n (r • u) * (1 - r)⁻¹ * M =
        R * (liuGradientFactor n (r • u) * xn⁻¹ * M) := by
      dsimp [R]
      field_simp [hxn.ne', h1r.ne']
    rw [hrhs_eq] at hliu_M
    exact le_of_mul_le_mul_left hliu_M hR_pos
  have htend := ((tendsto_liuGradientFactor_smul hn hu).mul_const xn⁻¹).mul_const M
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hr_bound)

/-- **Sharp Kresin–Maz'ya half-space directional derivative estimate (`2 ≤ n`).** For `2 ≤ n`, any
real-valued bounded harmonic function `U` on `upperHalfSpace n`, any `x' ∈ ℝⁿ⁻¹`, any `0 < xn`, and
any unit direction `ℓ` (`‖ℓ‖ = 1`),
`|lineDeriv ℝ U (halfSpacePoint x' xn) ℓ| ≤ ((n - 1) / n) * khavinsonHalfSpaceConst n * xn⁻¹ *
  sSup ((fun y ↦ |U y|) '' upperHalfSpace n)`. -/
theorem kresin_mazya_sharp_halfSpace_directional_estimate {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn)
    {ℓ : EuclideanSpace ℝ (Fin n)} (hℓ : ‖ℓ‖ = 1) :
    |lineDeriv ℝ U (halfSpacePoint x' xn) ℓ| ≤
      ((n : ℝ) - 1) / (n : ℝ) * khavinsonHalfSpaceConst n * xn⁻¹ *
        sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  have hn1 : 1 ≤ n := by omega
  have hdU : DifferentiableAt ℝ U (halfSpacePoint x' xn) :=
    (hU _ ((halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr hxn)).1.differentiableAt (by norm_num)
  rw [lineDeriv_eq_inner_gradient hdU]
  calc
    |⟪gradient U (halfSpacePoint x' xn), ℓ⟫|
      ≤ ‖gradient U (halfSpacePoint x' xn)‖ * ‖ℓ‖ := abs_real_inner_le_norm _ _
    _ = ‖gradient U (halfSpacePoint x' xn)‖ := by rw [hℓ, mul_one]
    _ ≤ ((n : ℝ) - 1) / (n : ℝ) * khavinsonHalfSpaceConst n * xn⁻¹ *
          sSup ((fun y ↦ |U y|) '' upperHalfSpace n) :=
      kresin_mazya_sharp_halfSpace_gradient_estimate hn hU hbdd x' hxn

/-- **Sharp Kresin–Maz'ya half-space vertical derivative estimate (`2 ≤ n`).** For `2 ≤ n`, any
real-valued bounded harmonic function `U` on `upperHalfSpace n`, any `x' ∈ ℝⁿ⁻¹`, and any `0 < xn`,
`|deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤ ((n - 1) / n) * khavinsonHalfSpaceConst n * xn⁻¹ *
  sSup ((fun y ↦ |U y|) '' upperHalfSpace n)`. -/
theorem kresin_mazya_sharp_halfSpace_vertical_estimate {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
      ((n : ℝ) - 1) / (n : ℝ) * khavinsonHalfSpaceConst n * xn⁻¹ *
        sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  have hn1 : 1 ≤ n := by omega
  have hdU : DifferentiableAt ℝ U (halfSpacePoint x' xn) :=
    (hU _ ((halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr hxn)).1.differentiableAt (by norm_num)
  rw [deriv_halfSpacePoint_eq_lineDeriv hn1 hdU]
  exact kresin_mazya_sharp_halfSpace_directional_estimate hn hU hbdd x' hxn (norm_lastBasisVec hn1)

/-- **Kresin–Maz'ya half-space gradient estimate (`1 ≤ n`).** For `1 ≤ n`, any real-valued bounded
harmonic function `U` on `upperHalfSpace n`, any `x' ∈ ℝⁿ⁻¹`, and any `0 < xn`,
`‖gradient U (halfSpacePoint x' xn)‖ ≤ khavinsonHalfSpaceConst n * xn⁻¹ *
  sSup ((fun y ↦ |U y|) '' upperHalfSpace n)`. -/
theorem kresin_mazya_halfSpace_gradient_estimate {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ‖gradient U (halfSpacePoint x' xn)‖ ≤
      khavinsonHalfSpaceConst n * xn⁻¹ * sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  have hM_nn : 0 ≤ sSup ((fun y ↦ |U y|) '' upperHalfSpace n) :=
    sSup_abs_image_upperHalfSpace_nonneg hn hbdd
  have hK_nn : 0 ≤ khavinsonHalfSpaceConst n := khavinsonHalfSpaceConst_nonneg hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hx_mem : halfSpacePoint x' xn ∈ upperHalfSpace 1 :=
      (halfSpacePoint_mem_upperHalfSpace_iff le_rfl).mpr hxn
    rw [gradient_eq_zero_of_harmonicOnNhd_upperHalfSpace_one hU hbdd hx_mem, norm_zero]
    exact mul_nonneg (mul_nonneg hK_nn (inv_nonneg.mpr hxn.le)) hM_nn
  · refine (kresin_mazya_sharp_halfSpace_gradient_estimate hn2 hU hbdd x' hxn).trans ?_
    have hfrac_le : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc
      ((n : ℝ) - 1) / (n : ℝ) * khavinsonHalfSpaceConst n * xn⁻¹ *
          sSup ((fun y ↦ |U y|) '' upperHalfSpace n)
        ≤ 1 * khavinsonHalfSpaceConst n * xn⁻¹ *
            sSup ((fun y ↦ |U y|) '' upperHalfSpace n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfrac_le hK_nn) (inv_nonneg.mpr hxn.le)) hM_nn
      _ = khavinsonHalfSpaceConst n * xn⁻¹ *
            sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by ring

/-- **Kresin–Maz'ya half-space directional derivative estimate (`1 ≤ n`).** For `1 ≤ n`, any
real-valued bounded harmonic function `U` on `upperHalfSpace n`, any `x' ∈ ℝⁿ⁻¹`, any `0 < xn`, and
any unit direction `ℓ` (`‖ℓ‖ = 1`),
`|lineDeriv ℝ U (halfSpacePoint x' xn) ℓ| ≤ khavinsonHalfSpaceConst n * xn⁻¹ *
  sSup ((fun y ↦ |U y|) '' upperHalfSpace n)`. -/
theorem kresin_mazya_halfSpace_directional_estimate {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn)
    {ℓ : EuclideanSpace ℝ (Fin n)} (hℓ : ‖ℓ‖ = 1) :
    |lineDeriv ℝ U (halfSpacePoint x' xn) ℓ| ≤
      khavinsonHalfSpaceConst n * xn⁻¹ * sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  have hdU : DifferentiableAt ℝ U (halfSpacePoint x' xn) :=
    (hU _ ((halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hxn)).1.differentiableAt (by norm_num)
  rw [lineDeriv_eq_inner_gradient hdU]
  calc
    |⟪gradient U (halfSpacePoint x' xn), ℓ⟫|
      ≤ ‖gradient U (halfSpacePoint x' xn)‖ * ‖ℓ‖ := abs_real_inner_le_norm _ _
    _ = ‖gradient U (halfSpacePoint x' xn)‖ := by rw [hℓ, mul_one]
    _ ≤ khavinsonHalfSpaceConst n * xn⁻¹ * sSup ((fun y ↦ |U y|) '' upperHalfSpace n) :=
      kresin_mazya_halfSpace_gradient_estimate hn hU hbdd x' hxn

/-- **Kresin–Maz'ya half-space vertical derivative estimate (`1 ≤ n`).** For `1 ≤ n`, any
real-valued bounded harmonic function `U` on `upperHalfSpace n`, any `x' ∈ ℝⁿ⁻¹`, and any `0 < xn`,
`|deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤ khavinsonHalfSpaceConst n * xn⁻¹ *
  sSup ((fun y ↦ |U y|) '' upperHalfSpace n)`. -/
theorem kresin_mazya_halfSpace_vertical_estimate {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
      khavinsonHalfSpaceConst n * xn⁻¹ * sSup ((fun y ↦ |U y|) '' upperHalfSpace n) := by
  have hdU : DifferentiableAt ℝ U (halfSpacePoint x' xn) :=
    (hU _ ((halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hxn)).1.differentiableAt (by norm_num)
  rw [deriv_halfSpacePoint_eq_lineDeriv hn hdU]
  exact kresin_mazya_halfSpace_directional_estimate hn hU hbdd x' hxn (norm_lastBasisVec hn)

/-- **Combined Kresin–Maz'ya half-space gradient and vertical derivative estimates (`1 ≤ n`).**
For `1 ≤ n`, any real-valued bounded harmonic function `U` on `upperHalfSpace n`, any `x' ∈ ℝⁿ⁻¹`,
and any `0 < xn`, both `‖gradient U (halfSpacePoint x' xn)‖` and
`|deriv (fun s ↦ U (halfSpacePoint x' s)) xn|` are bounded by
`khavinsonHalfSpaceConst n * xn⁻¹ * sSup ((fun y ↦ |U y|) '' upperHalfSpace n)`. -/
theorem kresin_mazya_halfSpace_estimates {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ‖gradient U (halfSpacePoint x' xn)‖ ≤
        khavinsonHalfSpaceConst n * xn⁻¹ * sSup ((fun y ↦ |U y|) '' upperHalfSpace n) ∧
      |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
        khavinsonHalfSpaceConst n * xn⁻¹ * sSup ((fun y ↦ |U y|) '' upperHalfSpace n) :=
  ⟨kresin_mazya_halfSpace_gradient_estimate hn hU hbdd x' hxn,
    kresin_mazya_halfSpace_vertical_estimate hn hU hbdd x' hxn⟩

end Papers.arxiv_2501_15315

end
