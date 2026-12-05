module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.19177/README.md.
-/

public import Papers.arxiv_2509_19177.ErrataTaylorRate
public import Papers.arxiv_2509_19177.ExampleTwoAlphaStableRates

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# $\alpha$-Stable Rate Counterexamples for arXiv:2509.19177v1

This module formalizes explicit rate-function and rate-constant counterexamples for Section 4
(Example 2) of Yana Mokanu, *On ergodic property of some Lévy-type processes in $\mathbb{R}^d$*
(`arXiv:2509.19177v1`):

1. **Unshifted $\log$ rate at $\alpha = 1$ (`erratum_alphaStable_log_rate_counterexample`)**:
   $u \mapsto C u^\theta \log u$ vanishes at $u = 1$ (violating `IsLyapunovRateFun`) and fails
   concavity on $[1, \infty)$ whenever $C > 0$ and $\theta > 1/2$.
2. **Cone-dependent rate constant (`erratum_skewCone_rate_constant_counterexample`)**:
   for negatively skewed cones in dimension $d = 3$ with narrow aperture ($\zeta_0 = 199/200$,
   $\alpha = 7/4$, $\beta = 3/4$, $p = \lambda = \eta = 1/2$), all standing assumptions and
   `IsGeneratorLyapunov` hold for some $K > 0$, yet the cone-annulus prefactor satisfies
   `negConeVolRatio 3 ζ₀ * (Metric.unitSphereArea 3 / (α - 1)) < 1 / 2`, so `IsGeneratorLyapunov`
   fails for the cone-independent rate constant $p \zeta_0$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_19177

section AlphaStableRateCounterexamples

/-! ### 1. Unshifted Logarithmic Rate at $\alpha = 1$ -/

/-- **Unshifted $\log$ rate at $\alpha = 1$ counterexample**:
For any constants $C, \theta \in \mathbb{R}$, the function $f(u) = C u^\theta \log u$ vanishes at
$u = 1$ and therefore fails `IsLyapunovRateFun`. Moreover, whenever $C > 0$ and $\theta > 1/2$,
$f$ is strictly convex in a right neighborhood of $u = 1$ and hence fails concavity on
$[1, \infty)$. -/
theorem erratum_alphaStable_log_rate_counterexample :
    (∀ (C θ : ℝ),
      (fun u : ℝ ↦ C * (u ^ θ * Real.log u)) 1 = 0 ∧
      ¬ IsLyapunovRateFun (fun u : ℝ ↦ C * (u ^ θ * Real.log u))) ∧
    (∀ {C θ : ℝ}, 0 < C → 1 / 2 < θ →
      ¬ ConcaveOn ℝ (Set.Ici 1) (fun u : ℝ ↦ C * (u ^ θ * Real.log u))) := by
  refine ⟨fun C θ ↦ ⟨by simp, fun hf ↦ by have h := hf.pos (le_refl (1 : ℝ)); simp at h⟩,
    fun {C θ} hC hθ hconc ↦ ?_⟩
  set f : ℝ → ℝ := fun u ↦ C * (u ^ θ * Real.log u)
  set h : ℝ → ℝ := fun u ↦ θ * (θ - 1) * Real.log u + (2 * θ - 1)
  have hh_cont : ContinuousAt h 1 :=
    (continuousAt_const.mul (Real.continuousAt_log one_ne_zero)).add continuousAt_const
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (hh_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simp [h]; linarith : 0 < h 1)))
  set b : ℝ := 1 + δ / 2
  have hb_gt : 1 < b := by dsimp only [b]; linarith
  have hf_cont : ContinuousOn f (Set.Icc 1 b) := fun u hu ↦
    (continuousAt_const.mul
      ((continuousAt_id.rpow_const (Or.inl (zero_lt_one.trans_le hu.1).ne')).mul
        (Real.continuousAt_log (zero_lt_one.trans_le hu.1).ne'))).continuousWithinAt
  have hf'' : ∀ x ∈ interior (Set.Icc 1 b), 0 < (deriv^[2] f) x := by
    rw [interior_Icc]; intro x hx; have hx0 : 0 < x := zero_lt_one.trans hx.1
    set g₁ : ℝ → ℝ := fun u ↦ C * (θ * u ^ (θ - 1) * Real.log u + u ^ (θ - 1))
    have hev : deriv f =ᶠ[𝓝 x] g₁ := eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
      have hy0 : 0 < y := zero_lt_one.trans hy.1
      have hmul := (Real.hasDerivAt_rpow_const (p := θ) (Or.inl hy0.ne')).mul
        (Real.hasDerivAt_log hy0.ne')
      rw [show y ^ θ * y⁻¹ = y ^ (θ - 1) by
        rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0, sub_eq_add_neg]] at hmul
      exact (hmul.const_mul C).deriv
    have hp1 : HasDerivAt (fun u : ℝ ↦ u ^ (θ - 1)) ((θ - 1) * x ^ (θ - 2)) x := by
      simpa only [show θ - 1 - 1 = θ - 2 by ring] using
        Real.hasDerivAt_rpow_const (p := θ - 1) (Or.inl hx0.ne')
    have hg1 : HasDerivAt g₁ (C * x ^ (θ - 2) * h x) x := by
      have hsum := (((hp1.const_mul θ).mul (Real.hasDerivAt_log hx0.ne')).add hp1).const_mul C
      have hx_inv : x ^ (θ - 1) * x⁻¹ = x ^ (θ - 2) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 1; ring
      rwa [show C * ((θ * ((θ - 1) * x ^ (θ - 2))) * Real.log x +
          (θ * x ^ (θ - 1)) * x⁻¹ + (θ - 1) * x ^ (θ - 2)) = C * x ^ (θ - 2) * h x by
        rw [mul_assoc θ (x ^ (θ - 1)) x⁻¹, hx_inv]; dsimp only [h]; ring] at hsum
    have hhx : 0 < h x := hδ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      have hx2 : x < 1 + δ / 2 := hx.2; linarith)
    change 0 < deriv (deriv f) x
    rw [hev.deriv_eq, hg1.deriv]
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hx0 _)) hhx
  have hlt := (strictConvexOn_of_deriv2_pos (convex_Icc 1 b) hf_cont hf'').2
    (left_mem_Icc.mpr hb_gt.le) (right_mem_Icc.mpr hb_gt.le) hb_gt.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle := hconc.2 (Set.Icc_subset_Ici_self (left_mem_Icc.mpr hb_gt.le))
    (Set.Icc_subset_Ici_self (right_mem_Icc.mpr hb_gt.le))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  linarith

/-! ### 2. Narrow-Cone Rate-Constant Prefactor -/

private lemma negConeVolRatio_three_199_200_le :
    negConeVolRatio 3 (199 / 200) ≤ 27 / 1600 := by
  have hd : 0 < 3 := by norm_num
  rw [negConeVolRatio_eq hd]
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  let c : ℕ → EuclideanSpace ℝ (Fin 3) := fun j ↦ -(((2 * (j : ℝ) + 1) / 10) • e₀)
  have hsub : negCone e₀ (199 / 200) ∩ Metric.ball 0 1 ⊆
      ⋃ j ∈ Finset.range 5, Metric.ball (c j) (3 / 20) := by
    rintro u ⟨hu_cone, hu_ball⟩
    rw [mem_negCone_iff, he₀, mul_one] at hu_cone
    rw [Metric.mem_ball, dist_zero_right] at hu_ball
    set s : ℝ := -⟪e₀, u⟫
    have hs_ge : (199 / 200 : ℝ) * ‖u‖ ≤ s := by dsimp only [s]; linarith
    have hs0 : 0 ≤ s := le_trans (mul_nonneg (by norm_num) (norm_nonneg u)) hs_ge
    have hs_lt1 : s < 1 := by
      have hcs := abs_real_inner_le_norm e₀ u
      rw [he₀, one_mul] at hcs
      dsimp only [s]
      linarith [(abs_le.mp hcs).1]
    set j : ℕ := ⌊5 * s⌋₊
    have hj_lt5 : j < 5 := by rw [Nat.floor_lt (by positivity)]; norm_num; linarith
    have hs_lo : (j : ℝ) ≤ 5 * s := Nat.floor_le (by positivity)
    have hs_hi : 5 * s < (j : ℝ) + 1 := Nat.lt_floor_add_one (5 * s)
    have hperp_sq : ‖u + s • e₀‖ ^ 2 ≤ 399 / 40000 := by
      have hid : ‖u + s • e₀‖ ^ 2 = ‖u‖ ^ 2 - s ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hs0, he₀, mul_one,
          real_inner_comm e₀ u]
        dsimp only [s]; ring
      have hsq_ge : ((199 / 200 : ℝ) * ‖u‖) ^ 2 ≤ s ^ 2 :=
        pow_le_pow_left₀ (by positivity) hs_ge 2
      have hu2_le : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      rw [hid]; nlinarith
    set d_j : ℝ := s - (2 * (j : ℝ) + 1) / 10
    have hdj_abs : |d_j| ≤ 1 / 10 := by rw [abs_le]; dsimp only [d_j]; constructor <;> linarith
    have hdj_sq : d_j ^ 2 ≤ 1 / 100 := by
      rw [← sq_abs d_j]
      exact (pow_le_pow_left₀ (abs_nonneg d_j) hdj_abs 2).trans_eq (by norm_num)
    have hdecomp : u - c j = (u + s • e₀) - d_j • e₀ := by
      dsimp only [c, d_j]; rw [sub_neg_eq_add, sub_smul]; abel
    have horth : ⟪u + s • e₀, e₀⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm e₀ u, he₀_sq]
      dsimp only [s]; ring
    have hpyth : ‖(u + s • e₀) - d_j • e₀‖ ^ 2 = ‖u + s • e₀‖ ^ 2 + d_j ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, horth, mul_zero, norm_smul, Real.norm_eq_abs,
        he₀, mul_one, sq_abs]
      ring
    refine Set.mem_biUnion (Finset.mem_range.mpr hj_lt5) ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hdecomp, hpyth]; nlinarith)
  have hvol_small : ∀ j : ℕ, volume (Metric.ball (c j) (3 / 20)) =
      ENNReal.ofReal (Metric.unitBallVolume 3 * (3 / 20 : ℝ) ^ 3) := fun j ↦ by
    have : Nonempty (Fin 3) := ⟨0⟩
    have hpi : Real.sqrt Real.pi ^ 3 = Real.pi ^ (((3 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul Real.pi_pos.le,
        show (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) / 2 by ring]
    rw [EuclideanSpace.volume_ball (Fin 3) (c j) (3 / 20), Fintype.card_fin, hpi,
      ← Metric.unitBallVolume_def, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), mul_comm]
  have hmeas_le : volume (negCone e₀ (199 / 200) ∩ Metric.ball 0 1) ≤
      ENNReal.ofReal ((27 / 1600 : ℝ) * Metric.unitBallVolume 3) := by
    calc volume (negCone e₀ (199 / 200) ∩ Metric.ball 0 1)
        ≤ volume (⋃ j ∈ Finset.range 5, Metric.ball (c j) (3 / 20)) := measure_mono hsub
      _ ≤ ∑ j ∈ Finset.range 5, volume (Metric.ball (c j) (3 / 20)) :=
          measure_biUnion_finset_le (Finset.range 5) _
      _ = ENNReal.ofReal ((27 / 1600 : ℝ) * Metric.unitBallVolume 3) := by
          simp_rw [hvol_small]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat,
            ← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hvb_pos : 0 < Metric.unitBallVolume 3 := Metric.unitBallVolume_pos 3
  rw [Metric.volume_real_unitBall_euclideanSpace 3, div_le_iff₀ hvb_pos, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma unitSphereArea_three_lt_sixteen : Metric.unitSphereArea 3 < 16 := by
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) + 1 from rfl, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have heq : Metric.unitSphereArea 3 = 4 * Real.pi := by
    rw [Metric.unitSphereArea_def, Metric.unitBallVolume_def, Nat.cast_ofNat, hpi32, hgamma]
    field_simp [hsqrt_ne]
  linarith [Real.pi_lt_four]

private lemma sub_half_alg_ge {a b r : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hr0 : 0 ≤ r)
    (htri : a ^ 2 ≤ b ^ 2 + r) :
    -2 * a⁻¹ * r ≤ b - a := by
  have hba : -r ≤ (b - a) * a := by
    rcases le_or_gt a b with hab | hab <;> nlinarith
  have hmul := mul_le_mul_of_nonneg_left hba (inv_nonneg.mpr ha.le)
  rw [show a⁻¹ * ((b - a) * a) = b - a by field_simp [ha.ne']] at hmul
  have hnn : 0 ≤ a⁻¹ * r := mul_nonneg (inv_nonneg.mpr ha.le) hr0
  linarith

private lemma taylor_half_alg_ge {a b r : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb2 : b ≤ 2 * a)
    (hdiff : |b ^ 2 - a ^ 2| ≤ r) :
    -3 * (a ^ 3)⁻¹ * r ^ 2 ≤ (b - a) - ((b ^ 2) ^ 2 - (a ^ 2) ^ 2 - r ^ 2) / (4 * a ^ 3) := by
  have hdiff_sq : (b ^ 2 - a ^ 2) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs (b ^ 2 - a ^ 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have ha_le : a ^ 2 ≤ (b + a) ^ 2 := by nlinarith
  have hba_a2 : (b - a) ^ 2 * a ^ 2 ≤ r ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left ha_le (sq_nonneg (b - a))
    linarith [show (b - a) ^ 2 * (b + a) ^ 2 = (b ^ 2 - a ^ 2) ^ 2 by ring]
  have hquad_le : b ^ 2 + 2 * a * b + 3 * a ^ 2 ≤ 12 * a ^ 2 := by nlinarith
  have hprod_le : (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2) ≤ 12 * r ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hquad_le (sq_nonneg (b - a))
    linarith
  have hrem : (b - a) - ((b ^ 2) ^ 2 - (a ^ 2) ^ 2 - r ^ 2) / (4 * a ^ 3) =
      (r ^ 2 - (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2)) / (4 * a ^ 3) := by
    field_simp [ha.ne']; ring
  rw [hrem, le_div_iff₀ (by positivity : 0 < 4 * a ^ 3)]
  have hcancel : (-3 * (a ^ 3)⁻¹ * r ^ 2) * (4 * a ^ 3) = -12 * r ^ 2 := by
    field_simp [ha.ne']; ring
  rw [hcancel]
  linarith [sq_nonneg r]

private lemma radialPowerLyapunov_half_sub_ge {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff (1 / 2) φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 2 ≤ ‖x‖) (u : EuclideanSpace ℝ (Fin d)) :
    -2 * ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖u‖ ≤
      radialPowerLyapunov (1 / 2) φ (x + u) - radialPowerLyapunov (1 / 2) φ x := by
  have hφ_nn : ∀ y, 0 ≤ φ y := hφ.1
  have hφ_eq : ∀ y, 1 < ‖y‖ → φ y = ‖y‖ := hφ.2.2.1
  clear hφ
  have hx1 : 1 < ‖x‖ := by linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  have hVx : radialPowerLyapunov (1 / 2) φ x = 1 + ‖x‖ ^ (1 / 2 : ℝ) :=
    radialPowerLyapunov_eq_of_one_lt_norm hφ_eq hx1
  set a : ℝ := ‖x‖ ^ (1 / 2 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hx_pos _
  have ha_sq : a ^ 2 = ‖x‖ := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hx_pos.le]; norm_num
  have ha_inv : a⁻¹ = ‖x‖ ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_neg hx_pos.le]
  have htri : ‖x‖ ≤ ‖x + u‖ + ‖u‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x + u) u
  by_cases hxu : 1 < ‖x + u‖
  · have hVxu : radialPowerLyapunov (1 / 2) φ (x + u) = 1 + ‖x + u‖ ^ (1 / 2 : ℝ) :=
      radialPowerLyapunov_eq_of_one_lt_norm hφ_eq hxu
    set b : ℝ := ‖x + u‖ ^ (1 / 2 : ℝ)
    have hb_sq : b ^ 2 = ‖x + u‖ := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [← ha_inv, hVxu, hVx, show (1 + b) - (1 + a) = b - a by ring]
    exact sub_half_alg_ge ha_pos (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg u)
      (by linarith)
  · have hxu_le : ‖x + u‖ ≤ 1 := not_lt.mp hxu
    have ha2_le : a ^ 2 ≤ 2 * ‖u‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left ha2_le (inv_nonneg.mpr ha_pos.le)
    rw [show a⁻¹ * a ^ 2 = a by field_simp [ha_pos.ne']] at hmul
    have hVxu1 : 1 ≤ radialPowerLyapunov (1 / 2) φ (x + u) :=
      one_le_radialPowerLyapunov hφ_nn (x + u)
    rw [← ha_inv, hVx]
    linarith

private lemma radialPowerLyapunov_half_taylor_ge {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff (1 / 2) φ)
    {x u : EuclideanSpace ℝ (Fin d)} (hx : 256 < ‖x‖)
    (hu : u ∈ openBall0 (‖x‖ ^ (1 / 2 : ℝ))) :
    -3 * ‖x‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ 2 ≤
      radialPowerLyapunov (1 / 2) φ (x + u) - radialPowerLyapunov (1 / 2) φ x -
        ⟪eucGrad (radialPowerLyapunov (1 / 2) φ) x, u⟫ := by
  have hφ_eq : ∀ y, 1 < ‖y‖ → φ y = ‖y‖ := hφ.2.2.1
  clear hφ
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx1 : 1 < ‖x‖ := by linarith
  rw [mem_openBall0_iff] at hu
  set a : ℝ := ‖x‖ ^ (1 / 2 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hx_pos _
  have ha_sq : a ^ 2 = ‖x‖ := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hx_pos.le]; norm_num
  have ha_gt16 : 16 < a := by
    by_contra hle; push Not at hle
    have hsq : a ^ 2 ≤ 256 := (pow_le_pow_left₀ ha_pos.le hle 2).trans_eq (by norm_num)
    linarith
  have htri : ‖x‖ ≤ ‖x + u‖ + ‖u‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x + u) u
  have hxu_gt1 : 1 < ‖x + u‖ := by
    have h16a : 16 * a ≤ a ^ 2 := by
      simpa only [sq] using mul_le_mul_of_nonneg_right ha_gt16.le ha_pos.le
    linarith
  have hxu_le4 : ‖x + u‖ ≤ (2 * a) ^ 2 := by
    have hadd := norm_add_le x u
    have ha2 : a ≤ a ^ 2 := by
      have h1a : 1 * a ≤ a * a := mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
      linarith [sq a]
    linarith [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
  set b : ℝ := ‖x + u‖ ^ (1 / 2 : ℝ)
  have hb0 : 0 ≤ b := Real.rpow_nonneg (norm_nonneg _) _
  have hb_sq : b ^ 2 = ‖x + u‖ := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hb_le2a : b ≤ 2 * a := by
    by_contra hgt; push Not at hgt
    have hsq : (2 * a) ^ 2 < b ^ 2 := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    linarith
  have hVx : radialPowerLyapunov (1 / 2) φ x = 1 + a :=
    radialPowerLyapunov_eq_of_one_lt_norm hφ_eq hx1
  have hVxu : radialPowerLyapunov (1 / 2) φ (x + u) = 1 + b :=
    radialPowerLyapunov_eq_of_one_lt_norm hφ_eq hxu_gt1
  have hrpow3 : ‖x‖ ^ (-(3 / 2 : ℝ)) = (a ^ 3)⁻¹ := by
    rw [← ha_sq, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha_pos.le,
      show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ha_pos.le, Real.rpow_natCast]
  have hgrad_in : ⟪eucGrad (radialPowerLyapunov (1 / 2) φ) x, u⟫ =
      (1 / 2 : ℝ) * (a ^ 3)⁻¹ * ⟪x, u⟫ := by
    rw [eucGrad_radialPowerLyapunov hx1 hφ_eq,
      show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, hrpow3, inner_smul_left,
      RCLike.conj_to_real]
  have hnorm_sq := norm_add_sq_real x u
  rw [← hb_sq, ← ha_sq] at hnorm_sq
  have hinner : ⟪x, u⟫ = ((b ^ 2) ^ 2 - (a ^ 2) ^ 2 - ‖u‖ ^ 2) / 2 := by linarith
  have hdiff_abs : |b ^ 2 - a ^ 2| ≤ ‖u‖ := by
    rw [hb_sq, ha_sq]
    simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x + u) x
  rw [hrpow3, hVxu, hVx, hgrad_in, hinner,
    show (1 + b) - (1 + a) - (1 / 2 : ℝ) * (a ^ 3)⁻¹ *
      (((b ^ 2) ^ 2 - (a ^ 2) ^ 2 - ‖u‖ ^ 2) / 2) =
      (b - a) - ((b ^ 2) ^ 2 - (a ^ 2) ^ 2 - ‖u‖ ^ 2) / (4 * a ^ 3) by ring]
  exact taylor_half_alg_ge ha_pos hb0 hb_le2a hdiff_abs

private lemma skewCone_three_gen_lower_bounds {x : EuclideanSpace ℝ (Fin 3)} (hx256 : 256 < ‖x‖)
    (hw : (1 + ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) ≤ (9 / 8 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ)) :
    (-((9 / 32 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ)) - (1 / 2 : ℝ) ≤
      driftGen (radialNegDrift (1 / 2)) (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200))
        (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x) ∧
    (-3 * phiBallPos (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200))
        (1 / 2) (1 / 2) x ≤
      ballGen (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200)) (1 / 2)
        (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x) ∧
    (-(5 / 2 : ℝ) * phiAnnCone 3 (7 / 4) (3 / 4) (199 / 200) (1 / 2) (1 / 2) x ≤
      bigGen (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200)) (1 / 2)
        (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x) ∧
    (-phiLarge (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200)) (1 / 2) x ≤
      largeGen (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200))
        (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x) := by
  have hd : 0 < 3 := by norm_num
  have hφ_nn : ∀ y, 0 ≤ canonicalRadialCutoff 3 (1 / 2) y :=
    (isRadialCutoff_canonicalRadialCutoff (d := 3) (by norm_num)).1
  have hφ_eq : ∀ y, 1 < ‖y‖ → canonicalRadialCutoff 3 (1 / 2) y = ‖y‖ :=
    (isRadialCutoff_canonicalRadialCutoff (d := 3) (by norm_num)).2.2.1
  have hx1 : 1 < ‖x‖ := by linarith only [hx256]
  have hx2 : 2 ≤ ‖x‖ := by linarith only [hx256]
  have hx_pos : 0 < ‖x‖ := by linarith only [hx256]
  have hc_prod_lt :
      negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / ((7 / 4 : ℝ) - 1)) < 1 / 2 :=
    (mul_le_mul negConeVolRatio_three_199_200_le
      (div_le_div_of_nonneg_right unitSphereArea_three_lt_sixteen.le (by norm_num))
      (div_nonneg (Metric.unitSphereArea_nonneg 3) (by norm_num)) (by norm_num)).trans_lt
      (by norm_num)
  have hgrad_norm :
      ‖eucGrad (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x‖ =
        (1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    rw [eucGrad_radialPowerLyapunov hx1 hφ_eq, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))]
    calc (1 / 2 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 2) * ‖x‖
        = (1 / 2 : ℝ) * (‖x‖ ^ ((1 / 2 : ℝ) - 2) * ‖x‖ ^ (1 : ℝ)) := by
          rw [Real.rpow_one, mul_assoc]
      _ = (1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hx_pos]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [driftGen_apply]
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm
      (eucGrad (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x)
      (radialNegDrift (1 / 2) x +
        ∫ u in annulus0 1 ‖x‖, u ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x)))
    have hsum_norm :
        ‖radialNegDrift (1 / 2) x +
          ∫ u in annulus0 1 ‖x‖, u
            ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x)‖ ≤
          ‖x‖ ^ (1 / 2 : ℝ) +
            ∫ u in annulus0 1 ‖x‖, ‖u‖
              ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x) := by
      have hℓ : ‖radialNegDrift (1 / 2) x‖ ≤ ‖x‖ ^ (1 / 2 : ℝ) := by
        rw [radialNegDrift_eq, norm_smul, norm_neg,
          Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hx_pos.le _) (norm_unitVec_le_one x)
      exact (norm_add_le _ _).trans (add_le_add hℓ (norm_integral_le_integral_norm _))
    have hprod_le :
        ‖eucGrad (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x‖ *
          ‖radialNegDrift (1 / 2) x +
            ∫ u in annulus0 1 ‖x‖, u
              ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x)‖ ≤
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * phiAnnCone 3 (7 / 4) (3 / 4) (199 / 200) (1 / 2) 0 x := by
      have h1 : ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hphi0_def : ‖x‖ ^ ((1 / 2 : ℝ) - 1) *
          ∫ u in annulus0 1 ‖x‖, ‖u‖
            ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x) =
          phiAnnCone 3 (7 / 4) (3 / 4) (199 / 200) (1 / 2) 0 x := by
        rw [phiAnnCone_apply, Real.rpow_zero]
      have hp1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      calc ‖eucGrad (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x‖ *
            ‖radialNegDrift (1 / 2) x +
              ∫ u in annulus0 1 ‖x‖, u
                ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x)‖
          ≤ ((1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ))) *
              (‖x‖ ^ (1 / 2 : ℝ) +
                ∫ u in annulus0 1 ‖x‖, ‖u‖
                  ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x)) := by
            rw [← hgrad_norm]
            exact mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
        _ = (1 / 2 : ℝ) * (‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (1 / 2 : ℝ)) +
              (1 / 2 : ℝ) * (‖x‖ ^ ((1 / 2 : ℝ) - 1) *
                ∫ u in annulus0 1 ‖x‖, ‖u‖
                  ∂(skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x)) := by
            rw [hp1]; ring
        _ = (1 / 2 : ℝ) + (1 / 2 : ℝ) * phiAnnCone 3 (7 / 4) (3 / 4) (199 / 200) (1 / 2) 0 x := by
            rw [h1, mul_one, hphi0_def]
    have hphi0_le :
        phiAnnCone 3 (7 / 4) (3 / 4) (199 / 200) (1 / 2) 0 x ≤
          (9 / 16 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) := by
      rw [phiAnnCone_skewConeAlphaStableKernel_gt_one hd (by norm_num) (3 / 4) (by norm_num)
        (by norm_num) (1 / 2) le_rfl zero_le_one hx1, mul_zero, Real.rpow_zero]
      have hsub_le1 : 1 - ‖x‖ ^ (1 - (7 / 4 : ℝ)) ≤ 1 :=
        sub_le_self 1 (Real.rpow_nonneg hx_pos.le (1 - (7 / 4 : ℝ)))
      have hsub_nn : 0 ≤ 1 - ‖x‖ ^ (1 - (7 / 4 : ℝ)) :=
        sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num))
      have hpow_prod : ‖x‖ ^ (3 / 4 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 1) = ‖x‖ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      calc negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / ((7 / 4 : ℝ) - 1)) *
            (1 + ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) *
            ‖x‖ ^ ((1 / 2 : ℝ) - 1) * (1 - ‖x‖ ^ (1 - (7 / 4 : ℝ)))
          ≤ (1 / 2 : ℝ) * ((9 / 8 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ)) *
              ‖x‖ ^ ((1 / 2 : ℝ) - 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul hc_prod_lt.le hw (by positivity) (by norm_num))
              (Real.rpow_nonneg hx_pos.le _)) hsub_le1 hsub_nn (by positivity)
        _ = (9 / 16 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) := by rw [← hpow_prod]; ring
    have hlin :
        -((9 / 32 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ)) - (1 / 2 : ℝ) ≤
          -((1 / 2 : ℝ) + (1 / 2 : ℝ) * phiAnnCone 3 (7 / 4) (3 / 4) (199 / 200) (1 / 2) 0 x) := by
      have hmul := mul_le_mul_of_nonneg_left hphi0_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc -((9 / 32 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ)) - (1 / 2 : ℝ)
          = -((1 / 2 : ℝ) + (1 / 2 : ℝ) * ((9 / 16 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ))) := by ring
        _ ≤ _ := neg_le_neg (add_le_add_right hmul (1 / 2))
    exact hlin.trans ((neg_le_neg hprod_le).trans hcs)
  · rw [ballGen_apply]
    have hνx := isLevyMeasure_skewConeAlphaStableKernel (α := 7 / 4) hd (by norm_num)
      (by norm_num) (3 / 4) (199 / 200) x
    have hφ := isRadialCutoff_canonicalRadialCutoff (d := 3) (p := 1 / 2) (by norm_num)
    have hdom := mem_levyTypeDomain_skewConeAlphaStableKernel (α := 7 / 4) hd (by norm_num)
      (by norm_num) (by norm_num) (3 / 4) (199 / 200) hφ
    have hint_lhs : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ (-3 * ‖x‖ ^ (-(3 / 2 : ℝ))) * ‖u‖ ^ 2)
        (openBall0 (‖x‖ ^ (1 / 2 : ℝ)))
        (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x) :=
      (integrableOn_openBall_norm_sq hνx (‖x‖ ^ (1 / 2 : ℝ))).const_mul _
    have hint_rhs := integrableOn_ballGen_integrand (lam := 1 / 2) (by norm_num) hdom hνx hx1
    have hmono := setIntegral_mono_on hint_lhs hint_rhs
      (measurableSet_openBall0 (‖x‖ ^ (1 / 2 : ℝ)))
      (fun u hu ↦ radialPowerLyapunov_half_taylor_ge hφ hx256 hu)
    rw [integral_const_mul] at hmono
    rwa [phiBallPos_apply, show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, ← mul_assoc]
  · rw [bigGen_apply]
    have hrx_pos : 0 < ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hpoint : ∀ u : EuclideanSpace ℝ (Fin 3),
        (-(5 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ))) * ‖u‖ ≤
          radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) (x + u) -
            radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) x -
            ⟪eucGrad (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x, u⟫ := by
      intro u
      have hsub_ge := radialPowerLyapunov_half_sub_ge
        (isRadialCutoff_canonicalRadialCutoff (by norm_num)) hx2 u
      have hcs := abs_real_inner_le_norm
        (eucGrad (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x) u
      rw [hgrad_norm] at hcs
      have hgrad_le := (le_abs_self _).trans hcs
      calc (-(5 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ))) * ‖u‖
          = -2 * ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖u‖ - (1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖u‖ := by ring
        _ ≤ _ := sub_le_sub hsub_ge hgrad_le
    have hνx := isLevyMeasure_skewConeAlphaStableKernel (α := 7 / 4) hd (by norm_num)
      (by norm_num) (3 / 4) (199 / 200) x
    have hdom := mem_levyTypeDomain_skewConeAlphaStableKernel (α := 7 / 4) (p := 1 / 2) hd
      (by norm_num) (by norm_num) (by norm_num) (3 / 4) (199 / 200)
      (isRadialCutoff_canonicalRadialCutoff (by norm_num))
    have hint_lhs : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ (-(5 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ))) * ‖u‖)
        (annulus0 (‖x‖ ^ (1 / 2 : ℝ)) ‖x‖)
        (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x) :=
      (integrableOn_annulus_norm hνx hrx_pos ‖x‖).const_mul _
    have hint_rhs := integrableOn_bigGen_integrand (lam := 1 / 2) hdom hνx hx1
    have hmono := setIntegral_mono_on hint_lhs hint_rhs
      (measurableSet_annulus0 (‖x‖ ^ (1 / 2 : ℝ)) ‖x‖) (fun u _ ↦ hpoint u)
    rw [integral_const_mul] at hmono
    rwa [phiAnnCone_apply, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, ← mul_assoc]
  · rw [largeGen_apply]
    have hpoint : ∀ u ∈ complBall0 ‖x‖, -(‖u‖ ^ (1 / 2 : ℝ)) ≤
        radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) (x + u) -
          radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) x := fun u hu ↦ by
      rw [mem_complBall0_iff] at hu
      have hVxu1 := one_le_radialPowerLyapunov (p := 1 / 2) hφ_nn (x + u)
      have hVx := radialPowerLyapunov_eq_of_one_lt_norm (p := 1 / 2) hφ_eq hx1
      have hrp : ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖u‖ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hx_pos.le hu (by norm_num)
      rw [hVx]
      calc -(‖u‖ ^ (1 / 2 : ℝ))
          ≤ -(‖x‖ ^ (1 / 2 : ℝ)) := neg_le_neg hrp
        _ = 1 - (1 + ‖x‖ ^ (1 / 2 : ℝ)) := by ring
        _ ≤ _ := sub_le_sub_right hVxu1 _
    have hνx := isLevyMeasure_skewConeAlphaStableKernel (α := 7 / 4) hd (by norm_num)
      (by norm_num) (3 / 4) (199 / 200) x
    have hφ := isRadialCutoff_canonicalRadialCutoff (d := 3) (p := 1 / 2) (by norm_num)
    have hdom := mem_levyTypeDomain_skewConeAlphaStableKernel (α := 7 / 4) hd (by norm_num)
      (by norm_num) (by norm_num) (3 / 4) (199 / 200) hφ
    have hint_lhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 3) ↦ -(‖u‖ ^ (1 / 2 : ℝ)))
        (complBall0 ‖x‖) (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200) x) :=
      (integrableOn_complBall_norm_rpow_of_mem_levyTypeDomain (by norm_num) hνx hφ hdom
        hx1.le).neg
    have hint_rhs := integrableOn_largeGen_integrand hdom hνx hx1
    have hmono := setIntegral_mono_on hint_lhs hint_rhs (measurableSet_complBall0 ‖x‖) hpoint
    rwa [integral_neg, ← phiLarge_apply] at hmono

private lemma eventually_skewCone_three_levyTypeOp_ge :
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin 3)),
      -(3 / 8 : ℝ) * radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) x ^
        (((1 / 2 : ℝ) - 1 + 3 / 4) / (1 / 2)) ≤
        levyTypeOp (radialNegDrift (1 / 2))
          (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200))
          (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x := by
  have hd : 0 < 3 := by norm_num
  have hφ_eq : ∀ y, 1 < ‖y‖ → canonicalRadialCutoff 3 (1 / 2) y = ‖y‖ :=
    (isRadialCutoff_canonicalRadialCutoff (d := 3) (by norm_num)).2.2.1
  have hS_lt := unitSphereArea_three_lt_sixteen
  filter_upwards [eventually_norm_gt_cobounded ((2 : ℝ) ^ 80)] with x hx_big
  have hx256 : 256 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx_big.le
  have hx1 : 1 < ‖x‖ := by linarith only [hx256]
  have hx_pos : 0 < ‖x‖ := by linarith only [hx256]
  have hw : (1 + ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) ≤ (9 / 8 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ) := by
    have hsq : 1 + ‖x‖ ^ 2 ≤ (9 / 8 : ℝ) * ‖x‖ ^ 2 := by
      have h256 : 256 ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hx256.le 2
      linarith only [h256]
    have hr1 : (1 + ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) ≤
        ((9 / 8 : ℝ) * ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    have hr2 : ((9 / 8 : ℝ) * ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) =
        (9 / 8 : ℝ) ^ ((3 / 4 : ℝ) / 2) * ‖x‖ ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg ‖x‖), ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat]
      ring_nf
    have h98 : (9 / 8 : ℝ) ^ ((3 / 4 : ℝ) / 2) ≤ 9 / 8 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 9 / 8) (by norm_num : (3 / 4 : ℝ) / 2 ≤ 1)
    exact hr1.trans (hr2 ▸ mul_le_mul_of_nonneg_right h98 (Real.rpow_nonneg hx_pos.le _))
  obtain ⟨hdr_ge, hball_ge, hbig_ge, hlarge_ge⟩ := skewCone_three_gen_lower_bounds hx256 hw
  have hx_neg18 : ‖x‖ ^ (-(1 / 8 : ℝ)) ≤ 1 / 1024 := by
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 80) hx_big.le
      (by norm_num : -(1 / 8 : ℝ) ≤ 0)
    rwa [← Real.rpow_natCast 2 80, ← Real.rpow_mul zero_le_two,
      show ((80 : ℕ) : ℝ) * -(1 / 8 : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast,
      show ((2 : ℝ) ^ 10)⁻¹ = 1 / 1024 by norm_num] at hle
  have hx14 : (32 / 3 : ℝ) ≤ ‖x‖ ^ (1 / 4 : ℝ) := by
    have hle := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 80) hx_big.le
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast 2 80, ← Real.rpow_mul zero_le_two,
      show ((80 : ℕ) : ℝ) * (1 / 4 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hle
    exact le_trans (by norm_num : (32 / 3 : ℝ) ≤ (2 : ℝ) ^ 20) hle
  rw [levyTypeOp_eq_driftGen_add_ballGen_add_bigGen_add_largeGen (radialNegDrift (1 / 2))
    (lam := 1 / 2) (by norm_num)
    (mem_levyTypeDomain_skewConeAlphaStableKernel hd (by norm_num) (by norm_num) (by norm_num)
      (3 / 4) (199 / 200) (isRadialCutoff_canonicalRadialCutoff (by norm_num)))
    (isLevyMeasure_skewConeAlphaStableKernel hd (by norm_num) (by norm_num) (3 / 4)
      (199 / 200) x) hx1]
  have hc_le1 : negConeVolRatio 3 (199 / 200) ≤ 1 := negConeVolRatio_le_one hd (199 / 200)
  have hS_nn : 0 ≤ unitSphereArea 3 := Metric.unitSphereArea_nonneg 3
  have hcS_ball : negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / (2 - (7 / 4 : ℝ))) ≤ 64 :=
    (mul_le_mul hc_le1 (div_le_div_of_nonneg_right hS_lt.le (by norm_num))
      (div_nonneg hS_nn (by norm_num)) zero_le_one).trans (by norm_num)
  have hcS_big : negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / ((7 / 4 : ℝ) - 1)) ≤ 64 :=
    (mul_le_mul hc_le1 (div_le_div_of_nonneg_right hS_lt.le (by norm_num))
      (div_nonneg hS_nn (by norm_num)) zero_le_one).trans (by norm_num)
  have hcS_large :
      negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / ((7 / 4 : ℝ) - 1 / 2)) ≤ 64 :=
    (mul_le_mul hc_le1 (div_le_div_of_nonneg_right hS_lt.le (by norm_num))
      (div_nonneg hS_nn (by norm_num)) zero_le_one).trans (by norm_num)
  have hball_num :
      -(27 / 128 : ℝ) ≤
        ballGen (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200)) (1 / 2)
          (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x := by
    have hphi :
        phiBallPos (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200))
          (1 / 2) (1 / 2) x ≤ 9 / 128 := by
      rw [phiBallPos_skewConeAlphaStableKernel_eq hd (by norm_num) (3 / 4) (by norm_num)
        (by norm_num) (1 / 2) (1 / 2) hx1]
      have hexp :
          ‖x‖ ^ (3 / 4 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 2 + (1 / 2 : ℝ) * (2 - (7 / 4 : ℝ))) =
            ‖x‖ ^ (-(5 / 8 : ℝ)) := by rw [← Real.rpow_add hx_pos]; norm_num
      have hmon : ‖x‖ ^ (-(5 / 8 : ℝ)) ≤ 1 / 1024 :=
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hx_neg18
      calc negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / (2 - (7 / 4 : ℝ))) *
            (1 + ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) *
            ‖x‖ ^ ((1 / 2 : ℝ) - 2 + (1 / 2 : ℝ) * (2 - (7 / 4 : ℝ)))
          ≤ 64 * ((9 / 8 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ)) *
              ‖x‖ ^ ((1 / 2 : ℝ) - 2 + (1 / 2 : ℝ) * (2 - (7 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcS_ball hw (by positivity) (by norm_num))
              (Real.rpow_nonneg hx_pos.le _)
        _ = 72 * ‖x‖ ^ (-(5 / 8 : ℝ)) := by rw [← hexp]; ring
        _ ≤ 9 / 128 := by linarith only [hmon]
    exact le_trans (by linarith only [hphi]) hball_ge
  have hbig_num :
      -(45 / 256 : ℝ) ≤
        bigGen (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200)) (1 / 2)
          (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x := by
    have hphi : phiAnnCone 3 (7 / 4) (3 / 4) (199 / 200) (1 / 2) (1 / 2) x ≤ 9 / 128 := by
      rw [phiAnnCone_skewConeAlphaStableKernel_gt_one hd (by norm_num) (3 / 4) (by norm_num)
        (by norm_num) (1 / 2) (by norm_num) (by norm_num) hx1]
      have hdiff_le : ‖x‖ ^ ((1 - (7 / 4 : ℝ)) * (1 / 2 : ℝ)) - ‖x‖ ^ (1 - (7 / 4 : ℝ)) ≤
          ‖x‖ ^ ((1 - (7 / 4 : ℝ)) * (1 / 2 : ℝ)) :=
        sub_le_self _ (Real.rpow_nonneg hx_pos.le (1 - (7 / 4 : ℝ)))
      have hdiff_nn : 0 ≤ ‖x‖ ^ ((1 - (7 / 4 : ℝ)) * (1 / 2 : ℝ)) - ‖x‖ ^ (1 - (7 / 4 : ℝ)) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num))
      have hexp : ‖x‖ ^ (3 / 4 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 1) *
          ‖x‖ ^ ((1 - (7 / 4 : ℝ)) * (1 / 2 : ℝ)) = ‖x‖ ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      calc negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / ((7 / 4 : ℝ) - 1)) *
            (1 + ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) *
            ‖x‖ ^ ((1 / 2 : ℝ) - 1) *
            (‖x‖ ^ ((1 - (7 / 4 : ℝ)) * (1 / 2 : ℝ)) - ‖x‖ ^ (1 - (7 / 4 : ℝ)))
          ≤ 64 * ((9 / 8 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ)) * ‖x‖ ^ ((1 / 2 : ℝ) - 1) *
              ‖x‖ ^ ((1 - (7 / 4 : ℝ)) * (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul hcS_big hw (by positivity) (by norm_num)) (Real.rpow_nonneg hx_pos.le _))
              hdiff_le hdiff_nn (by positivity)
        _ = 72 * ‖x‖ ^ (-(1 / 8 : ℝ)) := by rw [← hexp]; ring
        _ ≤ 9 / 128 := by linarith only [hx_neg18]
    exact le_trans (by linarith only [hphi]) hbig_ge
  have hlarge_num :
      -(9 / 128 : ℝ) ≤
        largeGen (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200))
          (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2))) x := by
    have hphi :
        phiLarge (skewConeAlphaStableKernel 3 (7 / 4) (3 / 4) (199 / 200)) (1 / 2) x ≤ 9 / 128 := by
      rw [phiLarge_skewConeAlphaStableKernel_eq hd (by norm_num) (3 / 4) (by norm_num)
        (by norm_num) hx1]
      have hexp : ‖x‖ ^ (3 / 4 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 7 / 4) = ‖x‖ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hmon : ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ 1 / 1024 :=
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hx_neg18
      calc negConeVolRatio 3 (199 / 200) * (unitSphereArea 3 / ((7 / 4 : ℝ) - 1 / 2)) *
            (1 + ‖x‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) * ‖x‖ ^ ((1 / 2 : ℝ) - 7 / 4)
          ≤ 64 * ((9 / 8 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ)) * ‖x‖ ^ ((1 / 2 : ℝ) - 7 / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcS_large hw (by positivity) (by norm_num))
              (Real.rpow_nonneg hx_pos.le _)
        _ = 72 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by rw [← hexp]; ring
        _ ≤ 9 / 128 := by linarith only [hmon]
    exact le_trans (by linarith only [hphi]) hlarge_ge
  have hVx_rpow :
      ‖x‖ ^ (1 / 4 : ℝ) ≤
        radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) x ^
          (((1 / 2 : ℝ) - 1 + 3 / 4) / (1 / 2)) := by
    have hVx : radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) x =
        1 + ‖x‖ ^ (1 / 2 : ℝ) :=
      radialPowerLyapunov_eq_of_one_lt_norm hφ_eq hx1
    have hθ : ((1 / 2 : ℝ) - 1 + 3 / 4) / (1 / 2) = 1 / 2 := by norm_num
    have h14 : (‖x‖ ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = ‖x‖ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hx_pos.le]; norm_num
    rw [hVx, hθ, ← h14]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _)
      (le_add_of_nonneg_left zero_le_one) (by norm_num)
  have hnum_le :
      -(3 / 8 : ℝ) * radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) x ^
          (((1 / 2 : ℝ) - 1 + 3 / 4) / (1 / 2)) ≤
        (-((9 / 32 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ)) - (1 / 2 : ℝ)) + -(27 / 128 : ℝ) +
          -(45 / 256 : ℝ) + -(9 / 128 : ℝ) := by
    linarith only [hVx_rpow, hx14]
  exact hnum_le.trans (add_le_add (add_le_add (add_le_add hdr_ge hball_num) hbig_num) hlarge_num)

/-- **Cone-dependent rate constant counterexample**:
On $\mathbb{R}^3$ with $p = 1/2$, $\lambda = 1/2$, $\alpha = 7/4$, $\beta = 3/4$,
$\zeta_0 = 199/200$, and $\eta = 1/2$, `radialNegDrift η` and
`skewConeAlphaStableKernel 3 α β ζ₀` satisfy `IsLevyMeasure`, `V ∈ levyTypeDomain`,
`HasBoundedContSymbol`, `HasVanishingLargeScaleSymbol`, and `IsGeneratorLyapunov` with some
rate $u \mapsto K u^{(p - 1 + \beta) / p}$ ($K > 0$), yet the narrow cone aperture makes
`negConeVolRatio 3 ζ₀ * (unitSphereArea 3 / (α - 1)) < 1 / 2`, so `IsGeneratorLyapunov` fails
for the cone-independent rate constant $p \zeta_0$ for every compact set $K_{\mathrm{set}}$
and constant $C$. -/
theorem erratum_skewCone_rate_constant_counterexample :
    let d : ℕ := 3
    let α : ℝ := 7 / 4
    let β : ℝ := 3 / 4
    let ζ₀ : ℝ := 199 / 200
    let η : ℝ := 1 / 2
    let p : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff d p)
    (∀ x, IsLevyMeasure (skewConeAlphaStableKernel d α β ζ₀ x)) ∧
    V ∈ levyTypeDomain (skewConeAlphaStableKernel d α β ζ₀) ∧
    HasBoundedContSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) ∧
    HasVanishingLargeScaleSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) ∧
    (∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀))
        V (fun u : ℝ ↦ K * u ^ ((p - 1 + β) / p)) K_set C) ∧
    (∀ (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      ¬ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀))
        V (fun u : ℝ ↦ (p * ζ₀) * u ^ ((p - 1 + β) / p)) K_set C) := by
  dsimp only
  have hd : 0 < 3 := by norm_num
  have hφ : IsRadialCutoff (1 / 2) (canonicalRadialCutoff 3 (1 / 2)) :=
    isRadialCutoff_canonicalRadialCutoff (by norm_num)
  refine ⟨isLevyMeasure_skewConeAlphaStableKernel hd (by norm_num) (by norm_num) (3 / 4)
      (199 / 200),
    mem_levyTypeDomain_skewConeAlphaStableKernel hd (by norm_num) (by norm_num) (by norm_num)
      (3 / 4) (199 / 200) hφ,
    hasBoundedContSymbol_skewConeAlphaStableKernel hd (by norm_num) (by norm_num) (3 / 4)
      (by norm_num) (by norm_num) (by norm_num),
    hasVanishingLargeScaleSymbol_skewConeAlphaStableKernel hd (by norm_num) (by norm_num)
      (by norm_num) (199 / 200) (by norm_num) (by norm_num),
    exists_isGeneratorLyapunov_skewCone_gt_one hd (by norm_num) (by norm_num) (lam := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ,
    not_isGeneratorLyapunov_of_eventually_mul_le hd _
      (tendsto_radialPowerLyapunov_cobounded (by norm_num) hφ.2.2.1)
      (m := -(3 / 8 : ℝ)) (by norm_num) (by norm_num)
      eventually_skewCone_three_levyTypeOp_ge⟩

end AlphaStableRateCounterexamples

end Papers.arxiv_2509_19177
