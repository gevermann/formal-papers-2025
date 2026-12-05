module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Osmar R. Severiano, "Dynamics
   for affine composition operators on weighted Bergman space of a half plane",
   arXiv:2506.15822, https://arxiv.org/abs/2506.15822v1, DOI:
   https://doi.org/10.1007/s00574-025-00491-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15822.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TFAE

/-!
# Linear Dynamics, Expansivity, Shadowing, and Absolute Cesàro Boundedness

This module formalizes the dynamical properties of affine composition operators `C_{a w + b}` on
`Complex.HalfPlaneWeightedBergmanSpace α` (`α > -1`) from Artur Blois and Osmar R. Severiano,
*Dynamics for affine composition operators on weighted Bergman space of a half plane*
(`arXiv:2506.15822v1`), Sections 3:

* Lemma 3.2 (`exists_lower_bound_affineCompOp_pow`): exponential lower bound for `‖C_φ^n f‖`
  when `0 < a < 1`.
* Proposition 3.3 (`not_isIrregularVector_affineCompOp`) and Corollary 3.4
  (`not_isLiYorkeChaotic_affineCompOp`): absence of irregular vectors and Li–Yorke chaos.
* Proposition 3.5 (`isUniformlyExpansive_affineCompEquiv_tfae`): characterization of expansivity
  and uniform expansivity when `b.re = 0`.
* Proposition 3.6 (`not_prop36_literal`, `not_isUniformlyPositivelyExpansive_of_re_pos`,
  `isPositivelyExpansive_and_not_uniformly_of_lt_one_re_pos`,
  `isPositivelyExpansive_affineCompOp_iff`, `isUniformlyPositivelyExpansive_affineCompOp_iff`):
  disproof of the literal `(iii) ⇒ (i)` claim when `b.re > 0`, non-vacuity witness, and sharp
  iff characterizations.
* Lemma 3.8 (`not_hasPositiveShadowing_of_fixed_point`) and Theorem 3.9
  (`hasPositiveShadowing_affineCompOp_iff`): direct characterization of the positive shadowing
  property.
* Proposition 3.10 (`isAbsolutelyCesaroBounded_affineCompOp_iff`): characterization of absolute
  Cesàro boundedness.
-/

namespace Papers.arxiv_2506_15822

open scoped ComplexConjugate InnerProductSpace ENNReal Topology
open Complex MeasureTheory Filter Set

noncomputable section

public section

/-! ### Private Helpers -/

private lemma convex_openRightHalfPlane : Convex ℝ Complex.openRightHalfPlane := by
  intro x hx y hy a b ha hb hab
  simp only [Complex.mem_openRightHalfPlane_iff, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · nlinarith

private lemma isPreconnected_openRightHalfPlane : IsPreconnected Complex.openRightHalfPlane :=
  convex_openRightHalfPlane.isPreconnected

private lemma rpow_neg_half_mul_nat {a α : ℝ} (ha : 0 < a) (n : ℕ) :
    a ^ (-((α + 2) / 2) * (n : ℝ)) = (a ^ (-((α + 2) / 2))) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]

private lemma rpow_half_mul_nat {a α : ℝ} (ha : 0 < a) (n : ℕ) :
    a ^ (((α + 2) / 2) * (n : ℝ)) = (a ^ ((α + 2) / 2)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]

private lemma one_lt_rpow_neg_half {α a : ℝ} (hα : -1 < α) (ha0 : 0 < a) (ha1 : a < 1) :
    1 < a ^ (-((α + 2) / 2)) := by
  have hexp : -((α + 2) / 2) < 0 := by linarith
  have h1 : a ^ (-((α + 2) / 2)) = (a⁻¹) ^ ((α + 2) / 2) := by
    rw [Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le]
  rw [h1]
  exact Real.one_lt_rpow (one_lt_inv_iff₀.mpr ⟨ha0, ha1⟩) (by linarith)

private lemma rpow_neg_half_lt_one {α a : ℝ} (hα : -1 < α) (ha : 1 < a) :
    a ^ (-((α + 2) / 2)) < 1 := by
  have h1 : a ^ (-((α + 2) / 2)) = (a ^ ((α + 2) / 2))⁻¹ := by
    rw [Real.rpow_neg (by linarith)]
  rw [h1]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow ha (by linarith))

private lemma rpow_neg_half_le_one {α a : ℝ} (hα : -1 < α) (ha : 1 ≤ a) :
    a ^ (-((α + 2) / 2)) ≤ 1 := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · simp
  · exact (rpow_neg_half_lt_one hα hlt).le

private lemma one_lt_rpow_half {α a : ℝ} (hα : -1 < α) (ha : 1 < a) :
    1 < a ^ ((α + 2) / 2) :=
  Real.one_lt_rpow ha (by linarith)

private lemma rpow_half_lt_one {α a : ℝ} (hα : -1 < α) (ha0 : 0 < a) (ha1 : a < 1) :
    a ^ ((α + 2) / 2) < 1 :=
  Real.rpow_lt_one ha0.le ha1 (by linarith)

private lemma exists_unit_bergman {α : ℝ} (hα : -1 < α) :
    ∃ f : Complex.HalfPlaneWeightedBergmanSpace α, ‖f‖ = 1 := by
  let k := Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel hα ⟨1, by simp⟩
  have hk : k ≠ 0 := Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel_ne_zero hα ⟨1, by simp⟩
  have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  refine ⟨(‖k‖⁻¹ : ℝ) • k, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']

private lemma norm_sq_Lp_eq_integral' {μ : Measure ℝ} (F : Lp ℂ 2 μ) :
    ‖F‖ ^ 2 = ∫ t, ‖(F : ℝ → ℂ) t‖ ^ 2 ∂μ := by
  have hre : ‖F‖ ^ 2 = RCLike.re ⟪F, F⟫_ℂ := InnerProductSpace.norm_sq_eq_re_inner F
  rw [hre, L2.inner_def]
  have hint : Integrable (fun t : ℝ ↦ ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ) μ :=
    L2.integrable_inner F F
  rw [show RCLike.re (∫ t, ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ ∂μ) =
      Complex.reCLM (∫ t, ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ ∂μ) from rfl,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change RCLike.re ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ = ‖(F : ℝ → ℂ) t‖ ^ 2
  exact (InnerProductSpace.norm_sq_eq_re_inner ((F : ℝ → ℂ) t)).symm

private lemma bergmanLaplaceMeasure_Ioo_pos_and_lt_top {α r s : ℝ} (hα : -1 < α)
    (hr : 0 < r) (hrs : r < s) :
    0 < Complex.bergmanLaplaceMeasure α (Ioo r s) ∧
      Complex.bergmanLaplaceMeasure α (Ioo r s) < ⊤ := by
  have hsub : Ioo r s ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans hr ht.1
  have hvol_pos : 0 < volume (Ioo r s) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hrs)
  have hvol_lt_top : volume (Ioo r s) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have hmin_pos : 0 < Real.Gamma (α + 1) / (2 ^ α * s ^ (α + 1)) :=
    div_pos hG (mul_pos h2 (Real.rpow_pos_of_pos (lt_trans hr hrs) (α + 1)))
  have hmax_pos : 0 < Real.Gamma (α + 1) / (2 ^ α * r ^ (α + 1)) :=
    div_pos hG (mul_pos h2 (Real.rpow_pos_of_pos hr (α + 1)))
  have heq : Complex.bergmanLaplaceMeasure α (Ioo r s) =
      ∫⁻ t in Ioo r s, ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) := by
    rw [Complex.bergmanLaplaceMeasure_def, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub]
  constructor
  · rw [heq]
    have hle : ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * s ^ (α + 1))) * volume (Ioo r s) ≤
        ∫⁻ t in Ioo r s, ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : t ^ (α + 1) ≤ s ^ (α + 1) :=
        Real.rpow_le_rpow (lt_trans hr ht.1).le ht.2.le (by linarith)
      exact div_le_div_of_nonneg_left hG.le
        (mul_pos h2 (Real.rpow_pos_of_pos (lt_trans hr ht.1) (α + 1)))
        (mul_le_mul_of_nonneg_left hpow h2.le)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hmin_pos).ne' hvol_pos.ne') hle
  · rw [heq]
    have hle : ∫⁻ t in Ioo r s, ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) ≤
        ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * r ^ (α + 1))) * volume (Ioo r s) := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : r ^ (α + 1) ≤ t ^ (α + 1) :=
        Real.rpow_le_rpow hr.le ht.1.le (by linarith)
      exact div_le_div_of_nonneg_left hG.le
        (mul_pos h2 (Real.rpow_pos_of_pos hr (α + 1)))
        (mul_le_mul_of_nonneg_left hpow h2.le)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt_top)

private lemma exists_unit_Lp_supported_Ioo {α r s : ℝ} (hα : -1 < α) (hr : 0 < r) (hrs : r < s) :
    ∃ F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α),
      ‖F‖ = 1 ∧ ∀ᵐ t ∂Complex.bergmanLaplaceMeasure α, t ∉ Ioo r s → (F : ℝ → ℂ) t = 0 := by
  have ⟨hpos, hlt⟩ := bergmanLaplaceMeasure_Ioo_pos_and_lt_top hα hr hrs
  let g : ℝ → ℂ := (Ioo r s).indicator (fun _ ↦ (1 : ℂ))
  have hmeas : AEStronglyMeasurable g (Complex.bergmanLaplaceMeasure α) :=
    (aestronglyMeasurable_const.indicator measurableSet_Ioo)
  have hmem : MemLp g 2 (Complex.bergmanLaplaceMeasure α) := by
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hsq : (fun t : ℝ ↦ ‖g t‖ ^ 2) = (Ioo r s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      by_cases ht : t ∈ Ioo r s <;> simp [g, ht]
    rw [hsq, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const hlt.ne
  let G : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) := hmem.toLp g
  have hGnorm_sq : ‖G‖ ^ 2 = (Complex.bergmanLaplaceMeasure α (Ioo r s)).toReal := by
    rw [norm_sq_Lp_eq_integral']
    have hcongr : ∫ t, ‖(G : ℝ → ℂ) t‖ ^ 2 ∂Complex.bergmanLaplaceMeasure α =
        ∫ t, (Ioo r s).indicator (1 : ℝ → ℝ) t ∂Complex.bergmanLaplaceMeasure α := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with t ht
      rw [ht]
      by_cases hmemt : t ∈ Ioo r s <;> simp [g, hmemt]
    rw [hcongr, integral_indicator_one measurableSet_Ioo, Measure.real]
  have hGpos : 0 < ‖G‖ := by
    have hsqpos : 0 < ‖G‖ ^ 2 := by
      rw [hGnorm_sq]
      exact ENNReal.toReal_pos hpos.ne' hlt.ne
    exact lt_of_le_of_ne (norm_nonneg G) fun h ↦ by rw [← h] at hsqpos; norm_num at hsqpos
  let F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) := (‖G‖⁻¹ : ℝ) • G
  refine ⟨F, ?_, ?_⟩
  · simp only [F, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le),
      inv_mul_cancel₀ hGpos.ne']
  · filter_upwards [Lp.coeFn_smul (‖G‖⁻¹ : ℝ) G, hmem.coeFn_toLp] with t ht1 ht2 hnot
    rw [ht1, Pi.smul_apply, ht2]
    simp only [g, Set.indicator_of_notMem hnot, smul_zero]

private lemma one_add_pow_ge_quad {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    1 + (n : ℝ) * t + ((n : ℝ) * ((n : ℝ) - 1) / 2) * t ^ 2 ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        push_cast
        nlinarith
    have hmul : (1 + t) * (1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2) ≤
        (1 + t) ^ (k + 1) := by
      rw [pow_succ' (1 + t) k]
      exact mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + t)
    have ht3 : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 3 :=
      mul_nonneg (div_nonneg hk (by norm_num)) (pow_nonneg ht 3)
    push_cast
    nlinarith

/-! ### Section 1: Lemma 3.2 (Lower Estimates) -/

/-- Lemma 3.2 (`\label{lower estimates}`, `main.tex:272-298`): for `0 < a < 1` and `b.re ≥ 0`,
every `f ∈ HalfPlaneWeightedBergmanSpace α` satisfies an eventual exponential lower bound
`δ * a ^ (-((α + 2) / 2) * n) * ‖f‖ ≤ ‖(C_φ ^ n) f‖` for some `δ > 0`. -/
theorem exists_lower_bound_affineCompOp_pow {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b.re) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        δ * a ^ (-((α + 2) / 2) * (n : ℝ)) * ‖f‖ ≤ ‖((affineCompOp hα ha0 hb) ^ n) f‖ := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨1, one_pos, Eventually.of_forall fun n ↦ by simp⟩
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let g : Complex.HalfPlaneWeightedBergmanSpace α := (‖f‖⁻¹ : ℝ) • f
  have hgnorm : ‖g‖ = 1 := by
    simp only [g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
      inv_mul_cancel₀ hfnorm.ne']
  have hgne : g ≠ 0 := by
    intro hg0
    rw [hg0, norm_zero] at hgnorm
    norm_num at hgnorm
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let c : ℂ := (((1 - a)⁻¹ : ℝ) : ℂ) * b
  have hcre : 0 ≤ c.re := by
    simp only [c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr h1a.le) hb
  have hex_z0 : ∃ z₀ : ℂ, z₀ ∈ Complex.openRightHalfPlane ∧ g (z₀ + c) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    let z₁ : ℂ := c + 1
    have hz₁ : z₁ ∈ Complex.openRightHalfPlane := by
      simp only [z₁, Complex.mem_openRightHalfPlane_iff, Complex.add_re, Complex.one_re]
      linarith
    let U : Set ℂ := {w : ℂ | c.re < w.re}
    have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hz₁U : z₁ ∈ U := by
      simp only [U, z₁, mem_ofPred_eq, Complex.add_re, Complex.one_re]
      linarith
    have hev : (g : ℂ → ℂ) =ᶠ[𝓝 z₁] 0 := by
      refine Filter.eventually_of_mem (hUopen.mem_nhds hz₁U) fun w hw ↦ ?_
      have hwc : w - c ∈ Complex.openRightHalfPlane := by
        simp only [Complex.mem_openRightHalfPlane_iff, Complex.sub_re]
        exact sub_pos.mpr hw
      have h0 := hnone (w - c) hwc
      rwa [sub_add_cancel] at h0
    have hzero := g.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_openRightHalfPlane hz₁ hev
    exact hgne (Complex.HalfPlaneWeightedBergmanSpace.ext fun w hw ↦ hzero hw)
  obtain ⟨z₀, hz₀, hgz₀⟩ := hex_z0
  let u₀ : Complex.openRightHalfPlane := ⟨z₀, hz₀⟩
  let k : Complex.HalfPlaneWeightedBergmanSpace α :=
    Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel hα u₀
  have hknorm : 0 < ‖k‖ :=
    norm_pos_iff.mpr (Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel_ne_zero hα u₀)
  have hgz₀_pos : 0 < ‖g (z₀ + c)‖ := norm_pos_iff.mpr hgz₀
  let δ : ℝ := ‖g (z₀ + c)‖ / (2 * ‖k‖)
  have hδ : 0 < δ := div_pos hgz₀_pos (mul_pos two_pos hknorm)
  have hz₀c : z₀ + c ∈ Complex.openRightHalfPlane := by
    simp only [Complex.mem_openRightHalfPlane_iff, Complex.add_re] at hz₀ ⊢
    linarith
  have hshift_tendsto :
      Tendsto (fun n : ℕ ↦ z₀ + affineIterateShift a b n) atTop (𝓝 (z₀ + c)) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
    have hratio : Tendsto (fun n : ℕ ↦ (1 - a ^ n) / (1 - a)) atTop (𝓝 (1 - a)⁻¹) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - a ^ n) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hpow0
      simpa [sub_zero, one_div] using hsub.div_const (1 - a)
    have hshift : Tendsto (fun n : ℕ ↦ affineIterateShift a b n) atTop (𝓝 c) := by
      have heq : (fun n : ℕ ↦ affineIterateShift a b n) =
          fun n : ℕ ↦ (((1 - a ^ n) / (1 - a) : ℝ) : ℂ) * b := by
        ext n
        rw [affineIterateShift_def, ite_eq_right]
        intro h
        exact absurd h ha1.ne
      rw [heq]
      exact (Complex.continuous_ofReal.tendsto _ |>.comp hratio).mul tendsto_const_nhds
    exact tendsto_const_nhds.add hshift
  have hcont_at : ContinuousAt (fun w : ℂ ↦ ‖g w‖) (z₀ + c) :=
    (g.continuousOn.continuousAt (Complex.isOpen_openRightHalfPlane.mem_nhds hz₀c)).norm
  have hev_g : ∀ᶠ n : ℕ in atTop, ‖g (z₀ + c)‖ / 2 ≤ ‖g (z₀ + affineIterateShift a b n)‖ := by
    have hmem : Set.Ici (‖g (z₀ + c)‖ / 2) ∈ 𝓝 ‖g (z₀ + c)‖ :=
      Ici_mem_nhds (half_lt_self hgz₀_pos)
    exact (hcont_at.tendsto.comp hshift_tendsto).eventually hmem
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev_g] with n hn
  have hfactor : ((affineCompOp hα ha0 hb) ^ n) g =
      affineCompOp hα (pow_pos ha0 n) (by simp : (0 : ℝ) ≤ (0 : ℂ).re)
        (affineCompOp hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g) := by
    ext w hw
    rw [affineCompOp_pow,
      affineCompOp_apply hα (pow_pos ha0 n) (affineIterateShift_re_nonneg ha0 hb n) g hw,
      affineCompOp_apply hα (pow_pos ha0 n) (by simp) _ hw,
      affineCompOp_apply hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g
        (mapsTo_affineSymbol (pow_pos ha0 n) (by simp) hw)]
    simp only [affineSymbol_apply, add_zero, Complex.ofReal_one, one_mul]
  have hnorm_g : ‖((affineCompOp hα ha0 hb) ^ n) g‖ =
      a ^ (-((α + 2) / 2) * (n : ℝ)) *
        ‖affineCompOp hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g‖ := by
    rw [hfactor, norm_affineCompOp_of_re_eq_zero hα (pow_pos ha0 n) (by simp) rfl]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le, mul_comm]
  have hcs : ‖g (z₀ + affineIterateShift a b n)‖ ≤
      ‖k‖ * ‖affineCompOp hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g‖ := by
    have heval : ⟪k, affineCompOp hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g⟫_ℂ =
        g (z₀ + affineIterateShift a b n) := by
      rw [Complex.HalfPlaneWeightedBergmanSpace.inner_reproducingKernel,
        affineCompOp_apply hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g hz₀]
      simp
    rw [← heval]
    exact norm_inner_le_norm k _
  have hψ_lower : δ ≤ ‖affineCompOp hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g‖ := by
    have h1 : ‖g (z₀ + c)‖ / 2 ≤
        ‖k‖ * ‖affineCompOp hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g‖ :=
      hn.trans hcs
    have h2 : δ = (‖g (z₀ + c)‖ / 2) / ‖k‖ := by
      dsimp only [δ]
      ring
    rw [h2, div_le_iff₀ hknorm]
    linarith
  have hfg : f = (‖f‖ : ℝ) • g := by
    simp only [g, smul_smul, mul_inv_cancel₀ hfnorm.ne', one_smul]
  have hnorm_f : ‖((affineCompOp hα ha0 hb) ^ n) f‖ =
      ‖f‖ * ‖((affineCompOp hα ha0 hb) ^ n) g‖ := by
    conv_lhs => rw [hfg]
    rw [ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_of_nonneg hfnorm.le]
  rw [hnorm_f, hnorm_g]
  have hpow_nn : 0 ≤ a ^ (-((α + 2) / 2) * (n : ℝ)) := Real.rpow_nonneg ha0.le _
  have hstep : δ * a ^ (-((α + 2) / 2) * (n : ℝ)) ≤
      a ^ (-((α + 2) / 2) * (n : ℝ)) *
        ‖affineCompOp hα zero_lt_one (affineIterateShift_re_nonneg ha0 hb n) g‖ := by
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left hψ_lower hpow_nn
  have hstep2 := mul_le_mul_of_nonneg_right hstep hfnorm.le
  linarith

/-! ### Section 2: Proposition 3.3 and Corollary 3.4 (No Irregular Vectors / Li–Yorke Chaos) -/

/-- Proposition 3.3 (`main.tex:300-304`): for `a > 0` and `b.re ≥ 0`, no vector in
`HalfPlaneWeightedBergmanSpace α` is irregular for `affineCompOp hα ha hb`. -/
theorem not_isIrregularVector_affineCompOp {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ¬ IsIrregularVector (affineCompOp hα ha hb) f := by
  intro hirr
  rw [isIrregularVector_iff_frequently] at hirr
  rcases le_or_gt 1 a with ha1 | ha1
  · have hbound : ∀ n : ℕ, ‖((affineCompOp hα ha hb) ^ n) f‖ ≤ ‖f‖ := by
      intro n
      have hle := norm_affineCompOp_pow_le hα ha hb n f
      rw [rpow_neg_half_mul_nat ha n] at hle
      have hc : (a ^ (-((α + 2) / 2))) ^ n ≤ 1 :=
        pow_le_one₀ (Real.rpow_nonneg ha.le _) (rpow_neg_half_le_one hα ha1)
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg f) hc)
    obtain ⟨n, hn⟩ := (hirr.2 ‖f‖).exists
    exact not_lt_of_ge (hbound n) hn
  · by_cases hf : f = 0
    · subst hf
      obtain ⟨n, hn⟩ := (hirr.2 0).exists
      simp at hn
    · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
      obtain ⟨δ, hδ, hev⟩ := exists_lower_bound_affineCompOp_pow hα ha ha1 hb f
      have hc : 1 < a ^ (-((α + 2) / 2)) := one_lt_rpow_neg_half hα ha ha1
      have htend : Tendsto (fun n : ℕ ↦ (a ^ (-((α + 2) / 2))) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hc
      have hev_big : ∀ᶠ n : ℕ in atTop, 2 / (δ * ‖f‖) ≤ (a ^ (-((α + 2) / 2))) ^ n :=
        htend.eventually_ge_atTop (2 / (δ * ‖f‖))
      have hev_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ ‖((affineCompOp hα ha hb) ^ n) f‖ := by
        filter_upwards [hev, hev_big] with n hn hbig
        rw [rpow_neg_half_mul_nat ha n] at hn
        have hmul : 2 ≤ δ * (a ^ (-((α + 2) / 2))) ^ n * ‖f‖ := by
          have h1 := (div_le_iff₀ (mul_pos hδ hfnorm)).mp hbig
          linarith
        exact hmul.trans hn
      have hnot : ¬ (∃ᶠ n in atTop, ‖((affineCompOp hα ha hb) ^ n) f‖ < 2) := by
        rw [Filter.not_frequently]
        exact hev_ge2.mono fun n hn ↦ not_lt_of_ge hn
      exact hnot (hirr.1 2 two_pos)

/-- Corollary 3.4 (`main.tex:306-308`): for `a > 0` and `b.re ≥ 0`, `affineCompOp hα ha hb`
is not Li–Yorke chaotic. -/
theorem not_isLiYorkeChaotic_affineCompOp {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    ¬ IsLiYorkeChaotic (affineCompOp hα ha hb) := by
  rw [isLiYorkeChaotic_iff]
  rintro ⟨f, hf⟩
  exact not_isIrregularVector_affineCompOp hα ha hb f hf

/-! ### Section 3: Proposition 3.5 (Expansivity for `b.re = 0`) -/

private lemma affineCompEquiv_pow_apply {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb0 : b.re = 0) (n : ℕ) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ((affineCompEquiv hα ha hb0) ^ n) f = ((affineCompOp hα ha hb0.ge) ^ n) f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change (affineCompEquiv hα ha hb0) (((affineCompEquiv hα ha hb0) ^ k) f) = _
    rw [ih, ← affineCompEquiv_toContinuousLinearMap hα ha hb0]
    rfl

private lemma norm_affineCompEquiv_zpow_of_eq_one {α : ℝ} (hα : -1 < α) {b : ℂ} (hb0 : b.re = 0)
    (z : ℤ) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ‖((affineCompEquiv hα zero_lt_one hb0) ^ z) f‖ = ‖f‖ := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, affineCompEquiv_pow_apply,
      norm_affineCompOp_pow_of_re_eq_zero hα zero_lt_one hb0.ge hb0 n f]
    simp
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    change ‖((affineCompEquiv hα zero_lt_one hb0).symm ^ (n + 1)) f‖ = ‖f‖
    rw [norm_affineCompEquiv_symm_pow hα zero_lt_one hb0 (n + 1) f]
    simp

/-- Proposition 3.5 (`\label{uniformly expansive}`, `main.tex:311-326`): for `a > 0` and
`b.re = 0`, uniform expansivity of `affineCompEquiv hα ha hb0`, expansivity, and `a ≠ 1` are
equivalent. -/
theorem isUniformlyExpansive_affineCompEquiv_tfae {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb0 : b.re = 0) :
    List.TFAE
      [IsUniformlyExpansive (affineCompEquiv hα ha hb0),
       IsExpansive (affineCompEquiv hα ha hb0),
       a ≠ 1] := by
  tfae_have 1 → 2 := IsUniformlyExpansive.isExpansive
  tfae_have 2 → 3 := by
    intro hexp ha1
    subst ha1
    rw [isExpansive_iff] at hexp
    obtain ⟨f, hf⟩ := exists_unit_bergman hα
    obtain ⟨z, hz⟩ := hexp f hf
    rw [norm_affineCompEquiv_zpow_of_eq_one hα hb0 z f, hf] at hz
    norm_num at hz
  tfae_have 3 → 1 := by
    intro hne
    rw [isUniformlyExpansive_iff]
    rcases lt_or_gt_of_ne hne with ha1 | ha1
    · have hc : 1 < a ^ (-((α + 2) / 2)) := one_lt_rpow_neg_half hα ha ha1
      have htend : Tendsto (fun n : ℕ ↦ (a ^ (-((α + 2) / 2))) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hc
      obtain ⟨n, hn1, hge⟩ :=
        ((Filter.eventually_ge_atTop (1 : ℕ)).and (htend.eventually_ge_atTop 2)).exists
      refine ⟨n, hn1, fun f hf ↦ Or.inl ?_⟩
      rw [affineCompEquiv_pow_apply,
        norm_affineCompOp_pow_of_re_eq_zero hα ha hb0.ge hb0 n f,
        rpow_neg_half_mul_nat ha n, hf, mul_one]
      exact hge
    · have hc : 1 < a ^ ((α + 2) / 2) := one_lt_rpow_half hα ha1
      have htend : Tendsto (fun n : ℕ ↦ (a ^ ((α + 2) / 2)) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hc
      obtain ⟨n, hn1, hge⟩ :=
        ((Filter.eventually_ge_atTop (1 : ℕ)).and (htend.eventually_ge_atTop 2)).exists
      refine ⟨n, hn1, fun f hf ↦ Or.inr ?_⟩
      rw [norm_affineCompEquiv_symm_pow hα ha hb0 n f, rpow_half_mul_nat ha n, hf, mul_one]
      exact hge
  tfae_finish

/-! ### Section 4: Proposition 3.6 (Refutation of Literal Statement and Sharp Repairs) -/

/-- Non-vacuity witness for the standing hypotheses of Proposition 3.6 together with the
counterexample regime `a ∈ (0, 1)` and `b.re > 0`. -/
theorem exists_prop36_standing_hypotheses :
    ∃ (α a : ℝ) (b : ℂ), -1 < α ∧ 0 < a ∧ 0 ≤ b.re ∧ a ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < b.re :=
  ⟨0, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Whenever `b.re > 0`, `affineCompOp hα ha hb.le` is never uniformly positively expansive,
refuting the literal `(iii) ⇒ (i)` claim of Proposition 3.6 (`main.tex:329-339`). -/
theorem not_isUniformlyPositivelyExpansive_of_re_pos {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 < b.re) :
    ¬ IsUniformlyPositivelyExpansive (affineCompOp hα ha hb.le) := by
  rw [isUniformlyPositivelyExpansive_iff]
  rintro ⟨n, hn, hbound⟩
  let bn : ℂ := affineIterateShift a b n
  have hbn : 0 < bn.re := affineIterateShift_re_pos ha hb hn
  let C : ℝ := (a ^ n) ^ (-(α + 2))
  have hCpos : 0 < C := Real.rpow_pos_of_pos (pow_pos ha n) (-(α + 2))
  let R : ℝ := max 1 ((Real.log C + 1) / (2 * bn.re))
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCR : C * Real.exp (-2 * bn.re * R) < 1 := by
    have h1 : (Real.log C + 1) / (2 * bn.re) ≤ R := le_max_right _ _
    have h2 : Real.log C + 1 ≤ 2 * bn.re * R := by
      have hmul := (div_le_iff₀ (mul_pos two_pos hbn)).mp h1
      linarith
    have h3 : -2 * bn.re * R < -Real.log C := by linarith
    have hexp : Real.exp (-2 * bn.re * R) < C⁻¹ := by
      rw [← Real.exp_log hCpos, ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr h3
    calc C * Real.exp (-2 * bn.re * R) < C * C⁻¹ := mul_lt_mul_of_pos_left hexp hCpos
      _ = 1 := mul_inv_cancel₀ hCpos.ne'
  obtain ⟨F, hFnorm, hFsupp⟩ := exists_unit_Lp_supported_Ioo hα hRpos (lt_add_one R)
  let f : Complex.HalfPlaneWeightedBergmanSpace α :=
    Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F
  have hfnorm : ‖f‖ = 1 := by
    rw [show ‖f‖ = ‖F‖ from (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).norm_map F,
      hFnorm]
  have hge2 : 2 ≤ ‖((affineCompOp hα ha hb.le) ^ n) f‖ := hbound f hfnorm
  have hsq_eq : ‖((affineCompOp hα ha hb.le) ^ n) f‖ ^ 2 =
      C * ∫ t, Real.exp (-2 * bn.re * t) * ‖(F : ℝ → ℂ) t‖ ^ 2
        ∂Complex.bergmanLaplaceMeasure α := by
    rw [affineCompOp_pow, norm_affineCompOp_sq_eq_integral]
  have hFsq : Integrable (fun t : ℝ ↦ ‖(F : ℝ → ℂ) t‖ ^ 2) (Complex.bergmanLaplaceMeasure α) :=
    (Lp.memLp F).norm.integrable_sq
  have hint_exp : Integrable
      (fun t : ℝ ↦ Real.exp (-2 * bn.re * t) * ‖(F : ℝ → ℂ) t‖ ^ 2)
      (Complex.bergmanLaplaceMeasure α) := by
    refine hFsq.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((Lp.aestronglyMeasurable F).norm.pow 2)) ?_
    filter_upwards [Complex.ae_pos_bergmanLaplaceMeasure α] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hint_le : ∫ t, Real.exp (-2 * bn.re * t) * ‖(F : ℝ → ℂ) t‖ ^ 2
        ∂Complex.bergmanLaplaceMeasure α ≤
      Real.exp (-2 * bn.re * R) * ‖F‖ ^ 2 := by
    rw [norm_sq_Lp_eq_integral', ← integral_const_mul]
    refine integral_mono_ae hint_exp (hFsq.const_mul _) ?_
    filter_upwards [hFsupp] with t ht
    by_cases hmem : t ∈ Ioo R (R + 1)
    · have hexp_le : Real.exp (-2 * bn.re * t) ≤ Real.exp (-2 * bn.re * R) :=
        Real.exp_le_exp.mpr (by nlinarith [hmem.1])
      exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
    · simp [ht hmem]
  have hsq_lt : ‖((affineCompOp hα ha hb.le) ^ n) f‖ ^ 2 < 1 := by
    rw [hsq_eq]
    calc C * ∫ t, Real.exp (-2 * bn.re * t) * ‖(F : ℝ → ℂ) t‖ ^ 2
          ∂Complex.bergmanLaplaceMeasure α
        ≤ C * (Real.exp (-2 * bn.re * R) * ‖F‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le hCpos.le
      _ = C * Real.exp (-2 * bn.re * R) := by rw [hFnorm]; ring
      _ < 1 := hCR
  nlinarith

/-- Disproof of the literal statement of Proposition 3.6 (`\label{uniformly positive expansive}`,
`main.tex:329-339`): the three-way equivalence fails under the paper's standing hypotheses
`α > -1`, `a > 0`, `b.re ≥ 0`. -/
theorem not_prop36_literal :
    ¬ (∀ {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re),
      List.TFAE
        [IsUniformlyPositivelyExpansive (affineCompOp hα ha hb),
         IsPositivelyExpansive (affineCompOp hα ha hb),
         a ∈ Set.Ioo (0 : ℝ) 1]) := by
  intro hlit
  obtain ⟨α, a, b, hα, ha, hb, haIoo, hbpos⟩ := exists_prop36_standing_hypotheses
  have htfae := hlit hα ha hb
  have hunif : IsUniformlyPositivelyExpansive (affineCompOp hα ha hb) :=
    (htfae.out 3 1).mp haIoo
  exact not_isUniformlyPositivelyExpansive_of_re_pos hα ha hbpos hunif

/-- Sharp repair of Proposition 3.6 `(ii) ↔ (iii)`: `affineCompOp hα ha hb` is positively
expansive if and only if `a ∈ (0, 1)`. -/
theorem isPositivelyExpansive_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    IsPositivelyExpansive (affineCompOp hα ha hb) ↔ a ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [isPositivelyExpansive_iff]
  constructor
  · intro hexp
    refine ⟨ha, ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨f, hf⟩ := exists_unit_bergman hα
    obtain ⟨n, _, hge2⟩ := hexp f hf
    have hupper := norm_affineCompOp_pow_le hα ha hb n f
    rw [rpow_neg_half_mul_nat ha n, hf, mul_one] at hupper
    have hc : (a ^ (-((α + 2) / 2))) ^ n ≤ 1 :=
      pow_le_one₀ (Real.rpow_nonneg ha.le _) (rpow_neg_half_le_one hα hle)
    linarith
  · rintro ⟨_, ha1⟩ f hf
    obtain ⟨δ, hδ, hev⟩ := exists_lower_bound_affineCompOp_pow hα ha ha1 hb f
    have hc : 1 < a ^ (-((α + 2) / 2)) := one_lt_rpow_neg_half hα ha ha1
    have htend : Tendsto (fun n : ℕ ↦ (a ^ (-((α + 2) / 2))) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hc
    have hev_big := htend.eventually_ge_atTop (2 / δ)
    obtain ⟨n, hn1, hn_low, hn_big⟩ :=
      ((Filter.eventually_ge_atTop (1 : ℕ)).and (hev.and hev_big)).exists
    refine ⟨n, hn1, ?_⟩
    rw [rpow_neg_half_mul_nat ha n, hf, mul_one] at hn_low
    have hmul : 2 ≤ δ * (a ^ (-((α + 2) / 2))) ^ n := by
      have h1 := (div_le_iff₀ hδ).mp hn_big
      linarith
    exact hmul.trans hn_low

/-- Explicit separation of positive expansivity and uniform positive expansivity on the entire
counterexample locus `a ∈ (0, 1)` and `b.re > 0`. -/
theorem isPositivelyExpansive_and_not_uniformly_of_lt_one_re_pos {α : ℝ} (hα : -1 < α)
    {a : ℝ} {b : ℂ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b.re) :
    IsPositivelyExpansive (affineCompOp hα ha0 hb.le) ∧
      ¬ IsUniformlyPositivelyExpansive (affineCompOp hα ha0 hb.le) :=
  ⟨(isPositivelyExpansive_affineCompOp_iff hα ha0 hb.le).mpr ⟨ha0, ha1⟩,
   not_isUniformlyPositivelyExpansive_of_re_pos hα ha0 hb⟩

/-- Sharp repair of Proposition 3.6 `(i)`: `affineCompOp hα ha hb` is uniformly positively
expansive if and only if `a ∈ (0, 1)` and `b.re = 0`. -/
theorem isUniformlyPositivelyExpansive_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    IsUniformlyPositivelyExpansive (affineCompOp hα ha hb) ↔ a ∈ Set.Ioo (0 : ℝ) 1 ∧ b.re = 0 := by
  constructor
  · intro hunif
    refine ⟨(isPositivelyExpansive_affineCompOp_iff hα ha hb).mp hunif.isPositivelyExpansive, ?_⟩
    rcases eq_or_lt_of_le hb with h0 | hpos
    · exact h0.symm
    · exact False.elim (not_isUniformlyPositivelyExpansive_of_re_pos hα ha hpos hunif)
  · rintro ⟨⟨_, ha1⟩, hb0⟩
    rw [isUniformlyPositivelyExpansive_iff]
    have hc : 1 < a ^ (-((α + 2) / 2)) := one_lt_rpow_neg_half hα ha ha1
    have htend : Tendsto (fun n : ℕ ↦ (a ^ (-((α + 2) / 2))) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hc
    obtain ⟨n, hn1, hge⟩ :=
      ((Filter.eventually_ge_atTop (1 : ℕ)).and (htend.eventually_ge_atTop 2)).exists
    refine ⟨n, hn1, fun f hf ↦ ?_⟩
    rw [norm_affineCompOp_pow_of_re_eq_zero hα ha hb hb0 n f,
      rpow_neg_half_mul_nat ha n, hf, mul_one]
    exact hge

/-! ### Section 5: Lemma 3.8 and Theorem 3.9 (Positive Shadowing Property) -/

/-- Lemma 3.8 (`\label{lemma shadowing}`, `main.tex:374-375`): if a bounded composition operator
`T` on `HalfPlaneWeightedBergmanSpace α` has a symbol with a fixed point in `openRightHalfPlane`,
then `T` does not have the positive shadowing property. -/
theorem not_hasPositiveShadowing_of_fixed_point {α : ℝ} (hα : -1 < α) {φ : ℂ → ℂ}
    {T : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ] Complex.HalfPlaneWeightedBergmanSpace α}
    (hT : Complex.HalfPlaneWeightedBergmanSpace.IsCompositionOp φ T) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Complex.openRightHalfPlane) (hfix : φ w₀ = w₀) :
    ¬ HasPositiveShadowing T := by
  let u₀ : Complex.openRightHalfPlane := ⟨w₀, hw₀⟩
  let k : Complex.HalfPlaneWeightedBergmanSpace α :=
    Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel hα u₀
  have hk_ne : k ≠ 0 :=
    Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel_ne_zero hα u₀
  have hknorm : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
  have hφu₀ : φ u₀ ∈ Complex.openRightHalfPlane := by
    simpa [u₀, hfix] using hw₀
  have hadj_k : ContinuousLinearMap.adjoint T k = k := by
    have h := Complex.HalfPlaneWeightedBergmanSpace.adjoint_compOp_reproducingKernel
      hα hT u₀ hφu₀
    have hu_eq : (⟨φ u₀, hφu₀⟩ : Complex.openRightHalfPlane) = u₀ := Subtype.ext hfix
    simpa [k, hu_eq] using h
  have hinner_pow : ∀ (n : ℕ) (z : Complex.HalfPlaneWeightedBergmanSpace α),
      ⟪k, (T ^ n) z⟫_ℂ = ⟪k, z⟫_ℂ := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, hadj_k, ih]
  have hTk_ne : T k ≠ 0 := by
    intro h0
    have h1 : ⟪k, k⟫_ℂ = 0 := by
      have h := hinner_pow 1 k
      rw [pow_one, h0, inner_zero_right] at h
      exact h.symm
    exact hk_ne (inner_self_eq_zero.mp h1)
  have hTknorm : 0 < ‖T k‖ := norm_pos_iff.mpr hTk_ne
  intro hshad
  rw [hasPositiveShadowing_iff] at hshad
  obtain ⟨δ, hδ, hshadow⟩ := hshad 1 one_pos
  let y : ℕ → Complex.HalfPlaneWeightedBergmanSpace α := canonicalPseudoOrbit T δ k
  have hy : IsPositivePseudoOrbit T δ y :=
    isPositivePseudoOrbit_canonicalPseudoOrbit hδ hTk_ne
  obtain ⟨x, hx⟩ := hshadow y hy
  have hinner_y : ∀ n : ℕ,
      ⟪k, y n⟫_ℂ = (((δ / ‖T k‖) * ((n - 1 : ℕ) : ℝ) * ‖k‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    simp only [y, canonicalPseudoOrbit_def]
    rw [← algebraMap_smul ℂ (δ / ‖T k‖), inner_smul_right, inner_sum]
    have hsum : ∑ j ∈ Finset.Icc 1 (n - 1), ⟪k, (T ^ (n - j)) k⟫_ℂ =
        ∑ _j ∈ Finset.Icc 1 (n - 1), ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinner_pow (n - j) k]
      simp [Complex.ofReal_pow]
    rw [hsum, Finset.sum_const, Nat.card_Icc,
      show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul,
      show algebraMap ℝ ℂ (δ / ‖T k‖) = ((δ / ‖T k‖ : ℝ) : ℂ) from rfl]
    push_cast
    ring
  have hbound : ∀ n : ℕ,
      (δ / ‖T k‖) * ((n - 1 : ℕ) : ℝ) * ‖k‖ ^ 2 ≤ ‖k‖ + ‖⟪k, x⟫_ℂ‖ := by
    intro n
    have hcs : ‖⟪k, (T ^ n) x - y n⟫_ℂ‖ ≤ ‖k‖ := by
      calc ‖⟪k, (T ^ n) x - y n⟫_ℂ‖ ≤ ‖k‖ * ‖(T ^ n) x - y n‖ := norm_inner_le_norm k _
        _ ≤ ‖k‖ * 1 := mul_le_mul_of_nonneg_left (hx n) hknorm.le
        _ = ‖k‖ := mul_one _
    have hdiff : ⟪k, (T ^ n) x - y n⟫_ℂ = ⟪k, x⟫_ℂ - ⟪k, y n⟫_ℂ := by
      rw [inner_sub_right, hinner_pow n x]
    rw [hdiff] at hcs
    have htri : ‖⟪k, y n⟫_ℂ‖ ≤ ‖⟪k, x⟫_ℂ - ⟪k, y n⟫_ℂ‖ + ‖⟪k, x⟫_ℂ‖ := by
      calc ‖⟪k, y n⟫_ℂ‖ = ‖⟪k, x⟫_ℂ - (⟪k, x⟫_ℂ - ⟪k, y n⟫_ℂ)‖ := by ring_nf
        _ ≤ ‖⟪k, x⟫_ℂ‖ + ‖⟪k, x⟫_ℂ - ⟪k, y n⟫_ℂ‖ := norm_sub_le _ _
        _ = ‖⟪k, x⟫_ℂ - ⟪k, y n⟫_ℂ‖ + ‖⟪k, x⟫_ℂ‖ := add_comm _ _
    have hnorm_yn : ‖⟪k, y n⟫_ℂ‖ = (δ / ‖T k‖) * ((n - 1 : ℕ) : ℝ) * ‖k‖ ^ 2 := by
      rw [hinner_y n, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg hδ.le hTknorm.le)
          (Nat.cast_nonneg _)) (sq_nonneg _))]
    linarith
  have hcpos : 0 < (δ / ‖T k‖) * ‖k‖ ^ 2 :=
    mul_pos (div_pos hδ hTknorm) (sq_pos_of_pos hknorm)
  obtain ⟨m, hm⟩ := exists_nat_gt ((‖k‖ + ‖⟪k, x⟫_ℂ‖) / ((δ / ‖T k‖) * ‖k‖ ^ 2))
  have hbm := hbound (m + 1)
  rw [Nat.add_sub_cancel] at hbm
  have hlt : ‖k‖ + ‖⟪k, x⟫_ℂ‖ < (δ / ‖T k‖) * (m : ℝ) * ‖k‖ ^ 2 := by
    have h1 := (div_lt_iff₀ hcpos).mp hm
    linarith
  linarith

private lemma hasPositiveShadowing_of_opNorm_lt_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hT : ‖T‖ ≤ r) :
    HasPositiveShadowing T := by
  rw [hasPositiveShadowing_iff]
  intro ε hε
  refine ⟨(1 - r) * ε, mul_pos (sub_pos.mpr hr1) hε, fun y hy ↦ ⟨y 0, fun n ↦ ?_⟩⟩
  rw [isPositivePseudoOrbit_iff] at hy
  have hrec : ∀ k : ℕ, ‖(T ^ k) (y 0) - y k‖ ≤ (∑ j ∈ Finset.range k, r ^ j) * ((1 - r) * ε) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hsplit : (T ^ (m + 1)) (y 0) - y (m + 1) =
          T ((T ^ m) (y 0) - y m) + (T (y m) - y (m + 1)) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]
        abel
      calc ‖(T ^ (m + 1)) (y 0) - y (m + 1)‖
          ≤ ‖T ((T ^ m) (y 0) - y m)‖ + ‖T (y m) - y (m + 1)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖T‖ * ‖(T ^ m) (y 0) - y m‖ + (1 - r) * ε :=
            add_le_add (T.le_opNorm _) (hy m)
        _ ≤ r * ((∑ j ∈ Finset.range m, r ^ j) * ((1 - r) * ε)) + (1 - r) * ε := by
            gcongr
        _ = (r * (∑ j ∈ Finset.range m, r ^ j) + 1) * ((1 - r) * ε) := by ring
        _ = (∑ j ∈ Finset.range (m + 1), r ^ j) * ((1 - r) * ε) := by
            rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
            congr 1
            refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [pow_succ']
  have hgeom : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
    have hmul : (∑ j ∈ Finset.range n, r ^ j) * (r - 1) = r ^ n - 1 := geom_sum_mul r n
    have hnn : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  calc ‖(T ^ n) (y 0) - y n‖
      ≤ (∑ j ∈ Finset.range n, r ^ j) * ((1 - r) * ε) := hrec n
    _ = ((∑ j ∈ Finset.range n, r ^ j) * (1 - r)) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hgeom hε.le
    _ = ε := one_mul ε

private lemma hasPositiveShadowing_of_lt_one_re_eq_zero {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b.re) (hb0 : b.re = 0) :
    HasPositiveShadowing (affineCompOp hα ha0 hb) := by
  let T : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ] Complex.HalfPlaneWeightedBergmanSpace α :=
    affineCompOp hα ha0 hb
  let E := affineCompEquiv hα ha0 hb0
  let S : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ] Complex.HalfPlaneWeightedBergmanSpace α :=
    E.symm.toContinuousLinearMap
  have hTS : ∀ z, T (S z) = z := fun z ↦ by
    dsimp only [T, S]
    rw [← affineCompEquiv_toContinuousLinearMap hα ha0 hb0]
    exact E.apply_symm_apply z
  let r : ℝ := a ^ ((α + 2) / 2)
  have hr0 : 0 < r := Real.rpow_pos_of_pos ha0 _
  have hr1 : r < 1 := rpow_half_lt_one hα ha0 ha1
  have hS_pow_norm : ∀ (m : ℕ) (z : Complex.HalfPlaneWeightedBergmanSpace α),
      ‖(S ^ m) z‖ = r ^ m * ‖z‖ := by
    intro m z
    have hEq : (S ^ m) z = (E.symm ^ m) z := by
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        change E.symm ((S ^ k) z) = E.symm ((E.symm ^ k) z)
        rw [ih]
    rw [hEq, norm_affineCompEquiv_symm_pow hα ha0 hb0 m z, rpow_half_mul_nat ha0 m]
  rw [hasPositiveShadowing_iff]
  intro ε hε
  let δ : ℝ := (1 - r) / r * ε
  have hδ : 0 < δ := mul_pos (div_pos (sub_pos.mpr hr1) hr0) hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [isPositivePseudoOrbit_iff] at hy
  let d : ℕ → Complex.HalfPlaneWeightedBergmanSpace α := fun k ↦ y (k + 1) - T (y k)
  have hd : ∀ k, ‖d k‖ ≤ δ := fun k ↦ by
    simpa only [d, norm_sub_rev] using hy k
  have hterm_le : ∀ n m : ℕ, ‖(S ^ (m + 1)) (d (n + m))‖ ≤ (r * δ) * r ^ m := by
    intro n m
    rw [hS_pow_norm (m + 1) (d (n + m)), pow_succ']
    have := mul_le_mul_of_nonneg_left (hd (n + m)) (mul_nonneg hr0.le (pow_nonneg hr0.le m))
    linarith
  have hgeom_summable : Summable (fun m : ℕ ↦ (r * δ) * r ^ m) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left (r * δ)
  have hgeom_tsum : ∑' m : ℕ, (r * δ) * r ^ m = ε := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
    have hrne : r ≠ 0 := hr0.ne'
    have h1rne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    dsimp only [δ]
    field_simp [hrne, h1rne]
  have hs_norm_summable : ∀ n : ℕ, Summable (fun m : ℕ ↦ ‖(S ^ (m + 1)) (d (n + m))‖) := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le n) hgeom_summable
  have hs_summable : ∀ n : ℕ, Summable (fun m : ℕ ↦ (S ^ (m + 1)) (d (n + m))) := fun n ↦
    (hs_norm_summable n).of_norm
  let u : ℕ → Complex.HalfPlaneWeightedBergmanSpace α :=
    fun n ↦ ∑' m : ℕ, (S ^ (m + 1)) (d (n + m))
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ ε := fun n ↦ by
    calc ‖u n‖ ≤ ∑' m : ℕ, ‖(S ^ (m + 1)) (d (n + m))‖ :=
          norm_tsum_le_tsum_norm (hs_norm_summable n)
      _ ≤ ∑' m : ℕ, (r * δ) * r ^ m :=
          Summable.tsum_le_tsum (hterm_le n) (hs_norm_summable n) hgeom_summable
      _ = ε := hgeom_tsum
  have hu_rec : ∀ n : ℕ, T (u n) = d n + u (n + 1) := fun n ↦ by
    have hsplit := (hs_summable n).tsum_eq_zero_add
    have hshift_summable : Summable (fun m : ℕ ↦ (S ^ (m + 2)) (d (n + (m + 1)))) :=
      (summable_nat_add_iff 1).mpr (hs_summable n)
    have hmap : T (∑' m : ℕ, (S ^ (m + 2)) (d (n + (m + 1)))) =
        ∑' m : ℕ, T ((S ^ (m + 2)) (d (n + (m + 1)))) :=
      T.map_tsum hshift_summable
    have hTS_pow : ∀ m : ℕ, T ((S ^ (m + 2)) (d (n + (m + 1)))) =
        (S ^ (m + 1)) (d (n + 1 + m)) := fun m ↦ by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hTS]
      congr 2
      omega
    calc T (u n) = T ((S ^ 1) (d n) + ∑' m : ℕ, (S ^ (m + 2)) (d (n + (m + 1)))) := by
          dsimp only [u]
          rw [hsplit]
          simp
      _ = T (S (d n)) + T (∑' m : ℕ, (S ^ (m + 2)) (d (n + (m + 1)))) := by
          rw [pow_one, map_add]
      _ = d n + ∑' m : ℕ, (S ^ (m + 1)) (d (n + 1 + m)) := by
          rw [hTS, hmap]
          congr 1
          exact tsum_congr hTS_pow
      _ = d n + u (n + 1) := rfl
  refine ⟨y 0 + u 0, fun n ↦ ?_⟩
  have hdiff : ∀ k : ℕ, (T ^ k) (y 0 + u 0) - y k = u k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hEq : (T ^ m) (y 0 + u 0) = y m + u m := eq_add_of_sub_eq' ih
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hEq, map_add, hu_rec m]
      dsimp only [d]
      abel
  rw [hdiff n]
  exact hu_norm n

private lemma not_hasPositiveShadowing_of_eq_one {α : ℝ} (hα : -1 < α) {b : ℂ} (hb : 0 ≤ b.re) :
    ¬ HasPositiveShadowing (affineCompOp hα zero_lt_one hb) := by
  let T := affineCompOp hα zero_lt_one hb
  have hTnorm : ‖T‖ ≤ 1 := by
    have h := opNorm_affineCompOp_le hα zero_lt_one hb
    simpa using h
  intro hshad
  rw [hasPositiveShadowing_iff] at hshad
  obtain ⟨δ, hδ, hshadow⟩ := hshad 1 one_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / (3 * δ))
  let N : ℕ := M + 2
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_big : 2 < (3 / 4 : ℝ) * δ * ((N - 1 : ℕ) : ℝ) := by
    have h1 : 8 / (3 * δ) < ((N - 1 : ℕ) : ℝ) := by
      have : M < N - 1 := by omega
      exact lt_trans hM (Nat.cast_lt.mpr this)
    have h2 := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hδ)).mp h1
    linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ Complex.exp (-b * (t : ℂ)) - 1) 0 := by
    fun_prop
  have heps : (0 : ℝ) < (4 * (N : ℝ))⁻¹ := inv_pos.mpr (mul_pos (by norm_num) hNpos)
  obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp hcont (4 * (N : ℝ))⁻¹ heps
  obtain ⟨F, hFnorm, hFsupp⟩ :=
    exists_unit_Lp_supported_Ioo hα (half_pos hη) (half_lt_self hη)
  let u : Complex.HalfPlaneWeightedBergmanSpace α :=
    Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F
  have hunorm : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖F‖ from (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).norm_map F,
      hFnorm]
  have hTu_sub : ‖T u - u‖ ≤ (4 * (N : ℝ))⁻¹ := by
    let D : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) := laplaceAffineOp hα zero_lt_one hb F - F
    have hsq_eq : ‖T u - u‖ ^ 2 =
        ∫ t, ‖(D : ℝ → ℂ) t‖ ^ 2 ∂Complex.bergmanLaplaceMeasure α := by
      have h1 : T u - u = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα D := by
        dsimp only [D, u, T]
        rw [map_sub, affineCompOp_laplaceEquiv]
      rw [h1, (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).norm_map,
        norm_sq_Lp_eq_integral']
    have hFsq : Integrable (fun t : ℝ ↦ ‖(F : ℝ → ℂ) t‖ ^ 2) (Complex.bergmanLaplaceMeasure α) :=
      (Lp.memLp F).norm.integrable_sq
    have hDsq : Integrable (fun t : ℝ ↦ ‖(D : ℝ → ℂ) t‖ ^ 2) (Complex.bergmanLaplaceMeasure α) :=
      (Lp.memLp D).norm.integrable_sq
    have hsq_le : ‖T u - u‖ ^ 2 ≤ ((4 * (N : ℝ))⁻¹) ^ 2 := by
      rw [hsq_eq]
      have h1 : ((4 * (N : ℝ))⁻¹) ^ 2 =
          ∫ t, ((4 * (N : ℝ))⁻¹) ^ 2 * ‖(F : ℝ → ℂ) t‖ ^ 2
            ∂Complex.bergmanLaplaceMeasure α := by
        rw [integral_const_mul, ← norm_sq_Lp_eq_integral', hFnorm]
        ring
      rw [h1]
      refine integral_mono_ae hDsq (hFsq.const_mul _) ?_
      filter_upwards [Lp.coeFn_sub (laplaceAffineOp hα zero_lt_one hb F) F,
        laplaceAffineOp_coeFn_ae hα zero_lt_one hb F, hFsupp] with t hsub hlap hsupp
      change ‖((laplaceAffineOp hα zero_lt_one hb F - F :
        Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) : ℝ → ℂ) t‖ ^ 2 ≤ _
      rw [hsub, Pi.sub_apply, hlap]
      simp only [inv_one, Complex.ofReal_one, one_mul, div_one]
      have hfac : Complex.exp (-b * (t : ℂ)) * (F : ℝ → ℂ) t - (F : ℝ → ℂ) t =
          (Complex.exp (-b * (t : ℂ)) - 1) * (F : ℝ → ℂ) t := by ring
      rw [hfac, norm_mul, mul_pow]
      by_cases hmem : t ∈ Ioo (η / 2) η
      · have hdist : dist t 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans (half_pos hη) hmem.1)]
          exact hmem.2
        have hlt := hη_bound hdist
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
          dist_zero_right] at hlt
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg (Complex.exp (-b * (t : ℂ)) - 1)]) hlt.le)
          (sq_nonneg _)
      · simp [hsupp hmem]
    exact le_of_sq_le_sq hsq_le heps.le
  have hTu_pos : 0 < ‖T u‖ := by
    have h1 : ‖u‖ - ‖T u - u‖ ≤ ‖T u‖ := by
      have htri : ‖u‖ ≤ ‖T u‖ + ‖T u - u‖ := by
        calc ‖u‖ = ‖T u - (T u - u)‖ := by abel_nf
          _ ≤ ‖T u‖ + ‖T u - u‖ := norm_sub_le _ _
      linarith
    have h4N : (4 * (N : ℝ))⁻¹ ≤ 1 / 8 := by
      rw [one_div, inv_le_inv₀ (mul_pos (by norm_num) hNpos) (by norm_num)]
      have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    linarith
  have hTu_ne : T u ≠ 0 := norm_pos_iff.mp hTu_pos
  have hTu_le : ‖T u‖ ≤ 1 := by
    calc ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ 1 * 1 := mul_le_mul hTnorm hunorm.le (norm_nonneg u) zero_le_one
      _ = 1 := one_mul 1
  have hpow_diff : ∀ k : ℕ, ‖(T ^ k) u - u‖ ≤ (k : ℝ) * (4 * (N : ℝ))⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hsplit : (T ^ (m + 1)) u - u = T ((T ^ m) u - u) + (T u - u) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]
        abel
      calc ‖(T ^ (m + 1)) u - u‖
          ≤ ‖T ((T ^ m) u - u)‖ + ‖T u - u‖ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖T‖ * ‖(T ^ m) u - u‖ + (4 * (N : ℝ))⁻¹ :=
            add_le_add (T.le_opNorm _) hTu_sub
        _ ≤ 1 * ((m : ℝ) * (4 * (N : ℝ))⁻¹) + (4 * (N : ℝ))⁻¹ := by
            gcongr
        _ = ((m + 1 : ℕ) : ℝ) * (4 * (N : ℝ))⁻¹ := by push_cast; ring
  let y := canonicalPseudoOrbit T δ u
  obtain ⟨x, hx⟩ := hshadow y (isPositivePseudoOrbit_canonicalPseudoOrbit hδ hTu_ne)
  have hxnorm : ‖x‖ ≤ 1 := by
    have h0 := hx 0
    simpa [y, canonicalPseudoOrbit_def] using h0
  have hTNx : ‖(T ^ N) x‖ ≤ 1 := by
    have hle := norm_affineCompOp_pow_le hα zero_lt_one hb N x
    simp only [Real.one_rpow, one_mul] at hle
    exact hle.trans hxnorm
  have hyN_le : ‖y N‖ ≤ 2 := by
    have htri : ‖y N‖ ≤ ‖(T ^ N) x‖ + ‖(T ^ N) x - y N‖ := by
      calc ‖y N‖ = ‖(T ^ N) x - ((T ^ N) x - y N)‖ := by abel_nf
        _ ≤ ‖(T ^ N) x‖ + ‖(T ^ N) x - y N‖ := norm_sub_le _ _
    linarith [hx N]
  let S : Complex.HalfPlaneWeightedBergmanSpace α :=
    ∑ j ∈ Finset.Icc 1 (N - 1), (T ^ (N - j)) u
  have hcard : (Finset.Icc 1 (N - 1)).card = N - 1 := by
    rw [Nat.card_Icc]; omega
  have hS_diff : ‖((N - 1 : ℕ) : ℝ) • u - S‖ ≤ ((N - 1 : ℕ) : ℝ) * (1 / 4) := by
    have hEq : ((N - 1 : ℕ) : ℝ) • u - S =
        ∑ j ∈ Finset.Icc 1 (N - 1), (u - (T ^ (N - j)) u) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul]
    rw [hEq]
    calc ‖∑ j ∈ Finset.Icc 1 (N - 1), (u - (T ^ (N - j)) u)‖
        ≤ ∑ j ∈ Finset.Icc 1 (N - 1), ‖u - (T ^ (N - j)) u‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 (N - 1), (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_sub_rev]
          have hkj : ((N - j : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N j)
          calc ‖(T ^ (N - j)) u - u‖ ≤ ((N - j : ℕ) : ℝ) * (4 * (N : ℝ))⁻¹ := hpow_diff (N - j)
            _ ≤ (N : ℝ) * (4 * (N : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hkj heps.le
            _ = 1 / 4 := by field_simp [hNpos.ne']
      _ = ((N - 1 : ℕ) : ℝ) * (1 / 4) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hS_ge : (3 / 4 : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ ‖S‖ := by
    have htri : ‖((N - 1 : ℕ) : ℝ) • u‖ ≤ ‖S‖ + ‖((N - 1 : ℕ) : ℝ) • u - S‖ := by
      calc ‖((N - 1 : ℕ) : ℝ) • u‖ = ‖S + (((N - 1 : ℕ) : ℝ) • u - S)‖ := by abel_nf
        _ ≤ ‖S‖ + ‖((N - 1 : ℕ) : ℝ) • u - S‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), hunorm, mul_one] at htri
    linarith
  have hyN_ge : (3 / 4 : ℝ) * δ * ((N - 1 : ℕ) : ℝ) ≤ ‖y N‖ := by
    have hyN_eq : ‖y N‖ = (δ / ‖T u‖) * ‖S‖ := by
      simp only [y, canonicalPseudoOrbit_def, S, norm_smul,
        Real.norm_of_nonneg (div_nonneg hδ.le hTu_pos.le)]
    rw [hyN_eq]
    have hdiv : δ ≤ δ / ‖T u‖ := le_div_iff₀ hTu_pos |>.mpr (mul_le_of_le_one_right hδ.le hTu_le)
    calc (3 / 4 : ℝ) * δ * ((N - 1 : ℕ) : ℝ)
        = δ * ((3 / 4 : ℝ) * ((N - 1 : ℕ) : ℝ)) := by ring
      _ ≤ (δ / ‖T u‖) * ‖S‖ :=
          mul_le_mul hdiv hS_ge (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (div_nonneg hδ.le hTu_pos.le)
  linarith

/-- Theorem 3.9 (`\label{shadowing}`, `main.tex:377-385`): for `a > 0` and `b.re ≥ 0`,
`affineCompOp hα ha hb` has the positive shadowing property if and only if either
`a ∈ (0, 1)` and `b.re = 0`, or `1 < a`. -/
theorem hasPositiveShadowing_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    HasPositiveShadowing (affineCompOp hα ha hb) ↔
      (a ∈ Set.Ioo (0 : ℝ) 1 ∧ b.re = 0) ∨ 1 < a := by
  constructor
  · intro hshad
    rcases lt_trichotomy a 1 with ha1 | rfl | ha1
    · rcases eq_or_lt_of_le hb with hb0 | hbpos
      · exact Or.inl ⟨⟨ha, ha1⟩, hb0.symm⟩
      · exfalso
        have h1a : 0 < 1 - a := sub_pos.mpr ha1
        let w₀ : ℂ := b / ((1 - a : ℝ) : ℂ)
        have hw₀ : w₀ ∈ Complex.openRightHalfPlane := by
          simp only [w₀, Complex.mem_openRightHalfPlane_iff, div_eq_mul_inv,
            ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
          exact mul_pos hbpos (inv_pos.mpr h1a)
        have hfix : affineSymbol a b w₀ = w₀ := by
          simp only [w₀, affineSymbol_apply]
          have h1aC : ((1 - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a.ne'
          field_simp [h1aC]
          push_cast
          ring
        exact not_hasPositiveShadowing_of_fixed_point hα
          (isCompositionOp_affineCompOp hα ha hb) hw₀ hfix hshad
    · exact False.elim (not_hasPositiveShadowing_of_eq_one hα hb hshad)
    · exact Or.inr ha1
  · rintro (⟨⟨_, ha1⟩, hb0⟩ | ha1)
    · exact hasPositiveShadowing_of_lt_one_re_eq_zero hα ha ha1 hb hb0
    · exact hasPositiveShadowing_of_opNorm_lt_one
        (Real.rpow_nonneg ha.le _) (rpow_neg_half_lt_one hα ha1) (opNorm_affineCompOp_le hα ha hb)

/-! ### Section 6: Proposition 3.10 (Absolute Cesàro Boundedness) -/

/-- Proposition 3.10 (`main.tex:390-407`): for `a > 0` and `b.re ≥ 0`, `affineCompOp hα ha hb`
is absolutely Cesàro bounded if and only if `1 ≤ a`. -/
theorem isAbsolutelyCesaroBounded_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    IsAbsolutelyCesaroBounded (affineCompOp hα ha hb) ↔ 1 ≤ a := by
  rw [isAbsolutelyCesaroBounded_iff]
  constructor
  · rintro ⟨M, hM, hbound⟩
    by_contra hlt
    push Not at hlt
    let k₁ := Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel hα ⟨1, by simp⟩
    have hk₁ : 0 < ‖k₁‖ :=
      norm_pos_iff.mpr
        (Complex.HalfPlaneWeightedBergmanSpace.reproducingKernel_ne_zero hα ⟨1, by simp⟩)
    obtain ⟨δ, hδ, hev⟩ := exists_lower_bound_affineCompOp_pow hα ha hlt hb k₁
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    let c : ℝ := a ^ (-((α + 2) / 2))
    have hc : 1 < c := one_lt_rpow_neg_half hα ha hlt
    let t : ℝ := c - 1
    have ht : 0 < t := sub_pos.mpr hc
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / (δ * t ^ 2))
    let n : ℕ := max N₀ (K + 2)
    have hn_pos : 0 < n := by omega
    have hn_ge : N₀ ≤ n := le_max_left _ _
    have hn_K : K + 2 ≤ n := le_max_right _ _
    have hlow := hN₀ n hn_ge
    rw [rpow_neg_half_mul_nat ha n] at hlow
    have hces := hbound k₁ n hn_pos
    have hsingle : ‖((affineCompOp hα ha hb) ^ n) k₁‖ ≤
        ∑ j ∈ Finset.Icc 1 n, ‖((affineCompOp hα ha hb) ^ j) k₁‖ :=
      Finset.single_le_sum (f := fun j ↦ ‖((affineCompOp hα ha hb) ^ j) k₁‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩)
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hstep1 : (1 / (n : ℝ)) * (δ * c ^ n * ‖k₁‖) ≤ M * ‖k₁‖ := by
      calc (1 / (n : ℝ)) * (δ * c ^ n * ‖k₁‖)
          ≤ (1 / (n : ℝ)) * ‖((affineCompOp hα ha hb) ^ n) k₁‖ :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖((affineCompOp hα ha hb) ^ j) k₁‖ :=
            mul_le_mul_of_nonneg_left hsingle (by positivity)
        _ ≤ M * ‖k₁‖ := hces
    have hstep2 : δ * (c ^ n / (n : ℝ)) ≤ M := by
      have h1 : (δ * (c ^ n / (n : ℝ))) * ‖k₁‖ ≤ M * ‖k₁‖ := by
        linarith [show (1 / (n : ℝ)) * (δ * c ^ n * ‖k₁‖) =
          (δ * (c ^ n / (n : ℝ))) * ‖k₁‖ by ring]
      exact le_of_mul_le_mul_right h1 hk₁
    have hquad : ((n : ℝ) * ((n : ℝ) - 1) / 2) * t ^ 2 ≤ c ^ n := by
      have hq := one_add_pow_ge_quad ht.le n
      have hc1 : 1 + t = c := by dsimp only [t]; ring
      rw [hc1] at hq
      have hlin : 0 ≤ 1 + (n : ℝ) * t := by positivity
      linarith
    have hdiv_ge : (((n : ℝ) - 1) / 2) * t ^ 2 ≤ c ^ n / (n : ℝ) := by
      rw [le_div_iff₀ hnr_pos]
      linarith
    have hK_lt : 2 * M / (δ * t ^ 2) < (n : ℝ) - 1 := by
      have hKm : (K : ℝ) < (n : ℝ) - 1 := by
        have : K + 1 < n := by omega
        have hcast : (K : ℝ) + 1 < (n : ℝ) := by exact_mod_cast this
        linarith
      exact lt_trans hK hKm
    have hgt : M < δ * ((((n : ℝ) - 1) / 2) * t ^ 2) := by
      have h1 := (div_lt_iff₀ (mul_pos hδ (sq_pos_of_pos ht))).mp hK_lt
      linarith
    have hle_M : δ * ((((n : ℝ) - 1) / 2) * t ^ 2) ≤ M :=
      (mul_le_mul_of_nonneg_left hdiv_ge hδ.le).trans hstep2
    linarith
  · intro ha1
    refine ⟨1, one_pos, fun f n hn ↦ ?_⟩
    have hsum_le : ∑ j ∈ Finset.Icc 1 n, ‖((affineCompOp hα ha hb) ^ j) f‖ ≤
        ∑ _j ∈ Finset.Icc 1 n, ‖f‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle := norm_affineCompOp_pow_le hα ha hb j f
      rw [rpow_neg_half_mul_nat ha j] at hle
      have hc : (a ^ (-((α + 2) / 2))) ^ j ≤ 1 :=
        pow_le_one₀ (Real.rpow_nonneg ha.le _) (rpow_neg_half_le_one hα ha1)
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg f) hc)
    have hcard : (Finset.Icc 1 n).card = n := by
      rw [Nat.card_Icc]; omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_le
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖((affineCompOp hα ha hb) ^ j) f‖
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 * ‖f‖ := by field_simp [hnr_pos.ne']

end

end

end Papers.arxiv_2506_15822
