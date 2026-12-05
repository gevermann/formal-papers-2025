module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.ConditionedMixtureLaws
public import Papers.arxiv_2511_12654.SetDistribution
public import PaperLib.Analysis.Complex.HardySpace.HalfPlane

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hard-Wall Edge Kernel, Positive Semidefiniteness, and Uniform Kernel Asymptotics

This module defines the limiting hard-wall determinantal correlation kernel $K_{\mathcal{X}}$ on
the right half-plane $\mathbb{C}_+$ (`hardWallKernel`), proves its integral representation and
positive semidefiniteness (Remark following Theorem `hard wall limit distribution`), establishes
phase-gauge invariance for `detCorrelation`, and proves the uniform $O((\log^2 N) / N)$ edge
kernel asymptotics (Steps A and B of Theorem `hard wall limit distribution`,
`GinibreOvercrowdingRMTA2.tex`, lines 742–889 of `arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Real Topology Interval

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Hard-Wall Correlation Kernel on the Open Right Half-Plane -/

/-- The hard-wall edge correlation kernel
$$K_{\mathcal{X}}(z, w) = \frac{1 - (z + \overline{w} + 1) e^{-(z + \overline{w})}}
{\pi (z + \overline{w})^2} \mathbf{1}_{\{z, w \in \mathbb{C}_+\}}.$$ -/
noncomputable def hardWallKernel (z w : ℂ) : ℂ :=
  if 0 < z.re ∧ 0 < w.re then
    (1 - (z + starRingEnd ℂ w + 1) * Complex.exp (-(z + starRingEnd ℂ w))) /
      ((Real.pi : ℂ) * (z + starRingEnd ℂ w) ^ 2)
  else 0

/-- Unfolding lemma for `hardWallKernel`. -/
theorem hardWallKernel_def (z w : ℂ) :
    hardWallKernel z w =
      if 0 < z.re ∧ 0 < w.re then
        (1 - (z + starRingEnd ℂ w + 1) * Complex.exp (-(z + starRingEnd ℂ w))) /
          ((Real.pi : ℂ) * (z + starRingEnd ℂ w) ^ 2)
      else 0 := by
  dsimp only [hardWallKernel]

/-- Outside $\mathbb{C}_+ \times \mathbb{C}_+$, `hardWallKernel z w` vanishes. -/
theorem hardWallKernel_eq_zero_of_not {z w : ℂ} (h : ¬(0 < z.re ∧ 0 < w.re)) :
    hardWallKernel z w = 0 := by
  rw [hardWallKernel_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Joint Borel measurability of `Function.uncurry hardWallKernel`. -/
theorem measurable_hardWallKernel : Measurable (Function.uncurry hardWallKernel) := by
  have hcond : MeasurableSet {p : ℂ × ℂ | 0 < p.1.re ∧ 0 < p.2.re} :=
    (measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp measurable_snd))
  have hbody : Measurable (fun p : ℂ × ℂ ↦
      (1 - (p.1 + starRingEnd ℂ p.2 + 1) * Complex.exp (-(p.1 + starRingEnd ℂ p.2))) /
        ((Real.pi : ℂ) * (p.1 + starRingEnd ℂ p.2) ^ 2)) := by
    fun_prop
  have heq : Function.uncurry hardWallKernel = fun p : ℂ × ℂ ↦
      if 0 < p.1.re ∧ 0 < p.2.re then
        (1 - (p.1 + starRingEnd ℂ p.2 + 1) * Complex.exp (-(p.1 + starRingEnd ℂ p.2))) /
          ((Real.pi : ℂ) * (p.1 + starRingEnd ℂ p.2) ^ 2)
      else 0 := by
    ext p
    exact hardWallKernel_def p.1 p.2
  rw [heq]
  exact Measurable.ite hcond hbody measurable_const

/-- Integral representation of the hard-wall kernel on $\mathbb{C}_+ \times \mathbb{C}_+$:
$K_{\mathcal{X}}(z, w) = \pi^{-1} \int_0^1 s e^{-s (z + \overline{w})} \, \mathrm{d}s$. -/
theorem hardWallKernel_eq_integral {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    hardWallKernel z w =
      ((Real.pi : ℂ)⁻¹) *
        ∫ s in Ioo (0 : ℝ) 1, (s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ w)) := by
  let a : ℂ := z + starRingEnd ℂ w
  have ha_re : 0 < a.re := by
    dsimp [a]
    simpa [Complex.conj_re] using add_pos hz hw
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at ha_re
    exact lt_irrefl 0 ha_re
  let F : ℝ → ℂ := fun s ↦ (-((s : ℂ) / a) - (1 : ℂ) / a ^ 2) * Complex.exp (-(s : ℂ) * a)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((s : ℂ) * Complex.exp (-(s : ℂ) * a)) s := by
    intro s _
    have h_ofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
      Complex.ofRealCLM.hasDerivAt
    have h_lin : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) / a) - (1 : ℂ) / a ^ 2) (-1 / a) s := by
      have h1 := (h_ofReal.div_const a).neg.sub_const ((1 : ℂ) / a ^ 2)
      convert h1 using 1
      ring
    have h_exp_arg : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * a) (-a) s := by
      convert (h_ofReal.neg.mul_const a) using 1
      ring
    have h_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * a))
        (Complex.exp (-(s : ℂ) * a) * (-a)) s :=
      Complex.hasDerivAt_exp _ |>.comp s h_exp_arg
    have h_prod := h_lin.mul h_exp
    refine h_prod.congr_deriv ?_
    field_simp [ha_ne]
    ring
  have hint_cont : Continuous (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-(s : ℂ) * a)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint_cont.intervalIntegrable 0 1)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub_eq : F 1 - F 0 = (1 - (a + 1) * Complex.exp (-a)) / a ^ 2 := by
    dsimp [F]
    simp only [zero_div, neg_zero, zero_sub, zero_mul, Complex.exp_zero, mul_one]
    field_simp [ha_ne]
    ring
  rw [hftc, hsub_eq, hardWallKernel_def, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hz, hw⟩ h']
  dsimp [a]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, ha_ne]

/-- Global uniform bound $\|K_{\mathcal{X}}(z, w)\| \le (2\pi)^{-1}$ on
$\mathbb{C} \times \mathbb{C}$. -/
theorem norm_hardWallKernel_le (z w : ℂ) :
    ‖hardWallKernel z w‖ ≤ (2 * Real.pi)⁻¹ := by
  by_cases hzw : 0 < z.re ∧ 0 < w.re
  · rw [hardWallKernel_eq_integral hzw.1 hzw.2, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h_re : 0 < (z + starRingEnd ℂ w).re := by
      simpa [Complex.conj_re] using add_pos hzw.1 hzw.2
    have h_norm_int :
        ‖∫ s in Ioo (0 : ℝ) 1, (s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ w))‖ ≤
          ∫ s in Ioo (0 : ℝ) 1, s := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun s hs ↦ ?_
      · have hc : Continuous (fun s : ℝ ↦
            ‖(s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ w))‖) := by fun_prop
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      · exact (continuous_id : Continuous fun s : ℝ ↦ s).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, Complex.norm_exp]
        have hre_exp : (-(s : ℂ) * (z + starRingEnd ℂ w)).re =
            -s * (z + starRingEnd ℂ w).re := by
          simp [Complex.mul_re]
        rw [hre_exp]
        have hexp_le : Real.exp (-s * (z + starRingEnd ℂ w).re) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1, h_re])
        nlinarith [hs.1]
    have h_eval : ∫ s in Ioo (0 : ℝ) 1, s = (1 / 2 : ℝ) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_id]
      norm_num
    calc Real.pi⁻¹ *
          ‖∫ s in Ioo (0 : ℝ) 1, (s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ w))‖
        ≤ Real.pi⁻¹ * (1 / 2 : ℝ) := by
          gcongr
          exact h_norm_int.trans_eq h_eval
      _ = (2 * Real.pi)⁻¹ := by ring
  · rw [hardWallKernel_eq_zero_of_not hzw, norm_zero]
    positivity

/-- On the diagonal $z = w \in \mathbb{C}_+$, `hardWallKernel z z` is real and nonnegative. -/
theorem hardWallKernel_diag_real {z : ℂ} (hz : 0 < z.re) :
    (hardWallKernel z z).im = 0 ∧ 0 ≤ (hardWallKernel z z).re := by
  rw [hardWallKernel_eq_integral hz hz]
  have h_eq : (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ z))) =
      fun s : ℝ ↦ Complex.ofReal (s * Real.exp (-s * (2 * z.re))) := by
    ext s
    have hz_sum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hz_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [h_eq]
  have hint_real : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s * (2 * z.re))) (Ioo 0 1) :=
    (by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (-s * (2 * z.re))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hcomp :
      (∫ s in Ioo (0 : ℝ) 1, Complex.ofReal (s * Real.exp (-s * (2 * z.re)))) =
      Complex.ofReal (∫ s in Ioo (0 : ℝ) 1, s * Real.exp (-s * (2 * z.re))) :=
    Complex.ofRealCLM.integral_comp_comm hint_real
  rw [hcomp, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  refine ⟨Complex.ofReal_im _, mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ?_⟩
  exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg hs.1.le (Real.exp_nonneg _)

/-- Lower bound on the diagonal $K_{\mathcal{X}}(z, z) \ge e^{-2} / (2\pi)$ for $z \in \mathbb{C}_+$
with $\mathrm{Re}(z) \le 1$. -/
theorem hardWallKernel_diag_ge {z : ℂ} (hz : 0 < z.re) (hre : z.re ≤ 1) :
    Real.exp (-2) / (2 * Real.pi) ≤ (hardWallKernel z z).re := by
  rw [hardWallKernel_eq_integral hz hz]
  have hz_sum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have h_eq : (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ z))) =
      fun s : ℝ ↦ Complex.ofReal (s * Real.exp (-s * (2 * z.re))) := by
    ext s
    rw [hz_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [h_eq]
  have hint_real : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s * (2 * z.re))) (Ioo 0 1) :=
    (by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (-s * (2 * z.re))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hcomp :
      (∫ s in Ioo (0 : ℝ) 1, Complex.ofReal (s * Real.exp (-s * (2 * z.re)))) =
      Complex.ofReal (∫ s in Ioo (0 : ℝ) 1, s * Real.exp (-s * (2 * z.re))) :=
    Complex.ofRealCLM.integral_comp_comm hint_real
  rw [hcomp, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_lb : (1 / 2 : ℝ) * Real.exp (-2) ≤
      ∫ s in Ioo (0 : ℝ) 1, s * Real.exp (-s * (2 * z.re)) := by
    have h_eval : ∫ s in Ioo (0 : ℝ) 1, s * Real.exp (-2) = (1 / 2 : ℝ) * Real.exp (-2) := by
      rw [integral_mul_const, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    rw [← h_eval]
    refine setIntegral_mono_on ?_ hint_real measurableSet_Ioo fun s hs ↦ ?_
    · exact (by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (-2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    · have hexp_ge : Real.exp (-2) ≤ Real.exp (-s * (2 * z.re)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
      exact mul_le_mul_of_nonneg_left hexp_ge hs.1.le
  calc Real.exp (-2) / (2 * Real.pi)
      = Real.pi⁻¹ * ((1 / 2 : ℝ) * Real.exp (-2)) := by ring
    _ ≤ Real.pi⁻¹ * ∫ s in Ioo (0 : ℝ) 1, s * Real.exp (-s * (2 * z.re)) := by gcongr

/-- Positive semidefiniteness of `hardWallKernel` (Remark following Theorem
`hard wall limit distribution`): for any compactly supported continuous
$g : \mathbb{C} \to \mathbb{C}$ with $\mathrm{supp}(g) \subseteq \mathbb{C}_+$, the
quadratic form equals
$$\frac{1}{\pi} \int_0^1 s \left|\int_{\mathbb{C}} e^{-s z} g(z) \, \mathrm{d}z\right|^2
\mathrm{d}s \ge 0.$$ -/
theorem hardWallKernel_positive_semidefinite {g : ℂ → ℂ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_rhp : tsupport g ⊆ Complex.openRightHalfPlane) :
    (∫ z : ℂ, ∫ w : ℂ, hardWallKernel z w * g z * starRingEnd ℂ (g w) =
      ((Real.pi : ℂ)⁻¹) * ∫ s in Ioo (0 : ℝ) 1,
        (s : ℂ) * (Complex.normSq (∫ z : ℂ, Complex.exp (-(s : ℂ) * z) * g z) : ℂ)) ∧
    0 ≤ (∫ z : ℂ, ∫ w : ℂ, hardWallKernel z w * g z * starRingEnd ℂ (g w)).re ∧
    (∫ z : ℂ, ∫ w : ℂ, hardWallKernel z w * g z * starRingEnd ℂ (g w)).im = 0 := by
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  let F : (ℂ × ℂ) × ℝ → ℂ := fun ⟨⟨z, w⟩, s⟩ ↦
    (s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ w)) * g z * starRingEnd ℂ (g w)
  have hF_bound : ∀ p : (ℂ × ℂ) × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      ‖F p‖ ≤ ‖g p.1.1‖ * ‖g p.1.2‖ := by
    rintro ⟨⟨z, w⟩, s⟩ hs
    by_cases hgz : g z = 0
    · simp [F, hgz]
    by_cases hgw : g w = 0
    · simp [F, hgw]
    have hz : z ∈ Complex.openRightHalfPlane :=
      hg_rhp (subset_tsupport g (Function.mem_support.mpr hgz))
    have hw : w ∈ Complex.openRightHalfPlane :=
      hg_rhp (subset_tsupport g (Function.mem_support.mpr hgw))
    rw [Complex.mem_openRightHalfPlane_iff] at hz hw
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hs.1.le, Complex.norm_exp]
    have hre : (-(s : ℂ) * (z + starRingEnd ℂ w)).re = -s * (z.re + w.re) := by
      simp [Complex.mul_re, Complex.conj_re]
    rw [hre]
    have hexp_le : Real.exp (-s * (z.re + w.re)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hz, hw])
    have hs_le : s ≤ 1 := hs.2.le
    have h1 : s * Real.exp (-s * (z.re + w.re)) ≤ 1 :=
      by nlinarith [hs.1, Real.exp_pos (-s * (z.re + w.re))]
    calc s * Real.exp (-s * (z.re + w.re)) * ‖g z‖ * ‖g w‖
        ≤ 1 * ‖g z‖ * ‖g w‖ := by gcongr
      _ = ‖g z‖ * ‖g w‖ := by ring
  let μI : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hbound_int : Integrable (fun p : (ℂ × ℂ) × ℝ ↦ ‖g p.1.1‖ * ‖g p.1.2‖)
      ((volume.prod volume).prod μI) := by
    have h1 : Integrable (fun p : ℂ × ℂ ↦ ‖g p.1‖ * ‖g p.2‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hg_int.norm
    have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μI := by
      refine integrableOn_const ?_
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    simpa [mul_one] using h1.mul_prod h2
  have hF_meas : AEStronglyMeasurable F ((volume.prod volume).prod μI) :=
    (by fun_prop : Continuous F).aestronglyMeasurable
  have hF_int : Integrable F ((volume.prod volume).prod μI) := by
    refine hbound_int.mono' hF_meas ?_
    have hae : ∀ᵐ p : (ℂ × ℂ) × ℝ ∂((volume.prod volume).prod μI), p.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      have hset : {p : (ℂ × ℂ) × ℝ | p.2 ∉ Ioo (0 : ℝ) 1} = univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ := by
        ext p; simp
      rw [hset, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl,
        compl_inter_self, measure_empty, mul_zero]
    filter_upwards [hae] with p hp
    exact hF_bound p hp
  have h_inner_eq : ∀ z w : ℂ,
      hardWallKernel z w * g z * starRingEnd ℂ (g w) =
        ((Real.pi : ℂ)⁻¹) * ∫ s in Ioo (0 : ℝ) 1, F ((z, w), s) := by
    intro z w
    by_cases hgz : g z = 0
    · simp [F, hgz]
    by_cases hgw : g w = 0
    · simp [F, hgw]
    have hz : z ∈ Complex.openRightHalfPlane :=
      hg_rhp (subset_tsupport g (Function.mem_support.mpr hgz))
    have hw : w ∈ Complex.openRightHalfPlane :=
      hg_rhp (subset_tsupport g (Function.mem_support.mpr hgw))
    rw [Complex.mem_openRightHalfPlane_iff] at hz hw
    rw [hardWallKernel_eq_integral hz hw]
    have hrew : (fun s : ℝ ↦ F ((z, w), s)) =
        fun s : ℝ ↦ ((s : ℂ) * Complex.exp (-(s : ℂ) * (z + starRingEnd ℂ w))) *
          (g z * starRingEnd ℂ (g w)) := by
      ext s; dsimp [F]; ring
    rw [hrew, integral_mul_const]
    ring
  have h_outer_eq :
      (∫ z : ℂ, ∫ w : ℂ, hardWallKernel z w * g z * starRingEnd ℂ (g w)) =
        ((Real.pi : ℂ)⁻¹) * ∫ p : ℂ × ℂ, (∫ s in Ioo (0 : ℝ) 1, F (p, s)) := by
    have h1 : (fun z : ℂ ↦ ∫ w : ℂ, hardWallKernel z w * g z * starRingEnd ℂ (g w)) =
        fun z : ℂ ↦ ((Real.pi : ℂ)⁻¹) * ∫ w : ℂ, ∫ s in Ioo (0 : ℝ) 1, F ((z, w), s) := by
      ext z
      simp_rw [h_inner_eq z, integral_const_mul]
    rw [h1, integral_const_mul, Measure.volume_eq_prod]
    congr 1
    exact (integral_prod (fun p : ℂ × ℂ ↦ ∫ s in Ioo (0 : ℝ) 1, F (p, s))
      (hF_int.integral_prod_left)).symm
  have h_swap :
      (∫ p : ℂ × ℂ, ∫ s in Ioo (0 : ℝ) 1, F (p, s)) =
        ∫ s in Ioo (0 : ℝ) 1, ∫ p : ℂ × ℂ, F (p, s) :=
    integral_integral_swap hF_int
  have h_prod_eval : ∀ s ∈ Ioo (0 : ℝ) 1,
      (∫ p : ℂ × ℂ, F (p, s)) =
        (s : ℂ) * (Complex.normSq (∫ z : ℂ, Complex.exp (-(s : ℂ) * z) * g z) : ℂ) := by
    intro s hs
    have hint_z : Integrable (fun z : ℂ ↦ Complex.exp (-(s : ℂ) * z) * g z) := by
      refine hg_int.norm.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards with z
      by_cases hgz : g z = 0
      · simp [hgz]
      have hz : z ∈ Complex.openRightHalfPlane :=
        hg_rhp (subset_tsupport g (Function.mem_support.mpr hgz))
      rw [Complex.mem_openRightHalfPlane_iff] at hz
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(s : ℂ) * z).re = -s * z.re := by simp [Complex.mul_re]
      rw [hre]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
        (norm_nonneg _)).trans_eq (one_mul _)
    have hsplit : (fun p : ℂ × ℂ ↦ F (p, s)) = fun p : ℂ × ℂ ↦
        ((s : ℂ) * (Complex.exp (-(s : ℂ) * p.1) * g p.1)) *
          starRingEnd ℂ (Complex.exp (-(s : ℂ) * p.2) * g p.2) := by
      ext ⟨z, w⟩
      dsimp [F]
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
        show -(s : ℂ) * (z + starRingEnd ℂ w) = -(s : ℂ) * z + -(s : ℂ) * starRingEnd ℂ w by ring,
        Complex.exp_add]
      ring
    rw [hsplit, Measure.volume_eq_prod,
      integral_prod_mul (f := fun z : ℂ ↦ (s : ℂ) * (Complex.exp (-(s : ℂ) * z) * g z))
        (g := fun w : ℂ ↦ starRingEnd ℂ (Complex.exp (-(s : ℂ) * w) * g w)),
      integral_const_mul]
    have hconj_int :
        (∫ w : ℂ, starRingEnd ℂ (Complex.exp (-(s : ℂ) * w) * g w)) =
          starRingEnd ℂ (∫ w : ℂ, Complex.exp (-(s : ℂ) * w) * g w) :=
      integral_conj
    rw [hconj_int, mul_assoc, Complex.mul_conj]
  have h_eq_main :
      (∫ z : ℂ, ∫ w : ℂ, hardWallKernel z w * g z * starRingEnd ℂ (g w)) =
        ((Real.pi : ℂ)⁻¹) * ∫ s in Ioo (0 : ℝ) 1,
          (s : ℂ) * (Complex.normSq (∫ z : ℂ, Complex.exp (-(s : ℂ) * z) * g z) : ℂ) := by
    rw [h_outer_eq, h_swap]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo h_prod_eval
  have h_int_real :
      IntegrableOn (fun s : ℝ ↦
        s * Complex.normSq (∫ z : ℂ, Complex.exp (-(s : ℂ) * z) * g z)) (Ioo (0 : ℝ) 1) := by
    have h_int_complex :
        IntegrableOn (fun s : ℝ ↦ ∫ p : ℂ × ℂ, F (p, s)) (Ioo (0 : ℝ) 1) :=
      hF_int.integral_prod_right
    have h_int_c :
        IntegrableOn (fun s : ℝ ↦
          ((s * Complex.normSq (∫ z : ℂ, Complex.exp (-(s : ℂ) * z) * g z) : ℝ) : ℂ))
          (Ioo (0 : ℝ) 1) := by
      refine h_int_complex.congr_fun ?_ measurableSet_Ioo
      intro s hs
      dsimp only
      rw [h_prod_eval s hs, Complex.ofReal_mul]
    have hre := Complex.reCLM.integrable_comp h_int_c
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    exact hre
  have h_eq_c :
      (∫ s in Ioo (0 : ℝ) 1,
        (s : ℂ) * (Complex.normSq (∫ z : ℂ, Complex.exp (-(s : ℂ) * z) * g z) : ℂ)) =
      Complex.ofReal (∫ s in Ioo (0 : ℝ) 1,
        s * Complex.normSq (∫ z : ℂ, Complex.exp (-(s : ℂ) * z) * g z)) := by
    have hc := Complex.ofRealCLM.integral_comp_comm h_int_real
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at hc
    exact hc
  refine ⟨h_eq_main, ?_, ?_⟩
  · rw [h_eq_main, h_eq_c, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ?_
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg hs.1.le (Complex.normSq_nonneg _)
  · rw [h_eq_main, h_eq_c, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]

/-! ### 2. Edge Rescaling, Phase-Gauge Cancellation, and Rescaled Subset Kernels -/

/-- The hard-wall edge rescaling factor $\alpha_N = \frac{N (R^2 - 1 + c)}{R}$. -/
noncomputable def edgeRescale (N : ℕ) (R c : ℝ) : ℝ :=
  (N : ℝ) * (R ^ 2 - 1 + c) / R

/-- Unfolding lemma for `edgeRescale`. -/
theorem edgeRescale_def (N : ℕ) (R c : ℝ) :
    edgeRescale N R c = (N : ℝ) * (R ^ 2 - 1 + c) / R := by
  dsimp only [edgeRescale]

/-- The intermediate $N$-zoom map $z \mapsto R + z / N$ around the boundary circle radius $R$. -/
noncomputable def yZoom (N : ℕ) (R : ℝ) (z : ℂ) : ℂ :=
  (R : ℂ) + z / (N : ℂ)

/-- Unfolding lemma for `yZoom`. -/
theorem yZoom_def (N : ℕ) (R : ℝ) (z : ℂ) :
    yZoom N R z = (R : ℂ) + z / (N : ℂ) := by
  dsimp only [yZoom]

/-- Unimodular phase-gauge factor $u(z) = \exp(-i R \mathrm{Im}(z))$ cancelling the
spurious cross-phase in the edge expansion. -/
noncomputable def hardWallGaugeFactor (R : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(R : ℂ) * (z.im : ℂ) * Complex.I)

/-- Unfolding lemma for `hardWallGaugeFactor`. -/
theorem hardWallGaugeFactor_def (R : ℝ) (z : ℂ) :
    hardWallGaugeFactor R z = Complex.exp (-(R : ℂ) * (z.im : ℂ) * Complex.I) := by
  dsimp only [hardWallGaugeFactor]

/-- `hardWallGaugeFactor R z` is never zero. -/
theorem hardWallGaugeFactor_ne_zero (R : ℝ) (z : ℂ) : hardWallGaugeFactor R z ≠ 0 := by
  rw [hardWallGaugeFactor_def]
  exact Complex.exp_ne_zero _

/-- `hardWallGaugeFactor R z` has unit modulus. -/
theorem norm_hardWallGaugeFactor (R : ℝ) (z : ℂ) : ‖hardWallGaugeFactor R z‖ = 1 := by
  rw [hardWallGaugeFactor_def,
    show -(R : ℂ) * (z.im : ℂ) * Complex.I = (((-R * z.im : ℝ) : ℂ)) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Conjugating a correlation kernel by a nowhere-vanishing gauge `z ↦ u z` leaves every
determinantal correlation function invariant. -/
theorem detCorrelation_conj_gauge {S : Type*} (u : S → ℂ) (K : S → S → ℂ) {k : ℕ}
    (x : Fin k → S) (hu : ∀ a : Fin k, u (x a) ≠ 0) :
    detCorrelation (fun z w ↦ u z * K z w * (u w)⁻¹) x = detCorrelation K x := by
  rw [detCorrelation_def, detCorrelation_def, detKernelMatrix_def, detKernelMatrix_def,
    Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  congr 1
  have hprod : (∏ a : Fin k, u (x (σ a)) * K (x (σ a)) (x a) * (u (x a))⁻¹) =
      (∏ a : Fin k, u (x (σ a))) * (∏ a : Fin k, (u (x a))⁻¹) *
        ∏ a : Fin k, K (x (σ a)) (x a) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    ring
  rw [hprod, Equiv.prod_comp σ (fun a : Fin k ↦ u (x a)), ← Finset.prod_mul_distrib]
  have hunit : (∏ a : Fin k, u (x a) * (u (x a))⁻¹) = 1 :=
    Finset.prod_eq_one fun a _ ↦ mul_inv_cancel₀ (hu a)
  rw [hunit, one_mul]

/-- The $N$-rescaled outer subset kernel
$\tilde{K}_{\mathcal{Y}}^J(z, w) = N^{-2} K^J(R + z / N, R + w / N)$. -/
noncomputable def rescaledYKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ginibreOuterSubsetKernel N R J (yZoom N R z) (yZoom N R w)

/-- Unfolding lemma for `rescaledYKernel`. -/
theorem rescaledYKernel_def (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) :
    rescaledYKernel N R J z w =
      ((N : ℂ) ^ 2)⁻¹ * ginibreOuterSubsetKernel N R J (yZoom N R z) (yZoom N R w) := by
  dsimp only [rescaledYKernel]

/-- The phase-gauged $N$-rescaled outer subset kernel
$u(z) \tilde{K}_{\mathcal{Y}}^J(z, w) u(w)^{-1}$ with $u(z) = \exp(-i R \mathrm{Im}(z))$. -/
noncomputable def gaugedYKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) : ℂ :=
  hardWallGaugeFactor R z * rescaledYKernel N R J z w * (hardWallGaugeFactor R w)⁻¹

/-- Unfolding lemma for `gaugedYKernel`. -/
theorem gaugedYKernel_def (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) :
    gaugedYKernel N R J z w =
      hardWallGaugeFactor R z * rescaledYKernel N R J z w * (hardWallGaugeFactor R w)⁻¹ := by
  dsimp only [gaugedYKernel]

/-- Measurability of `Function.uncurry (ginibreOuterSubsetKernel N R J)`. -/
theorem measurable_ginibreOuterSubsetKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) :
    Measurable (Function.uncurry (ginibreOuterSubsetKernel N R J)) := by
  have hcond : MeasurableSet {p : ℂ × ℂ | R < ‖p.1‖ ∧ R < ‖p.2‖} :=
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_snd))
  have hmode : ∀ k : Fin N, Measurable (fun z : ℂ ↦ ginibreOuterMode N k.1 R z) := by
    intro k
    simp_rw [ginibreOuterMode_def]
    fun_prop
  have hbody : Measurable (fun p : ℂ × ℂ ↦
      ∑ k ∈ J, ginibreOuterMode N k.1 R p.1 * starRingEnd ℂ (ginibreOuterMode N k.1 R p.2)) := by
    refine Finset.measurable_sum J fun k _ ↦ ?_
    exact (hmode k |>.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp ((hmode k).comp measurable_snd))
  have heq : Function.uncurry (ginibreOuterSubsetKernel N R J) = fun p : ℂ × ℂ ↦
      if R < ‖p.1‖ ∧ R < ‖p.2‖ then
        ∑ k ∈ J, ginibreOuterMode N k.1 R p.1 * starRingEnd ℂ (ginibreOuterMode N k.1 R p.2)
      else 0 := by
    ext p
    exact ginibreOuterSubsetKernel_def N R J p.1 p.2
  rw [heq]
  exact Measurable.ite hcond hbody measurable_const

/-- Measurability of `Function.uncurry (rescaledYKernel N R J)`. -/
theorem measurable_rescaledYKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) :
    Measurable (Function.uncurry (rescaledYKernel N R J)) := by
  have hzoom : Continuous (fun z : ℂ ↦ yZoom N R z) := by
    simp_rw [yZoom_def]
    fun_prop
  have hpair : Measurable (fun p : ℂ × ℂ ↦ (yZoom N R p.1, yZoom N R p.2)) :=
    (hzoom.measurable.comp measurable_fst).prodMk (hzoom.measurable.comp measurable_snd)
  have heq : Function.uncurry (rescaledYKernel N R J) = fun p : ℂ × ℂ ↦
      ((N : ℂ) ^ 2)⁻¹ * Function.uncurry (ginibreOuterSubsetKernel N R J)
        (yZoom N R p.1, yZoom N R p.2) := by
    ext p
    exact rescaledYKernel_def N R J p.1 p.2
  rw [heq]
  exact measurable_const.mul ((measurable_ginibreOuterSubsetKernel N R J).comp hpair)

/-- Measurability of `Function.uncurry (gaugedYKernel N R J)`. -/
theorem measurable_gaugedYKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) :
    Measurable (Function.uncurry (gaugedYKernel N R J)) := by
  have hg : Continuous (fun z : ℂ ↦ hardWallGaugeFactor R z) := by
    simp_rw [hardWallGaugeFactor_def]
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im)).mul
        continuous_const)
  have heq : Function.uncurry (gaugedYKernel N R J) = fun p : ℂ × ℂ ↦
      hardWallGaugeFactor R p.1 * Function.uncurry (rescaledYKernel N R J) p *
        (hardWallGaugeFactor R p.2)⁻¹ := by
    ext p
    exact gaugedYKernel_def N R J p.1 p.2
  rw [heq]
  exact ((hg.measurable.comp measurable_fst).mul (measurable_rescaledYKernel N R J)).mul
    ((hg.measurable.comp measurable_snd).inv)

/-! ### 3. Uniform Asymptotics for the Gauged Edge Kernel -/

/-- Radial normalization prefactor in the $k$-th mode of `gaugedYKernel`. -/
noncomputable def edgePrefactor (N k : ℕ) (R : ℝ) : ℝ :=
  ((N : ℝ) * R ^ 2) ^ k * Real.exp (-((N : ℝ) * R ^ 2)) /
    ((N : ℝ) * Real.pi * Real.upperIncompleteGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2))

/-- Unfolding lemma for `edgePrefactor`. -/
theorem edgePrefactor_def (N k : ℕ) (R : ℝ) :
    edgePrefactor N k R =
      ((N : ℝ) * R ^ 2) ^ k * Real.exp (-((N : ℝ) * R ^ 2)) /
        ((N : ℝ) * Real.pi * Real.upperIncompleteGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)) := by
  dsimp only [edgePrefactor]

/-- The $k$-th mode summand in the expansion of `gaugedYKernel N R J z w`. -/
noncomputable def edgeSummand (N k : ℕ) (R : ℝ) (z w : ℂ) : ℂ :=
  (edgePrefactor N k R : ℂ) *
    Complex.exp (-(R : ℂ) * (z + starRingEnd ℂ w) -
      ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ))) *
    (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
      z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k

/-- Unfolding lemma for `edgeSummand`. -/
theorem edgeSummand_def (N k : ℕ) (R : ℝ) (z w : ℂ) :
    edgeSummand N k R z w =
      (edgePrefactor N k R : ℂ) *
        Complex.exp (-(R : ℂ) * (z + starRingEnd ℂ w) -
          ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ))) *
        (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
          z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k := by
  dsimp only [edgeSummand]

private lemma norm_yZoom_gt_of_re_pos {N : ℕ} (hN : 0 < N) (R : ℝ) {z : ℂ}
    (hz : 0 < z.re) : R < ‖yZoom N R z‖ := by
  have hre : R < (yZoom N R z).re := by
    rw [yZoom_def, Complex.add_re, Complex.ofReal_re, Complex.div_natCast_re]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    linarith [div_pos hz hN_pos]
  exact hre.trans_le (Complex.re_le_norm _)

private lemma normSq_yZoom (N : ℕ) (hN : 0 < N) (R : ℝ) (z : ℂ) :
    Complex.normSq (yZoom N R z) =
      R ^ 2 + 2 * R * z.re / (N : ℝ) + Complex.normSq z / (N : ℝ) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [yZoom_def, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_add, Complex.div_natCast_re, Complex.div_natCast_im,
    Complex.normSq_apply]
  field_simp [hN_ne]
  ring

private lemma gauged_mode_prod_eq_edgeSummand {N k : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (z w : ℂ) :
    hardWallGaugeFactor R z *
      (((N : ℂ) ^ 2)⁻¹ * (ginibreOuterMode N k R (yZoom N R z) *
        starRingEnd ℂ (ginibreOuterMode N k R (yZoom N R w)))) *
      (hardWallGaugeFactor R w)⁻¹ = edgeSummand N k R z w := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hG_pos : 0 < Real.upperIncompleteGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2) :=
    Real.upperIncompleteGamma_pos (by positivity) _
  let A : ℝ := (N : ℝ) ^ (k + 1) /
    (Real.pi * Real.upperIncompleteGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2))
  have hA_nonneg : 0 ≤ A := by positivity
  have hsqrt_sq : (Real.sqrt A : ℂ) * (Real.sqrt A : ℂ) = (A : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hA_nonneg]
  have hy_z : yZoom N R z = (R : ℂ) * (1 + z / ((N : ℂ) * R)) := by
    rw [yZoom_def]; field_simp [hN_ne, hR_ne]
  have hy_w : starRingEnd ℂ (yZoom N R w) =
      (R : ℂ) * (1 + starRingEnd ℂ w / ((N : ℂ) * R)) := by
    rw [yZoom_def, map_add, Complex.conj_ofReal, map_div₀, Complex.conj_natCast]
    field_simp [hN_ne, hR_ne]
  have hpow : (yZoom N R z) ^ k * starRingEnd ℂ ((yZoom N R w) ^ k) =
      (((R ^ 2) ^ k : ℝ) : ℂ) *
        (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
          z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k := by
    rw [map_pow, hy_z, hy_w, mul_pow, mul_pow]
    have hrpow : (R : ℂ) ^ k * (R : ℂ) ^ k = (((R ^ 2) ^ k : ℝ) : ℂ) := by
      rw [← mul_pow, ← pow_two]; push_cast; rfl
    have hprod : (1 + z / ((N : ℂ) * R)) ^ k * (1 + starRingEnd ℂ w / ((N : ℂ) * R)) ^ k =
        (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
          z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp [hN_ne, hR_ne]
      ring
    calc ((R : ℂ) ^ k * (1 + z / ((N : ℂ) * R)) ^ k) *
          ((R : ℂ) ^ k * (1 + starRingEnd ℂ w / ((N : ℂ) * R)) ^ k)
        = ((R : ℂ) ^ k * (R : ℂ) ^ k) *
            ((1 + z / ((N : ℂ) * R)) ^ k * (1 + starRingEnd ℂ w / ((N : ℂ) * R)) ^ k) := by ring
      _ = (((R ^ 2) ^ k : ℝ) : ℂ) *
            (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
              z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k := by rw [hrpow, hprod]
  have hpre : ((N : ℂ) ^ 2)⁻¹ * (A : ℂ) * (((R ^ 2) ^ k : ℝ) : ℂ) =
      (edgePrefactor N k R : ℂ) * (Real.exp ((N : ℝ) * R ^ 2) : ℂ) := by
    dsimp [A, edgePrefactor]
    have hexp_ne : Real.exp (-((N : ℝ) * R ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
    have hreal : ((N : ℝ) ^ 2)⁻¹ *
        ((N : ℝ) ^ (k + 1) /
          (Real.pi * Real.upperIncompleteGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
        (R ^ 2) ^ k =
        (((N : ℝ) * R ^ 2) ^ k * Real.exp (-((N : ℝ) * R ^ 2)) /
          ((N : ℝ) * Real.pi * Real.upperIncompleteGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
          Real.exp ((N : ℝ) * R ^ 2) := by
      rw [mul_pow, pow_succ, Real.exp_neg]
      field_simp [hN_pos.ne', Real.pi_ne_zero, hG_pos.ne', hexp_ne]
      ring
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal hreal
  have hexp_comb :
      hardWallGaugeFactor R z *
        Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R z) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R w) : ℂ))) *
        (hardWallGaugeFactor R w)⁻¹ * (Real.exp ((N : ℝ) * R ^ 2) : ℂ) =
      Complex.exp (-(R : ℂ) * (z + starRingEnd ℂ w) -
        ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ))) := by
    rw [hardWallGaugeFactor_def, hardWallGaugeFactor_def, ← Complex.exp_conj, ← Complex.exp_neg,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow]
    rw [normSq_yZoom N hN R z, normSq_yZoom N hN R w]
    have hzw_conj : z + starRingEnd ℂ w =
        ((z.re + w.re : ℝ) : ℂ) + ((z.im - w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [hzw_conj]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    field_simp [hN_ne]
    ring
  rw [ginibreOuterMode_def, ginibreOuterMode_def]
  change hardWallGaugeFactor R z *
      (((N : ℂ) ^ 2)⁻¹ * (((Real.sqrt A : ℂ) * (yZoom N R z) ^ k *
          Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R z) : ℂ))) *
        starRingEnd ℂ ((Real.sqrt A : ℂ) * (yZoom N R w) ^ k *
          Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R w) : ℂ))))) *
      (hardWallGaugeFactor R w)⁻¹ = _
  rw [map_mul, map_mul, Complex.conj_ofReal]
  have hgroup :
      hardWallGaugeFactor R z *
        (((N : ℂ) ^ 2)⁻¹ * (((Real.sqrt A : ℂ) * (yZoom N R z) ^ k *
            Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R z) : ℂ))) *
          ((Real.sqrt A : ℂ) * starRingEnd ℂ ((yZoom N R w) ^ k) *
            starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) *
              (Complex.normSq (yZoom N R w) : ℂ)))))) *
        (hardWallGaugeFactor R w)⁻¹ =
      (((N : ℂ) ^ 2)⁻¹ * ((Real.sqrt A : ℂ) * (Real.sqrt A : ℂ)) *
        ((yZoom N R z) ^ k * starRingEnd ℂ ((yZoom N R w) ^ k))) *
      (hardWallGaugeFactor R z *
        Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R z) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R w) : ℂ))) *
        (hardWallGaugeFactor R w)⁻¹) := by ring
  rw [hgroup, hsqrt_sq, hpow]
  have hleft :
      ((N : ℂ) ^ 2)⁻¹ * (A : ℂ) *
        ((((R ^ 2) ^ k : ℝ) : ℂ) *
          (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
            z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k) =
      (edgePrefactor N k R : ℂ) * (Real.exp ((N : ℝ) * R ^ 2) : ℂ) *
        (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
          z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k := by
    rw [← mul_assoc, hpre]
  have hgroup2 :
      (edgePrefactor N k R : ℂ) * (Real.exp ((N : ℝ) * R ^ 2) : ℂ) *
        (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
          z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k *
        (hardWallGaugeFactor R z *
          Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R z) : ℂ)) *
          starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R w) : ℂ))) *
          (hardWallGaugeFactor R w)⁻¹) =
      (edgePrefactor N k R : ℂ) *
        (hardWallGaugeFactor R z *
          Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R z) : ℂ)) *
          starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (yZoom N R w) : ℂ))) *
          (hardWallGaugeFactor R w)⁻¹ * (Real.exp ((N : ℝ) * R ^ 2) : ℂ)) *
        (1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
          z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k := by ring
  rw [hleft, hgroup2, hexp_comb, edgeSummand_def]

/-- On $\mathbb{C}_+ \times \mathbb{C}_+$, `gaugedYKernel N R J z w` equals the finite sum
$\sum_{k \in J} \mathrm{edgeSummand}(N, k, R, z, w)$. -/
theorem gaugedYKernel_eq_sum_edgeSummand {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (J : Finset (Fin N)) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    gaugedYKernel N R J z w = ∑ k ∈ J, edgeSummand N k.1 R z w := by
  rw [gaugedYKernel_def, rescaledYKernel_def, ginibreOuterSubsetKernel_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨norm_yZoom_gt_of_re_pos hN R hz,
      norm_yZoom_gt_of_re_pos hN R hw⟩ h,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact gauged_mode_prod_eq_edgeSummand hN hR z w

/-- Exact Erlang-series ratio formula for `edgePrefactor`. -/
theorem edgePrefactor_eq_series_ratio {N k : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    edgePrefactor N k R =
      (Real.pi * (N : ℝ))⁻¹ *
        ((((N : ℝ) * R ^ 2) ^ k / (k.factorial : ℝ)) /
          ∑ j ∈ Finset.range (k + 1), ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hx_pos : 0 < (N : ℝ) * R ^ 2 := by positivity
  have hGamma : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k
  have hU_eq : Real.upperIncompleteGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2) =
      (k.factorial : ℝ) * Real.exp (-((N : ℝ) * R ^ 2)) *
        ∑ j ∈ Finset.range (k + 1), ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ) := by
    have hreg := Real.regularizedUpperGamma_of_pos_left hk_pos ((N : ℝ) * R ^ 2)
    have hser := series_rep_of_incomplete (n := k + 1) (by omega) hx_pos
    rw [hGamma] at hreg
    simp only [Nat.cast_add, Nat.cast_one] at hser
    rw [hser] at hreg
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    linarith [(div_eq_iff hfac_ne).mp hreg.symm]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hexp_ne : Real.exp (-((N : ℝ) * R ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hsum_pos : 0 < ∑ j ∈ Finset.range (k + 1), ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ) :=
    Finset.sum_pos' (fun j _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), by simp⟩
  rw [edgePrefactor_def, hU_eq]
  field_simp [hN_ne, Real.pi_ne_zero, hfac_ne, hexp_ne, hsum_pos.ne']

/-- Nonnegativity and uniform $(\pi N)^{-1}$ upper bound for `edgePrefactor`. -/
theorem edgePrefactor_nonneg_and_le {N k : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    0 ≤ edgePrefactor N k R ∧ edgePrefactor N k R ≤ (Real.pi * (N : ℝ))⁻¹ := by
  rw [edgePrefactor_eq_series_ratio hN hR]
  have hsum_pos : 0 < ∑ j ∈ Finset.range (k + 1), ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ) :=
    Finset.sum_pos' (fun j _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), by simp⟩
  have hterm_le : ((N : ℝ) * R ^ 2) ^ k / (k.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (f := fun j ↦ ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ div_nonneg (pow_nonneg (by positivity) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hratio_le : (((N : ℝ) * R ^ 2) ^ k / (k.factorial : ℝ)) /
      ∑ j ∈ Finset.range (k + 1), ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ) ≤ 1 :=
    (div_le_one hsum_pos).mpr hterm_le
  refine ⟨by positivity, ?_⟩
  calc (Real.pi * (N : ℝ))⁻¹ *
        ((((N : ℝ) * R ^ 2) ^ k / (k.factorial : ℝ)) /
          ∑ j ∈ Finset.range (k + 1), ((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ))
      ≤ (Real.pi * (N : ℝ))⁻¹ * 1 := by gcongr
    _ = (Real.pi * (N : ℝ))⁻¹ := mul_one _

/-- Bound on `‖edgeSummand N k R z w‖` in terms of `edgePrefactor N k R` on $\mathbb{C}_+$ with
`‖z‖, ‖w‖ ≤ B`. -/
theorem norm_edgeSummand_le_prefactor {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) {R B : ℝ} (hR : 0 < R)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B) :
    ‖edgeSummand N k R z w‖ ≤ edgePrefactor N k R * Real.exp (2 * B / R) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB_nn : 0 ≤ B := (norm_nonneg z).trans hzB
  have hpre := (edgePrefactor_nonneg_and_le (k := k) hN hR).1
  have hexp_norm : ‖Complex.exp (-(R : ℂ) * (z + starRingEnd ℂ w) -
      ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ)))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-(R : ℂ) * (z + starRingEnd ℂ w) -
        ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ))).re =
        -R * (z.re + w.re) - (Complex.normSq z + Complex.normSq w) / (2 * (N : ℝ)) := by
      have hdiv : ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ)) =
          (((Complex.normSq z + Complex.normSq w) / (2 * (N : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [Complex.sub_re, hdiv, Complex.ofReal_re]
      simp [Complex.mul_re, Complex.conj_re]
    rw [hre]
    have hns1 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    have hns2 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
    have hdiv_nn : 0 ≤ (Complex.normSq z + Complex.normSq w) / (2 * (N : ℝ)) := by positivity
    linarith [mul_pos hR (add_pos hz hw)]
  have hpoly_norm : ‖(1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
      z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k‖ ≤ Real.exp (2 * B / R) := by
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hfact : 1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
        z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2) =
        (1 + z / ((N : ℂ) * R)) * (1 + starRingEnd ℂ w / ((N : ℂ) * R)) := by
      field_simp [hN_ne, hR_ne]; ring
    have h1z : ‖1 + z / ((N : ℂ) * R)‖ ≤ Real.exp (B / ((N : ℝ) * R)) := by
      calc ‖1 + z / ((N : ℂ) * R)‖ ≤ ‖(1 : ℂ)‖ + ‖z / ((N : ℂ) * R)‖ := norm_add_le _ _
        _ = 1 + ‖z‖ / ((N : ℝ) * R) := by
            rw [norm_one, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg hR.le]
        _ ≤ 1 + B / ((N : ℝ) * R) := by gcongr
        _ ≤ Real.exp (B / ((N : ℝ) * R)) := by
            linarith [Real.add_one_le_exp (B / ((N : ℝ) * R))]
    have h1w : ‖1 + starRingEnd ℂ w / ((N : ℂ) * R)‖ ≤ Real.exp (B / ((N : ℝ) * R)) := by
      calc ‖1 + starRingEnd ℂ w / ((N : ℂ) * R)‖
          ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w / ((N : ℂ) * R)‖ := norm_add_le _ _
        _ = 1 + ‖w‖ / ((N : ℝ) * R) := by
            rw [norm_one, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast,
              Complex.norm_real, Real.norm_of_nonneg hR.le]
        _ ≤ 1 + B / ((N : ℝ) * R) := by gcongr
        _ ≤ Real.exp (B / ((N : ℝ) * R)) := by
            linarith [Real.add_one_le_exp (B / ((N : ℝ) * R))]
    rw [hfact, norm_pow, norm_mul]
    calc (‖1 + z / ((N : ℂ) * R)‖ * ‖1 + starRingEnd ℂ w / ((N : ℂ) * R)‖) ^ k
        ≤ (Real.exp (B / ((N : ℝ) * R)) * Real.exp (B / ((N : ℝ) * R))) ^ k := by gcongr
      _ = Real.exp ((k : ℝ) * (2 * B / ((N : ℝ) * R))) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (2 * B / R) := by
          apply Real.exp_le_exp.mpr
          have hkR : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
          calc (k : ℝ) * (2 * B / ((N : ℝ) * R))
              ≤ (N : ℝ) * (2 * B / ((N : ℝ) * R)) := by gcongr
            _ = 2 * B / R := by field_simp [hN_pos.ne', hR.ne']
  rw [edgeSummand_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpre]
  calc edgePrefactor N k R *
        ‖Complex.exp (-(R : ℂ) * (z + starRingEnd ℂ w) -
          ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ)))‖ *
        ‖(1 + (z + starRingEnd ℂ w) / ((N : ℂ) * R) +
          z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)) ^ k‖
      ≤ edgePrefactor N k R * 1 * Real.exp (2 * B / R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_norm hpre) hpoly_norm
          (norm_nonneg _) (mul_nonneg hpre zero_le_one)
    _ = edgePrefactor N k R * Real.exp (2 * B / R) := by ring

/-- Uniform bound on `‖edgeSummand N k R z w‖` for $k \le N$ and $z, w \in \mathbb{C}_+$ with
$\|z\|, \|w\| \le B$. -/
theorem norm_edgeSummand_le {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) {R B : ℝ} (hR : 0 < R)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B) :
    ‖edgeSummand N k R z w‖ ≤ Real.exp (2 * B / R) / (Real.pi * (N : ℝ)) := by
  have hpre := (edgePrefactor_nonneg_and_le (k := k) hN hR).2
  calc ‖edgeSummand N k R z w‖
      ≤ edgePrefactor N k R * Real.exp (2 * B / R) :=
        norm_edgeSummand_le_prefactor hN hk hR hz hw hzB hwB
    _ ≤ (Real.pi * (N : ℝ))⁻¹ * Real.exp (2 * B / R) := by gcongr
    _ = Real.exp (2 * B / R) / (Real.pi * (N : ℝ)) := by ring

/-- Universal uniform upper bound on `gaugedYKernel N R J z w` for all subsets `J : Finset (Fin N)`
and all `z, w ∈ Complex.openRightHalfPlane` with `‖z‖, ‖w‖ ≤ B`. -/
theorem norm_gaugedYKernel_le {N : ℕ} (hN : 0 < N) {R B : ℝ} (hR : 0 < R) (J : Finset (Fin N))
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B) :
    ‖gaugedYKernel N R J z w‖ ≤ Real.exp (2 * B / R) / Real.pi := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gaugedYKernel_eq_sum_edgeSummand hN hR J hz hw]
  calc ‖∑ k ∈ J, edgeSummand N k.1 R z w‖
      ≤ ∑ k ∈ J, ‖edgeSummand N k.1 R z w‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ J, (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
        refine Finset.sum_le_sum fun k _ ↦ norm_edgeSummand_le hN k.2.le hR hz hw hzB hwB
    _ = (J.card : ℝ) * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
        gcongr
        exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin N)
    _ = Real.exp (2 * B / R) / Real.pi := by field_simp [hN_pos.ne', Real.pi_ne_zero]

/-- Step A: uniform $O((\log N) / N)$ kernel comparison between `gaugedYKernel N R J` and the
ground subset kernel `gaugedYKernel N R (groundSubset hm).1` for typical `J`. -/
theorem gaugedYKernel_sub_ground_le {R c M B : ℝ} (hR : 0 < R) (hc1 : c ≤ 1)
    (hM : 0 ≤ M) {N : ℕ} (hN3 : 3 ≤ N) (hm : overcrowdingCount c N ≤ N)
    (J : Finset (Fin N)) (hJ : J.card = overcrowdingCount c N)
    (htyp : c < 1 →
      subsetToPartitionVec hm ⟨J, hJ⟩ ∈ typicalPartitionSet N (overcrowdingCount c N) M)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B) :
    ‖gaugedYKernel N R J z w - gaugedYKernel N R (groundSubset hm).1 z w‖ ≤
      (2 * (M + 1) * Real.exp (2 * B / R) / Real.pi) * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hN : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB_nn : 0 ≤ B := (norm_nonneg z).trans hzB
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h2 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h3
  rcases hc1.eq_or_lt with rfl | hc_lt
  · have hmN : overcrowdingCount 1 N = N := by
      rw [overcrowdingCount_def, one_mul, Nat.floor_natCast]
    have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J (by simpa [hmN] using hJ)
    have hJ0_univ : (groundSubset hm).1 = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [hmN] using (groundSubset hm).2)
    rw [hJ_univ, hJ0_univ, sub_self, norm_zero]
    positivity
  · let m : ℕ := overcrowdingCount c N
    let v : PartitionVec N m := subsetToPartitionVec hm ⟨J, hJ⟩
    have hv : v ∈ typicalPartitionSet N m M := htyp hc_lt
    rw [mem_typicalPartitionSet_iff] at hv
    have hJv : J = ((subsetToPartitionVec hm).symm v).1 := by
      have heq : (⟨J, hJ⟩ : SubsetOfCard N m) = (subsetToPartitionVec hm).symm v :=
        ((subsetToPartitionVec hm).symm_apply_apply ⟨J, hJ⟩).symm
      exact congrArg Subtype.val heq
    let J₀ : Finset (Fin N) := (groundSubset hm).1
    let D : ℕ := Nat.floor (M * Real.log (N : ℝ)) + 1
    have hD_real : (D : ℝ) ≤ M * Real.log (N : ℝ) + 1 := by
      dsimp [D]; push_cast
      linarith [Nat.floor_le (mul_nonneg hM (zero_le_one.trans hlog_ge1))]
    have hdiff_card : (J₀ \ J).card ≤ D := by
      by_cases hDm : D ≤ m
      · have hsub_lt : ∀ y ∈ J₀ \ J, N - m ≤ y.1 ∧ y.1 < N - m + D := by
          intro y hy
          obtain ⟨hy0, hyJ⟩ := Finset.mem_sdiff.mp hy
          dsimp only [J₀] at hy0
          rw [groundSubset_val_eq_filter] at hy0
          have hy_ge : N - m ≤ y.1 := (Finset.mem_filter.mp hy0).2
          refine ⟨hy_ge, ?_⟩
          by_contra hnot
          push Not at hnot
          have hsum_ge := le_sum_of_not_mem_subset hm hDm v (hJv ▸ hyJ) hnot
          have hsum_real : (D : ℝ) ≤ ∑ k : Fin m, (v.1 k : ℝ) := by exact_mod_cast hsum_ge
          have hlt_D : M * Real.log (N : ℝ) < (D : ℝ) := by
            dsimp [D]; push_cast; exact Nat.lt_floor_add_one _
          linarith [hsum_real.trans hv]
        let f : ↥(J₀ \ J) → Fin D := fun y ↦ ⟨y.1.1 - (N - m), by
          have := hsub_lt y.1 y.2; omega⟩
        have hinj : Function.Injective f := by
          intro y₁ y₂ h
          have h1 := Fin.mk.inj h
          have hy₁ := (hsub_lt y₁.1 y₁.2).1
          have hy₂ := (hsub_lt y₂.1 y₂.2).1
          exact Subtype.ext (Fin.ext (by omega))
        rw [← Fintype.card_coe (J₀ \ J), ← Fintype.card_fin D]
        exact Fintype.card_le_of_injective f hinj
      · push Not at hDm
        have hle : (J₀ \ J).card ≤ J₀.card := Finset.card_le_card Finset.sdiff_subset
        have hJ0_card : J₀.card = m := (groundSubset hm).2
        omega
    have hsymm_card : (J \ J₀).card = (J₀ \ J).card := by
      have h1 := Finset.card_sdiff_add_card_inter J J₀
      have h2 := Finset.card_sdiff_add_card_inter J₀ J
      have hJ0_card : J₀.card = m := (groundSubset hm).2
      rw [Finset.inter_comm] at h2
      omega
    rw [gaugedYKernel_eq_sum_edgeSummand hN hR J hz hw,
      gaugedYKernel_eq_sum_edgeSummand hN hR J₀ hz hw]
    have hsum_eq : (∑ k ∈ J, edgeSummand N k.1 R z w) -
        ∑ k ∈ J₀, edgeSummand N k.1 R z w =
        (∑ k ∈ J \ J₀, edgeSummand N k.1 R z w) -
          ∑ k ∈ J₀ \ J, edgeSummand N k.1 R z w := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : J ∩ J₀ ⊆ J),
        ← Finset.sum_sdiff (Finset.inter_subset_right : J ∩ J₀ ⊆ J₀),
        Finset.sdiff_inter_self_right, Finset.sdiff_inter_self_left]
      ring
    rw [hsum_eq]
    have hb1 : ‖∑ k ∈ J \ J₀, edgeSummand N k.1 R z w‖ ≤
        (J \ J₀).card * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
      calc ‖∑ k ∈ J \ J₀, edgeSummand N k.1 R z w‖
          ≤ ∑ k ∈ J \ J₀, ‖edgeSummand N k.1 R z w‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ J \ J₀, (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) :=
            Finset.sum_le_sum fun k _ ↦ norm_edgeSummand_le hN k.2.le hR hz hw hzB hwB
        _ = (J \ J₀).card * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hb2 : ‖∑ k ∈ J₀ \ J, edgeSummand N k.1 R z w‖ ≤
        (J₀ \ J).card * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
      calc ‖∑ k ∈ J₀ \ J, edgeSummand N k.1 R z w‖
          ≤ ∑ k ∈ J₀ \ J, ‖edgeSummand N k.1 R z w‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ J₀ \ J, (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) :=
            Finset.sum_le_sum fun k _ ↦ norm_edgeSummand_le hN k.2.le hR hz hw hzB hwB
        _ = (J₀ \ J).card * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖(∑ k ∈ J \ J₀, edgeSummand N k.1 R z w) - ∑ k ∈ J₀ \ J, edgeSummand N k.1 R z w‖
        ≤ ‖∑ k ∈ J \ J₀, edgeSummand N k.1 R z w‖ +
            ‖∑ k ∈ J₀ \ J, edgeSummand N k.1 R z w‖ := norm_sub_le _ _
      _ ≤ (J \ J₀).card * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) +
            (J₀ \ J).card * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := add_le_add hb1 hb2
      _ ≤ (2 * (D : ℝ)) * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
          rw [hsymm_card]
          have hDc : ((J₀ \ J).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdiff_card
          nlinarith [show (0 : ℝ) ≤ Real.exp (2 * B / R) / (Real.pi * (N : ℝ)) by positivity]
      _ ≤ (2 * ((M + 1) * Real.log (N : ℝ))) * (Real.exp (2 * B / R) / (Real.pi * (N : ℝ))) := by
          have h1 : (D : ℝ) ≤ (M + 1) * Real.log (N : ℝ) := by linarith
          gcongr
      _ = (2 * (M + 1) * Real.exp (2 * B / R) / Real.pi) * (Real.log (N : ℝ) / (N : ℝ)) := by ring

private lemma sq_mul_half_pow_le (k : ℕ) :
    ((k : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k - 1) ≤ 32 * (3 / 4 : ℝ) ^ k := by
  have hbase : (k : ℝ) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases le_or_gt k 4 with hk4 | hk4
      · interval_cases k <;> norm_num
      · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
          push_cast; nlinarith
        calc ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := hstep
          _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ k) := by gcongr
          _ = 16 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
  rcases k with _ | k
  · norm_num
  · calc ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k + 1 - 1)
        = 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [Nat.add_sub_cancel, pow_succ']; ring
      _ ≤ 2 * (16 * (3 / 2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by gcongr
      _ = 32 * (3 / 4 : ℝ) ^ (k + 1) := by
          rw [show 2 * (16 * (3 / 2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ (k + 1) =
              32 * (((3 / 2 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) ^ (k + 1))) by ring,
            ← mul_pow]
          norm_num

/-- Uniform error bound for `edgePrefactor N n R` in the small-index regime $n \le N R^2 / 2$. -/
theorem edgePrefactor_small_n_bound {N n : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (hn : (n : ℝ) ≤ (N : ℝ) * R ^ 2 / 2) :
    |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| ≤
      (Real.pi * (N : ℝ))⁻¹ * (128 / ((N : ℝ) * R ^ 2) + (1 / 2 : ℝ) ^ n) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let x : ℝ := (N : ℝ) * R ^ 2
  have hx_pos : 0 < x := by positivity
  let r : ℝ := (n : ℝ) / x
  have hr_nn : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := (div_le_iff₀ hx_pos).mpr (by dsimp [x]; linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  let Sn : ℝ := ∑ k ∈ Finset.range (n + 1), ∏ l ∈ Finset.range k, ((n - l : ℝ) / x)
  have hSn_eq :
      (∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ)) / (x ^ n / (n.factorial : ℝ)) =
        Sn := by
    rw [Finset.sum_div, ← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_nk : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hdesc : ∏ l ∈ Finset.range k, ((n - l : ℝ) / x) =
        (n.descFactorial k : ℝ) / x ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      congr 1
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ n := (Finset.mem_range.mp hl).le.trans hk_le
      rw [Nat.cast_sub hl_le]
    have hdesc_fac : (n.descFactorial k : ℝ) = (n.factorial : ℝ) / ((n - k).factorial : ℝ) := by
      have hdiv : n.descFactorial k * (n - k).factorial = n.factorial := by
        rw [Nat.descFactorial_eq_div hk_le,
          Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n k))]
      have hcast : (n.descFactorial k : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast hdiv
      exact eq_div_of_mul_eq hfac_nk hcast
    rw [hdesc, hdesc_fac]
    have hx_split : x ^ n = x ^ (n - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [hx_split]
    field_simp [hfac_n, hfac_nk, pow_ne_zero (n - k) hx_pos.ne', pow_ne_zero k hx_pos.ne']
  have hSn_ge_one : 1 ≤ Sn := by
    have h0 : ∏ l ∈ Finset.range 0, ((n - l : ℝ) / x) = 1 := by simp
    rw [← h0]
    refine Finset.single_le_sum
      (f := fun k ↦ ∏ l ∈ Finset.range k, (((n : ℝ) - (l : ℝ)) / x))
      (fun k hk ↦ ?_) (Finset.mem_range.mpr (Nat.succ_pos n))
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.prod_nonneg fun l hl ↦ ?_
    have hl_le : l ≤ n := (Finset.mem_range.mp hl).le.trans hk_le
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl_le)) hx_pos.le
  have hSn_le_geom : Sn ≤ ∑ k ∈ Finset.range (n + 1), r ^ k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc ∏ l ∈ Finset.range k, ((n - l : ℝ) / x)
        ≤ ∏ _l ∈ Finset.range k, r := by
          refine Finset.prod_le_prod₀ (fun l hl ↦ ?_) (fun l _ ↦ ?_)
          · have hl_le : l ≤ n := (Finset.mem_range.mp hl).le.trans hk_le
            exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl_le)) hx_pos.le
          · dsimp [r]
            exact div_le_div_of_nonneg_right (sub_le_self (n : ℝ) (Nat.cast_nonneg l)) hx_pos.le
      _ = r ^ k := by rw [Finset.prod_const, Finset.card_range]
  have hgeom_le : ∑ k ∈ Finset.range (n + 1), r ^ k ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq (by linarith : r ≠ 1)]
    have hnum : 1 - r ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hr_nn (n + 1)]
    calc (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) := by
          field_simp [(by linarith : r - 1 ≠ 0), h1r_pos.ne']; ring
      _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum h1r_pos.le
      _ = (1 - r)⁻¹ := one_div _
  have hSn_diff_le : (1 - r)⁻¹ - Sn ≤ 128 / x + (1 / 2 : ℝ) ^ n := by
    have htail : (1 - r)⁻¹ - ∑ k ∈ Finset.range (n + 1), r ^ k ≤ (1 / 2 : ℝ) ^ n := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have heq : (1 - r)⁻¹ - (r ^ (n + 1) - 1) / (r - 1) = r ^ (n + 1) / (1 - r) := by
        field_simp [h1r_pos.ne', (by linarith : r - 1 ≠ 0)]; ring
      rw [heq]
      calc r ^ (n + 1) / (1 - r) ≤ (1 / 2 : ℝ) ^ (n + 1) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ hr_nn hr_half (n + 1))
              (by norm_num) (by linarith)
        _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hterm_diff : ∀ k ∈ Finset.range (n + 1),
        r ^ k - ∏ l ∈ Finset.range k, ((n - l : ℝ) / x) ≤
          ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k - 1)) / x := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let u : Fin k → ℂ := fun _ ↦ (r : ℂ)
      let v : Fin k → ℂ := fun l ↦ (((n - (l.1 : ℝ)) / x : ℝ) : ℂ)
      have huv : ∀ l : Fin k, ‖u l‖ ≤ r ∧ ‖v l‖ ≤ r ∧ ‖u l - v l‖ ≤ (k : ℝ) / x := by
        intro l
        have hl_lt : l.1 < k := l.2
        have hl_le : l.1 ≤ n := hl_lt.le.trans hk_le
        have hvl_nn : 0 ≤ ((n : ℝ) - (l.1 : ℝ)) / x :=
          div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl_le)) hx_pos.le
        have hvl_le : ((n : ℝ) - (l.1 : ℝ)) / x ≤ r := by
          dsimp [r]
          exact div_le_div_of_nonneg_right (sub_le_self (n : ℝ) (Nat.cast_nonneg l.1)) hx_pos.le
        refine ⟨by dsimp [u]; rw [Complex.norm_real, Real.norm_of_nonneg hr_nn],
          by dsimp [v]; rw [Complex.norm_real, Real.norm_of_nonneg hvl_nn]; exact hvl_le, ?_⟩
        dsimp [u, v, r]
        rw [← Complex.ofReal_sub, Complex.norm_real,
          show (n : ℝ) / x - ((n : ℝ) - (l.1 : ℝ)) / x = (l.1 : ℝ) / x by ring,
          Real.norm_of_nonneg (by positivity)]
        gcongr
      have hnp := norm_prod_sub_prod_le hr_nn (by positivity : 0 ≤ (k : ℝ) / x) huv
      have hprod_u : (∏ l : Fin k, u l) = ((r ^ k : ℝ) : ℂ) := by
        simp [u, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_v : (∏ l : Fin k, v l) =
          ((∏ l ∈ Finset.range k, ((n - (l : ℝ)) / x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        exact Fin.prod_univ_eq_prod_range
          (fun l ↦ ((((n : ℝ) - (l : ℝ)) / x : ℝ) : ℂ)) k
      rw [hprod_u, hprod_v, ← Complex.ofReal_sub, Complex.norm_real] at hnp
      have hr_pow_le : r ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ hr_nn hr_half (k - 1)
      calc r ^ k - ∏ l ∈ Finset.range k, ((n - l : ℝ) / x)
          ≤ |r ^ k - ∏ l ∈ Finset.range k, ((n - l : ℝ) / x)| := le_abs_self _
        _ ≤ (k : ℝ) * r ^ (k - 1) * ((k : ℝ) / x) := hnp
        _ ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * ((k : ℝ) / x) := by gcongr
        _ = ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k - 1)) / x := by ring
    have hsum_diff : (∑ k ∈ Finset.range (n + 1), r ^ k) - Sn ≤ 128 / x := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.range (n + 1), (r ^ k - ∏ l ∈ Finset.range k, ((n - l : ℝ) / x))
          ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k - 1)) / x :=
            Finset.sum_le_sum hterm_diff
        _ ≤ ∑ k ∈ Finset.range (n + 1), (32 * (3 / 4 : ℝ) ^ k) / x := by
            refine Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
              (sq_mul_half_pow_le k) hx_pos.le
        _ = (32 / x) * ∑ k ∈ Finset.range (n + 1), (3 / 4 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ (32 / x) * 4 := by
            gcongr
            rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
            have h0 : 0 ≤ (3 / 4 : ℝ) ^ (n + 1) := by positivity
            linarith [show ((3 / 4 : ℝ) ^ (n + 1) - 1) / (3 / 4 - 1) =
              4 * (1 - (3 / 4 : ℝ) ^ (n + 1)) by ring]
        _ = 128 / x := by ring
    linarith
  have hpre_eq : edgePrefactor N n R = (Real.pi * (N : ℝ))⁻¹ * Sn⁻¹ := by
    rw [edgePrefactor_eq_series_ratio hN hR, ← hSn_eq, inv_div]
  have hr_sub_eq : (Real.pi * (N : ℝ))⁻¹ * (1 - r) =
      (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2) := by
    dsimp [r, x]
    field_simp [hN_pos.ne', Real.pi_ne_zero, hR.ne']
  rw [hpre_eq, ← hr_sub_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * (N : ℝ)))]
  gcongr
  have hSn_inv_nonneg : 0 ≤ Sn⁻¹ - (1 - r) := by
    have : Sn ≤ (1 - r)⁻¹ := hSn_le_geom.trans hgeom_le
    have := inv_anti₀ (by positivity : 0 < Sn) this
    rw [inv_inv] at this
    linarith
  rw [abs_of_nonneg hSn_inv_nonneg]
  have halg : Sn⁻¹ - (1 - r) = ((1 - r) / Sn) * ((1 - r)⁻¹ - Sn) := by
    field_simp [(by positivity : 0 < Sn).ne', h1r_pos.ne']
  rw [halg]
  have hfac_le : (1 - r) / Sn ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc ((1 - r) / Sn) * ((1 - r)⁻¹ - Sn)
      ≤ 1 * ((1 - r)⁻¹ - Sn) :=
        mul_le_mul_of_nonneg_right hfac_le (by linarith [hSn_le_geom.trans hgeom_le])
    _ = (1 - r)⁻¹ - Sn := one_mul _
    _ ≤ 128 / x + (1 / 2 : ℝ) ^ n := hSn_diff_le

/-- Uniform error bound for `edgePrefactor N n R` in the intermediate regime
$N R^2 / 2 < n \le N R^2 - \sqrt{N} \log N$. -/
theorem edgePrefactor_asymp_mid {R : ℝ} (hR : 0 < R) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ n : ℕ, (N : ℝ) * R ^ 2 / 2 < (n : ℝ) →
        (n : ℝ) ≤ (N : ℝ) * R ^ 2 - Real.sqrt (N : ℝ) * Real.log (N : ℝ) →
        |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| ≤
          C₁ / (N : ℝ) ^ 2 + C₂ / ((N : ℝ) * ((N : ℝ) * R ^ 2 - (n : ℝ) - 1)) := by
  obtain ⟨C, hC, A₀, hA₀, hasymp⟩ := incomplete_gamma_upper_asymp (by norm_num : (1 : ℝ) < 2)
  let B₀ : ℝ := 2 * A₀ / R ^ 2 + (R + 2) ^ 2 + 16 * C / R ^ 2 +
    Real.exp (4 * Real.sqrt C * R + R + 2) + 16
  let N₁ : ℕ := Nat.ceil B₀ + 16
  refine ⟨(2 * (2 * C + 1) + 1) / (Real.pi * R ^ 2), by positivity,
    (2 * C + 1) / Real.pi, by positivity, N₁, fun N hN n hn_lo hn_hi ↦ ?_⟩
  have hN_ge16 : 16 ≤ N := by dsimp [N₁] at hN; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge_real : B₀ ≤ (N : ℝ) :=
    (Nat.le_ceil B₀).trans (by exact_mod_cast (by dsimp [N₁] at hN; omega : Nat.ceil B₀ ≤ N))
  have hlog_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have hexp2 : Real.exp 2 ≤ (N : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he := Real.exp_one_lt_d9
      have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge16
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hexp2
  have hlog_ge_exp : 4 * Real.sqrt C * R + R + 2 ≤ Real.log (N : ℝ) := by
    have hexp_le : Real.exp (4 * Real.sqrt C * R + R + 2) ≤ (N : ℝ) := by
      dsimp [B₀] at hN_ge_real
      linarith [show 0 ≤ 2 * A₀ / R ^ 2 + (R + 2) ^ 2 + 16 * C / R ^ 2 + 16 by positivity]
    rw [← Real.log_exp (4 * Real.sqrt C * R + R + 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  let a : ℝ := (n : ℝ) + 1
  let z : ℝ := (N : ℝ) * R ^ 2
  let lam : ℝ := z / a
  have ha_ge_half : z / 2 < a := by dsimp [a, z]; linarith
  have ha_ge_A₀ : A₀ ≤ a := by
    have hz_ge : 2 * A₀ ≤ z := by
      have h1 : 2 * A₀ / R ^ 2 ≤ (N : ℝ) := by
        dsimp [B₀] at hN_ge_real
        linarith [show 0 ≤ (R + 2) ^ 2 + 16 * C / R ^ 2 +
          Real.exp (4 * Real.sqrt C * R + R + 2) + 16 by positivity]
      dsimp [z]; exact (div_le_iff₀ (sq_pos_of_pos hR)).mp h1
    linarith
  have ha_pos : 0 < a := by linarith [hA₀.trans ha_ge_A₀]
  have hz_pos : 0 < z := by positivity
  have hsqrtN_ge : 4 ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast hN_ge16
  have hza_ge : Real.sqrt (N : ℝ) * Real.log (N : ℝ) - 1 ≤ z - a := by dsimp [a, z]; linarith
  have hR_sqrtN_le : R * Real.sqrt (N : ℝ) ≤ z - a := by
    have h1 : R + 1 ≤ Real.log (N : ℝ) := by linarith [show 0 ≤ 4 * Real.sqrt C * R by positivity]
    have h2 : (R + 1) * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by nlinarith
    nlinarith
  have hza_pos : 0 < z - a := by
    have h1 : 0 < R * Real.sqrt (N : ℝ) := by positivity
    linarith
  have hlam_gt1 : 1 < lam := (one_lt_div ha_pos).mpr (by linarith)
  have hlam_le2 : lam ≤ 2 := (div_le_iff₀ ha_pos).mpr (by linarith)
  have hza_prod : 1 ≤ (lam - 1) * Real.sqrt a := by
    have hlam_sub : lam - 1 = (z - a) / a := by dsimp [lam]; field_simp [ha_pos.ne']
    have hsqrt_a : Real.sqrt a ≤ Real.sqrt z := Real.sqrt_le_sqrt (by linarith)
    have hsqrt_z : Real.sqrt z = R * Real.sqrt (N : ℝ) := by
      dsimp [z]; rw [Real.sqrt_mul hN_pos.le, Real.sqrt_sq hR.le, mul_comm]
    rw [hlam_sub, div_mul_eq_mul_div, one_le_div ha_pos]
    calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha_pos.le).symm
      _ ≤ Real.sqrt z * Real.sqrt a := by gcongr
      _ = (R * Real.sqrt (N : ℝ)) * Real.sqrt a := by rw [hsqrt_z]
      _ ≤ (z - a) * Real.sqrt a := by gcongr
  have hQ_bound := hasymp ha_ge_A₀ hlam_gt1 hlam_le2 hza_prod
  rw [show lam * a = z from div_mul_cancel₀ z ha_pos.ne'] at hQ_bound
  let M : ℝ := Real.exp (-a * (lam - 1 - Real.log lam)) /
    (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let S : ℝ := Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)
  have hS_pos : 0 < S := by positivity
  have hG_eq : Real.Gamma a = (n.factorial : ℝ) := by
    dsimp [a]; simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial n
  have hG_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
  have hS_lt_G : S < Real.Gamma a := Real.sqrt_two_pi_mul_rpow_lt_Gamma ha_pos
  have hG_lt_S : Real.Gamma a < S * Real.exp (1 / (12 * a)) :=
    Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ha_pos
  have hSM_eq : S * M = z ^ (n + 1) * Real.exp (-z) / (z - a) := by
    dsimp [S, M, lam]
    have hlam_sub : z / a - 1 = (z - a) / a := by field_simp [ha_pos.ne']
    rw [hlam_sub]
    have hexp_a : Real.exp (-a) * Real.exp (-a * (z / a - 1 - Real.log (z / a))) =
        z ^ (n + 1) * Real.exp (-z) / a ^ (n + 1) := by
      rw [← Real.exp_add]
      have halg : -a + -a * (z / a - 1 - Real.log (z / a)) =
          -z + (Real.log z * a - Real.log a * a) := by
        rw [Real.log_div hz_pos.ne' ha_pos.ne']
        field_simp [ha_pos.ne']; ring
      rw [halg, Real.exp_add, Real.exp_sub, Real.exp_mul, Real.exp_log hz_pos,
        Real.exp_mul, Real.exp_log ha_pos]
      have ha_pow : a ^ a = a ^ (n + 1) := by
        dsimp [a]; rw [← Nat.cast_add_one, Real.rpow_natCast]
      have hz_pow : z ^ a = z ^ (n + 1) := by
        dsimp [a]; rw [← Nat.cast_add_one, Real.rpow_natCast]
      rw [ha_pow, hz_pow]; ring
    have ha_rpow : a ^ (a - 1 / 2) / Real.sqrt a = a ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ha_pos,
        show a - 1 / 2 - 1 / 2 = (n : ℝ) by dsimp [a]; ring, Real.rpow_natCast]
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a) *
          (Real.exp (-a * ((z - a) / a - Real.log (z / a))) /
            (Real.sqrt (2 * Real.pi) * ((z - a) / a) * Real.sqrt a))
        = (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
            (a ^ (a - 1 / 2) / Real.sqrt a) * (a / (z - a)) *
            (Real.exp (-a) * Real.exp (-a * ((z - a) / a - Real.log (z / a)))) := by
          field_simp [hpi_ne, ha_pos.ne', hza_pos.ne']
      _ = 1 * a ^ n * (a / (z - a)) * (z ^ (n + 1) * Real.exp (-z) / a ^ (n + 1)) := by
          rw [div_self hpi_ne, ha_rpow, ← hlam_sub, hexp_a]
      _ = z ^ (n + 1) * Real.exp (-z) / (z - a) := by
          rw [one_mul, pow_succ]
          field_simp [ha_pos.ne', hza_pos.ne']
          ring
  let η : ℝ := 1 / a + 1 / (a * (lam - 1) ^ 2)
  have hη_pos : 0 < η := by positivity
  have hlam_sub_sq : a * (lam - 1) ^ 2 = (z - a) ^ 2 / a := by
    dsimp [lam]; field_simp [ha_pos.ne']
  have hη_le : C * η ≤ 1 / 2 := by
    have h1 : 1 / a ≤ 1 / (4 * C) := by
      have hN_c : 16 * C / R ^ 2 ≤ (N : ℝ) := by
        dsimp [B₀] at hN_ge_real
        linarith [show 0 ≤ 2 * A₀ / R ^ 2 + (R + 2) ^ 2 +
          Real.exp (4 * Real.sqrt C * R + R + 2) + 16 by positivity]
      have hz_c : 8 * C ≤ z := by
        dsimp [z]
        calc 8 * C ≤ 16 * C := by linarith [hC]
          _ = (16 * C / R ^ 2) * R ^ 2 := by field_simp [hR.ne']
          _ ≤ (N : ℝ) * R ^ 2 := by gcongr
      rw [div_le_div_iff₀ ha_pos (by positivity)]
      dsimp [z] at ha_ge_half
      linarith
    have h2 : 1 / (a * (lam - 1) ^ 2) ≤ 1 / (4 * C) := by
      rw [hlam_sub_sq, one_div_div]
      have hza_big : Real.sqrt (N : ℝ) * Real.log (N : ℝ) / 2 ≤ z - a := by
        have hsqrt_log : 2 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by nlinarith
        linarith
      have hsq : (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / 4 ≤ (z - a) ^ 2 := by
        calc (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / 4
            = (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / 2) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
          _ ≤ (z - a) ^ 2 := by gcongr
      have hlog_sq_c : 16 * C * R ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
        have h1' : 4 * Real.sqrt C * R ≤ Real.log (N : ℝ) := by linarith
        calc 16 * C * R ^ 2 = (4 * Real.sqrt C * R) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]; ring
          _ ≤ (Real.log (N : ℝ)) ^ 2 := by gcongr
      calc a / (z - a) ^ 2 ≤ z / ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 / 4) := by
            gcongr; linarith
        _ = 4 * R ^ 2 / (Real.log (N : ℝ)) ^ 2 := by dsimp [z]; field_simp [hN_pos.ne']
        _ ≤ 4 * R ^ 2 / (16 * C * R ^ 2) := by gcongr
        _ = 1 / (4 * C) := by field_simp [hR.ne', hC.ne']; ring
    calc C * η = C * (1 / a + 1 / (a * (lam - 1) ^ 2)) := rfl
      _ ≤ C * (1 / (4 * C) + 1 / (4 * C)) := by gcongr
      _ = 1 / 2 := by field_simp [hC.ne']; ring
  let Q : ℝ := Real.regularizedUpperGamma a z
  have hQ_ge : M / 2 ≤ Q := by
    have habs := (abs_le.mp hQ_bound).1
    have hCM : C * M * η ≤ M / 2 := by
      calc C * M * η = M * (C * η) := by ring
        _ ≤ M * (1 / 2) := by gcongr
        _ = M / 2 := by ring
    dsimp [Q]; linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (half_pos hM_pos) hQ_ge
  let u : ℝ := S / Real.Gamma a
  let v : ℝ := M / Q
  have hu_lt1 : u < 1 := (div_lt_one hG_pos).mpr hS_lt_G
  have hu_pos : 0 < u := div_pos hS_pos hG_pos
  have hu_ge : 1 - 1 / (12 * a) ≤ u := by
    have h1 : Real.exp (-(1 / (12 * a))) < u := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) hG_pos]
      simpa only [one_mul] using hG_lt_S
    linarith [Real.add_one_le_exp (-(1 / (12 * a)))]
  have hu_abs : |u - 1| ≤ η := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hu_lt1)]
    have h1 : 1 / (12 * a) ≤ 1 / a := one_div_le_one_div_of_le ha_pos (by linarith)
    dsimp [η]; linarith [show 0 < 1 / (a * (lam - 1) ^ 2) by positivity]
  have hv_pos : 0 < v := div_pos hM_pos hQ_pos
  have hv_abs : |v - 1| ≤ 2 * C * η := by
    rw [show v - 1 = (M - Q) / Q by dsimp [v]; field_simp [hQ_pos.ne'], abs_div,
      abs_of_pos hQ_pos, abs_sub_comm]
    calc |Q - M| / Q ≤ (C * M * η) / (M / 2) :=
          div_le_div₀ (by positivity) hQ_bound (half_pos hM_pos) hQ_ge
      _ = 2 * C * η := by field_simp [hM_pos.ne']
  have huv_abs : |u * v - 1| ≤ (2 * C + 1) * η := by
    rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
    calc |u * (v - 1) + (u - 1)| ≤ |u * (v - 1)| + |u - 1| := abs_add_le _ _
      _ = u * |v - 1| + |u - 1| := by rw [abs_mul, abs_of_pos hu_pos]
      _ ≤ 1 * (2 * C * η) + η := by gcongr
      _ = (2 * C + 1) * η := by ring
  have hpre_factor : edgePrefactor N n R = ((z - a) / ((N : ℝ) * Real.pi * z)) * (u * v) := by
    have hU : Real.upperIncompleteGamma ((n : ℝ) + 1) z = Real.Gamma a * Q := by
      dsimp [Q, a]
      rw [Real.regularizedUpperGamma_of_pos_left ha_pos z, mul_div_cancel₀ _ hG_pos.ne']
    have hprod_eq : ((z - a) / ((N : ℝ) * Real.pi * z)) * (u * v) =
        z ^ n * Real.exp (-z) / ((N : ℝ) * Real.pi * (Real.Gamma a * Q)) := by
      dsimp [u, v]
      have halg1 : ((z - a) / ((N : ℝ) * Real.pi * z)) * ((S / Real.Gamma a) * (M / Q)) =
          (z - a) * (S * M) / ((N : ℝ) * Real.pi * z * (Real.Gamma a * Q)) := by ring
      have hnum_eq : (z - a) * (z ^ (n + 1) * Real.exp (-z) / (z - a)) =
          z * (z ^ n * Real.exp (-z)) := by
        rw [mul_div_cancel₀ _ hza_pos.ne', pow_succ]
        ring
      rw [halg1, hSM_eq, hnum_eq]
      field_simp [hN_pos.ne', Real.pi_ne_zero, hz_pos.ne', hG_pos.ne', hQ_pos.ne']
    rw [edgePrefactor_def]
    change z ^ n * Real.exp (-z) /
        ((N : ℝ) * Real.pi * Real.upperIncompleteGamma ((n : ℝ) + 1) z) = _
    rw [hU, hprod_eq]
  have hterm_diff : |(z - a) / ((N : ℝ) * Real.pi * z) -
      (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| =
      1 / (Real.pi * R ^ 2) / (N : ℝ) ^ 2 := by
    have heq : (z - a) / ((N : ℝ) * Real.pi * z) -
        (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2) =
        -(1 / (Real.pi * R ^ 2) / (N : ℝ) ^ 2) := by
      dsimp [z, a]
      field_simp [hN_pos.ne', Real.pi_ne_zero, hR.ne']
      ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
  have hmain_err : |edgePrefactor N n R - (z - a) / ((N : ℝ) * Real.pi * z)| ≤
      (2 * (2 * C + 1) / (Real.pi * R ^ 2)) / (N : ℝ) ^ 2 +
        ((2 * C + 1) / Real.pi) / ((N : ℝ) * (z - a)) := by
    rw [hpre_factor,
      show ((z - a) / ((N : ℝ) * Real.pi * z)) * (u * v) - (z - a) / ((N : ℝ) * Real.pi * z) =
        ((z - a) / ((N : ℝ) * Real.pi * z)) * (u * v - 1) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    have hpiece1 : ((z - a) / ((N : ℝ) * Real.pi * z)) * (1 / a) ≤
        2 / (Real.pi * R ^ 2 * (N : ℝ) ^ 2) := by
      have h1 : (z - a) / z ≤ 1 := (div_le_one hz_pos).mpr (by linarith)
      have h2 : 1 / a ≤ 2 / ((N : ℝ) * R ^ 2) := by
        rw [div_le_div_iff₀ ha_pos (by positivity)]; dsimp [z] at ha_ge_half; linarith
      calc ((z - a) / ((N : ℝ) * Real.pi * z)) * (1 / a)
          = ((z - a) / z) * (1 / a) / ((N : ℝ) * Real.pi) := by ring
        _ ≤ 1 * (2 / ((N : ℝ) * R ^ 2)) / ((N : ℝ) * Real.pi) := by gcongr
        _ = 2 / (Real.pi * R ^ 2 * (N : ℝ) ^ 2) := by ring
    have hpiece2 : ((z - a) / ((N : ℝ) * Real.pi * z)) * (1 / (a * (lam - 1) ^ 2)) ≤
        1 / (Real.pi * (N : ℝ) * (z - a)) := by
      rw [hlam_sub_sq, one_div_div]
      have ha_le_z : a / z ≤ 1 := (div_le_one hz_pos).mpr (by linarith)
      calc ((z - a) / ((N : ℝ) * Real.pi * z)) * (a / (z - a) ^ 2)
          = (a / z) / (Real.pi * (N : ℝ) * (z - a)) := by
            field_simp [hN_pos.ne', Real.pi_ne_zero, hz_pos.ne', hza_pos.ne']
        _ ≤ 1 / (Real.pi * (N : ℝ) * (z - a)) := by gcongr
    calc ((z - a) / ((N : ℝ) * Real.pi * z)) * |u * v - 1|
        ≤ ((z - a) / ((N : ℝ) * Real.pi * z)) * ((2 * C + 1) * η) := by gcongr
      _ = (2 * C + 1) * (((z - a) / ((N : ℝ) * Real.pi * z)) * (1 / a) +
            ((z - a) / ((N : ℝ) * Real.pi * z)) * (1 / (a * (lam - 1) ^ 2))) := by
          dsimp [η]; ring
      _ ≤ (2 * C + 1) * (2 / (Real.pi * R ^ 2 * (N : ℝ) ^ 2) +
            1 / (Real.pi * (N : ℝ) * (z - a))) := by gcongr
      _ = (2 * (2 * C + 1) / (Real.pi * R ^ 2)) / (N : ℝ) ^ 2 +
            ((2 * C + 1) / Real.pi) / ((N : ℝ) * (z - a)) := by
          field_simp [Real.pi_ne_zero, hR.ne', hN_pos.ne', hza_pos.ne']
  calc |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)|
      = |(edgePrefactor N n R - (z - a) / ((N : ℝ) * Real.pi * z)) +
          ((z - a) / ((N : ℝ) * Real.pi * z) -
            (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2))| := by congr 1; ring
    _ ≤ |edgePrefactor N n R - (z - a) / ((N : ℝ) * Real.pi * z)| +
          |(z - a) / ((N : ℝ) * Real.pi * z) -
            (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| := abs_add_le _ _
    _ ≤ ((2 * (2 * C + 1) / (Real.pi * R ^ 2)) / (N : ℝ) ^ 2 + ((2 * C + 1) / Real.pi) /
            ((N : ℝ) * (z - a))) + 1 / (Real.pi * R ^ 2) / (N : ℝ) ^ 2 := by rw [hterm_diff]; gcongr
    _ = ((2 * (2 * C + 1) + 1) / (Real.pi * R ^ 2)) / (N : ℝ) ^ 2 +
          ((2 * C + 1) / Real.pi) / ((N : ℝ) * ((N : ℝ) * R ^ 2 - (n : ℝ) - 1)) := by
        dsimp [z, a]; ring

end

end Papers.arxiv_2511_12654
