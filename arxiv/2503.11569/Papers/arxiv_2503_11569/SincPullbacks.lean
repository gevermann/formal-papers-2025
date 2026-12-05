module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Sinc.DoubleExpTransform
public import PaperLib.NumericalAnalysis.Approximation.Sinc.StripApprox
public import Papers.arxiv_2503_11569.SincProjectors

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sinc Pullback Change-of-Variables and Strip-Envelope Tail Estimates

This module proves the definite and indefinite pullback change-of-variables identities for the
single-exponential (`SE`) and double-exponential (`DE`) Sinc transformations together with
strip-decay and finite-cutoff tail lemmas used in the error analyses of Section 2, Section 3, and
Section 6 of `VolterraFredholm.tex` (`arXiv:2503.11569v3`).

## Main declarations

* `Papers.arxiv_2503_11569.intervalIntegrable_of_endpoint_rpow`,
  `Papers.arxiv_2503_11569.integrable_of_norm_le_exp_abs`,
  `Papers.arxiv_2503_11569.hasBiExpStripDecay_of_cosh_sinh_bound`,
  `Papers.arxiv_2503_11569.pullback_intervalIntegrals_eq`.
* `Papers.arxiv_2503_11569.intervalIntegral_eq_pullback_se`,
  `Papers.arxiv_2503_11569.intervalIntegral_Ioo_eq_pullback_se`,
  `Papers.arxiv_2503_11569.intervalIntegral_eq_pullback_de`,
  `Papers.arxiv_2503_11569.intervalIntegral_Ioo_eq_pullback_de`,
  `Papers.arxiv_2503_11569.intervalIntegral_eq_pullback_de_strip`,
  `Papers.arxiv_2503_11569.intervalIntegral_Ioo_eq_pullback_de_strip`,
  `Papers.arxiv_2503_11569.exists_norm_mul_deComplexDeriv_le_strip`.
* `Papers.arxiv_2503_11569.seStepIds`,
  `Papers.arxiv_2503_11569.deSinhRatio_le`,
  `Papers.arxiv_2503_11569.deTailExp_le`,
  `Papers.arxiv_2503_11569.deFiniteCutoffBounds`,
  `Papers.arxiv_2503_11569.deCoshSinhTailBound`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Supporting pullback and strip-envelope machinery for Section 2.2–2.3 and Section 6.5–6.6.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2503_11569

private lemma abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    have hs' : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x :=
      fun x ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun x _ ↦ (hs' x).differentiableAt.differentiableWithinAt) fun x _ ↦ by
        rw [(hs' x).deriv]; linarith [Real.one_le_cosh x]
    simpa using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]; exact hpos u hu
  · have hs := hpos (-u) (neg_nonneg.mpr hu)
    rw [Real.sinh_neg] at hs
    rw [abs_of_nonpos hu, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu)]
    linarith

/-- Continuity of `Sinc.seDeriv a b` on `ℝ`. -/
theorem continuous_seDeriv (a b : ℝ) : Continuous (Sinc.seDeriv a b) := by
  rw [funext (Sinc.seDeriv_def a b)]
  exact Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity

/-- Continuity of `Sinc.deDeriv a b` on `ℝ`. -/
theorem continuous_deDeriv (a b : ℝ) : Continuous (Sinc.deDeriv a b) := by
  rw [funext (Sinc.deDeriv_def a b)]
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity

/-- Interval integrability on `[a, b]` under continuity on `(a, b)` and an endpoint power bound
`L * (t - a)^(α - 1) * (b - t)^(α - 1)` for `α > 0`. -/
theorem intervalIntegrable_of_endpoint_rpow {a b α L : ℝ} {f : ℂ → ℂ}
    (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    (hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioo a b))
    (hf_bd : ∀ t ∈ Set.Ioo a b, ‖f (t : ℂ)‖ ≤ L * (t - a) ^ (α - 1) * (b - t) ^ (α - 1)) :
    IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume a b := by
  set m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hr_am : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (α - 1)) volume a m := by
    simpa [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (a := 0) (b := m - a)
        (by linarith)).comp_sub_right a
  have hr_mb : IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (α - 1)) volume m b := by
    simpa [sub_sub_cancel, sub_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (a := b - m) (b := 0)
        (by linarith)).comp_sub_left b
  set B₁ : ℝ := L * max ((b - m) ^ (α - 1)) ((b - a) ^ (α - 1))
  set B₂ : ℝ := L * max ((m - a) ^ (α - 1)) ((b - a) ^ (α - 1))
  have hint_am : IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume a m := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ham.le]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ham.le).mp
      (hr_am.const_mul B₁)).mono'
      ((hf_cont.mono (Set.Ioo_subset_Ioo_right hmb.le)).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs_ioo : s ∈ Set.Ioo a b := ⟨hs.1, hs.2.trans hmb⟩
    have hbs_le : (b - s) ^ (α - 1) ≤ max ((b - m) ^ (α - 1)) ((b - a) ^ (α - 1)) := by
      rcases le_or_gt 0 (α - 1) with hge | hlt
      · exact (Real.rpow_le_rpow (by linarith [hs_ioo.2]) (by linarith [hs.1]) hge).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith [hs.2, hmb]) (by linarith [hs.2])
          hlt.le).trans (le_max_left _ _)
    have hnorm : ‖f (s : ℂ)‖ ≤ B₁ * (s - a) ^ (α - 1) := by
      calc ‖f (s : ℂ)‖
          ≤ L * (s - a) ^ (α - 1) * (b - s) ^ (α - 1) := hf_bd s hs_ioo
        _ ≤ L * (s - a) ^ (α - 1) * max ((b - m) ^ (α - 1)) ((b - a) ^ (α - 1)) :=
                  (mul_le_mul_of_nonneg_left hbs_le
        (mul_nonneg hL (Real.rpow_nonneg (by linarith [hs.1]) _)))
        _ = B₁ * (s - a) ^ (α - 1) := by dsimp [B₁]; ring
    exact hnorm
  have hint_mb : IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume m b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hmb.le]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmb.le).mp
      (hr_mb.const_mul B₂)).mono'
      ((hf_cont.mono (Set.Ioo_subset_Ioo_left ham.le)).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs_ioo : s ∈ Set.Ioo a b := ⟨ham.trans hs.1, hs.2⟩
    have hsa_le : (s - a) ^ (α - 1) ≤ max ((m - a) ^ (α - 1)) ((b - a) ^ (α - 1)) := by
      rcases le_or_gt 0 (α - 1) with hge | hlt
      · exact (Real.rpow_le_rpow (by linarith [hs_ioo.1]) (by linarith [hs.2]) hge).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith [ham, hs.1]) (by linarith [hs.1])
          hlt.le).trans (le_max_left _ _)
    have hnorm : ‖f (s : ℂ)‖ ≤ B₂ * (b - s) ^ (α - 1) := by
      calc ‖f (s : ℂ)‖
          ≤ L * (s - a) ^ (α - 1) * (b - s) ^ (α - 1) := hf_bd s hs_ioo
        _ ≤ L * max ((m - a) ^ (α - 1)) ((b - a) ^ (α - 1)) * (b - s) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsa_le hL)
              (Real.rpow_nonneg (by linarith [hs.2]) _)
        _ = B₂ * (b - s) ^ (α - 1) := by dsimp [B₂]
    exact hnorm
  exact hint_am.trans hint_mb

/-- Global integrability on `ℝ` of a continuous function bounded by
`A * exp (-c * |x|)` (`c > 0`). -/
theorem integrable_of_norm_le_exp_abs {g : ℝ → ℂ} {A c : ℝ} (hc : 0 < c)
    (hg_cont : Continuous g) (hg_bd : ∀ x : ℝ, ‖g x‖ ≤ A * Real.exp (-c * |x|)) :
    Integrable g := by
  have hbound_int : Integrable (fun x : ℝ ↦ A * Real.exp (-c * |x|)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact (IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hc 0).const_mul A)
      (fun x (hx : x ≤ 0) ↦ by simp [abs_of_nonpos hx]) measurableSet_Iic).union
      (IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul A)
        (fun x (hx : 0 < x) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi)
  exact hbound_int.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall hg_bd)

/-- Elementary `cosh u * exp (-c * |sinh u|) ≤ (2 / c + 1) * exp (-(c / 2) * |u|)` estimate. -/
theorem cosh_mul_exp_neg_sinh_le {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Real.cosh u * Real.exp (-c * |Real.sinh u|) ≤ (2 / c + 1) * Real.exp (-(c / 2) * |u|) := by
  have hcosh_le : Real.cosh u ≤ |Real.sinh u| + 1 := by
    have heq : Real.cosh |u| = Real.sinh |u| + Real.exp (-|u|) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp1 : Real.exp (-|u|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u])
    rw [← Real.cosh_abs, heq, Real.abs_sinh]
    linarith
  set s : ℝ := |Real.sinh u|
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs_exp : s * Real.exp (-(c / 2) * s) ≤ 2 / c := by
    have hlin : (c / 2) * s ≤ Real.exp ((c / 2) * s) := by
      linarith [Real.add_one_le_exp ((c / 2) * s)]
    have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(c / 2) * s)).le
    have hcancel : Real.exp ((c / 2) * s) * Real.exp (-(c / 2) * s) = 1 := by
      rw [← Real.exp_add, show (c / 2) * s + -(c / 2) * s = 0 by ring, Real.exp_zero]
    rw [hcancel] at hmul; rw [le_div_iff₀ hc]; linarith
  have hhalf_le1 : Real.exp (-(c / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdecay : Real.exp (-(c / 2) * s) ≤ Real.exp (-(c / 2) * |u|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_le_abs_sinh u])
  have hexp_split : Real.exp (-c * s) = Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.cosh u * Real.exp (-c * s)
      ≤ (s + 1) * Real.exp (-c * s) := mul_le_mul_of_nonneg_right hcosh_le (Real.exp_pos _).le
    _ = (s * Real.exp (-(c / 2) * s) + 1 * Real.exp (-(c / 2) * s)) * Real.exp (-(c / 2) * s) := by
        rw [hexp_split]; ring
    _ ≤ (2 / c + 1) * Real.exp (-(c / 2) * |u|) := by
        rw [one_mul]
        exact mul_le_mul (add_le_add hs_exp hhalf_le1) hdecay (Real.exp_pos _).le (by positivity)

/-- Conversion of a hyperbolic-cosine double-exponential strip bound on `Quadrature.openStrip d`
to `Quadrature.HasBiExpStripDecay` and a uniform `stripBoundaryL1` bound. -/
theorem hasBiExpStripDecay_of_cosh_sinh_bound {Φ : ℂ → ℂ} {d c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hdiff : DifferentiableOn ℂ Φ (Quadrature.openStrip d))
    (hbd : ∀ ζ ∈ Quadrature.openStrip d,
      ‖Φ ζ‖ ≤ K * Real.cosh ζ.re * Real.exp (-c * |Real.sinh ζ.re|)) :
    (∀ ζ ∈ Quadrature.openStrip d, ‖Φ ζ‖ ≤ K * (2 / c + 1) * Real.exp (-(c / 2) * |ζ.re|)) ∧
      (∀ y ∈ Set.Ioo 0 d, Quadrature.stripBoundaryL1 Φ y ≤ 4 * (K * (2 / c + 1)) / (c / 2)) ∧
      (∀ {y : ℝ}, y < d →
        Quadrature.HasBiExpStripDecay Φ y (c / 2) (c / 2) (K * (2 / c + 1))) := by
  have hbi_bd : ∀ ζ ∈ Quadrature.openStrip d,
      ‖Φ ζ‖ ≤ K * (2 / c + 1) * Real.exp (-(c / 2) * |ζ.re|) := fun ζ hζ ↦
    (hbd ζ hζ).trans <| by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (cosh_mul_exp_neg_sinh_le hc ζ.re) hK).trans_eq (by ring)
  have hneg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 →
      ‖Φ ζ‖ ≤ K * (2 / c + 1) * Real.exp ((c / 2) * ζ.re) := fun ζ hζ hre ↦ by
    simpa [abs_of_nonpos hre] using hbi_bd ζ hζ
  have hpos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re →
      ‖Φ ζ‖ ≤ K * (2 / c + 1) * Real.exp (-(c / 2) * ζ.re) := fun ζ hζ hre ↦ by
    simpa [abs_of_nonneg hre] using hbi_bd ζ hζ
  refine ⟨hbi_bd, fun y hy ↦ ?_, fun hy ↦ Sinc.hasBiExpStripDecay_of_openStrip hdiff hneg hpos hy⟩
  have hdec := Sinc.hasBiExpStripDecay_of_openStrip hdiff hneg hpos hy.2
  exact (hdec.stripBoundaryL1_le hy.1.le (by positivity) (by positivity)).trans_eq (by ring)

/-- General definite and indefinite pullback identities for continuous maps `ψ : ℝ → (a, b)`. -/
theorem pullback_intervalIntegrals_eq {a b : ℝ} (hab : a < b) {ψ ψInv ψ' : ℝ → ℝ}
    (hψ_deriv : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ'_cont : Continuous ψ')
    (hψ_mem : ∀ x, ψ x ∈ Set.Ioo a b) (hright : ∀ t ∈ Set.Ioo a b, ψ (ψInv t) = t)
    (hlim_a : Tendsto ψ atBot (𝓝 a)) (hlim_b : Tendsto ψ atTop (𝓝 b)) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioo a b))
    (hf_int : IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume a b)
    (hpull_int : Integrable (fun x : ℝ ↦ f (ψ x : ℂ) * (ψ' x : ℂ))) :
    (∫ s in a..b, f (s : ℂ)) = ∫ x : ℝ, f (ψ x : ℂ) * (ψ' x : ℂ) ∧
      ∀ t ∈ Set.Ioo a b,
        (∫ s in a..t, f (s : ℂ)) = ∫ x in Set.Iic (ψInv t), f (ψ x : ℂ) * (ψ' x : ℂ) := by
  have hfin : ∀ u v : ℝ,
      (∫ x in u..v, f (ψ x : ℂ) * (ψ' x : ℂ)) = ∫ s in ψ u..ψ v, f (s : ℂ) := fun u v ↦ by
    have hrew : (fun x : ℝ ↦ f (ψ x : ℂ) * (ψ' x : ℂ)) = fun x : ℝ ↦ ψ' x • f (ψ x : ℂ) := by
      ext x; rw [Complex.real_smul, mul_comm]
    rw [hrew]
    exact intervalIntegral.integral_deriv_smul_comp' (fun x _ ↦ hψ_deriv x) hψ'_cont.continuousOn
      (hf_cont.mono (Set.image_subset_iff.mpr fun x _ ↦ hψ_mem x))
  let F : ℝ → ℂ := fun s ↦ ∫ r in a..s, f (r : ℂ)
  have hF_cont : ContinuousOn F (Set.uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hf_int Set.left_mem_uIcc
  have hF_sub : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Ioo a b → s₂ ∈ Set.Ioo a b →
      (∫ r in s₁..s₂, f (r : ℂ)) = F s₂ - F s₁ := fun s₁ s₂ hs₁ hs₂ ↦ by
    have hi₁ := hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hs₁))
    have hi₂ := hf_int.mono_set (Set.uIcc_subset_uIcc
      (Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hs₁)
      (Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hs₂))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    dsimp [F]; linear_combination hadd
  have hFa : Tendsto (fun R : ℝ ↦ F (ψ (-R))) atTop (𝓝 0) := by
    have hF0 : F a = 0 := by simp [F]
    rw [← hF0]
    refine (hF_cont a Set.left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact hlim_a.comp tendsto_neg_atTop_atBot
    · exact Eventually.of_forall fun R ↦
        Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self (hψ_mem (-R))
  have hFb : Tendsto (fun R : ℝ ↦ F (ψ R)) atTop (𝓝 (∫ s in a..b, f (s : ℂ))) := by
    change Tendsto (fun R : ℝ ↦ F (ψ R)) atTop (𝓝 (F b))
    refine (hF_cont b Set.right_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim_b, ?_⟩)
    exact Eventually.of_forall fun R ↦
      Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self (hψ_mem R)
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hlhs : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f (ψ x : ℂ) * (ψ' x : ℂ))
        atTop (𝓝 (∫ s in a..b, f (s : ℂ))) := by
      have hcongr : (fun R : ℝ ↦ ∫ x in (-R)..R, f (ψ x : ℂ) * (ψ' x : ℂ)) =
          fun R : ℝ ↦ F (ψ R) - F (ψ (-R)) := by
        ext R; rw [hfin, hF_sub _ _ (hψ_mem (-R)) (hψ_mem R)]
      rw [hcongr]; simpa only [sub_zero] using hFb.sub hFa
    exact tendsto_nhds_unique hlhs
      (intervalIntegral_tendsto_integral hpull_int tendsto_neg_atTop_atBot tendsto_id)
  · have hlhs : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..(ψInv t), f (ψ x : ℂ) * (ψ' x : ℂ))
        atTop (𝓝 (∫ s in a..t, f (s : ℂ))) := by
      have hcongr : (fun R : ℝ ↦ ∫ x in (-R)..(ψInv t), f (ψ x : ℂ) * (ψ' x : ℂ)) =
          fun R : ℝ ↦ F t - F (ψ (-R)) := by
        ext R; rw [hfin, hright t ht, hF_sub _ _ (hψ_mem (-R)) ht]
      rw [hcongr]; simpa only [sub_zero] using tendsto_const_nhds.sub hFa
    exact tendsto_nhds_unique hlhs
      (intervalIntegral_tendsto_integral_Iic (ψInv t) hpull_int.integrableOn
        tendsto_neg_atTop_atBot)

private lemma se_pullback_both {a b α d L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Sinc.seDomain a b d))
    (hf_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) :
    (∫ s in a..b, f (s : ℂ)) = ∫ x : ℝ, f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) ∧
      ∀ t ∈ Set.Ioo a b, (∫ s in a..t, f (s : ℂ)) =
        ∫ x in Set.Iic (Sinc.seInv a b t),
          f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) := by
  have hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioo a b) :=
    hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ ht ↦ Sinc.Ioo_subset_seDomain hab hd0 ⟨_, ht, rfl⟩
  have hint := intervalIntegrable_of_endpoint_rpow hab hα hL hf_cont fun t ht ↦ by
    simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ht.1).le,
      Real.norm_of_nonneg (sub_pos.mpr ht.2).le] using
      hf_bd (t : ℂ) (Sinc.Ioo_subset_seDomain hab hd0 ⟨t, ht, rfl⟩)
  have hse_cont : Continuous
      (fun x : ℝ ↦ f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ)) :=
    (hf_diff.continuousOn.comp_continuous
      (Complex.continuous_ofReal.comp (Sinc.continuous_seReal a b))
      fun x ↦ Sinc.Ioo_subset_seDomain hab hd0 ⟨_, Sinc.seReal_mem_Ioo hab x, rfl⟩).mul
      (Complex.continuous_ofReal.comp (continuous_seDeriv a b))
  have hse_int : Integrable (fun x : ℝ ↦ f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ)) :=
    integrable_of_norm_le_exp_abs hα hse_cont fun x ↦ by
      have hbd := Sinc.norm_mul_seComplexDeriv_le_of_endpoint_rpow hab hd0 hdπ hα hL hf_bd
        (ζ := (x : ℂ)) (by simpa [Quadrature.mem_openStrip_iff] using hd0)
      simpa [Sinc.seTransform_ofReal, Sinc.seComplexDeriv_ofReal] using hbd
  exact pullback_intervalIntegrals_eq hab (Sinc.hasDerivAt_seReal a b) (continuous_seDeriv a b)
    (Sinc.seReal_mem_Ioo hab) (fun _ ht ↦ Sinc.seReal_seInv hab ht)
    (Sinc.tendsto_seReal_atBot a b) (Sinc.tendsto_seReal_atTop a b) hf_cont hint hse_int

private lemma de_pullback_both {a b α L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioo a b))
    (hf_bd : ∀ t ∈ Set.Ioo a b,
      ‖f (t : ℂ)‖ ≤ L * (t - a) ^ (α - 1) * (b - t) ^ (α - 1)) :
    (∫ s in a..b, f (s : ℂ)) = ∫ x : ℝ, f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ) ∧
      ∀ t ∈ Set.Ioo a b, (∫ s in a..t, f (s : ℂ)) =
        ∫ x in Set.Iic (Sinc.deInv a b t),
          f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ) := by
  have hint := intervalIntegrable_of_endpoint_rpow hab hα hL hf_cont hf_bd
  have hde_cont : Continuous
      (fun x : ℝ ↦ f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ)) :=
    (hf_cont.comp_continuous (Sinc.continuous_deReal a b)
      (Sinc.deReal_mem_Ioo hab)).mul (Complex.continuous_ofReal.comp (continuous_deDeriv a b))
  have hde_int : Integrable (fun x : ℝ ↦ f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ)) :=
    integrable_of_norm_le_exp_abs (A := Real.pi * L * (b - a) ^ (2 * α - 1) *
      (2 / (Real.pi * α) + 1)) (by positivity : 0 < Real.pi * α / 2) hde_cont fun x ↦ by
      have hreal := Sinc.norm_mul_deDeriv_le_of_endpoint_rpow (f := fun t : ℝ ↦ ‖f (t : ℂ)‖)
        hab hα hL (fun t ht ↦ by simpa using hf_bd t ht) x
      have hnorm_eq : ‖f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ)‖ =
          ‖‖f (Sinc.deReal a b x : ℂ)‖ * Sinc.deDeriv a b x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sinc.deDeriv_pos hab x).le,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Sinc.deDeriv_pos hab x).le)]
      rw [hnorm_eq]
      refine hreal.trans ?_
      have hba_nn : 0 ≤ Real.pi * L * (b - a) ^ (2 * α - 1) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le hL) (Real.rpow_nonneg (sub_pos.mpr hab).le _)
      have hfac : Real.pi * L * (b - a) ^ (2 * α - 1) *
          ((2 / (Real.pi * α) + 1) * Real.exp (-(Real.pi * α / 2) * |x|)) =
          Real.pi * L * (b - a) ^ (2 * α - 1) * (2 / (Real.pi * α) + 1) *
            Real.exp (-(Real.pi * α / 2) * |x|) := by ring
      rw [mul_assoc (Real.pi * L * (b - a) ^ (2 * α - 1)),
        show -Real.pi * α = -(Real.pi * α) by ring]
      exact (mul_le_mul_of_nonneg_left
        (cosh_mul_exp_neg_sinh_le (mul_pos Real.pi_pos hα) x) hba_nn).trans_eq hfac
  exact pullback_intervalIntegrals_eq hab (Sinc.hasDerivAt_deReal a b) (continuous_deDeriv a b)
    (Sinc.deReal_mem_Ioo hab) (fun _ ht ↦ Sinc.deReal_deInv hab ht)
    (Sinc.tendsto_deReal_atBot a b) (Sinc.tendsto_deReal_atTop a b) hf_cont hint hde_int

/-- Definite SE pullback identity $\int_a^b f(s)\,\mathrm{d}s =
\int_{-\infty}^\infty f(\psi^{\mathrm{SE}}(x))\,(\psi^{\mathrm{SE}})'(x)\,\mathrm{d}x$. -/
theorem intervalIntegral_eq_pullback_se {a b α d L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Sinc.seDomain a b d))
    (hf_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) :
    (∫ s in a..b, f (s : ℂ)) =
      ∫ x : ℝ, f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) :=
  (se_pullback_both hab hα hL hd0 hdπ hf_diff hf_bd).1

/-- Indefinite SE pullback identity $\int_a^t f(s)\,\mathrm{d}s =
\int_{-\infty}^{(\psi^{\mathrm{SE}})^{-1}(t)} f(\psi^{\mathrm{SE}}(x))\,
(\psi^{\mathrm{SE}})'(x)\,\mathrm{d}x$ for $t \in (a, b)$. -/
theorem intervalIntegral_Ioo_eq_pullback_se {a b α d L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Sinc.seDomain a b d))
    (hf_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    (∫ s in a..t, f (s : ℂ)) =
      ∫ x in Set.Iic (Sinc.seInv a b t), f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) :=
  (se_pullback_both hab hα hL hd0 hdπ hf_diff hf_bd).2 t ht

/-- Definite DE pullback identity $\int_a^b f(s)\,\mathrm{d}s =
\int_{-\infty}^\infty f(\psi^{\mathrm{DE}}(x))\,(\psi^{\mathrm{DE}})'(x)\,\mathrm{d}x$. -/
theorem intervalIntegral_eq_pullback_de {a b α L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioo a b))
    (hf_bd : ∀ t ∈ Set.Ioo a b,
      ‖f (t : ℂ)‖ ≤ L * (t - a) ^ (α - 1) * (b - t) ^ (α - 1)) :
    (∫ s in a..b, f (s : ℂ)) =
      ∫ x : ℝ, f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ) :=
  (de_pullback_both hab hα hL hf_cont hf_bd).1

/-- Indefinite DE pullback identity $\int_a^t f(s)\,\mathrm{d}s =
\int_{-\infty}^{(\psi^{\mathrm{DE}})^{-1}(t)} f(\psi^{\mathrm{DE}}(x))\,
(\psi^{\mathrm{DE}})'(x)\,\mathrm{d}x$ for $t \in (a, b)$. -/
theorem intervalIntegral_Ioo_eq_pullback_de {a b α L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioo a b))
    (hf_bd : ∀ t ∈ Set.Ioo a b,
      ‖f (t : ℂ)‖ ≤ L * (t - a) ^ (α - 1) * (b - t) ^ (α - 1))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    (∫ s in a..t, f (s : ℂ)) =
      ∫ x in Set.Iic (Sinc.deInv a b t), f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ) :=
  (de_pullback_both hab hα hL hf_cont hf_bd).2 t ht

private lemma de_pullback_both_strip {a b α d L : ℝ} (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    (hd0 : 0 < d) {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Quadrature.openStrip d))
    (hF_bd : ∀ ζ ∈ Quadrature.openStrip d,
      ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
        ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) :
    (∫ s in a..b, F (Sinc.deInv a b s : ℂ)) =
        ∫ x : ℝ, F (x : ℂ) * (Sinc.deDeriv a b x : ℂ) ∧
      ∀ t ∈ Set.Ioo a b, (∫ s in a..t, F (Sinc.deInv a b s : ℂ)) =
        ∫ x in Set.Iic (Sinc.deInv a b t), F (x : ℂ) * (Sinc.deDeriv a b x : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ F (Sinc.deInv a b z.re : ℂ)
  have hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioo a b) :=
    hF_diff.continuousOn.comp
      (Complex.continuous_ofReal.comp_continuousOn (Sinc.continuousOn_deInv a b))
      fun _ _ ↦ by simp [Quadrature.mem_openStrip_iff, hd0]
  have hf_bd : ∀ t ∈ Set.Ioo a b,
      ‖f (t : ℂ)‖ ≤ L * (t - a) ^ (α - 1) * (b - t) ^ (α - 1) := fun t ht ↦ by
    have hζ : (Sinc.deInv a b t : ℂ) ∈ Quadrature.openStrip d := by
      simp [Quadrature.mem_openStrip_iff, hd0]
    have hbd := hF_bd (Sinc.deInv a b t : ℂ) hζ
    rwa [Sinc.deTransform_ofReal, Sinc.deReal_deInv hab ht, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr ht.1).le,
      Real.norm_of_nonneg (sub_pos.mpr ht.2).le] at hbd
  have hboth := de_pullback_both hab hα hL hf_cont hf_bd
  have hf_rhs : ∀ x : ℝ, f (Sinc.deReal a b x : ℂ) = F (x : ℂ) := fun x ↦ by
    dsimp [f]
    rw [Sinc.deInv_deReal hab x]
  simpa only [f, Complex.ofReal_re, hf_rhs] using hboth

/-- Definite DE strip-pullback identity $\int_a^b F((\psi^{\mathrm{DE}})^{-1}(s))\,\mathrm{d}s =
\int_{-\infty}^\infty F(x)\,(\psi^{\mathrm{DE}})'(x)\,\mathrm{d}x$ for functions `F` on
`Quadrature.openStrip d`. -/
theorem intervalIntegral_eq_pullback_de_strip {a b α d L : ℝ} (hab : a < b) (hα : 0 < α)
    (hL : 0 ≤ L) (hd0 : 0 < d) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Quadrature.openStrip d))
    (hF_bd : ∀ ζ ∈ Quadrature.openStrip d,
      ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
        ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) :
    (∫ s in a..b, F (Sinc.deInv a b s : ℂ)) =
      ∫ x : ℝ, F (x : ℂ) * (Sinc.deDeriv a b x : ℂ) :=
  (de_pullback_both_strip hab hα hL hd0 hF_diff hF_bd).1

/-- Indefinite DE strip-pullback identity
$\int_a^t F((\psi^{\mathrm{DE}})^{-1}(s))\,\mathrm{d}s =
\int_{-\infty}^{(\psi^{\mathrm{DE}})^{-1}(t)} F(x)\,(\psi^{\mathrm{DE}})'(x)\,\mathrm{d}x$
for functions `F` on `Quadrature.openStrip d` and $t \in (a, b)$. -/
theorem intervalIntegral_Ioo_eq_pullback_de_strip {a b α d L : ℝ} (hab : a < b) (hα : 0 < α)
    (hL : 0 ≤ L) (hd0 : 0 < d) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Quadrature.openStrip d))
    (hF_bd : ∀ ζ ∈ Quadrature.openStrip d,
      ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
        ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    (∫ s in a..t, F (Sinc.deInv a b s : ℂ)) =
      ∫ x in Set.Iic (Sinc.deInv a b t), F (x : ℂ) * (Sinc.deDeriv a b x : ℂ) :=
  (de_pullback_both_strip hab hα hL hd0 hF_diff hF_bd).2 t ht

/-- Double-exponential strip-envelope bound for `F ζ * Sinc.deComplexDeriv a b ζ` under a
strip-lifted endpoint-power bound on `F` over `Quadrature.openStrip d`. -/
theorem exists_norm_mul_deComplexDeriv_le_strip {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C_d > 0, ∀ {a b α L : ℝ} {F : ℂ → ℂ}, a < b → 0 < α → 0 ≤ L →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
          ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) →
      ∀ {ζ : ℂ}, ζ ∈ Quadrature.openStrip d →
        ‖F ζ * Sinc.deComplexDeriv a b ζ‖ ≤
          Real.pi * C_d ^ (2 * α) * L * (b - a) ^ (2 * α - 1) * Real.cosh ζ.re *
            Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|) := by
  obtain ⟨C_d, hCd, hbd⟩ := Sinc.exists_norm_mul_deComplexDeriv_le_of_endpoint_rpow hd0 hdπ
  refine ⟨C_d, hCd, fun {a b α L F} hab hα hL hF {ζ} hζ ↦ ?_⟩
  classical
  let f : ℂ → ℂ := fun z ↦ if z = Sinc.deTransform a b ζ then F ζ else 0
  have hf_bd : ∀ z ∈ Sinc.deDomain a b d,
      ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1) := fun z _ ↦ by
    dsimp [f]
    split_ifs with hz
    · simpa [hz] using hF ζ hζ
    · rw [norm_zero]; positivity
  simpa [f] using hbd hab hα hL hf_bd hζ

/-- Algebraic mesh identities for `seStepSize d α N`. -/
theorem seStepIds {d α : ℝ} (hd0 : 0 < d) (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    let h := seStepSize d α N
    Real.pi * d / h = Real.sqrt (Real.pi * d * α * N) ∧
      α * N * h = Real.sqrt (Real.pi * d * α * N) ∧
      1 / h = Real.sqrt (α / (Real.pi * d)) * Real.sqrt N := by
  intro h
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hh : 0 < h := seStepSize_pos hd0 hα hN
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq (div_pos (mul_pos Real.pi_pos hd0) hh).le]; congr 1
    dsimp [h]; rw [seStepSize_def, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero, hd0.ne', hα.ne', hNpos.ne']
  · rw [← Real.sqrt_sq (mul_pos (mul_pos hα hNpos) hh).le]; congr 1
    dsimp [h]; rw [seStepSize_def, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hα.ne', hNpos.ne']
  · rw [← Real.sqrt_mul (by positivity : 0 ≤ α / (Real.pi * d)),
      ← Real.sqrt_sq (one_div_pos.mpr hh).le]; congr 1
    dsimp [h]; rw [seStepSize_def, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero, hd0.ne', hα.ne', hNpos.ne']

private lemma de_u_div_log_ge_exp_one {u : ℝ} (hu : 1 < u) : Real.exp 1 ≤ u / Real.log u := by
  have hlog : 0 < Real.log u := Real.log_pos hu
  have he : Real.log (u / Real.exp 1) ≤ u / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (Real.exp_pos 1))
  rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at he
  exact (le_div_iff₀ hlog).mpr ((le_div_iff₀' (Real.exp_pos 1)).mp (by linarith))

/-- Lower/upper sinh ratio bound for the DE step size `deStepSize d α N`. -/
theorem deSinhRatio_le {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d) {N : ℕ} (hN : 1 ≤ N)
    (hlog : 1 < 2 * d * N / α) :
    let h := deStepSize d α N
    let c₀ := Real.pi * α * Real.exp 1 / 2
    Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)) ≤
      (1 - Real.exp (-2 * c₀))⁻¹ *
        Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
  intro h c₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hh : 0 < h := deStepSize_pos hN hlog
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  set x : ℝ := Real.pi * d / h
  have hx_ge : c₀ ≤ x := by
    have hmul := mul_le_mul_of_nonneg_left (de_u_div_log_ge_exp_one hlog)
      (by positivity : 0 ≤ Real.pi * α / 2)
    have hr1 : Real.pi * α / 2 * Real.exp 1 = c₀ := by dsimp [c₀]; ring
    have hr2 : Real.pi * α / 2 * (2 * d * N / α / Real.log (2 * d * N / α)) = x := by
      dsimp [x, h]; rw [deStepSize_def]; field_simp [hα.ne', hNpos.ne', hlog_pos.ne']
    linarith
  have hexp_ge : 1 - Real.exp (-2 * c₀) ≤ 1 - Real.exp (-2 * x) := by
    linarith [Real.exp_le_exp.mpr (by linarith : -2 * x ≤ -2 * c₀)]
  have hden_pos : 0 < 1 - Real.exp (-2 * c₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsinh_eq : 2 * Real.sinh x = Real.exp x * (1 - Real.exp (-2 * x)) := by
    rw [Real.sinh_eq, mul_sub, ← Real.exp_add, show x + -2 * x = -x by ring]; ring
  have hfrac : Real.exp (-x) / (2 * Real.sinh x) = Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) := by
    rw [hsinh_eq, div_eq_div_iff (mul_ne_zero (Real.exp_pos x).ne'
      (hden_pos.trans_le hexp_ge).ne') (hden_pos.trans_le hexp_ge).ne']
    have h2 : Real.exp (-x) = Real.exp (-2 * x) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (1 - Real.exp (-2 * x)) * h2
  have h2x : -2 * x = -2 * Real.pi * d * N / Real.log (2 * d * N / α) := by
    dsimp [x, h]; rw [deStepSize_def]; field_simp [hlog_pos.ne', hNpos.ne']
  have hstep : Real.exp (-2 * x) * (1 - Real.exp (-2 * x))⁻¹ ≤
      (1 - Real.exp (-2 * c₀))⁻¹ * Real.exp (-2 * x) :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hexp_ge) (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)
  rw [show -Real.pi * d / h = -x by dsimp [x]; ring, hfrac, div_eq_mul_inv]
  exact h2x ▸ hstep

/-- Upper bound `h ≤ 2 * d / α` and
`exp (-π * α * sinh (N * h)) ≤ exp (π * α / 2) * exp (-π * d * N)`. -/
theorem deTailExp_le {α d : ℝ} (hα : 0 < α) (hd0 : 0 < d) {N : ℕ} (hN : 1 ≤ N)
    (hlog : 1 < 2 * d * N / α) :
    let h := deStepSize d α N
    h ≤ 2 * d / α ∧
      Real.exp (-Real.pi * α * Real.sinh ((N : ℝ) * h)) ≤
        Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N) := by
  intro h
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set u : ℝ := 2 * d * N / α
  have hle_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hh_le : h ≤ 2 * d / α := by
    dsimp [h]; rw [deStepSize_def, div_le_iff₀ hNpos]
    exact hle_u.trans_eq (by dsimp [u]; field_simp [hNpos.ne'])
  have hNh : (N : ℝ) * h = Real.log u := by
    dsimp [h, u]; rw [deStepSize_def]; field_simp [hNpos.ne']
  have hsinh : Real.sinh ((N : ℝ) * h) = (u - u⁻¹) / 2 := by
    rw [hNh, Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith)]
  have hexp_le : -Real.pi * α * Real.sinh ((N : ℝ) * h) ≤ Real.pi * α / 2 + (-Real.pi * d * N) := by
    rw [hsinh]
    have hmul : Real.pi * α * ((u - u⁻¹) / 2) = Real.pi * d * N - (Real.pi * α / 2) * u⁻¹ := by
      dsimp [u]; field_simp [hα.ne']
    have huinv : (Real.pi * α / 2) * u⁻¹ ≤ Real.pi * α / 2 :=
      mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hlog.le)
    linarith
  refine ⟨hh_le, (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_add _ _)⟩

/-- Uniform-in-`N` prefactor bounds comparing `exp (-π * d * N)` to
`exp (-π * d * N / log (2 * d * N / α))` across all `N ≥ 1` with `1 < 2 * d * N / α`. -/
theorem deFiniteCutoffBounds (α d : ℝ) (hα : 0 < α) (hd0 : 0 < d) :
    ∃ M_q M_h M_n : ℝ, 1 ≤ M_q ∧ 0 < M_h ∧ 0 < M_n ∧
      ∀ {N : ℕ}, 1 ≤ N → 1 < 2 * d * N / α →
        let h := deStepSize d α N
        Real.exp (-Real.pi * d * N) ≤
            M_q * Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) ∧
          (1 / h) * Real.exp (-Real.pi * d * N) ≤
            M_h * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) ∧
          (N : ℝ) * Real.exp (-Real.pi * d * N) ≤
            M_n * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
  let N₀ : ℕ := ⌊α * Real.exp 2 / (2 * d)⌋₊
  let S : Finset ℕ := (Finset.Icc 1 N₀).filter fun n : ℕ ↦ 1 < 2 * d * n / α
  let M_q : ℝ := 1 + ∑ n ∈ S, Real.exp (2 * Real.pi * d * n / Real.log (2 * d * n / α))
  let M_h : ℝ := 1 / (Real.pi * d) +
    ∑ n ∈ S, ((n : ℝ) / Real.log (2 * d * n / α)) *
      Real.exp (Real.pi * d * n / Real.log (2 * d * n / α))
  let M_n : ℝ := 2 / (Real.pi * d) +
    ∑ n ∈ S, (n : ℝ) * Real.exp (Real.pi * d * n / Real.log (2 * d * n / α))
  have hM_q1 : 1 ≤ M_q := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hSh_nn : 0 ≤ ∑ n ∈ S, ((n : ℝ) / Real.log (2 * d * n / α)) *
      Real.exp (Real.pi * d * n / Real.log (2 * d * n / α)) :=
    Finset.sum_nonneg fun n hn ↦ by have := Real.log_pos (Finset.mem_filter.mp hn).2; positivity
  have hSn_nn : 0 ≤ ∑ n ∈ S, (n : ℝ) * Real.exp (Real.pi * d * n / Real.log (2 * d * n / α)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hMh_lb : 1 / (Real.pi * d) ≤ M_h := le_add_of_nonneg_right hSh_nn
  have hMn_lb : 2 / (Real.pi * d) ≤ M_n := le_add_of_nonneg_right hSn_nn
  refine ⟨M_q, M_h, M_n, hM_q1, lt_of_lt_of_le (by positivity) hMh_lb,
    lt_of_lt_of_le (by positivity) hMn_lb, fun {N} hN hlog ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  have hh_eq : 1 / deStepSize d α N = N / Real.log (2 * d * N / α) := by
    rw [deStepSize_def, one_div_div]
  by_cases hbig : Real.exp 2 ≤ 2 * d * N / α
  · have hlog2 : 2 ≤ Real.log (2 * d * N / α) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hbig
    have hq1 : Real.exp (-Real.pi * d * N) ≤
        Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : 2 * Real.pi * d * N / Real.log (2 * d * N / α) ≤ Real.pi * d * N :=
        (div_le_iff₀ hlog_pos).mpr (by
          have hpdn : 0 ≤ Real.pi * d * N := by positivity
          calc 2 * Real.pi * d * N = (Real.pi * d * N) * 2 := by ring
            _ ≤ (Real.pi * d * N) * Real.log (2 * d * N / α) :=
              mul_le_mul_of_nonneg_left hlog2 hpdn)
      linarith [show -2 * Real.pi * d * N / Real.log (2 * d * N / α) =
        -(2 * Real.pi * d * N / Real.log (2 * d * N / α)) by ring]
    have hhalf_le : Real.exp (-Real.pi * d * N / 2) ≤
        Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -Real.pi * d * N / 2 = -(Real.pi * d * N / 2) by ring,
        show -Real.pi * d * N / Real.log (2 * d * N / α) =
          -(Real.pi * d * N / Real.log (2 * d * N / α)) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) zero_lt_two hlog2
    have hNexp : (N : ℝ) * Real.exp (-Real.pi * d * N / 2) ≤ 2 / (Real.pi * d) := by
      have h1 : Real.pi * d * N / 2 ≤ Real.exp (Real.pi * d * N / 2) := by
        linarith [Real.add_one_le_exp (Real.pi * d * N / 2)]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(Real.pi * d * N / 2))).le
      have hcan : Real.exp (Real.pi * d * N / 2) * Real.exp (-(Real.pi * d * N / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hcan] at hmul
      rw [le_div_iff₀ (mul_pos Real.pi_pos hd0)]
      calc (N : ℝ) * Real.exp (-Real.pi * d * N / 2) * (Real.pi * d)
          = 2 * ((Real.pi * d * N / 2) * Real.exp (-(Real.pi * d * N / 2))) := by
              rw [show -Real.pi * d * N / 2 = -(Real.pi * d * N / 2) by ring]; ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hmul zero_le_two
        _ = 2 := mul_one 2
    have hsplit : Real.exp (-Real.pi * d * N) =
        Real.exp (-Real.pi * d * N / 2) * Real.exp (-Real.pi * d * N / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    refine ⟨hq1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hM_q1), ?_, ?_⟩
    · calc (1 / deStepSize d α N) * Real.exp (-Real.pi * d * N)
          ≤ (N / 2) * (Real.exp (-Real.pi * d * N / 2) * Real.exp (-Real.pi * d * N / 2)) := by
              rw [hh_eq, hsplit]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hNpos.le zero_lt_two hlog2) (by positivity)
        _ = (1 / 2) * ((N : ℝ) * Real.exp (-Real.pi * d * N / 2)) *
              Real.exp (-Real.pi * d * N / 2) := by ring
        _ ≤ (1 / 2) * (2 / (Real.pi * d)) *
              Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNexp (by norm_num)) hhalf_le
              (Real.exp_pos _).le (by positivity)
        _ ≤ M_h * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
            rw [show (1 / 2 : ℝ) * (2 / (Real.pi * d)) = 1 / (Real.pi * d) by ring]
            exact mul_le_mul_of_nonneg_right hMh_lb (Real.exp_pos _).le
    · calc (N : ℝ) * Real.exp (-Real.pi * d * N)
          = (N * Real.exp (-Real.pi * d * N / 2)) * Real.exp (-Real.pi * d * N / 2) := by
              rw [hsplit]; ring
        _ ≤ (2 / (Real.pi * d)) * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
            mul_le_mul hNexp hhalf_le (Real.exp_pos _).le (by positivity)
        _ ≤ M_n * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
            mul_le_mul_of_nonneg_right hMn_lb (Real.exp_pos _).le
  · push Not at hbig
    have hN_le : N ≤ N₀ := Nat.le_floor <| by
      rw [div_lt_iff₀ hα] at hbig; rw [le_div_iff₀ (mul_pos zero_lt_two hd0)]; linarith
    have hNS : N ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN, hN_le⟩, hlog⟩
    have hexp_le1 : Real.exp (-Real.pi * d * N) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hd0.le) hNpos.le)
    have hc1 : Real.exp (2 * Real.pi * d * N / Real.log (2 * d * N / α)) *
        Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    have hc2 : Real.exp (Real.pi * d * N / Real.log (2 * d * N / α)) *
        Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    refine ⟨?_, ?_, ?_⟩
    · have hterm := Finset.single_le_sum (f := fun n : ℕ ↦
          Real.exp (2 * Real.pi * d * n / Real.log (2 * d * n / α)))
        (fun _ _ ↦ (Real.exp_pos _).le) hNS
      exact hexp_le1.trans (hc1.symm.trans_le (mul_le_mul_of_nonneg_right
        (hterm.trans (by dsimp [M_q]; linarith)) (Real.exp_pos _).le))
    · have hterm := Finset.single_le_sum (f := fun n : ℕ ↦
          ((n : ℝ) / Real.log (2 * d * n / α)) *
            Real.exp (Real.pi * d * n / Real.log (2 * d * n / α)))
        (fun n hn ↦ by have := Real.log_pos (Finset.mem_filter.mp hn).2; positivity) hNS
      have hterm_le : ((N : ℝ) / Real.log (2 * d * N / α)) *
          Real.exp (Real.pi * d * N / Real.log (2 * d * N / α)) ≤ M_h :=
        hterm.trans (le_add_of_nonneg_left (by positivity))
      calc (1 / deStepSize d α N) * Real.exp (-Real.pi * d * N)
          ≤ (N / Real.log (2 * d * N / α)) * 1 := by rw [hh_eq]; gcongr
        _ = ((N : ℝ) / Real.log (2 * d * N / α)) *
              Real.exp (Real.pi * d * N / Real.log (2 * d * N / α)) *
              Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
            rw [mul_assoc ((N : ℝ) / Real.log (2 * d * N / α)), hc2]
        _ ≤ M_h * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
            mul_le_mul_of_nonneg_right hterm_le (Real.exp_pos _).le
    · have hterm := Finset.single_le_sum (f := fun n : ℕ ↦
          (n : ℝ) * Real.exp (Real.pi * d * n / Real.log (2 * d * n / α)))
        (fun _ _ ↦ by positivity) hNS
      have hterm_le : (N : ℝ) * Real.exp (Real.pi * d * N / Real.log (2 * d * N / α)) ≤ M_n :=
        hterm.trans (le_add_of_nonneg_left (by positivity))
      calc (N : ℝ) * Real.exp (-Real.pi * d * N)
          ≤ (N : ℝ) * 1 := by gcongr
        _ = (N : ℝ) * Real.exp (Real.pi * d * N / Real.log (2 * d * N / α)) *
              Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
            rw [mul_assoc (N : ℝ), hc2]
        _ ≤ M_n * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
            mul_le_mul_of_nonneg_right hterm_le (Real.exp_pos _).le

/-- Double-exponential `ℤ`-series truncation tail bound under a
`cosh (j*h) * exp (-π α |sinh(j*h)|)` envelope. -/
theorem deCoshSinhTailBound {α d B : ℝ} (hα : 0 < α) (hd0 : 0 < d) (hB : 0 ≤ B)
    {N : ℕ} (hN : 1 ≤ N) (hlog : 1 < 2 * d * N / α) {a : ℤ → ℂ}
    (ha_sum : Summable (fun j : ℤ ↦ ‖a j‖))
    (ha_bd : ∀ j : ℤ,
      let h := deStepSize d α N
      ‖a j‖ ≤ B * Real.cosh (j * h) * Real.exp (-Real.pi * α * |Real.sinh (j * h)|)) :
    let h := deStepSize d α N
    ‖(∑' j : ℤ, a j) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j‖ ≤
      (2 * B * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) / (Real.pi * α)) *
        ((1 / h) * Real.exp (-Real.pi * d * N)) := by
  intro h
  have hh : 0 < h := deStepSize_pos hN hlog
  obtain ⟨hh_le, hsinh_exp⟩ := deTailExp_le hα hd0 hN hlog
  have htrunc := Sinc.norm_tsum_int_sub_sum_Icc_le ha_sum N
  have hpt : ∀ k : ℕ, ‖a ((k + N + 1 : ℕ) : ℤ)‖ + ‖a (-((k + N + 1 : ℕ) : ℤ))‖ ≤
      2 * B * (Real.cosh (((k + N + 1 : ℕ) : ℝ) * h) *
        Real.exp (-Real.pi * α * Real.sinh (((k + N + 1 : ℕ) : ℝ) * h))) := fun k ↦ by
    set u : ℝ := ((k + N + 1 : ℕ) : ℝ) * h
    have hu0 : 0 ≤ u := by positivity
    have h1 : ‖a ((k + N + 1 : ℕ) : ℤ)‖ ≤
        B * Real.cosh u * Real.exp (-Real.pi * α * Real.sinh u) := by
      have hb := ha_bd ((k + N + 1 : ℕ) : ℤ)
      have harg : ((((k + N + 1 : ℕ) : ℤ) : ℝ) * h) = u := by dsimp [u]; simp
      dsimp only at hb
      rwa [harg, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu0)] at hb
    have h2 : ‖a (-((k + N + 1 : ℕ) : ℤ))‖ ≤
        B * Real.cosh u * Real.exp (-Real.pi * α * Real.sinh u) := by
      have hb := ha_bd (-((k + N + 1 : ℕ) : ℤ))
      dsimp only at hb
      rw [Int.cast_neg] at hb
      have harg : (-(((k + N + 1 : ℕ) : ℤ) : ℝ) * deStepSize d α N) = -u := by
        dsimp [u, h]; push_cast; ring
      rwa [harg, Real.cosh_neg, Real.sinh_neg, abs_neg,
        abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu0)] at hb
    linarith
  have hsum_le := Summable.tsum_le_tsum hpt
    (Summable.add (ha_sum.comp_injective (fun _ _ h' ↦ by omega))
      (ha_sum.comp_injective (fun _ _ h' ↦ by omega)))
    ((Sinc.summable_cosh_exp_neg_sinh hα hh N).mul_left (2 * B))
  rw [tsum_mul_left] at hsum_le
  calc ‖(∑' j : ℤ, a j) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j‖
      ≤ 2 * B * ((Real.exp h / (Real.pi * α * h)) *
          Real.exp (-Real.pi * α * Real.sinh ((N : ℝ) * h))) :=
        htrunc.trans (hsum_le.trans (mul_le_mul_of_nonneg_left
          (Sinc.sum_tail_cosh_exp_neg_sinh_le hα hh N) (by positivity)))
    _ ≤ 2 * B * ((Real.exp (2 * d / α) / (Real.pi * α)) * (1 / h) *
          (Real.exp (Real.pi * α / 2) * Real.exp (-Real.pi * d * N))) := by
        rw [show Real.exp h / (Real.pi * α * h) = Real.exp h / (Real.pi * α) * (1 / h) by
          field_simp [Real.pi_ne_zero, hα.ne', hh.ne']]
        have hexp_h : Real.exp h ≤ Real.exp (2 * d / α) := Real.exp_le_exp.mpr hh_le
        gcongr
    _ = (2 * B * Real.exp (2 * d / α) * Real.exp (Real.pi * α / 2) / (Real.pi * α)) *
          ((1 / h) * Real.exp (-Real.pi * d * N)) := by ring

end Papers.arxiv_2503_11569
