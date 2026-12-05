module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19023.Defs
public import Papers.arxiv_2507_19023.RegionalCounterexample
public import Papers.arxiv_2507_19023.Regional1DSmoothDisproof
public import Papers.arxiv_2507_19023.RegionalNdDisproof
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smooth Counterexample to the Higher-Dimensional Regional Modulus Conjecture

Formalizes the higher-dimensional regional counterexample and
Steps 2–4 of Appendix B of Andrews and Chen, *Modulus of
continuity for solutions of non-local heat equations* (`arXiv:2507.19023v5`), disproving
`NonlocalRegionalModulusConjecture n` for every dimension `n + 1 ≥ 2` (`1 ≤ n`) strictly under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_19023.ndSmoothSol`: solution `u_{ε,η}` of the regional nonlocal heat
  equation `(u_{ε,η})_t = L_{Ω_ε}^{ρ_η} u_{ε,η}` on the thin cylinder `thinCylinder n ε` with
  linear initial datum `F(x) = x 0 / 2` (Step 2).
* `Papers.arxiv_2507_19023.contDiff_sliceKernel_smoothKernelNd`,
  `Papers.arxiv_2507_19023.sliceKernel_smoothKernelNd_radial`,
  `Papers.arxiv_2507_19023.ndComparisonSol`, `Papers.arxiv_2507_19023.ndSmoothPhi`,
  `Papers.arxiv_2507_19023.nd_smooth_conjectureHyp`: smooth, even, compactly supported, radially
  non-increasing induced 1D slice kernel `σ = sliceKernel (thinCylinder n ε) (smoothKernelNd n η)`,
  exact 1D comparison solution `v_{ε,η}` and modulus `φ_{ε,η}`, and verification of every
  hypothesis of `NonlocalRegionalModulusConjecture n` (Step 3).
* `Papers.arxiv_2507_19023.ndDefectDeriv`,
  `Papers.arxiv_2507_19023.tendsto_ndDefectDeriv_box_div`,
  `Papers.arxiv_2507_19023.abs_ndDefectDeriv_smooth_sub_box_le`,
  `Papers.arxiv_2507_19023.prop_nd_counterexample_smooth_witness`,
  `Papers.arxiv_2507_19023.prop_nd_counterexample`: convergence of the normalized reference defect
  `G'_{ε,0}(0) / c_ε → 1 / 200`, `L¹` kernel-continuity defect stability, explicit smooth
  compactly supported counterexample witness, and refutation `¬ NonlocalRegionalModulusConjecture n`
  for every `1 ≤ n` (Step 4).

## Source correspondence

* `main.tex`:
  Section 3.2 (`\label{prop:nd_counterexample}`, lines 2511–2542) and Appendix B, Steps 2–4
  (`\label{app:higher_dimensional_defect}`, lines 3553–3973).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### Step 3 (1D Infrastructure): Smooth comparison semigroup for general kernels `σ` -/

section GeneralSmooth1DSemigroup

private abbrev CI := C(Icc (-1 : ℝ) 1, ℝ)

private def extI (v : CI) (z : ℝ) : ℝ := v (Set.projIcc (-1) 1 (by norm_num) z)

private lemma continuous_extI (v : CI) : Continuous (extI v) :=
  v.continuous.comp continuous_projIcc

private lemma extI_of_mem (v : CI) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : extI v z = v ⟨z, hz⟩ := by
  simp [extI, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hz]

private lemma norm_extI_le (v : CI) (z : ℝ) : |extI v z| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs, extI] using ContinuousMap.norm_coe_le_norm v _

private lemma abs_intervalIntegral_mul_extI_le {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {c : ℝ → ℝ} (hc0 : ∀ z ∈ Ioc a b, 0 ≤ c z) (hc1 : ∀ z ∈ Ioc a b, c z ≤ M) (v : CI) :
    |∫ z in a..b, c z * extI v z| ≤ (b - a) * M * ‖v‖ := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := M * ‖v‖) (f := fun z ↦ c z * extI v z) fun z hz ↦ by
      rw [uIoc_of_le hab] at hz; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 z hz)]
      exact mul_le_mul (hc1 z hz) (norm_extI_le v z) (abs_nonneg _) hM
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hle
  exact hle.trans_eq (by ring)

private lemma integral_neg_symm (f : ℝ → ℝ) :
    (∫ z in (-1 : ℝ)..1, f (-z)) = ∫ z in (-1 : ℝ)..1, f z := by
  simpa only [neg_neg] using intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)

private lemma integral_even_bounds {f : ℝ → ℝ} (hf : ∀ z, f (-z) = f z) (a b : ℝ) :
    (∫ z in a..b, f z) = ∫ z in (-b)..(-a), f z :=
  (intervalIntegral.integral_congr fun z _ ↦ (hf z).symm).trans
    (intervalIntegral.integral_comp_neg f)

private def qSigma (σ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, σ (z - r)

private lemma hasDerivAt_qSigma {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ_neg : ∀ x, σ (-x) = σ x) (r : ℝ) :
    HasDerivAt (qSigma σ) (σ (1 + r) - σ (1 - r)) r := by
  have hc := hσ.continuous
  have hfun : qSigma σ = fun x ↦
      (∫ s in (0 : ℝ)..(1 - x), σ s) - ∫ s in (0 : ℝ)..(-1 - x), σ s := by
    ext x; rw [qSigma, intervalIntegral.integral_comp_sub_right σ x]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (-1 - x)) (hc.intervalIntegrable (-1 - x) (1 - x))]
  have hsub : ∀ c : ℝ,
      HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(c - x), σ s) (-σ (c - r)) r := fun c ↦
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (c - r))
      (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).comp r
        (by simpa using (hasDerivAt_id' r).const_sub c)).congr_deriv (by ring)
  rw [hfun, show σ (1 + r) = σ (-1 - r) by rw [show -1 - r = -(1 + r) by ring, hσ_neg]]
  exact ((hsub 1).sub (hsub (-1))).congr_deriv (by ring)

private lemma qSigma_nonneg {σ : ℝ → ℝ} (hσ_nn : ∀ x, 0 ≤ σ x) (r : ℝ) : 0 ≤ qSigma σ r :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ hσ_nn _

private lemma qSigma_le_two_mul {σ : ℝ → ℝ} {M : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ_le : ∀ x, σ x ≤ M) (r : ℝ) : qSigma σ r ≤ 2 * M := by
  calc qSigma σ r ≤ ∫ _z in (-1 : ℝ)..1, M :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hσ.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        intervalIntegrable_const fun _ _ ↦ hσ_le _
    _ = 2 * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma qSigma_neg {σ : ℝ → ℝ} (hσ_neg : ∀ x, σ (-x) = σ x) (r : ℝ) :
    qSigma σ (-r) = qSigma σ r := by
  rw [qSigma, qSigma, ← integral_neg_symm]
  exact intervalIntegral.integral_congr fun z _ ↦ by
    rw [show -z - -r = -(z - r) by ring, hσ_neg]

private lemma hasDerivAt_convI_sigma {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (v : CI) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ z in (-1 : ℝ)..1, σ (z - r) * extI v z)
      (-∫ z in (-1 : ℝ)..1, deriv σ (z - r₀) * extI v z) r₀ := by
  have hσ_diff := (contDiff_infty_iff_deriv.mp hσ).1
  have hσ'_cont := (contDiff_infty_iff_deriv.mp hσ).2.continuous
  have hc_ker := hσ.continuous; have hc_v := continuous_extI v
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -r₀ - 2 ≤ -r₀ + 2)) hσ'_cont.abs.continuousOn
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (F := fun r z ↦ σ (z - r) * extI v z)
    (F' := fun r z ↦ -deriv σ (z - r) * extI v z) (bound := fun _ ↦ |deriv σ x₀| * ‖v‖)
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Filter.Eventually.of_forall fun r ↦
      ((hc_ker.comp (continuous_id.sub continuous_const)).mul hc_v).aestronglyMeasurable)
    (((hc_ker.comp (continuous_id.sub continuous_const)).mul hc_v).integrableOn_Ioc)
    (((hσ'_cont.comp (continuous_id.sub continuous_const)).neg.mul hc_v).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz r hr ↦ by
      have hball := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hr)
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_mul (hx₀ ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        (norm_extI_le v z) (abs_nonneg _) (abs_nonneg _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z _ r _ ↦
      (((hσ_diff (z - r)).hasDerivAt.comp r
        (by simpa using (hasDerivAt_id' r).const_sub z)).mul_const (extI v z)).congr_deriv
        (by ring))).2
  rw [show (fun r ↦ ∫ z in Ioc (-1 : ℝ) 1, σ (z - r) * extI v z) =
      fun r ↦ ∫ z in (-1 : ℝ)..1, σ (z - r) * extI v z from
        funext fun _ ↦ (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm,
    show (∫ z in Ioc (-1 : ℝ) 1, -deriv σ (z - r₀) * extI v z) =
      -∫ z in (-1 : ℝ)..1, deriv σ (z - r₀) * extI v z by
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hd
  exact hd

private lemma continuous_convI_sigma {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (v : CI) :
    Continuous (fun r : ℝ ↦ ∫ z in (-1 : ℝ)..1, σ (z - r) * extI v z) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_convI_sigma hσ v r).continuousAt

private lemma hasDerivAt_exp_apply_CI (A : CI →L[ℝ] CI) (v : CI) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) v) (A (NormedSpace.exp (t • A) v)) t :=
  (ContinuousLinearMap.apply ℝ CI v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

private def f₀_CI : CI := ⟨fun r ↦ (r : ℝ) / 2, continuous_subtype_val.div_const 2⟩
private def h₀_CI : CI := ⟨fun _ ↦ (1 / 2 : ℝ), continuous_const⟩

private def J_op : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun r ↦ ∫ z in (0 : ℝ)..(r : ℝ), extI h z,
        (intervalIntegral.continuous_primitive
          (fun a b ↦ (continuous_extI h).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
      map_add' := fun h₁ h₂ ↦ by
        ext r; simpa [extI] using intervalIntegral.integral_add
          ((continuous_extI h₁).intervalIntegrable 0 r)
          ((continuous_extI h₂).intervalIntegrable 0 r)
      map_smul' := fun c h ↦ by ext r; simp [extI, intervalIntegral.integral_const_mul] }
    1 fun h ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg h)]; intro r
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (r : ℝ))
        (C := ‖h‖) (f := extI h) fun z _ ↦ by simpa [Real.norm_eq_abs] using norm_extI_le h z
      rw [Real.norm_eq_abs, sub_zero] at hle
      exact hle.trans (by nlinarith [abs_le.mpr r.2, norm_nonneg h])

private def B_val_sigma (σ : ℝ → ℝ) (h : CI) (r : ℝ) : ℝ :=
  (∫ z in (-1 : ℝ)..1, σ (z - r) * extI h z) -
    σ (1 + r) * (∫ z in (-1 : ℝ)..r, extI h z) - σ (1 - r) * (∫ z in r..1, extI h z)

private lemma B_val_sigma_eq_split {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (h : CI) (r : ℝ) :
    B_val_sigma σ h r = (∫ z in (-1 : ℝ)..r, (σ (z - r) - σ (1 + r)) * extI h z) +
      ∫ z in r..1, (σ (z - r) - σ (1 - r)) * extI h z := by
  have hc := hσ.continuous; have hh := continuous_extI h
  have hf1 : ∀ a b, IntervalIntegrable (fun z ↦ σ (z - r) * extI h z) volume a b :=
    fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b
  have hrew : ∀ (a b c : ℝ), (∫ z in a..b, (σ (z - r) - c) * extI h z) =
      (∫ z in a..b, σ (z - r) * extI h z) - c * ∫ z in a..b, extI h z := fun a b c ↦ by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hf1 a b) ((hh.intervalIntegrable a b).const_mul c)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [B_val_sigma, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf1 (-1) r) (hf1 r 1), hrew (-1) r _, hrew r 1 _]; ring

private lemma continuous_B_val_sigma {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (h : CI) :
    Continuous (B_val_sigma σ h) := by
  have hint : ∀ a b, IntervalIntegrable (extI h) volume a b :=
    fun a b ↦ (continuous_extI h).intervalIntegrable a b
  have h1 := intervalIntegral.continuous_primitive hint (-1)
  have h2 : Continuous (fun r : ℝ ↦ ∫ z in r..1, extI h z) :=
    ((continuous_const : Continuous fun _ : ℝ ↦ ∫ z in (-1 : ℝ)..1, extI h z).sub h1).congr
      fun r ↦ by
        dsimp only [Pi.sub_apply]
        linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hint (-1) r) (hint r 1)]
  have := continuous_convI_sigma hσ h; unfold B_val_sigma; fun_prop

private lemma B_coeff_sigma_nonneg_left {σ : ℝ → ℝ} (hσ_rad : IsRadialNonnegAntitoneKernel σ)
    {r z : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) r) :
    0 ≤ σ (z - r) - σ (1 + r) :=
  sub_nonneg.mpr (hσ_rad.antitone_norm (by rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [hz.2]), abs_of_nonneg (by linarith [hr.1])]; linarith [hz.1]))

private lemma B_coeff_sigma_nonneg_right {σ : ℝ → ℝ} (hσ_rad : IsRadialNonnegAntitoneKernel σ)
    {r z : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc r 1) :
    0 ≤ σ (z - r) - σ (1 - r) :=
  sub_nonneg.mpr (hσ_rad.antitone_norm (by rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith [hr.2])]; linarith [hz.2]))

private def IsEvenCI (h : CI) : Prop :=
  ∀ r : Icc (-1 : ℝ) 1, h ⟨-(r : ℝ), by linarith [r.2.2], by linarith [r.2.1]⟩ = h r

private lemma extI_neg_of_even {h : CI} (he : IsEvenCI h) (z : ℝ) : extI h (-z) = extI h z := by
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · rw [extI_of_mem h ⟨by linarith [hz.2], by linarith [hz.1]⟩, extI_of_mem h hz]; exact he ⟨z, hz⟩
  · rcases (not_and_or.mp (mem_Icc.not.mp hz)) with hlt | hgt
    · simp only [extI, Set.projIcc_of_le_left _ (not_le.mp hlt).le,
        Set.projIcc_of_right_le _ (by linarith [not_le.mp hlt] : (1 : ℝ) ≤ -z)]
      exact (he ⟨1, by norm_num⟩).symm
    · simp only [extI, Set.projIcc_of_right_le _ (not_le.mp hgt).le,
        Set.projIcc_of_le_left _ (by linarith [not_le.mp hgt] : -z ≤ -1)]
      exact he ⟨1, by norm_num⟩

section
variable {σ : ℝ → ℝ} {M : ℝ} (hσ : ContDiff ℝ ∞ σ)
  (hσ_rad : IsRadialNonnegAntitoneKernel σ) (hσ_le : ∀ x, σ x ≤ M) (hM : 0 ≤ M)

private def K_op_sigma : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun r ↦ ∫ z in (-1 : ℝ)..1, σ (z - (r : ℝ)) * extI v z,
        (continuous_convI_sigma hσ v).comp continuous_subtype_val⟩
      map_add' := fun v w ↦ by
        ext r; have := hσ.continuous; have := continuous_extI v; have := continuous_extI w
        simpa [extI, mul_add] using intervalIntegral.integral_add
          ((by fun_prop : Continuous fun z ↦ σ (z - r) * extI v z).intervalIntegrable (-1) 1)
          ((by fun_prop : Continuous fun z ↦ σ (z - r) * extI w z).intervalIntegrable (-1) 1)
      map_smul' := fun c v ↦ by
        ext r; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by simp [extI]; ring }
    (2 * M) fun v ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) hM) (norm_nonneg v))]
      exact fun r ↦ (abs_intervalIntegral_mul_extI_le (by norm_num : (-1 : ℝ) ≤ 1) hM
        (fun _ _ ↦ hσ_rad.nonneg _) (fun _ _ ↦ hσ_le _) v).trans_eq (by ring)

private def Q_op_sigma : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun r ↦ qSigma σ r * v r,
        ((continuous_iff_continuousAt.mpr fun r ↦
          (hasDerivAt_qSigma hσ hσ_rad.neg r).continuousAt).comp continuous_subtype_val).mul
            v.continuous⟩
      map_add' := fun _ _ ↦ by ext r; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext r; simp [smul_eq_mul]; ring }
    (2 * M) fun v ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) hM) (norm_nonneg v))]
      intro r
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (qSigma_nonneg hσ_rad.nonneg _)]
      exact mul_le_mul (qSigma_le_two_mul hσ hσ_le _)
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v r)
        (abs_nonneg _) (by positivity)

private def L_op_sigma : CI →L[ℝ] CI :=
  K_op_sigma hσ hσ_rad hσ_le hM - Q_op_sigma hσ hσ_rad hσ_le hM

private lemma L_op_sigma_apply_eq (v : CI) (r : Icc (-1 : ℝ) 1) :
    L_op_sigma hσ hσ_rad hσ_le hM v r = nonlocalOp (Icc (-1 : ℝ) 1) σ (extI v) r := by
  have := hσ.continuous; have := continuous_extI v
  change (∫ z in (-1 : ℝ)..1, σ (z - (r : ℝ)) * extI v z) - qSigma σ r * v r = _
  rw [qSigma, nonlocalOp_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun z ↦ σ (z - r) * extI v z).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun z ↦ σ (z - r) * v r).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [extI_of_mem v r.2]; ring

private def u_core_sigma (t : ℝ) : CI :=
  NormedSpace.exp (t • L_op_sigma hσ hσ_rad hσ_le hM) f₀_CI

private def B_op_sigma : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        ⟨fun r ↦ B_val_sigma σ h r, (continuous_B_val_sigma hσ h).comp continuous_subtype_val⟩
      map_add' := fun h₁ h₂ ↦ by
        ext r; have hh1 := continuous_extI h₁; have hh2 := continuous_extI h₂
        have hk : K_op_sigma hσ hσ_rad hσ_le hM (h₁ + h₂) r =
            K_op_sigma hσ hσ_rad hσ_le hM h₁ r + K_op_sigma hσ hσ_rad hσ_le hM h₂ r := by
          rw [map_add]; rfl
        change K_op_sigma hσ hσ_rad hσ_le hM (h₁ + h₂) r - _ - _ =
          (K_op_sigma hσ hσ_rad hσ_le hM h₁ r - _ - _) +
            (K_op_sigma hσ hσ_rad hσ_le hM h₂ r - _ - _)
        rw [hk, show extI (h₁ + h₂) = fun z ↦ extI h₁ z + extI h₂ z from rfl,
          intervalIntegral.integral_add (hh1.intervalIntegrable _ _) (hh2.intervalIntegrable _ _),
          intervalIntegral.integral_add (hh1.intervalIntegrable _ _) (hh2.intervalIntegrable _ _)]
        ring
      map_smul' := fun c h ↦ by
        ext r
        have hk : K_op_sigma hσ hσ_rad hσ_le hM (c • h) r =
            c * K_op_sigma hσ hσ_rad hσ_le hM h r := by rw [map_smul]; rfl
        change K_op_sigma hσ hσ_rad hσ_le hM (c • h) r - _ - _ =
          c * (K_op_sigma hσ hσ_rad hσ_le hM h r - _ - _)
        rw [hk, show extI (c • h) = fun z ↦ c * extI h z from rfl,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring }
    (2 * M) fun h ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) hM) (norm_nonneg h))]
      intro r; simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
        Real.norm_eq_abs, B_val_sigma_eq_split hσ]
      have hL := abs_intervalIntegral_mul_extI_le r.2.1 hM
        (fun z hz ↦ B_coeff_sigma_nonneg_left hσ_rad r.2 ⟨hz.1.le, hz.2⟩)
        (fun z _ ↦ by linarith [hσ_le (z - r), hσ_rad.nonneg (1 + r)]) h
      have hR := abs_intervalIntegral_mul_extI_le r.2.2 hM
        (fun z hz ↦ B_coeff_sigma_nonneg_right hσ_rad r.2 ⟨hz.1.le, hz.2⟩)
        (fun z _ ↦ by linarith [hσ_le (z - r), hσ_rad.nonneg (1 - r)]) h
      linarith [abs_add_le
        (∫ z in (-1 : ℝ)..(r : ℝ), (σ (z - r) - σ (1 + r)) * extI h z)
        (∫ z in (r : ℝ)..1, (σ (z - r) - σ (1 - r)) * extI h z)]

private lemma B_op_sigma_nonneg {h : CI} (hh : ∀ r, 0 ≤ h r) (r : Icc (-1 : ℝ) 1) :
    0 ≤ B_op_sigma hσ hσ_rad hσ_le hM h r := by
  change 0 ≤ B_val_sigma σ h r; rw [B_val_sigma_eq_split hσ]
  exact add_nonneg
    (intervalIntegral.integral_nonneg r.2.1 fun _ hz ↦
      mul_nonneg (B_coeff_sigma_nonneg_left hσ_rad r.2 hz) (hh _))
    (intervalIntegral.integral_nonneg r.2.2 fun _ hz ↦
      mul_nonneg (B_coeff_sigma_nonneg_right hσ_rad r.2 hz) (hh _))

private def M_op_sigma : CI →L[ℝ] CI :=
  B_op_sigma hσ hσ_rad hσ_le hM - Q_op_sigma hσ hσ_rad hσ_le hM

private def g_core_sigma (t : ℝ) : CI :=
  NormedSpace.exp (t • M_op_sigma hσ hσ_rad hσ_le hM) h₀_CI

private lemma g_core_sigma_nonneg {t : ℝ} (ht : 0 ≤ t) (r : Icc (-1 : ℝ) 1) :
    0 ≤ g_core_sigma hσ hσ_rad hσ_le hM t r := by
  let +nondep : NormedAlgebra ℚ (CI →L[ℝ] CI) := .restrictScalars ℚ ℝ _
  let B := B_op_sigma hσ hσ_rad hσ_le hM
  let Q := Q_op_sigma hσ hσ_rad hσ_le hM
  let P : CI →L[ℝ] CI := B + ((2 * M) • ContinuousLinearMap.id ℝ CI - Q)
  have hP_nn : ∀ (k : ℕ) (h : CI), (∀ s, 0 ≤ h s) → ∀ s, 0 ≤ ((P ^ k) h) s := by
    intro k; induction k with
    | zero => intro h hh s; rw [pow_zero]; exact hh s
    | succ k ih =>
        intro h hh s; rw [pow_succ, mul_apply_eq_comp]; refine ih (P h) (fun u ↦ ?_) s
        rw [show P h u = B h u + (2 * M - qSigma σ u) * h u by
          change B h u + (2 * M * h u - qSigma σ u * h u) = _; ring]
        exact add_nonneg (B_op_sigma_nonneg hσ hσ_rad hσ_le hM hh u)
          (mul_nonneg (by linarith [qSigma_le_two_mul hσ hσ_le u]) (hh u))
  have hsplit : t • M_op_sigma hσ hσ_rad hσ_le hM =
      t • P + (-(2 * M) * t) • (1 : CI →L[ℝ] CI) := by
    ext w s; simp only [M_op_sigma, B, Q, P, smul_apply, add_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.coe_id', id_eq, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, smul_eq_mul]; ring
  rw [g_core_sigma, hsplit, NormedSpace.exp_add_of_commute
      (((Commute.one_right P).smul_left t).smul_right (-(2 * M) * t)),
    mul_apply_eq_comp, NormedSpace.exp_real_smul_one, smul_apply, one_apply_eq_self, map_smul,
    ContinuousMap.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  let ev : (CI →L[ℝ] CI) →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ r).comp (ContinuousLinearMap.apply ℝ CI h₀_CI)
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (t • P) ^ k) (NormedSpace.exp (t • P)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • P)
  refine HasSum.nonneg (fun k ↦ ?_) (hsum.map ev ev.continuous)
  simp only [Function.comp_apply, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousMap.evalCLM_apply, smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_pow]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg ht k) (hP_nn k h₀_CI (fun _ ↦ by norm_num [h₀_CI]) r))

private lemma g_core_sigma_ge_exp {t : ℝ} (ht : 0 ≤ t) (r : Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) * Real.exp (-qSigma σ r * t) ≤ g_core_sigma hσ hσ_rad hσ_le hM t r := by
  let g := g_core_sigma hσ hσ_rad hσ_le hM; let B := B_op_sigma hσ hσ_rad hσ_le hM
  let evr : CI →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r
  have hy : ∀ s : ℝ, HasDerivAt (fun τ ↦ g τ r) (B (g s) r - qSigma σ r * g s r) s := fun s ↦
    (evr.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_apply_CI (M_op_sigma hσ hσ_rad hσ_le hM) h₀_CI s)).congr_deriv rfl
  have hw : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (qSigma σ r * τ) * g τ r)
      (Real.exp (qSigma σ r * s) * B (g s) r) s := fun s ↦
    ((by simpa using (hasDerivAt_id' s).const_mul (qSigma σ r) :
      HasDerivAt (fun τ ↦ qSigma σ r * τ) (qSigma σ r) s).exp.mul (hy s)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun τ ↦ Real.exp (qSigma σ r * τ) * g τ r) (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hw s).continuousAt).continuousOn
      (fun s _ ↦ (hw s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hw s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (B_op_sigma_nonneg hσ hσ_rad hσ_le hM
      (g_core_sigma_nonneg hσ hσ_rad hσ_le hM hs.le) r)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only at hle
  rw [mul_zero, Real.exp_zero, one_mul, show g 0 r = 1 / 2 by simp [g, g_core_sigma, h₀_CI]] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-qSigma σ r * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -qSigma σ r * t + qSigma σ r * t = 0 by ring,
    Real.exp_zero, one_mul, mul_comm] at hmul; exact hmul

private lemma isEvenCI_M_op_sigma {h : CI} (he : IsEvenCI h) :
    IsEvenCI (M_op_sigma hσ hσ_rad hσ_le hM h) := by
  intro r
  change B_val_sigma σ h (-(r : ℝ)) - qSigma σ (-(r : ℝ)) * h ⟨-(r : ℝ), _⟩ =
    B_val_sigma σ h (r : ℝ) - qSigma σ (r : ℝ) * h r
  rw [qSigma_neg hσ_rad.neg, he r, B_val_sigma, B_val_sigma]
  have hconv : (∫ z in (-1 : ℝ)..1, σ (z - -(r : ℝ)) * extI h z) =
      ∫ z in (-1 : ℝ)..1, σ (z - r) * extI h z := by
    rw [← integral_neg_symm]
    exact intervalIntegral.integral_congr fun z _ ↦ by
      rw [show -z - -(r : ℝ) = -(z - r) by ring, hσ_rad.neg, extI_neg_of_even he]
  have hleft : (∫ z in (-1 : ℝ)..(-(r : ℝ)), extI h z) = ∫ z in (r : ℝ)..1, extI h z := by
    rw [integral_even_bounds (extI_neg_of_even he)]; congr 1 <;> ring
  have hright : (∫ z in (-(r : ℝ))..1, extI h z) = ∫ z in (-1 : ℝ)..(r : ℝ), extI h z := by
    rw [integral_even_bounds (extI_neg_of_even he)]; congr 1; ring
  rw [hconv, hleft, hright, show (1 : ℝ) + -(r : ℝ) = 1 - r by ring,
    show (1 : ℝ) - -(r : ℝ) = 1 + r by ring]; ring

private lemma isEvenCI_M_op_sigma_pow (k : ℕ) {h : CI} (he : IsEvenCI h) :
    IsEvenCI ((M_op_sigma hσ hσ_rad hσ_le hM ^ k) h) := by
  induction k generalizing h with
  | zero => rw [pow_zero]; exact he
  | succ k ih => rw [pow_succ, mul_apply_eq_comp]; exact ih (isEvenCI_M_op_sigma _ _ _ _ he)

private lemma isEvenCI_g_core_sigma (t : ℝ) :
    IsEvenCI (g_core_sigma hσ hσ_rad hσ_le hM t) := by
  let +nondep : NormedAlgebra ℚ (CI →L[ℝ] CI) := .restrictScalars ℚ ℝ _
  intro r
  let nr : Icc (-1 : ℝ) 1 := ⟨-(r : ℝ), by linarith [r.2.2], by linarith [r.2.1]⟩
  let ev (s : Icc (-1 : ℝ) 1) : (CI →L[ℝ] CI) →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ s).comp (ContinuousLinearMap.apply ℝ CI h₀_CI)
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (t • M_op_sigma hσ hσ_rad hσ_le hM) ^ k)
      (NormedSpace.exp (t • M_op_sigma hσ hσ_rad hσ_le hM)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • M_op_sigma hσ hσ_rad hσ_le hM)
  refine (hsum.map (ev nr) (ev nr).continuous).unique
    ((hsum.map (ev r) (ev r).continuous).congr_fun fun k ↦ ?_)
  simp only [Function.comp_apply, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousMap.evalCLM_apply, smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_pow]
  congr 2; exact isEvenCI_M_op_sigma_pow hσ hσ_rad hσ_le hM k (fun _ ↦ rfl) r

private lemma L_op_sigma_J_op_eq {h : CI} (he : IsEvenCI h) :
    L_op_sigma hσ hσ_rad hσ_le hM (J_op h) = J_op (M_op_sigma hσ hσ_rad hσ_le hM h) := by
  have hσ_diff := (contDiff_infty_iff_deriv.mp hσ).1
  have hσ'_cont := (contDiff_infty_iff_deriv.mp hσ).2.continuous
  let vtilde : ℝ → ℝ := fun r ↦ ∫ z in (0 : ℝ)..r, extI h z
  have hv_deriv : ∀ r : ℝ, HasDerivAt vtilde (extI h r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right ((continuous_extI h).intervalIntegrable 0 r)
      ((continuous_extI h).stronglyMeasurableAtFilter volume _) (continuous_extI h).continuousAt
  have hv_eq : ∀ z ∈ Icc (-1 : ℝ) 1, extI (J_op h) z = vtilde z := fun z hz ↦ by
    rw [extI_of_mem (J_op h) hz]; rfl
  let F : ℝ → ℝ := fun r ↦
    (∫ z in (-1 : ℝ)..1, σ (z - r) * extI (J_op h) z) - qSigma σ r * vtilde r
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (B_val_sigma σ h r - qSigma σ r * extI h r) r := fun r ↦ by
    have hibp : -∫ z in (-1 : ℝ)..1, deriv σ (z - r) * extI (J_op h) z =
        (∫ z in (-1 : ℝ)..1, σ (z - r) * extI h z) - σ (1 - r) * vtilde 1 +
          σ (1 + r) * vtilde (-1) := by
      have hcongr : (∫ z in (-1 : ℝ)..1, deriv σ (z - r) * extI (J_op h) z) =
          ∫ z in (-1 : ℝ)..1, deriv σ (z - r) * vtilde z :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz; rw [hv_eq z hz]
      have := hσ.continuous; have hc_h := continuous_extI h
      have : Continuous vtilde :=
        intervalIntegral.continuous_primitive (fun a b ↦ hc_h.intervalIntegrable a b) 0
      have hi1 : IntervalIntegrable (fun z ↦ deriv σ (z - r) * vtilde z) volume (-1) 1 :=
        (by fun_prop : Continuous fun z ↦ deriv σ (z - r) * vtilde z).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun z ↦ σ (z - r) * extI h z) volume (-1) 1 :=
        (by fun_prop : Continuous fun z ↦ σ (z - r) * extI h z).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun w ↦ σ (w - r) * vtilde w) (fun z _ ↦ by
          have hker : HasDerivAt (fun w ↦ σ (w - r)) (deriv σ (z - r)) z :=
            ((hσ_diff (z - r)).hasDerivAt.comp z
              ((hasDerivAt_id' z).sub_const r)).congr_deriv (mul_one _)
          exact hker.mul (hv_deriv z)) (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2,
        show σ (-1 - r) = σ (1 + r) by rw [show -1 - r = -(1 + r) by ring, hσ_rad.neg]] at hftc
      rw [hcongr]; linarith
    have hi : ∀ a b, IntervalIntegrable (extI h) volume a b :=
      fun a b ↦ (continuous_extI h).intervalIntegrable a b
    have hv1 : vtilde 1 - vtilde r = ∫ z in r..1, extI h z := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hi 0 r) (hi r 1)]
    have hvm1 : vtilde r - vtilde (-1) = ∫ z in (-1 : ℝ)..r, extI h z := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hi (-1) 0) (hi 0 r)
      have := intervalIntegral.integral_symm (μ := volume) (f := extI h) (a := (0 : ℝ)) (b := -1)
      dsimp [vtilde]; linarith
    refine (((hasDerivAt_convI_sigma hσ (J_op h) r).sub
      ((hasDerivAt_qSigma hσ hσ_rad.neg r).mul (hv_deriv r))).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hibp]; dsimp only [B_val_sigma]; rw [← hv1, ← hvm1]; ring
  have hF0 : F 0 = 0 := by
    have hvodd : ∀ z : ℝ, vtilde (-z) = -vtilde z := fun z ↦ by
      dsimp [vtilde]; rw [integral_even_bounds (extI_neg_of_even he), neg_neg, neg_zero,
        intervalIntegral.integral_symm]
    have hcongr : (∫ z in (-1 : ℝ)..1, σ (z - 0) * extI (J_op h) z) =
        ∫ z in (-1 : ℝ)..1, σ z * vtilde z := intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz; rw [sub_zero, hv_eq z hz]
    have hneg := integral_neg_symm (fun z ↦ σ z * vtilde z)
    have hneg2 : (∫ z in (-1 : ℝ)..1, σ (-z) * vtilde (-z)) =
        -(∫ z in (-1 : ℝ)..1, σ z * vtilde z) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun z _ ↦ by rw [hσ_rad.neg, hvodd]; ring
    dsimp [F]; rw [hcongr]; simp only [vtilde, intervalIntegral.integral_same, mul_zero, sub_zero]
    linarith
  ext r
  have hcont := (continuous_B_val_sigma hσ h).sub ((continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_qSigma hσ hσ_rad.neg z).continuousAt).mul (continuous_extI h))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hF_deriv z) (hcont.intervalIntegrable 0 (r : ℝ))
  rw [hF0, sub_zero] at hftc
  refine hftc.symm.trans (intervalIntegral.integral_congr fun z hz ↦ ?_).symm
  have hzI : z ∈ Icc (-1 : ℝ) 1 := by
    rcases le_total 0 (r : ℝ) with hr0 | hr0
    · rw [uIcc_of_le hr0] at hz; exact ⟨by linarith [hz.1], hz.2.trans r.2.2⟩
    · rw [uIcc_of_ge hr0] at hz; exact ⟨r.2.1.trans hz.1, by linarith [hz.2]⟩
  rw [extI_of_mem (M_op_sigma hσ hσ_rad hσ_le hM h) hzI, extI_of_mem h hzI]; rfl

private lemma u_core_sigma_eq_J_op_g_core (t : ℝ) :
    u_core_sigma hσ hσ_rad hσ_le hM t = J_op (g_core_sigma hσ hσ_rad hσ_le hM t) := by
  let +nondep : NormedAlgebra ℚ (CI →L[ℝ] CI) := .restrictScalars ℚ ℝ _
  have hpow : ∀ k : ℕ, (L_op_sigma hσ hσ_rad hσ_le hM ^ k) f₀_CI =
        J_op ((M_op_sigma hσ hσ_rad hσ_le hM ^ k) h₀_CI) := fun k ↦ by
    induction k with
    | zero => ext r; simp only [pow_zero, one_apply_eq_self]
              change (r : ℝ) / 2 = ∫ _z in (0 : ℝ)..(r : ℝ), (1 / 2 : ℝ)
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    | succ k ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
        exact L_op_sigma_J_op_eq hσ hσ_rad hσ_le hM
          (isEvenCI_M_op_sigma_pow hσ hσ_rad hσ_le hM k fun _ ↦ rfl)
  have hsumL := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ)
    (t • L_op_sigma hσ hσ_rad hσ_le hM)).map (ContinuousLinearMap.apply ℝ CI f₀_CI)
    (ContinuousLinearMap.apply ℝ CI f₀_CI).continuous
  have hsumM := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ)
    (t • M_op_sigma hσ hσ_rad hσ_le hM)).map (ContinuousLinearMap.apply ℝ CI h₀_CI)
    (ContinuousLinearMap.apply ℝ CI h₀_CI).continuous
  refine hsumL.unique ((hsumM.map J_op J_op.continuous).congr_fun fun k ↦ ?_)
  simp only [Function.comp_apply, NormedSpace.expSeries_apply_eq, ContinuousLinearMap.apply_apply,
    map_smul, smul_pow]; rw [hpow k]

private def sigmaSol (r t : ℝ) : ℝ := extI (u_core_sigma hσ hσ_rad hσ_le hM t) r

private lemma sigmaSol_zero {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    sigmaSol hσ hσ_rad hσ_le hM r 0 = r / 2 := by
  simp [sigmaSol, u_core_sigma, extI_of_mem _ hr, f₀_CI]

private lemma hasDerivAt_sigmaSol {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun τ ↦ sigmaSol hσ hσ_rad hσ_le hM r τ)
      (nonlocalOp (Icc (-1 : ℝ) 1) σ (fun z ↦ sigmaSol hσ hσ_rad hσ_le hM z t) r) t := by
  rw [show (fun τ ↦ sigmaSol hσ hσ_rad hσ_le hM r τ) =
      fun τ ↦ u_core_sigma hσ hσ_rad hσ_le hM τ ⟨r, hr⟩ from
    funext fun τ ↦ by rw [sigmaSol, extI_of_mem _ hr]]
  refine ((ContinuousMap.evalCLM ℝ ⟨r, hr⟩).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_apply_CI (L_op_sigma hσ hσ_rad hσ_le hM) f₀_CI t)).congr_deriv ?_
  change L_op_sigma hσ hσ_rad hσ_le hM (u_core_sigma hσ hσ_rad hσ_le hM t) ⟨r, hr⟩ = _
  rw [L_op_sigma_apply_eq]; rfl

private lemma sigmaSol_neg {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    sigmaSol hσ hσ_rad hσ_le hM (-r) t = -sigmaSol hσ hσ_rad hσ_le hM r t := by
  have hnr : -r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [sigmaSol, sigmaSol, extI_of_mem _ hnr, extI_of_mem _ hr,
    u_core_sigma_eq_J_op_g_core hσ hσ_rad hσ_le hM]
  change (∫ z in (0 : ℝ)..(-r), extI (g_core_sigma hσ hσ_rad hσ_le hM t) z) =
    -∫ z in (0 : ℝ)..r, extI (g_core_sigma hσ hσ_rad hσ_le hM t) z
  rw [integral_even_bounds (extI_neg_of_even (isEvenCI_g_core_sigma hσ hσ_rad hσ_le hM t)),
    neg_neg, neg_zero, intervalIntegral.integral_symm]

private lemma sigmaSol_apply_zero (t : ℝ) : sigmaSol hσ hσ_rad hσ_le hM 0 t = 0 := by
  linarith [by simpa using sigmaSol_neg hσ hσ_rad hσ_le hM (r := 0) (by norm_num) t]

private lemma sigmaSol_hasDerivWithinAt_pos {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ d, (1 / 2 : ℝ) * Real.exp (-(∫ z in Icc (-1 : ℝ) 1, σ (z - r)) * t) ≤ d ∧
      HasDerivWithinAt (fun s ↦ sigmaSol hσ hσ_rad hσ_le hM s t) d (Icc (-1 : ℝ) 1) r := by
  let g := g_core_sigma hσ hσ_rad hσ_le hM t
  refine ⟨g ⟨r, hr⟩, ?_, ?_⟩
  · rw [show (∫ z in Icc (-1 : ℝ) 1, σ (z - r)) = qSigma σ r by
      rw [qSigma, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc]]
    exact g_core_sigma_ge_exp hσ hσ_rad hσ_le hM ht ⟨r, hr⟩
  · have hd := intervalIntegral.integral_hasDerivAt_right
      ((continuous_extI g).intervalIntegrable 0 r)
      ((continuous_extI g).stronglyMeasurableAtFilter volume _) (continuous_extI g).continuousAt
    rw [extI_of_mem _ hr] at hd
    refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · rw [sigmaSol, extI_of_mem _ hs, u_core_sigma_eq_J_op_g_core hσ hσ_rad hσ_le hM]; rfl
    · rw [sigmaSol, extI_of_mem _ hr, u_core_sigma_eq_J_op_g_core hσ hσ_rad hσ_le hM]; rfl

private lemma continuous_uncurry_sigmaSol :
    Continuous (Function.uncurry (sigmaSol hσ hσ_rad hσ_le hM)) := by
  rw [show Function.uncurry (sigmaSol hσ hσ_rad hσ_le hM) = fun p : ℝ × ℝ ↦
      u_core_sigma hσ hσ_rad hσ_le hM p.2 (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.1) from rfl]
  have hcu : Continuous (u_core_sigma hσ hσ_rad hσ_le hM) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_exp_apply_CI (L_op_sigma hσ hσ_rad hσ_le hM) f₀_CI t).continuousAt
  exact Continuous.eval (hcu.comp continuous_snd) (continuous_projIcc.comp continuous_fst)

private lemma sigmaSol_nonneg_of_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sigmaSol hσ hσ_rad hσ_le hM r t := by
  rw [sigmaSol, extI_of_mem _ ⟨by linarith [hr.1], hr.2⟩,
    u_core_sigma_eq_J_op_g_core hσ hσ_rad hσ_le hM]
  exact intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ g_core_sigma_nonneg hσ hσ_rad hσ_le hM ht _

end

end GeneralSmooth1DSemigroup

/-! ### Steps 2 & 3: Higher-dimensional solution `u_{ε,η}` and comparison modulus `φ_{ε,η}` -/

section Step2And3NdConstruction

private def ndLinInit (n : ℕ) (ε : ℝ) : C(thinCylinder n ε, ℝ) :=
  ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) 0 / 2,
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val).div_const 2⟩

private lemma thinCylinder_compactSpace (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CompactSpace (thinCylinder n ε) :=
  isCompact_iff_compactSpace.mp (thinCylinder_isCompact hε0 hε1)

private lemma norm_ndLinInit_le (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let _ : CompactSpace (thinCylinder n ε) := thinCylinder_compactSpace n hε0 hε1
    ‖ndLinInit n ε‖ ≤ Real.sqrt (1 - ε ^ 2) / 2 := by
  intro _; rw [ContinuousMap.norm_le _ (by positivity)]; intro x
  have hx := (mem_thinCylinder_iff n ε x).mp x.2
  change |(x : EuclideanSpace ℝ (Fin (n + 1))) 0 / 2| ≤ Real.sqrt (1 - ε ^ 2) / 2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_le.mpr hx.1) (by norm_num)

private def ndHeatCLM (n : ℕ) {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    C(thinCylinder n ε, ℝ) →L[ℝ] C(thinCylinder n ε, ℝ) :=
  nonlocalCompactCLM (thinCylinder n ε) (thinCylinder_isCompact hε0 hε1)
    (thinCylinder_isCompact hε0 hε1).measure_lt_top.ne (smoothKernelNd n η)
    (smoothKernelNd_contDiff hη).continuous (smoothKernelNd_radial hη).nonneg
    (smoothKernelNd_le_one hη) zero_le_one

/-- Smooth solution `u_{ε,η}(x, t)` of `(u_{ε,η})_t = L_{Ω_ε}^{ρ_η} u_{ε,η}` on
`thinCylinder n ε` with linear initial datum `u_{ε,η}(x, 0) = x 0 / 2`. -/
def ndSmoothSol (n : ℕ) (ε η : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) : ℝ :=
  if h : 0 ≤ ε ∧ ε ≤ 1 ∧ 0 < η then
    let _ : CompactSpace (thinCylinder n ε) := thinCylinder_compactSpace n h.1 h.2.1
    compactExtSet (thinCylinder n ε)
      (NormedSpace.exp (t • ndHeatCLM n h.1 h.2.1 h.2.2) (ndLinInit n ε)) x
  else 0

private lemma ndSmoothSol_of_valid {n : ℕ} {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    let _ : CompactSpace (thinCylinder n ε) := thinCylinder_compactSpace n hε0 hε1
    ndSmoothSol n ε η x t = compactExtSet (thinCylinder n ε)
      (NormedSpace.exp (t • ndHeatCLM n hε0 hε1 hη) (ndLinInit n ε)) x := by
  intro _; rw [ndSmoothSol, dite_eq_left ⟨hε0, hε1, hη⟩]

/-- Initial condition `u_{ε,η}(x, 0) = x 0 / 2` for `x ∈ thinCylinder n ε`. -/
theorem ndSmoothSol_zero {n : ℕ} {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ thinCylinder n ε) :
    ndSmoothSol n ε η x 0 = x 0 / 2 := by
  have := thinCylinder_compactSpace n hε0 hε1
  rw [ndSmoothSol_of_valid hε0 hε1 hη, compactExtSet_of_mem _ hx]; simp [ndLinInit]

/-- Joint continuity of `(x, t) ↦ u_{ε,η}(x, t)` on `thinCylinder n ε × [0, ∞)`. -/
theorem continuousOn_ndSmoothSol {n : ℕ} {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    ContinuousOn (Function.uncurry (ndSmoothSol n ε η)) (thinCylinder n ε ×ˢ Ici (0 : ℝ)) := by
  have := thinCylinder_compactSpace n hε0 hε1
  exact (continuousOn_exp_nonlocalCompactCLM (thinCylinder_isCompact hε0 hε1)
    (thinCylinder_isCompact hε0 hε1).measure_lt_top.ne (smoothKernelNd_contDiff hη).continuous
    (smoothKernelNd_radial hη).nonneg (smoothKernelNd_le_one hη) zero_le_one
    (ndLinInit n ε)).congr fun ⟨x, t⟩ _ ↦ ndSmoothSol_of_valid hε0 hε1 hη x t

/-- Uniform sup-norm bound `|u_{ε,η}(x, t)| ≤ √(1 - ε²) / 2` for `x : ℝ^{n+1}` and
`t ≥ 0`. -/
theorem abs_ndSmoothSol_le {n : ℕ} {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {t : ℝ} (ht : 0 ≤ t) :
    |ndSmoothSol n ε η x t| ≤ Real.sqrt (1 - ε ^ 2) / 2 := by
  have := thinCylinder_compactSpace n hε0 hε1
  rw [ndSmoothSol_of_valid hε0 hε1 hη]
  exact (abs_compactExtSet_le (NormedSpace.exp (t • ndHeatCLM n hε0 hε1 hη)
    (ndLinInit n ε)) x).trans ((norm_exp_nonlocalCompactCLM_le (thinCylinder_isCompact hε0 hε1)
      (thinCylinder_isCompact hε0 hε1).measure_lt_top.ne (smoothKernelNd_contDiff hη).continuous
      (smoothKernelNd_radial hη).nonneg (smoothKernelNd_le_one hη) zero_le_one
      (ndLinInit n ε) ht).trans (norm_ndLinInit_le n hε0 hε1))

/-- Evolution equation `(u_{ε,η})_t(x, t) = L_{Ω_ε}^{ρ_η} u_{ε,η}(x, t)` for
`x ∈ thinCylinder n ε` and all `t : ℝ`. -/
theorem hasDerivAt_ndSmoothSol {n : ℕ} {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ thinCylinder n ε) (t : ℝ) :
    HasDerivAt (ndSmoothSol n ε η x)
      (nonlocalOp (thinCylinder n ε) (smoothKernelNd n η) (fun z ↦ ndSmoothSol n ε η z t) x) t := by
  have := thinCylinder_compactSpace n hε0 hε1
  have hd := hasDerivAt_exp_nonlocalCompactCLM (thinCylinder_isCompact hε0 hε1)
    (thinCylinder_isCompact hε0 hε1).measure_lt_top.ne (smoothKernelNd_contDiff hη).continuous
    (smoothKernelNd_radial hη).nonneg (smoothKernelNd_le_one hη) zero_le_one (ndLinInit n ε)
    ⟨x, hx⟩ t
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · rw [ndSmoothSol_of_valid hε0 hε1 hη, compactExtSet_of_mem _ hx]; rfl
  · rw [nonlocalOp_def, nonlocalOp_def]
    refine setIntegral_congr_fun (thinCylinder_isClosed n ε).measurableSet fun z _ ↦ ?_
    rw [ndSmoothSol_of_valid hε0 hε1 hη, ndSmoothSol_of_valid hε0 hε1 hη]; rfl

/-- Transverse-ball integral formula for the induced slice kernel
`σ(q) = sliceKernel (thinCylinder n ε) (smoothKernelNd n η) q` when `0 < η < √(1 - ε²) - 1/2`. -/
theorem sliceKernel_thinCylinder_smoothKernelNd_eq {n : ℕ} {ε η : ℝ} (hη0 : 0 < η)
    (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) (q : ℝ) :
    sliceKernel (thinCylinder n ε) (smoothKernelNd n η) q =
      ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε,
        smoothKernelNd n η (consE q p) :=
  sliceKernel_thinCylinder_eq_closedBall
    (fun _ hx ↦ smoothKernelNd_eq_zero_of_le hη0 (by linarith)) q

private def consPairCLM (n : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun qp ↦ consE qp.1 qp.2
      map_add' := fun _ _ ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      map_smul' := fun _ _ ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    2 fun qp ↦ by
      change ‖consE qp.1 qp.2‖ ≤ 2 * ‖qp‖
      have hsq := norm_sq_consE qp.1 qp.2; rw [← sq_abs qp.1] at hsq
      have h1 : |qp.1| ≤ ‖qp‖ := le_max_left _ _; have h2 : ‖qp.2‖ ≤ ‖qp‖ := le_max_right _ _
      nlinarith [abs_nonneg qp.1, norm_nonneg qp.2, norm_nonneg (consE qp.1 qp.2), norm_nonneg qp]

/-- Smoothness (`C^∞`) of the induced 1D slice kernel
`sliceKernel (thinCylinder n ε) (smoothKernelNd n η)` when `0 < η < √(1 - ε²) - 1/2`. -/
theorem contDiff_sliceKernel_smoothKernelNd {n : ℕ} {ε η : ℝ} (hη0 : 0 < η)
    (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) :
    ContDiff ℝ ∞ (sliceKernel (thinCylinder n ε) (smoothKernelNd n η)) := by
  rw [show sliceKernel (thinCylinder n ε) (smoothKernelNd n η) =
      fun q ↦ ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε,
        smoothKernelNd n η (consE q p) from
    funext (sliceKernel_thinCylinder_smoothKernelNd_eq hη0 hη1)]
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 ε
  have := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)
  let μB : Measure ↥B := Measure.comap Subtype.val volume
  have hμB_univ : μB Set.univ < ⊤ := by
    have hemb := MeasurableEmbedding.subtype_coe
      (Metric.isClosed_closedBall : IsClosed B).measurableSet
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _
      MeasurableSet.univ, Subtype.coe_image_univ]
    exact measure_closedBall_lt_top
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (α := ↥B) (μ := μB)
    (integrableOn_univ.mp (integrableOn_const (C := (1 : ℝ)) hμB_univ.ne))
    continuous_subtype_val isOpen_univ
    (((smoothKernelNd_contDiff hη0).comp (consPairCLM n).contDiff).contDiffOn :
      ContDiffOn ℝ (↑(⊤ : ℕ∞))
        (fun qp : ℝ × EuclideanSpace ℝ (Fin n) ↦ smoothKernelNd n η (consE qp.1 qp.2)) Set.univ)
    (U := Set.univ) (fun _ _ _ ↦ mem_univ _)
  rw [contDiffOn_univ] at hcd
  have heq : (fun q : ℝ ↦ ∫ y : ↥B, (1 : ℝ) • smoothKernelNd n η (consE q y.1) ∂μB) =
      fun q ↦ ∫ p in B, smoothKernelNd n η (consE q p) := funext fun q ↦ by
    simp_rw [one_smul]
    exact MeasureTheory.integral_subtype_comap (μ := volume) (s := B)
      Metric.isClosed_closedBall.measurableSet fun p ↦ smoothKernelNd n η (consE q p)
  rwa [← heq]

private lemma continuous_smoothKernelNd_consE (n : ℕ) {η : ℝ} (hη0 : 0 < η) (q : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) ↦ smoothKernelNd n η (consE q p)) :=
  (smoothKernelNd_contDiff hη0).continuous.comp
    ((consPairCLM n).continuous.comp (continuous_const.prodMk continuous_id))

/-- Nonnegativity, evenness, and radial monotonicity of
`sliceKernel (thinCylinder n ε) (smoothKernelNd n η)` (`main.tex:3606-3628`). -/
theorem sliceKernel_smoothKernelNd_radial {n : ℕ} {ε η : ℝ} (hη0 : 0 < η)
    (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) :
    IsRadialNonnegAntitoneKernel (sliceKernel (thinCylinder n ε) (smoothKernelNd n η)) := by
  refine ⟨fun q ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
  · rw [sliceKernel_thinCylinder_smoothKernelNd_eq hη0 hη1]
    exact setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun p _ ↦
      (smoothKernelNd_radial hη0).nonneg _
  · rw [sliceKernel_thinCylinder_smoothKernelNd_eq hη0 hη1,
      sliceKernel_thinCylinder_smoothKernelNd_eq hη0 hη1]
    refine setIntegral_mono_on
      ((continuous_smoothKernelNd_consE n hη0 q₂).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ε))
      ((continuous_smoothKernelNd_consE n hη0 q₁).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ε))
      Metric.isClosed_closedBall.measurableSet fun p _ ↦ ?_
    refine (smoothKernelNd_radial hη0).antitone_norm ?_
    have h1 : |q₁| ≤ |q₂| := by simpa [Real.norm_eq_abs] using hq
    have hnsq : ‖consE q₁ p‖ ^ 2 ≤ ‖consE q₂ p‖ ^ 2 := by
      rw [norm_sq_consE, norm_sq_consE, ← sq_abs q₁, ← sq_abs q₂]
      nlinarith [abs_nonneg q₁, abs_nonneg q₂]
    nlinarith [norm_nonneg (consE q₁ p), norm_nonneg (consE q₂ p)]

/-- Upper bound `sliceKernel (thinCylinder n ε) (smoothKernelNd n η) q ≤ sliceVolume n ε`. -/
theorem sliceKernel_smoothKernelNd_le {n : ℕ} {ε η : ℝ} (hη0 : 0 < η)
    (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) (q : ℝ) :
    sliceKernel (thinCylinder n ε) (smoothKernelNd n η) q ≤ sliceVolume n ε := by
  rw [sliceKernel_thinCylinder_smoothKernelNd_eq hη0 hη1]
  have hle := setIntegral_mono_on
    ((continuous_smoothKernelNd_consE n hη0 q).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ε))
    (integrableOn_const (μ := volume) measure_closedBall_lt_top.ne)
    Metric.isClosed_closedBall.measurableSet fun p _ ↦ smoothKernelNd_le_one hη0 _
  rw [setIntegral_const, smul_eq_mul, mul_one] at hle; exact hle.trans_eq (sliceVolume_def n ε).symm

/-- Vanishing of `sliceKernel (thinCylinder n ε) (smoothKernelNd n η)` for `|q| ≥ 1/2 + η`. -/
theorem sliceKernel_smoothKernelNd_eq_zero_of_le {n : ℕ} {ε η : ℝ} (hη0 : 0 < η)
    (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) {q : ℝ} (hq : 1 / 2 + η ≤ |q|) :
    sliceKernel (thinCylinder n ε) (smoothKernelNd n η) q = 0 := by
  rw [sliceKernel_thinCylinder_smoothKernelNd_eq hη0 hη1]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ smoothKernelNd_eq_zero_of_le hη0 ?_
  calc 1 / 2 + η ≤ |q| := hq
    _ = |consE q p 0| := by rw [consE_zero]
    _ ≤ ‖consE q p‖ := abs_head_le_norm (consE q p)

/-- Compact support of `sliceKernel (thinCylinder n ε) (smoothKernelNd n η)`. -/
theorem sliceKernel_smoothKernelNd_hasCompactSupport {n : ℕ} {ε η : ℝ} (hη0 : 0 < η)
    (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) :
    HasCompactSupport (sliceKernel (thinCylinder n ε) (smoothKernelNd n η)) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1 / 2 + η)) (b := 1 / 2 + η)) fun q hq ↦ by
      by_contra hnot; exact hq (sliceKernel_smoothKernelNd_eq_zero_of_le hη0 hη1
        (by by_contra! hlt; exact hnot (abs_le.mp hlt.le)))

/-- Exact 1D comparison solution `v_{ε,η}(r, t)` on `I = [-1, 1]` driven by the induced slice
kernel `σ = sliceKernel (thinCylinder n ε) (smoothKernelNd n η)` with `v_{ε,η}(r, 0) = r / 2`. -/
def ndComparisonSol (n : ℕ) (ε η r t : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 3 / 5 ∧ 0 < η ∧ η < Real.sqrt (1 - ε ^ 2) - 1 / 2 then
    sigmaSol (contDiff_sliceKernel_smoothKernelNd h.2.2.1 h.2.2.2)
      (sliceKernel_smoothKernelNd_radial h.2.2.1 h.2.2.2)
      (sliceKernel_smoothKernelNd_le h.2.2.1 h.2.2.2)
      (sliceVolume_pos n h.1).le r t
  else 0

/-- Comparison modulus function `φ_{ε,η}(r, t) = v_{ε,η}(min(r, 1), t)` for `r ≥ 0`. -/
def ndSmoothPhi (n : ℕ) (ε η r t : ℝ) : ℝ :=
  if r ≤ 1 then ndComparisonSol n ε η r t else ndComparisonSol n ε η 1 t

private lemma ndComparisonSol_of_valid (n : ℕ) {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) (r t : ℝ) :
    ndComparisonSol n ε η r t =
      sigmaSol (contDiff_sliceKernel_smoothKernelNd hη0 hη1)
        (sliceKernel_smoothKernelNd_radial hη0 hη1)
        (sliceKernel_smoothKernelNd_le hη0 hη1)
        (sliceVolume_pos n hε0).le r t := by
  rw [ndComparisonSol, dite_eq_left ⟨hε0, hε1, hη0, hη1⟩]

/-- Initial condition `v_{ε,η}(r, 0) = r / 2` for `r ∈ [-1, 1]`. -/
theorem ndComparisonSol_zero {n : ℕ} {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    ndComparisonSol n ε η r 0 = r / 2 := by
  rw [ndComparisonSol_of_valid n hε0 hε1 hη0 hη1]; exact sigmaSol_zero _ _ _ _ hr

/-- Evolution equation `(v_{ε,η})_t(r, t) = L_I^σ v_{ε,η}(r, t)` for `r ∈ [-1, 1]`. -/
theorem hasDerivAt_ndComparisonSol {n : ℕ} {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (ndComparisonSol n ε η r)
      (nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (smoothKernelNd n η))
        (fun z ↦ ndComparisonSol n ε η z t) r) t := by
  have hd := hasDerivAt_sigmaSol (contDiff_sliceKernel_smoothKernelNd hη0 hη1)
    (sliceKernel_smoothKernelNd_radial hη0 hη1) (sliceKernel_smoothKernelNd_le hη0 hη1)
    (sliceVolume_pos n hε0).le hr t
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    ndComparisonSol_of_valid n hε0 hε1 hη0 hη1 r τ)).congr_deriv ?_
  rw [nonlocalOp_def, nonlocalOp_def]
  refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
  rw [ndComparisonSol_of_valid n hε0 hε1 hη0 hη1 z t,
    ndComparisonSol_of_valid n hε0 hε1 hη0 hη1 r t]

/-- Oddness preservation `v_{ε,η}(-r, t) = -v_{ε,η}(r, t)` for `r ∈ [-1, 1]`. -/
theorem ndComparisonSol_neg {n : ℕ} {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ndComparisonSol n ε η (-r) t = -ndComparisonSol n ε η r t := by
  rw [ndComparisonSol_of_valid n hε0 hε1 hη0 hη1, ndComparisonSol_of_valid n hε0 hε1 hη0 hη1]
  exact sigmaSol_neg _ _ _ _ hr t

/-- Vanishing at the origin `v_{ε,η}(0, t) = 0`. -/
theorem ndComparisonSol_apply_zero {n : ℕ} {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) (t : ℝ) :
    ndComparisonSol n ε η 0 t = 0 := by
  rw [ndComparisonSol_of_valid n hε0 hε1 hη0 hη1]; exact sigmaSol_apply_zero _ _ _ _ t

/-- Strict spatial monotonicity `(v_{ε,η})_r(r, t) ≥ (1/2) exp(-q_σ(r) t) > 0` for `r ∈ [-1, 1]`
and `t ≥ 0`. -/
theorem ndComparisonSol_hasDerivWithinAt_pos {n : ℕ} {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d, (1 / 2 : ℝ) *
        Real.exp (-(∫ z in Icc (-1 : ℝ) 1,
          sliceKernel (thinCylinder n ε) (smoothKernelNd n η) (z - r)) * t) ≤ d ∧
      HasDerivWithinAt (fun s ↦ ndComparisonSol n ε η s t) d (Icc (-1 : ℝ) 1) r := by
  obtain ⟨d, hd_ge, hd⟩ := sigmaSol_hasDerivWithinAt_pos
    (contDiff_sliceKernel_smoothKernelNd hη0 hη1) (sliceKernel_smoothKernelNd_radial hη0 hη1)
    (sliceKernel_smoothKernelNd_le hη0 hη1) (sliceVolume_pos n hε0).le hr ht
  exact ⟨d, hd_ge, hd.congr (fun s _ ↦ ndComparisonSol_of_valid n hε0 hε1 hη0 hη1 s t)
    (ndComparisonSol_of_valid n hε0 hε1 hη0 hη1 r t)⟩

/-- Step 3 verification: for every `n ≥ 1`, `0 < ε < 3/5`, and `0 < η < √(1 - ε²) - 1/2`, the
quadruple `(thinCylinder n ε, smoothKernelNd n η, ndSmoothSol n ε η, ndSmoothPhi n ε η)` satisfies
every hypothesis of `NonlocalRegionalModulusConjecture n` (`main.tex:3553-3755`). -/
theorem nd_smooth_conjectureHyp {n : ℕ} (hn : 1 ≤ n) {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) :
    let Ω := thinCylinder n ε
    let ρ := smoothKernelNd n η
    let u := ndSmoothSol n ε η
    let φ := ndSmoothPhi n ε η
    Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    (∀ z ∈ Ω, z 0 ∈ Icc (-Metric.diam Ω / 2) (Metric.diam Ω / 2)) ∧
    IsRadialNonnegAntitoneKernel ρ ∧ Integrable ρ volume ∧ Tendsto ρ (cocompact _) (𝓝 0) ∧
    ContinuousOn (Function.uncurry u) (Ω ×ˢ Ici 0) ∧
    (∃ M < (1 : ℝ), ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → |u x t| ≤ M) ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → HasDerivAt (u x) (nonlocalOp Ω ρ (fun z ↦ u z t) x) t) ∧
    ContinuousOn (Function.uncurry φ) (Icc 0 (Metric.diam Ω / 2) ×ˢ Ici 0) ∧
    (∀ r t : ℝ, 0 ≤ r → 0 ≤ t → 0 ≤ φ r t) ∧
    (∀ t : ℝ, 0 ≤ t →
      φ 0 t = 0 ∧ ContinuousWithinAt (fun r ↦ φ r t) (Ici 0) 0 ∧
        ∀ r ∈ Icc 0 (Metric.diam Ω / 2),
          ∃ d > 0, HasDerivWithinAt (fun s ↦ φ s t) d (Icc 0 (Metric.diam Ω / 2)) r) ∧
    IsModulusOfContinuity (fun r ↦ φ r 0) Ω (fun x ↦ u x 0) ∧
    (∀ r ∈ Ioc 0 (Metric.diam Ω / 2), ∀ t : ℝ, 0 < t →
      ∃ φ_t : ℝ, HasDerivAt (fun τ ↦ φ r τ) φ_t t ∧
        (∫ w in Icc (-Metric.diam Ω / 2) (Metric.diam Ω / 2),
          sliceKernel Ω ρ (w - r) *
            (oddExtension (fun s ↦ φ s t) w - oddExtension (fun s ↦ φ s t) r)) ≤ φ_t) := by
  have hε_le1 : ε ≤ 1 := by linarith
  have hdiam : Metric.diam (thinCylinder n ε) = 2 := thinCylinder_diam_eq_two hn hε0.le hε_le1
  have hI : Icc (-Metric.diam (thinCylinder n ε) / 2) (Metric.diam (thinCylinder n ε) / 2) =
      Icc (-1 : ℝ) 1 := by rw [hdiam]; norm_num
  have hhalf : Metric.diam (thinCylinder n ε) / 2 = 1 := by rw [hdiam]; norm_num
  have hcd := contDiff_sliceKernel_smoothKernelNd (n := n) hη0 hη1
  have hrad := sliceKernel_smoothKernelNd_radial (n := n) hη0 hη1
  have hle_vol := sliceKernel_smoothKernelNd_le (n := n) hη0 hη1
  have hvol_nn : 0 ≤ sliceVolume n ε := (sliceVolume_pos n hε0).le
  have hcu_comp : Continuous (Function.uncurry (ndComparisonSol n ε η)) :=
    (continuous_uncurry_sigmaSol hcd hrad hle_vol hvol_nn).congr
      fun ⟨r, t⟩ ↦ (ndComparisonSol_of_valid n hε0 hε1 hη0 hη1 r t).symm
  have hcont_phi0 : ∀ t : ℝ, ContinuousWithinAt (fun r ↦ ndSmoothPhi n ε η r t) (Ici 0) 0 := by
    intro t; refine ContinuousAt.continuousWithinAt ?_
    refine ((hcu_comp.comp (continuous_id.prodMk
      (continuous_const : Continuous fun _ : ℝ ↦ t))).continuousAt).congr ?_
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr
    simp [ndSmoothPhi, hr.le]
  have hphi_nn : ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → 0 ≤ ndSmoothPhi n ε η r t := fun r t hr ht ↦ by
    rw [ndSmoothPhi]; split_ifs with h1 <;> rw [ndComparisonSol_of_valid n hε0 hε1 hη0 hη1]
    · exact sigmaSol_nonneg_of_nonneg hcd hrad hle_vol hvol_nn ⟨hr, h1⟩ ht
    · exact sigmaSol_nonneg_of_nonneg hcd hrad hle_vol hvol_nn ⟨zero_le_one, le_rfl⟩ ht
  refine ⟨thinCylinder_convex n ε, thinCylinder_isBounded hε0.le hε_le1,
    thinCylinder_nonempty hε0.le, fun z hz ↦ hI ▸ thinCylinder_head_mem_Icc hz,
    smoothKernelNd_radial hη0, smoothKernelNd_integrable hη0,
    smoothKernelNd_tendsto_cocompact hη0, continuousOn_ndSmoothSol hε0.le hε_le1 hη0,
    ⟨Real.sqrt (1 - ε ^ 2) / 2, ?_, fun x _ t ht ↦ abs_ndSmoothSol_le hε0.le hε_le1 hη0 x ht⟩,
    fun x hx t _ ↦ hasDerivAt_ndSmoothSol hε0.le hε_le1 hη0 hx t, ?_, hphi_nn, ?_, ?_, ?_⟩
  · linarith [Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ε] : 1 - ε ^ 2 ≤ 1)]
  · rw [hhalf]; exact hcu_comp.continuousOn.congr fun ⟨r, t⟩ hp ↦ by
      simp [Function.uncurry, ndSmoothPhi, hp.1.2]
  · intro t ht; rw [hhalf]
    refine ⟨by simp [ndSmoothPhi, ndComparisonSol_apply_zero hε0 hε1 hη0 hη1], hcont_phi0 t,
      fun r hr ↦ ?_⟩
    obtain ⟨d, hd_ge, hd⟩ := ndComparisonSol_hasDerivWithinAt_pos (n := n)
      hε0 hε1 hη0 hη1 ⟨by linarith [hr.1], hr.2⟩ ht
    exact ⟨d, lt_of_lt_of_le (by positivity) hd_ge,
      (hd.mono fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ ⟨by linarith [hs.1], hs.2⟩).congr
        (fun s hs ↦ by simp [ndSmoothPhi, hs.2]) (by simp [ndSmoothPhi, hr.2])⟩
  · rw [isModulusOfContinuity_iff]
    refine ⟨hcont_phi0 0, by simp [ndSmoothPhi, ndComparisonSol_apply_zero hε0 hε1 hη0 hη1],
      fun r hr ↦ hphi_nn r 0 hr le_rfl, fun x hx y hy ↦ ?_⟩
    rw [ndSmoothSol_zero hε0.le hε_le1 hη0 hx, ndSmoothSol_zero hε0.le hε_le1 hη0 hy]
    have hdist : ‖y - x‖ / 2 ≤ 1 := by
      have hle := Metric.dist_le_diam_of_mem (thinCylinder_isBounded hε0.le hε_le1) hy hx
      rw [hdiam, dist_eq_norm] at hle; linarith
    rw [ndSmoothPhi, ite_eq_left_iff.mpr fun h ↦ (h hdist).elim,
      ndComparisonSol_zero hε0 hε1 hη0 hη1 ⟨by linarith [norm_nonneg (y - x)], hdist⟩]
    have hcoord : |y 0 - x 0| ≤ ‖y - x‖ := by
      simpa [PiLp.sub_apply] using abs_head_le_norm (y - x)
    rw [show y 0 / 2 - x 0 / 2 = (y 0 - x 0) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  · intro r hr t _; rw [hhalf] at hr; rw [hI]
    refine ⟨nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (smoothKernelNd n η))
      (fun z ↦ ndComparisonSol n ε η z t) r, ?_, le_of_eq ?_⟩
    · rw [show (fun τ ↦ ndSmoothPhi n ε η r τ) = ndComparisonSol n ε η r from
        funext fun τ ↦ by simp [ndSmoothPhi, hr.2]]
      exact hasDerivAt_ndComparisonSol hε0 hε1 hη0 hη1 ⟨by linarith [hr.1], hr.2⟩ t
    · rw [nonlocalOp_def]; refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
      have hodd_z : oddExtension (fun s ↦ ndSmoothPhi n ε η s t) z =
          ndComparisonSol n ε η z t := by
        rcases lt_or_ge z 0 with hlt | hz0
        · rw [oddExtension_of_neg _ hlt, ndSmoothPhi,
            ite_eq_left_iff.mpr fun h ↦ (h (by linarith [hz.1])).elim,
            ndComparisonSol_neg hε0 hε1 hη0 hη1 hz, neg_neg]
        · rw [oddExtension_of_nonneg _ hz0, ndSmoothPhi, ite_eq_left_iff.mpr fun h ↦ (h hz.2).elim]
      rw [hodd_z, oddExtension_of_nonneg _ hr.1.le, ndSmoothPhi,
        ite_eq_left_iff.mpr fun h ↦ (h hr.2).elim]

end Step2And3NdConstruction

/-! ### Step 4: Defect convergence and refutation -/

section Step4NdDefectAndRefutation

/-- First counterexample point `X = (-4/5, 0) ∈ thinCylinder n ε`. -/
@[expose] def ndCounterexampleX (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := consE (-4 / 5) 0

/-- Second counterexample point `Y = (3/5, 0) ∈ thinCylinder n ε`. -/
@[expose] def ndCounterexampleY (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := consE (3 / 5) 0

private lemma consE_zero_mem_thinCylinder {n : ℕ} {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hp : |p| ≤ 4 / 5) : consE p (0 : EuclideanSpace ℝ (Fin n)) ∈ thinCylinder n ε := by
  have h45 : 4 / 5 < Real.sqrt (1 - ε ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  rw [mem_thinCylinder_iff, consE_zero, mem_Icc]; have := abs_le.mp hp
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  change ‖tailE (consE p (0 : EuclideanSpace ℝ (Fin n)))‖ ≤ ε; rw [tailE_consE, norm_zero]
  exact hε0.le

/-- Membership `ndCounterexampleX n ∈ thinCylinder n ε` when `0 < ε < 3/5`. -/
theorem ndCounterexampleX_mem {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5) :
    ndCounterexampleX n ∈ thinCylinder n ε := consE_zero_mem_thinCylinder hε0 hε1 (by norm_num)

/-- Membership `ndCounterexampleY n ∈ thinCylinder n ε` when `0 < ε < 3/5`. -/
theorem ndCounterexampleY_mem {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5) :
    ndCounterexampleY n ∈ thinCylinder n ε := consE_zero_mem_thinCylinder hε0 hε1 (by norm_num)

/-- Exact half-distance `‖Y - X‖ / 2 = 7 / 10`. -/
theorem ndCounterexample_half_dist (n : ℕ) :
    ‖ndCounterexampleY n - ndCounterexampleX n‖ / 2 = 7 / 10 := by
  have hdiff : ndCounterexampleY n - ndCounterexampleX n = consE (7 / 5) 0 := by
    ext i; exact Fin.cases (by change (3 / 5 : ℝ) - (-4 / 5) = 7 / 5; norm_num)
      (fun _ ↦ by change (0 : ℝ) - 0 = 0; ring) i
  have hsq : ‖ndCounterexampleY n - ndCounterexampleX n‖ ^ 2 = (7 / 5 : ℝ) ^ 2 := by
    rw [hdiff, norm_sq_consE, norm_zero, zero_pow (by norm_num), add_zero]
  nlinarith [norm_nonneg (ndCounterexampleY n - ndCounterexampleX n)]

/-- Initial defect derivative `G'_{ε,ρ}(0)` at `t = 0` for the linear datum `F(x) = x 0 / 2` on
`thinCylinder n ε`. -/
@[expose] def ndDefectDeriv (n : ℕ) (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ :=
  nonlocalOp (thinCylinder n ε) ρ (fun z ↦ z 0 / 2) (ndCounterexampleY n) -
    nonlocalOp (thinCylinder n ε) ρ (fun z ↦ z 0 / 2) (ndCounterexampleX n) -
    2 * nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) ρ) (fun r ↦ r / 2) (7 / 10)

private lemma abs_half_sub_half_le {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    |a / 2 - b / 2| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma abs_sub_sub_two_mul_le (y₁ x₁ z₁ y₂ x₂ z₂ : ℝ) :
    |(y₁ - x₁ - 2 * z₁) - (y₂ - x₂ - 2 * z₂)| ≤ |y₁ - y₂| + |x₁ - x₂| + 2 * |z₁ - z₂| := by
  calc |(y₁ - x₁ - 2 * z₁) - (y₂ - x₂ - 2 * z₂)|
      = |((y₁ - y₂) - (x₁ - x₂)) - 2 * (z₁ - z₂)| := by ring_nf
    _ ≤ |(y₁ - y₂) - (x₁ - x₂)| + |2 * (z₁ - z₂)| := abs_sub _ _
    _ ≤ |y₁ - y₂| + |x₁ - x₂| + 2 * |z₁ - z₂| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_sub (y₁ - y₂) (x₁ - x₂)]

private lemma abs_integral_sub_kernel_le {σ₁ σ₂ : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hsI : s ⊆ Icc (-1 : ℝ) 1) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hi1 : IntegrableOn (fun q ↦ σ₁ (q - p) * (q / 2 - p / 2)) s)
    (hi2 : IntegrableOn (fun q ↦ σ₂ (q - p) * (q / 2 - p / 2)) s)
    (habs : Integrable (fun q : ℝ ↦ |σ₁ q - σ₂ q|)) :
    |(∫ q in s, σ₁ (q - p) * (q / 2 - p / 2)) - (∫ q in s, σ₂ (q - p) * (q / 2 - p / 2))| ≤
      ∫ q : ℝ, |σ₁ q - σ₂ q| := by
  rw [← integral_sub hi1 hi2]
  let d : ℝ → ℝ := fun q ↦ σ₁ (q - p) * (q / 2 - p / 2) - σ₂ (q - p) * (q / 2 - p / 2)
  calc |∫ q in s, d q| ≤ ∫ q in s, |d q| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm d
    _ ≤ ∫ q in s, |σ₁ (q - p) - σ₂ (q - p)| := by
        refine setIntegral_mono_on (hi1.sub hi2).norm
          (habs.comp_sub_right p).integrableOn hs fun q hq ↦ ?_
        dsimp only [d]; rw [← sub_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_half_sub_half_le (hsI hq) hp)
          (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ ∫ q : ℝ, |σ₁ (q - p) - σ₂ (q - p)| :=
        setIntegral_le_integral (habs.comp_sub_right p)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ = ∫ q : ℝ, |σ₁ q - σ₂ q| := integral_sub_right_eq_self (fun q ↦ |σ₁ q - σ₂ q|) p

private lemma abs_nonlocalOp_Icc_sub_le {σ₁ σ₂ : ℝ → ℝ} {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hi1 : IntegrableOn (fun q ↦ σ₁ (q - p) * (q / 2 - p / 2)) (Icc (-1 : ℝ) 1))
    (hi2 : IntegrableOn (fun q ↦ σ₂ (q - p) * (q / 2 - p / 2)) (Icc (-1 : ℝ) 1))
    (habs : Integrable (fun q : ℝ ↦ |σ₁ q - σ₂ q|)) :
    |nonlocalOp (Icc (-1 : ℝ) 1) σ₁ (fun r ↦ r / 2) p -
        nonlocalOp (Icc (-1 : ℝ) 1) σ₂ (fun r ↦ r / 2) p| ≤
      ∫ q : ℝ, |σ₁ q - σ₂ q| := by
  rw [nonlocalOp_def, nonlocalOp_def]
  exact abs_integral_sub_kernel_le measurableSet_Icc Subset.rfl hp hi1 hi2 habs

private lemma integrableOn_boxKernelNd_diff_thinCylinder (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (p : ℝ) :
    IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ boxKernelNd n (z - consE p 0) * (z 0 / 2 - p / 2))
      (thinCylinder n ε) := by
  have hm_box : Measurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      boxKernelNd n (z - consE p 0)) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ boxKernelNd n (z - consE p 0)) =
        (Metric.closedBall (consE p 0) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) from by
      ext z; simp only [boxKernelNd_def, indicator, Metric.mem_closedBall, dist_eq_norm]]
    exact (measurable_indicator_const_iff 1).mpr Metric.isClosed_closedBall.measurableSet
  have hm_lin : Measurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0 / 2 - p / 2) :=
    (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).div_const 2).sub continuous_const).measurable
  refine Integrable.mono'
    (integrableOn_const (C := 1 + |p| / 2) (thinCylinder_isCompact hε0 hε1).measure_lt_top.ne)
    (hm_box.mul hm_lin).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem (thinCylinder_isClosed n ε).measurableSet fun z hz ↦ ?_)
  have hz0 : |z 0| ≤ 1 := abs_le.mpr (thinCylinder_head_mem_Icc hz)
  have hlin : |z 0 / 2 - p / 2| ≤ 1 + |p| / 2 := (abs_sub _ _).trans (by
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((boxKernelNd_radial n).nonneg _)]
  exact (mul_le_mul (boxKernelNd_le_one n _) hlin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma integrableOn_boxKernel1D_diff (p : ℝ) :
    IntegrableOn (fun q : ℝ ↦ boxKernel1D (q - p) * (q / 2 - p / 2)) (Icc (-1 : ℝ) 1) := by
  have heq : (Icc (-1 : ℝ) 1).indicator (fun q ↦ boxKernel1D (q - p) * (q / 2 - p / 2)) =
      (Icc (-1 : ℝ) 1).indicator
        ((Icc (p - 1 / 2) (p + 1 / 2)).indicator (fun q ↦ q / 2 - p / 2)) := by
    ext q; by_cases hq : q ∈ Icc (-1 : ℝ) 1
    · simp only [indicator_of_mem hq, boxKernel1D_def]
      by_cases hm : q ∈ Icc (p - 1 / 2) (p + 1 / 2)
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (abs_le.mpr ⟨by linarith [hm.1],
            by linarith [hm.2]⟩)).elim, one_mul, indicator_of_mem hm]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hm ⟨by linarith [(abs_le.mp h).1],
            by linarith [(abs_le.mp h).2]⟩).elim, zero_mul, indicator_of_notMem hm]
    · simp [indicator_of_notMem hq]
  rw [← integrable_indicator_iff measurableSet_Icc, heq]
  exact (((by fun_prop : Continuous fun q : ℝ ↦ q / 2 - p / 2).continuousOn.integrableOn_Icc
    ).integrable_indicator measurableSet_Icc).indicator measurableSet_Icc

private lemma integrableOn_normSliceBoxKernel_diff {n : ℕ} {ε p : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 3 / 5) (hp : p ∈ Icc (-1 : ℝ) 1) :
    IntegrableOn (fun q : ℝ ↦ normSliceBoxKernel n ε (q - p) * (q / 2 - p / 2))
      (Icc (-1 : ℝ) 1) := by
  have hm_shift :=
    (aestronglyMeasurable_normSliceBoxKernel (n := n) hε0 hε1).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume p).quasiMeasurePreserving
  refine Integrable.mono' (integrableOn_const (C := 1) measure_Icc_lt_top.ne)
    ((hm_shift.mul ((by fun_prop : Continuous fun q : ℝ ↦ q / 2 - p / 2).aestronglyMeasurable)
      ).restrict) (ae_restrict_of_forall_mem measurableSet_Icc fun q hq ↦ ?_)
  have h1 : normSliceBoxKernel n ε (q - p) ≤ 1 :=
    (normSliceBoxKernel_le_box hε0 hε1 (q - p)).trans (by split_ifs <;> norm_num)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (normSliceBoxKernel_nonneg n ε (q - p))]
  exact (mul_le_mul h1 (abs_half_sub_half_le hq hp) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma nonlocalOp_thinCylinder_box_eq_slice {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (p : ℝ) :
    nonlocalOp (thinCylinder n ε) (boxKernelNd n) (fun z ↦ z 0 / 2) (consE p 0) /
        sliceVolume n ε =
      ∫ q in Icc (-Real.sqrt (1 - ε ^ 2)) (Real.sqrt (1 - ε ^ 2)),
        normSliceBoxKernel n ε (q - p) * (q / 2 - p / 2) := by
  rw [nonlocalOp_def, consE_zero, setIntegral_thinCylinder_eq
    (integrableOn_boxKernelNd_diff_thinCylinder n hε0.le (by linarith) p)]
  have hinner : ∀ q : ℝ,
      (∫ r in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε,
          boxKernelNd n (consE q r - consE p 0) * (consE q r 0 / 2 - p / 2)) =
        sliceKernel (thinCylinder n ε) (boxKernelNd n) (q - p) * (q / 2 - p / 2) := fun q ↦ by
    have hdiff : ∀ r : EuclideanSpace ℝ (Fin n), consE q r - consE p 0 = consE (q - p) r :=
      fun r ↦ by ext i; refine Fin.cases rfl (fun j ↦ ?_) i; change r j - 0 = r j; ring
    simp_rw [hdiff, consE_zero]
    rw [integral_mul_const, sliceKernel_thinCylinder_boxKernelNd_eq_closedBall hε0 hε1]
  simp_rw [hinner]; rw [div_eq_inv_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun q _ ↦ by
    rw [normSliceBoxKernel_def, div_eq_mul_inv]; ring

private lemma abs_slice_box_sub_box1D_le {n : ℕ} {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hp : p ∈ Icc (-1 : ℝ) 1) :
    |nonlocalOp (thinCylinder n ε) (boxKernelNd n) (fun z ↦ z 0 / 2) (consE p 0) /
          sliceVolume n ε -
        nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) p| ≤
      (∫ q : ℝ, |normSliceBoxKernel n ε q - boxKernel1D q|) +
        2 * (1 - Real.sqrt (1 - ε ^ 2)) := by
  rw [nonlocalOp_thinCylinder_box_eq_slice hε0 hε1, nonlocalOp_def]
  let a : ℝ := Real.sqrt (1 - ε ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ε])
  have hsub : Icc (-a) a ⊆ Icc (-1 : ℝ) 1 := fun q hq ↦ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  let g₁ : ℝ → ℝ := fun q ↦ normSliceBoxKernel n ε (q - p) * (q / 2 - p / 2)
  let g₂ : ℝ → ℝ := fun q ↦ boxKernel1D (q - p) * (q / 2 - p / 2)
  have hint_g2 := integrableOn_boxKernel1D_diff p
  have hint_g1 := (integrableOn_normSliceBoxKernel_diff (n := n) hε0 hε1 hp).mono_set hsub
  have hsplit_g2 : ∫ q in Icc (-1 : ℝ) 1, g₂ q =
      (∫ q in Icc (-a) a, g₂ q) + ∫ q in (Icc (-1 : ℝ) 1 \ Icc (-a) a), g₂ q := by
    have hu := Set.union_sdiff_cancel hsub
    rw [← hu, setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
      (hint_g2.mono_set hsub) (hint_g2.mono_set Set.sdiff_subset), hu]
  have hint_abs : Integrable (fun q : ℝ ↦ |normSliceBoxKernel n ε q - boxKernel1D q|) := by
    simpa [boxKernel1D_def] using integrable_normSliceBoxKernel_sub hε0 hε1
  have h1 := abs_integral_sub_kernel_le measurableSet_Icc hsub hp hint_g1
    (hint_g2.mono_set hsub) hint_abs
  have h2 : |∫ q in (Icc (-1 : ℝ) 1 \ Icc (-a) a), g₂ q| ≤ 2 * (1 - a) := by
    have hmeas_diff : volume.real (Icc (-1 : ℝ) 1 \ Icc (-a) a) = 2 * (1 - a) := by
      rw [Measure.real_def, measure_sdiff hsub measurableSet_Icc.nullMeasurableSet
          measure_Icc_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hsub) measure_Icc_lt_top.ne,
        Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by linarith)]; ring
    calc |∫ q in (Icc (-1 : ℝ) 1 \ Icc (-a) a), g₂ q|
        ≤ ∫ q in (Icc (-1 : ℝ) 1 \ Icc (-a) a), |g₂ q| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g₂
      _ ≤ ∫ _ in (Icc (-1 : ℝ) 1 \ Icc (-a) a), (1 : ℝ) := by
          refine setIntegral_mono_on (hint_g2.mono_set Set.sdiff_subset).norm
            (integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt measure_Icc_lt_top).ne)
            (measurableSet_Icc.diff measurableSet_Icc) fun q hq ↦ ?_
          have hbox : |boxKernel1D (q - p)| ≤ 1 := by rw [boxKernel1D_def]; split_ifs <;> norm_num
          dsimp only [g₂]; rw [abs_mul]
          exact (mul_le_mul hbox (abs_half_sub_half_le hq.1 hp) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)
      _ = 2 * (1 - a) := by rw [setIntegral_const, smul_eq_mul, mul_one, hmeas_diff]
  rw [hsplit_g2, show (∫ q in Icc (-a) a, g₁ q) -
      ((∫ q in Icc (-a) a, g₂ q) + ∫ q in (Icc (-1 : ℝ) 1 \ Icc (-a) a), g₂ q) =
      ((∫ q in Icc (-a) a, g₁ q) - ∫ q in Icc (-a) a, g₂ q) -
        ∫ q in (Icc (-1 : ℝ) 1 \ Icc (-a) a), g₂ q by ring]
  linarith [abs_sub ((∫ q in Icc (-a) a, g₁ q) - ∫ q in Icc (-a) a, g₂ q)
    (∫ q in (Icc (-1 : ℝ) 1 \ Icc (-a) a), g₂ q)]

/-- Convergence of the normalized reference defect `G'_{ε,0}(0) / c_ε → 1 / 200` as `ε → 0⁺`. -/
theorem tendsto_ndDefectDeriv_box_div (n : ℕ) :
    Tendsto (fun ε ↦ ndDefectDeriv n ε (boxKernelNd n) / sliceVolume n ε)
      (𝓝[>] 0) (𝓝 (1 / 200)) := by
  let err : ℝ → ℝ := fun ε ↦
    4 * (∫ q : ℝ, |normSliceBoxKernel n ε q - boxKernel1D q|) + 4 * (1 - Real.sqrt (1 - ε ^ 2))
  have herr_L1 : Tendsto (fun ε ↦ ∫ q : ℝ, |normSliceBoxKernel n ε q - boxKernel1D q|)
      (𝓝[>] 0) (𝓝 0) := by simpa [boxKernel1D_def] using tendsto_normSliceBoxKernel_L1 n
  have herr_sqrt : Tendsto (fun ε : ℝ ↦ 1 - Real.sqrt (1 - ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((by fun_prop :
        Continuous fun ε : ℝ ↦ 1 - Real.sqrt (1 - ε ^ 2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    rwa [show (1 : ℝ) - Real.sqrt (1 - (0 : ℝ) ^ 2) = 0 by norm_num] at ht
  have herr_tend : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    simpa [err] using (herr_L1.const_mul 4).add (herr_sqrt.const_mul 4)
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |ndDefectDeriv n ε (boxKernelNd n) / sliceVolume n ε - 1 / 200| ≤ err ε := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 5)] with ε ⟨hε0, hε1⟩
    have hthird : nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (boxKernelNd n))
          (fun r ↦ r / 2) (7 / 10) / sliceVolume n ε =
        nonlocalOp (Icc (-1 : ℝ) 1) (normSliceBoxKernel n ε) (fun r ↦ r / 2) (7 / 10) := by
      rw [nonlocalOp_def, nonlocalOp_def, div_eq_inv_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun w _ ↦ by
        rw [normSliceBoxKernel_def, div_eq_mul_inv]; ring
    have hsplit : ndDefectDeriv n ε (boxKernelNd n) / sliceVolume n ε - 1 / 200 =
        (nonlocalOp (thinCylinder n ε) (boxKernelNd n) (fun z ↦ z 0 / 2) (consE (3 / 5) 0) /
            sliceVolume n ε -
          nonlocalOp (thinCylinder n ε) (boxKernelNd n) (fun z ↦ z 0 / 2) (consE (-4 / 5) 0) /
            sliceVolume n ε -
          2 * nonlocalOp (Icc (-1 : ℝ) 1) (normSliceBoxKernel n ε) (fun r ↦ r / 2) (7 / 10)) -
        (nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) (3 / 5) -
          nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) (-4 / 5) -
          2 * nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) (7 / 10)) := by
      rw [← regionalDefect1D_boxKernel1D, regionalDefect1D_def, ndDefectDeriv]
      dsimp only [ndCounterexampleY, ndCounterexampleX]; rw [sub_div, sub_div, mul_div_assoc,
        hthird]
    have hY := abs_slice_box_sub_box1D_le (n := n) hε0 hε1 (p := 3 / 5) (by norm_num)
    have hX := abs_slice_box_sub_box1D_le (n := n) hε0 hε1 (p := -4 / 5) (by norm_num)
    have hint_abs : Integrable (fun q : ℝ ↦ |normSliceBoxKernel n ε q - boxKernel1D q|) := by
      simpa [boxKernel1D_def] using integrable_normSliceBoxKernel_sub hε0 hε1
    have h7 := abs_nonlocalOp_Icc_sub_le (p := 7 / 10) (by norm_num)
      (integrableOn_normSliceBoxKernel_diff (n := n) hε0 hε1 (by norm_num))
      (integrableOn_boxKernel1D_diff (7 / 10)) hint_abs
    rw [hsplit]; exact (abs_sub_sub_two_mul_le _ _ _ _ _ _).trans (by dsimp [err]; linarith)
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [hbound, herr_tend.eventually (gt_mem_nhds hδ)] with ε h1 h2
  simpa [Real.dist_eq] using h1.trans_lt h2

private lemma abs_nonlocalOp_thinCylinder_smooth_sub_box_le {n : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    |nonlocalOp (thinCylinder n ε) (smoothKernelNd n η) (fun z ↦ z 0 / 2) (consE p 0) -
        nonlocalOp (thinCylinder n ε) (boxKernelNd n) (fun z ↦ z 0 / 2) (consE p 0)| ≤
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), |smoothKernelNd n η x - boxKernelNd n x| := by
  rw [nonlocalOp_def, nonlocalOp_def, consE_zero]
  have hi1 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      smoothKernelNd n η (z - consE p 0) * (z 0 / 2 - p / 2)) (thinCylinder n ε) :=
    (((smoothKernelNd_contDiff hη0).continuous.comp (continuous_id.sub continuous_const)).mul
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).div_const 2).sub
        continuous_const)).continuousOn.integrableOn_compact (thinCylinder_isCompact hε0 hε1)
  have hi2 := integrableOn_boxKernelNd_diff_thinCylinder n hε0 hε1 p
  have hint_abs := ((smoothKernelNd_integrable hη0).sub (boxKernelNd_integrable n)).norm
  rw [← integral_sub hi1 hi2]
  let d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    smoothKernelNd n η (z - consE p 0) * (z 0 / 2 - p / 2) -
      boxKernelNd n (z - consE p 0) * (z 0 / 2 - p / 2)
  calc |∫ z in thinCylinder n ε, d z| ≤ ∫ z in thinCylinder n ε, |d z| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm d
    _ ≤ ∫ z in thinCylinder n ε,
          |smoothKernelNd n η (z - consE p 0) - boxKernelNd n (z - consE p 0)| := by
        refine setIntegral_mono_on (hi1.sub hi2).norm
          (hint_abs.comp_sub_right (consE p 0)).integrableOn
          (thinCylinder_isClosed n ε).measurableSet fun z hz ↦ ?_
        dsimp only [d]; rw [← sub_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_half_sub_half_le (thinCylinder_head_mem_Icc hz) hp)
          (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ ∫ z : EuclideanSpace ℝ (Fin (n + 1)),
          |smoothKernelNd n η (z - consE p 0) - boxKernelNd n (z - consE p 0)| :=
        setIntegral_le_integral (hint_abs.comp_sub_right (consE p 0))
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ = ∫ x : EuclideanSpace ℝ (Fin (n + 1)), |smoothKernelNd n η x - boxKernelNd n x| :=
        integral_sub_right_eq_self (fun x ↦ |smoothKernelNd n η x - boxKernelNd n x|) (consE p 0)

private lemma abs_sliceOp_smooth_sub_box_le {n : ℕ} {ε η : ℝ} (hη0 : 0 < η)
    (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    |nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (smoothKernelNd n η))
          (fun r ↦ r / 2) p -
        nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (boxKernelNd n))
          (fun r ↦ r / 2) p| ≤
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), |smoothKernelNd n η x - boxKernelNd n x| := by
  let σ₁ := sliceKernel (thinCylinder n ε) (smoothKernelNd n η)
  let σ₂ := sliceKernel (thinCylinder n ε) (boxKernelNd n)
  have hi1 : IntegrableOn (fun w : ℝ ↦ σ₁ (w - p) * (w / 2 - p / 2)) (Icc (-1 : ℝ) 1) :=
    (((contDiff_sliceKernel_smoothKernelNd hη0 hη1).continuous.comp
      (continuous_id.sub continuous_const)).mul
      (((continuous_id.div_const 2).sub continuous_const))).continuousOn.integrableOn_Icc
  have hi2 : IntegrableOn (fun w : ℝ ↦ σ₂ (w - p) * (w / 2 - p / 2)) (Icc (-1 : ℝ) 1) := by
    have hm_shift := (aestronglyMeasurable_sliceKernel_boxKernelNd n ε).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume p).quasiMeasurePreserving
    refine Integrable.mono' (integrableOn_const (C := sliceVolume n ε) measure_Icc_lt_top.ne)
      ((hm_shift.mul ((by fun_prop : Continuous fun w : ℝ ↦ w / 2 - p / 2).aestronglyMeasurable)
        ).restrict) (ae_restrict_of_forall_mem measurableSet_Icc fun w hw ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_sliceKernel_boxKernelNd_le n ε (w - p))
      (abs_half_sub_half_le hw hp) (abs_nonneg _) ENNReal.toReal_nonneg).trans_eq (mul_one _)
  have hdiff_int := (((contDiff_sliceKernel_smoothKernelNd (n := n) hη0 hη1
    ).continuous.integrable_of_hasCompactSupport
      (sliceKernel_smoothKernelNd_hasCompactSupport (n := n) hη0 hη1)).sub
      (integrable_sliceKernel_boxKernelNd n ε)).norm
  exact (abs_nonlocalOp_Icc_sub_le hp hi1 hi2 hdiff_int).trans
    (integral_abs_sliceKernel_sub_le ε (smoothKernelNd_integrable hη0) (boxKernelNd_integrable n))

/-- Kernel-continuity bound for the higher-dimensional initial defect:
`|G'_{ε,η}(0) - G'_{ε,0}(0)| ≤ 4 * ‖ρ_η - ρ_0‖_{L¹(ℝ^{n+1})}` (`main.tex:3920-3929`). -/
theorem abs_ndDefectDeriv_smooth_sub_box_le (n : ℕ) {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5)
    (hη0 : 0 < η) (hη1 : η < Real.sqrt (1 - ε ^ 2) - 1 / 2) :
    |ndDefectDeriv n ε (smoothKernelNd n η) - ndDefectDeriv n ε (boxKernelNd n)| ≤
      4 * ∫ x : EuclideanSpace ℝ (Fin (n + 1)), |smoothKernelNd n η x - boxKernelNd n x| := by
  have hY := abs_nonlocalOp_thinCylinder_smooth_sub_box_le (n := n) hε0.le (by linarith) hη0
    (p := 3 / 5) (by norm_num)
  have hX := abs_nonlocalOp_thinCylinder_smooth_sub_box_le (n := n) hε0.le (by linarith) hη0
    (p := -4 / 5) (by norm_num)
  have h7 := abs_sliceOp_smooth_sub_box_le (n := n) hη0 hη1 (p := 7 / 10) (by norm_num)
  rw [ndDefectDeriv, ndDefectDeriv]; dsimp only [ndCounterexampleY, ndCounterexampleX]
  exact (abs_sub_sub_two_mul_le _ _ _ _ _ _).trans (by linarith)

/-- Smooth, compactly supported counterexample witness refuting the higher-dimensional regional
modulus conjecture in dimension `n + 1 ≥ 2` (`1 ≤ n`): there
exist a convex bounded nonempty domain `Ω = thinCylinder n ε`, a `C^∞` compactly supported radial
non-increasing kernel `ρ = smoothKernelNd n η`, a solution `u`, and a comparison function `φ`
satisfying all hypotheses of `NonlocalRegionalModulusConjecture n` yet violating
`IsModulusOfContinuity` at some time `t > 0`. -/
theorem prop_nd_counterexample_smooth_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
      (φ : ℝ → ℝ → ℝ),
      Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      (∀ z ∈ Ω, z 0 ∈ Icc (-Metric.diam Ω / 2) (Metric.diam Ω / 2)) ∧
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      IsRadialNonnegAntitoneKernel ρ ∧ Integrable ρ volume ∧
      Tendsto ρ (cocompact _) (𝓝 0) ∧
      ContinuousOn (Function.uncurry u) (Ω ×ˢ Ici 0) ∧
      (∃ M < (1 : ℝ), ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → |u x t| ≤ M) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → HasDerivAt (u x) (nonlocalOp Ω ρ (fun z ↦ u z t) x) t) ∧
      ContinuousOn (Function.uncurry φ) (Icc 0 (Metric.diam Ω / 2) ×ˢ Ici 0) ∧
      (∀ r t : ℝ, 0 ≤ r → 0 ≤ t → 0 ≤ φ r t) ∧
      (∀ t : ℝ, 0 ≤ t → φ 0 t = 0 ∧ ContinuousWithinAt (fun r ↦ φ r t) (Ici 0) 0 ∧
        ∀ r ∈ Icc 0 (Metric.diam Ω / 2),
          ∃ d > 0, HasDerivWithinAt (fun s ↦ φ s t) d (Icc 0 (Metric.diam Ω / 2)) r) ∧
      IsModulusOfContinuity (fun r ↦ φ r 0) Ω (fun x ↦ u x 0) ∧
      (∀ r ∈ Ioc 0 (Metric.diam Ω / 2), ∀ t : ℝ, 0 < t →
        ∃ φ_t : ℝ, HasDerivAt (fun τ ↦ φ r τ) φ_t t ∧
          (∫ w in Icc (-Metric.diam Ω / 2) (Metric.diam Ω / 2),
            sliceKernel Ω ρ (w - r) *
              (oddExtension (fun s ↦ φ s t) w - oddExtension (fun s ↦ φ s t) r)) ≤ φ_t) ∧
      ∃ t > (0 : ℝ), ¬ IsModulusOfContinuity (fun r ↦ φ r t) Ω (fun x ↦ u x t) := by
  obtain ⟨ε, hdiv_pos, hε0, hε1⟩ := (((tendsto_ndDefectDeriv_box_div n).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 5))).exists
  have hG0_pos : 0 < ndDefectDeriv n ε (boxKernelNd n) :=
    (div_pos_iff_of_pos_right (sliceVolume_pos n hε0)).mp hdiv_pos
  have h45 : 4 / 5 < Real.sqrt (1 - ε ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  obtain ⟨η, _, hη0, hη1⟩ := ((((tendsto_smoothKernelNd_L1 n).const_mul 4).eventually
    (gt_mem_nhds (by linarith : 4 * 0 < ndDefectDeriv n ε (boxKernelNd n)))).and
      (Ioo_mem_nhdsGT (by linarith : 0 < Real.sqrt (1 - ε ^ 2) - 1 / 2))).exists
  have hGη_pos : 0 < ndDefectDeriv n ε (smoothKernelNd n η) := by
    linarith [(abs_le.mp (abs_ndDefectDeriv_smooth_sub_box_le n hε0 hε1 hη0 hη1)).1]
  obtain ⟨hconv, hbdd, hne, hcoord, hrad, hint, hcocomp, hu_cont, hu_bdd, hu_pde,
    hφ_cont, hφ_nn, hφ_reg, hφ_init, hφ_pde⟩ := nd_smooth_conjectureHyp hn hε0 hε1 hη0 hη1
  refine ⟨thinCylinder n ε, smoothKernelNd n η, ndSmoothSol n ε η, ndSmoothPhi n ε η,
    hconv, hbdd, hne, hcoord, smoothKernelNd_contDiff hη0, smoothKernelNd_hasCompactSupport hη0,
    hrad, hint, hcocomp, hu_cont, hu_bdd, hu_pde, hφ_cont, hφ_nn, hφ_reg, hφ_init, hφ_pde, ?_⟩
  let G : ℝ → ℝ := fun t ↦ ndSmoothSol n ε η (ndCounterexampleY n) t -
    ndSmoothSol n ε η (ndCounterexampleX n) t - 2 * ndSmoothPhi n ε η (7 / 10) t
  have hphi_eq : (fun τ ↦ ndSmoothPhi n ε η (7 / 10) τ) = ndComparisonSol n ε η (7 / 10) :=
    funext fun τ ↦ by simp [ndSmoothPhi, show (7 / 10 : ℝ) ≤ 1 by norm_num]
  have hG0 : G 0 = 0 := by
    dsimp [G]; rw [congrFun hphi_eq 0, ndSmoothSol_zero hε0.le (by linarith) hη0
      (ndCounterexampleY_mem hε0 hε1), ndSmoothSol_zero hε0.le (by linarith) hη0
      (ndCounterexampleX_mem hε0 hε1), ndComparisonSol_zero hε0 hε1 hη0 hη1 (by norm_num)]
    change (3 / 5 : ℝ) / 2 - (-4 / 5 : ℝ) / 2 - 2 * ((7 / 10 : ℝ) / 2) = 0; norm_num
  have hG_deriv : HasDerivAt G (ndDefectDeriv n ε (smoothKernelNd n η)) 0 := by
    have h1 := hasDerivAt_ndSmoothSol (n := n) hε0.le (by linarith) hη0
      (ndCounterexampleY_mem (n := n) hε0 hε1) 0
    have h2 := hasDerivAt_ndSmoothSol (n := n) hε0.le (by linarith) hη0
      (ndCounterexampleX_mem (n := n) hε0 hε1) 0
    have h3 : HasDerivAt (fun τ ↦ ndSmoothPhi n ε η (7 / 10) τ)
        (nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (smoothKernelNd n η))
          (fun z ↦ ndComparisonSol n ε η z 0) (7 / 10)) 0 :=
      hphi_eq ▸ hasDerivAt_ndComparisonSol hε0 hε1 hη0 hη1
        (by norm_num : (7 / 10 : ℝ) ∈ Icc (-1) 1) 0
    refine ((h1.sub h2).sub (h3.const_mul 2)).congr_deriv ?_
    have hcongr_cyl : ∀ P ∈ thinCylinder n ε,
        nonlocalOp (thinCylinder n ε) (smoothKernelNd n η) (fun z ↦ ndSmoothSol n ε η z 0) P =
        nonlocalOp (thinCylinder n ε) (smoothKernelNd n η) (fun z ↦ z 0 / 2) P := fun P hP ↦ by
      rw [nonlocalOp_def, nonlocalOp_def]
      refine setIntegral_congr_fun (thinCylinder_isClosed n ε).measurableSet fun z hz ↦ ?_
      rw [ndSmoothSol_zero hε0.le (by linarith) hη0 hz,
        ndSmoothSol_zero hε0.le (by linarith) hη0 hP]
    have hcongr_I :
        nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (smoothKernelNd n η))
          (fun z ↦ ndComparisonSol n ε η z 0) (7 / 10) =
        nonlocalOp (Icc (-1 : ℝ) 1) (sliceKernel (thinCylinder n ε) (smoothKernelNd n η))
          (fun r ↦ r / 2) (7 / 10) := by
      rw [nonlocalOp_def, nonlocalOp_def]
      refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
      rw [ndComparisonSol_zero hε0 hε1 hη0 hη1 hz,
        ndComparisonSol_zero hε0 hε1 hη0 hη1 (by norm_num)]
    rw [ndDefectDeriv, hcongr_cyl (ndCounterexampleY n) (ndCounterexampleY_mem hε0 hε1),
      hcongr_cyl (ndCounterexampleX n) (ndCounterexampleX_mem hε0 hε1), hcongr_I]
  have htend : Tendsto (fun t : ℝ ↦ (G t - G 0) / t) (𝓝[>] 0)
      (𝓝 (ndDefectDeriv n ε (smoothKernelNd n η))) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hG_deriv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr'
        (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul])
  obtain ⟨t, hqt, ht_pos⟩ :=
    ((htend.eventually (Ioi_mem_nhds hGη_pos)).and self_mem_nhdsWithin).exists
  rw [hG0, sub_zero, div_pos_iff_of_pos_right ht_pos] at hqt; refine ⟨t, ht_pos, fun hmod ↦ ?_⟩
  have hle := ((isModulusOfContinuity_iff _ _ _).mp hmod).2.2.2 (ndCounterexampleX n)
    (ndCounterexampleX_mem hε0 hε1) (ndCounterexampleY n) (ndCounterexampleY_mem hε0 hε1)
  rw [ndCounterexample_half_dist n] at hle
  linarith [lt_of_lt_of_le (by dsimp [G] at hqt; linarith) (le_abs_self
    (ndSmoothSol n ε η (ndCounterexampleY n) t - ndSmoothSol n ε η (ndCounterexampleX n) t))]

/-- Refutation of `NonlocalRegionalModulusConjecture n` in every
dimension `n + 1 ≥ 2` (`1 ≤ n`), proved strictly under standard Lean axioms. -/
theorem prop_nd_counterexample : ∀ {n : ℕ}, 1 ≤ n → ¬ NonlocalRegionalModulusConjecture n := by
  intro n hn hconj
  obtain ⟨Ω, ρ, u, φ, hconv, hbdd, hne, hcoord, _, _, hrad, hint, hcocomp, hu_cont, hu_bdd,
    hu_pde, hφ_cont, hφ_nn, hφ_reg, hφ_init, hφ_pde, t, ht_pos, hnot⟩ :=
    prop_nd_counterexample_smooth_witness hn
  exact hnot (hconj Ω hconv hbdd hne hcoord ρ hrad hint hcocomp u hu_cont hu_bdd hu_pde φ
    hφ_cont hφ_nn hφ_reg hφ_init hφ_pde t ht_pos.le)

end Step4NdDefectAndRefutation

end Papers.arxiv_2507_19023
