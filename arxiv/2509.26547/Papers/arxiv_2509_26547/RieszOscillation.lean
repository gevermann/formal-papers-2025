module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.Defs
public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth Cylinder Cutoffs and Local Riesz BMO Oscillation Bound

This module formalizes two quantitative harmonic-analysis tools from Lemma `lemaux` of Xavier
Tolsa's paper *Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability*
(`arXiv:2509.26547`, Section 2):

1. **Lipschitz cylinder cutoffs (`cylinderCutoff`)**: the distance-based smooth cutoff
   $\tilde{\chi}_P(x) = \max(0, 1 - \mathrm{dist}(x, P)/\rho)$ adapted to a closed vertical
   cylinder $P \subseteq \mathbb{R}^{n+1}$, its Lipschitz constant $\rho^{-1}$, and $L^1(\mu)$ /
   $L^2(\mu)$ collar approximation bounds on $U_\rho(P) \setminus P$.
2. **Local $L^\infty \to \mathrm{BMO}$ $L^2$-oscillation bound**: the standard near/far
   Calderón–Zygmund decomposition showing that the truncated $n$-dimensional vector Riesz
   transform $T_{\mu, \varepsilon}^n g$ of a bounded $L^2(\mu)$ function has uniformly controlled
   mean-square oscillation around any subset mean $m_S(T_{\mu, \varepsilon}^n g)$ on a ball
   $B(x_0, r_B)$.

## Main declarations

* `Papers.«arxiv-2509.26547».cylinderCutoff`: $\rho^{-1}$-Lipschitz cutoff adapted to a
  `ClosedCylinder`.
* `Papers.«arxiv-2509.26547».lipschitzWith_cylinderCutoff`: `LipschitzWith` bound with constant
  `Real.toNNReal ρ⁻¹`.
* `Papers.«arxiv-2509.26547».integral_abs_cylinderCutoff_sub_indicator_le`,
  `Papers.«arxiv-2509.26547».integral_sq_cylinderCutoff_sub_indicator_le`: $L^1(\mu)$ and
  $L^2(\mu)$ indicator approximation bounds by $\mu(U_\rho(P) \setminus P)$.
* `Papers.«arxiv-2509.26547».setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le_two_term`,
  `Papers.«arxiv-2509.26547».setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le`: local
  $L^\infty \to \mathrm{BMO}$ $L^2$-oscillation estimates for `truncatedRieszTransform`.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 2, proof of
  Lemma `lemaux`, lines 606–632).

-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

/-! ### 1. Smooth Lipschitz Cylinder Cutoffs -/

section CylinderCutoff

/-- Distance-based Lipschitz cutoff $\tilde{\chi}_P(x) = \max(0, 1 - \mathrm{dist}(x, P) / \rho)$
adapted to a closed cylinder $P$ at collar scale $\rho > 0$. -/
noncomputable def cylinderCutoff {n : ℕ} (P : ClosedCylinder n) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  max 0 (1 - Metric.infDist x P.carrier / ρ)

/-- Definitional expansion of `Papers.«arxiv-2509.26547».cylinderCutoff`. -/
theorem cylinderCutoff_def {n : ℕ} (P : ClosedCylinder n) (ρ : ℝ) :
    cylinderCutoff P ρ = fun x ↦ max 0 (1 - Metric.infDist x P.carrier / ρ) := by rfl

/-- Evaluation formula for `Papers.«arxiv-2509.26547».cylinderCutoff`. -/
@[simp, grind =]
theorem cylinderCutoff_apply {n : ℕ} (P : ClosedCylinder n) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cylinderCutoff P ρ x = max 0 (1 - Metric.infDist x P.carrier / ρ) := by rfl

/-- Nonnegativity of `cylinderCutoff`. -/
theorem cylinderCutoff_nonneg {n : ℕ} (P : ClosedCylinder n) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ cylinderCutoff P ρ x :=
  le_max_left _ _

/-- Upper bound `cylinderCutoff P ρ x ≤ 1` for `0 < ρ`. -/
theorem cylinderCutoff_le_one {n : ℕ} (P : ClosedCylinder n) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cylinderCutoff P ρ x ≤ 1 := by
  rw [cylinderCutoff_apply]
  refine max_le zero_le_one ?_
  have hnonneg : 0 ≤ Metric.infDist x P.carrier / ρ := div_nonneg Metric.infDist_nonneg hρ.le
  linarith

/-- `cylinderCutoff P ρ` equals `1` identically on `P.carrier`. -/
theorem cylinderCutoff_eq_one_of_mem {n : ℕ} {P : ClosedCylinder n} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ P.carrier) :
    cylinderCutoff P ρ x = 1 := by
  simp [cylinderCutoff_apply, Metric.infDist_zero_of_mem hx]

/-- `cylinderCutoff P ρ` vanishes outside the open `ρ`-thickening of `P.carrier` whenever
`P.carrier` is nonempty. -/
theorem cylinderCutoff_eq_zero_of_not_mem_thickening {n : ℕ} {P : ClosedCylinder n}
    (hP : P.carrier.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ Metric.thickening ρ P.carrier) :
    cylinderCutoff P ρ x = 0 := by
  rw [Metric.mem_thickening_iff_infDist_lt hP, not_lt] at hx
  rw [cylinderCutoff_apply, max_eq_left_iff]
  have hge : 1 ≤ Metric.infDist x P.carrier / ρ := (one_le_div hρ).mpr hx
  linarith

/-- Global Lipschitz bound with constant `ρ⁻¹` for `cylinderCutoff P ρ` when `0 < ρ`. -/
theorem lipschitzWith_cylinderCutoff {n : ℕ} (P : ClosedCylinder n) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (Real.toNNReal ρ⁻¹) (cylinderCutoff P ρ) := by
  refine LipschitzWith.of_le_add_mul' ρ⁻¹ fun x y ↦ ?_
  rw [cylinderCutoff_apply, cylinderCutoff_apply]
  refine max_le ?_ ?_
  · exact add_nonneg (le_max_left _ _) (mul_nonneg (inv_nonneg.mpr hρ.le) dist_nonneg)
  · have htri : Metric.infDist y P.carrier ≤ Metric.infDist x P.carrier + dist x y := by
      simpa [dist_comm] using
        Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := P.carrier)
    have hdiv : Metric.infDist y P.carrier / ρ ≤
        Metric.infDist x P.carrier / ρ + ρ⁻¹ * dist x y := by
      have h1 := div_le_div_of_nonneg_right htri hρ.le
      rw [add_div, show dist x y / ρ = ρ⁻¹ * dist x y by rw [div_eq_inv_mul]] at h1
      exact h1
    have hmax := le_max_right (0 : ℝ) (1 - Metric.infDist y P.carrier / ρ)
    linarith

private lemma abs_cylinderCutoff_sub_indicator_eq_indicator {n : ℕ} {P : ClosedCylinder n}
    (hP : P.carrier.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |cylinderCutoff P ρ x - P.carrier.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x| =
      (Metric.thickening ρ P.carrier \ P.carrier).indicator (cylinderCutoff P ρ) x := by
  by_cases hxP : x ∈ P.carrier
  · have hxD : x ∉ Metric.thickening ρ P.carrier \ P.carrier := fun h ↦ h.2 hxP
    rw [Set.indicator_of_notMem hxD, cylinderCutoff_eq_one_of_mem hxP,
      Set.indicator_of_mem hxP, Pi.one_apply, sub_self, abs_zero]
  · by_cases hxT : x ∈ Metric.thickening ρ P.carrier
    · have hxD : x ∈ Metric.thickening ρ P.carrier \ P.carrier := ⟨hxT, hxP⟩
      rw [Set.indicator_of_mem hxD, Set.indicator_of_notMem hxP, sub_zero,
        abs_of_nonneg (cylinderCutoff_nonneg P ρ x)]
    · have hxD : x ∉ Metric.thickening ρ P.carrier \ P.carrier := fun h ↦ hxT h.1
      rw [Set.indicator_of_notMem hxD, cylinderCutoff_eq_zero_of_not_mem_thickening hP hρ hxT,
        Set.indicator_of_notMem hxP, sub_zero, abs_zero]

/-- $L^1(\mu)$ collar approximation bound between `cylinderCutoff P ρ` and
`P.carrier.indicator 1`. -/
theorem integral_abs_cylinderCutoff_sub_indicator_le {n : ℕ} {P : ClosedCylinder n}
    (hP : P.carrier.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hthick : μ (Metric.thickening ρ P.carrier) ≠ ⊤) :
    ∫ x, |cylinderCutoff P ρ x - P.carrier.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x|
        ∂μ ≤
      μ.real (Metric.thickening ρ P.carrier \ P.carrier) := by
  let D : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.thickening ρ P.carrier \ P.carrier
  have hDm : MeasurableSet D :=
    Metric.isOpen_thickening.measurableSet.diff P.measurableSet_carrier
  have hD_fin : μ D ≠ ⊤ := ne_top_of_le_ne_top hthick (measure_mono Set.sdiff_subset)
  have hcont : Continuous (cylinderCutoff P ρ) := (lipschitzWith_cylinderCutoff P hρ).continuous
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ)) (μ.restrict D) :=
    integrableOn_const hD_fin
  have hint_cut : IntegrableOn (cylinderCutoff P ρ) D μ :=
    hint_const.mono' hcont.aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (cylinderCutoff_nonneg P ρ x)]
        exact cylinderCutoff_le_one P hρ x)
  calc ∫ x, |cylinderCutoff P ρ x -
          P.carrier.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x| ∂μ
      = ∫ x, D.indicator (cylinderCutoff P ρ) x ∂μ :=
        integral_congr_ae (ae_of_all _ (abs_cylinderCutoff_sub_indicator_eq_indicator hP hρ))
    _ = ∫ x in D, cylinderCutoff P ρ x ∂μ := integral_indicator hDm
    _ ≤ ∫ _ in D, (1 : ℝ) ∂μ :=
        setIntegral_mono_on hint_cut hint_const hDm fun x _ ↦ cylinderCutoff_le_one P hρ x
    _ = μ.real D := by rw [setIntegral_const, smul_eq_mul, mul_one]

/-- $L^2(\mu)$ collar approximation bound between `cylinderCutoff P ρ` and
`P.carrier.indicator 1`. -/
theorem integral_sq_cylinderCutoff_sub_indicator_le {n : ℕ} {P : ClosedCylinder n}
    (hP : P.carrier.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hthick : μ (Metric.thickening ρ P.carrier) ≠ ⊤) :
    ∫ x, (cylinderCutoff P ρ x -
          P.carrier.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) ^ 2 ∂μ ≤
      μ.real (Metric.thickening ρ P.carrier \ P.carrier) := by
  let D : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.thickening ρ P.carrier \ P.carrier
  have hDm : MeasurableSet D :=
    Metric.isOpen_thickening.measurableSet.diff P.measurableSet_carrier
  have hD_fin : μ D ≠ ⊤ := ne_top_of_le_ne_top hthick (measure_mono Set.sdiff_subset)
  have hcont : Continuous (cylinderCutoff P ρ) := (lipschitzWith_cylinderCutoff P hρ).continuous
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ)) (μ.restrict D) :=
    integrableOn_const hD_fin
  have hpt_eq : ∀ x,
      (cylinderCutoff P ρ x -
        P.carrier.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) ^ 2 =
      D.indicator (fun x ↦ cylinderCutoff P ρ x ^ 2) x := by
    intro x
    rw [← sq_abs, abs_cylinderCutoff_sub_indicator_eq_indicator hP hρ]
    by_cases hx : x ∈ D
    · have hx' : x ∈ Metric.thickening ρ P.carrier \ P.carrier := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    · have hx' : x ∉ Metric.thickening ρ P.carrier \ P.carrier := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, zero_pow (by norm_num)]
  have hsq_le : ∀ x, cylinderCutoff P ρ x ^ 2 ≤ 1 := fun x ↦ by
    have h0 := cylinderCutoff_nonneg P ρ x
    have h1 := cylinderCutoff_le_one P hρ x
    nlinarith
  have hint_sq : IntegrableOn (fun x ↦ cylinderCutoff P ρ x ^ 2) D μ :=
    hint_const.mono' (hcont.pow 2).aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hsq_le x)
  calc ∫ x, (cylinderCutoff P ρ x -
          P.carrier.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) ^ 2 ∂μ
      = ∫ x, D.indicator (fun x ↦ cylinderCutoff P ρ x ^ 2) x ∂μ :=
        integral_congr_ae (ae_of_all _ hpt_eq)
    _ = ∫ x in D, cylinderCutoff P ρ x ^ 2 ∂μ := integral_indicator hDm
    _ ≤ ∫ _ in D, (1 : ℝ) ∂μ := setIntegral_mono_on hint_sq hint_const hDm fun x _ ↦ hsq_le x
    _ = μ.real D := by rw [setIntegral_const, smul_eq_mul, mul_one]

end CylinderCutoff

/-! ### 2. Local $L^\infty \to \mathrm{BMO}$ $L^2$-Oscillation Bound -/

section RieszOscillation

private lemma integrableOn_smul_rieszLayerKernel {n : ℕ} {A ε : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hn : 1 ≤ n) (hgrow : HasUpperGrowth n A μ) (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f 2 μ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) {y | ε < dist x y} μ := by
  let E : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | ε < dist x y}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable
  let k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ ‖x - y‖ ^ (-(n : ℝ))
  have hk_meas : Measurable k :=
    ((continuous_const.sub continuous_id).norm.measurable).pow_const _
  have hk_memLp : MemLp k 2 (μ.restrict E) := by
    have hlt_top : eLpNorm k 2 (μ.restrict E) < ⊤ := by
      refine ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        two_ne_zero ENNReal.ofNat_ne_top) hk_meas.aestronglyMeasurable).mpr ?_
      simp only [ENNReal.toReal_ofNat]
      have hE_sub : E ⊆ (Metric.ball x ε)ᶜ := fun y hy hball ↦ by
        rw [Metric.mem_ball, dist_comm] at hball
        exact not_lt.mpr hball.le hy
      have hpt : ∀ y ∈ E, ‖k y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (ε ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1)) := by
        intro y hy
        have hxy_ge : ε ≤ ‖x - y‖ := by
          have hlt : ε < dist x y := hy
          rw [dist_eq_norm] at hlt
          exact hlt.le
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hε hxy_ge
        have hkn : 0 ≤ k y := Real.rpow_nonneg (norm_nonneg _) _
        rw [← ofReal_norm, Real.norm_of_nonneg hkn, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow hkn 2]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : k y ^ 2 = ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1) := by
          dsimp only [k]
          rw [← Real.rpow_natCast (‖x - y‖ ^ (-(n : ℝ))) 2,
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add hxy_pos]
          congr 1; push_cast; ring
        rw [hexp]
        have hle_eps : ‖x - y‖ ^ (1 - (n : ℝ)) ≤ ε ^ (1 - (n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hε hxy_ge
            (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
        exact mul_le_mul_of_nonneg_right hle_eps (Real.rpow_nonneg (norm_nonneg _) _)
      have hlint : ∫⁻ y in E, ‖k y‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal (ε ^ (1 - (n : ℝ))) * ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * ε⁻¹) := by
        calc ∫⁻ y in E, ‖k y‖ₑ ^ (2 : ℝ) ∂μ
            ≤ ∫⁻ y in E, ENNReal.ofReal (ε ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
              setLIntegral_mono' hEm hpt
          _ ≤ ∫⁻ y in (Metric.ball x ε)ᶜ,
                ENNReal.ofReal (ε ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
              lintegral_mono_set hE_sub
          _ = ENNReal.ofReal (ε ^ (1 - (n : ℝ))) *
                ∫⁻ y in (Metric.ball x ε)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
              simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]
              exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (ε ^ (1 - (n : ℝ))) *
                ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * ε⁻¹) :=
              mul_le_mul_right (setLIntegral_rpow_neg_succ_le hgrow x hε) _
      exact hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact hlt_top
  have hprod : Integrable (f * k) (μ.restrict E) := (hf.restrict E).integrable_mul hk_memLp
  have hcont_K :
      ContinuousOn (rieszLayerKernel n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hnorm : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖) ({0}ᶜ) :=
      continuous_norm.continuousOn
    exact (hnorm.rpow_const fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr hz)).smul continuousOn_id
  have hcont_Ky : ContinuousOn (fun y ↦ rieszLayerKernel n (x - y)) E :=
    hcont_K.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero]
      rintro rfl
      have hlt : ε < dist x x := hy
      rw [dist_self] at hlt
      linarith
  have hae : AEStronglyMeasurable (fun y ↦ f y • rieszLayerKernel n (x - y)) (μ.restrict E) :=
    (hf.aestronglyMeasurable.restrict).smul (hcont_Ky.aestronglyMeasurable hEm)
  refine hprod.norm.mono' hae ?_
  filter_upwards [ae_restrict_mem hEm] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ε < dist x y := hy
    rw [h, dist_self] at hlt
    linarith
  rw [Pi.mul_apply, norm_smul, Real.norm_eq_abs, norm_rieszLayerKernel_of_ne_zero hxy,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

private lemma norm_truncatedRieszTransform_tail_sub_le {n : ℕ} {A r_B ε_tr : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hn : 1 ≤ n) (hgrow : HasUpperGrowth n A μ)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_bound : ∀ x, |g x| ≤ 1) (hg_memLp : MemLp g 2 μ)
    {x₀ x : EuclideanSpace ℝ (Fin (n + 1))}
    (hr_B : 0 < r_B) (hε_pos : 0 < ε_tr) (hε_lt : ε_tr < r_B)
    (hx : x ∈ Metric.ball x₀ r_B) :
    ‖truncatedRieszTransform n μ ε_tr ((Metric.ball x₀ (2 * r_B))ᶜ.indicator g) x -
      truncatedRieszTransform n μ ε_tr ((Metric.ball x₀ (2 * r_B))ᶜ.indicator g) x₀‖ ≤
      ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A) := by
  let B₂ : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (2 * r_B)
  let g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := B₂ᶜ.indicator g
  have hB₂c_m : MeasurableSet B₂ᶜ := measurableSet_ball.compl
  have hsub_x₀ : B₂ᶜ ⊆ {y | ε_tr < dist x₀ y} := fun y hy ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] at hy
    change ε_tr < dist x₀ y
    linarith
  have hsub_x : B₂ᶜ ⊆ {y | ε_tr < dist x y} := fun y hy ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] at hy
    have hx_dist : dist x x₀ < r_B := Metric.mem_ball.mp hx
    have htri : dist x₀ y ≤ dist x₀ x + dist x y := dist_triangle x₀ x y
    rw [dist_comm x₀ x] at htri
    change ε_tr < dist x y
    linarith
  have hrewrite : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), B₂ᶜ ⊆ {y | ε_tr < dist z y} →
      truncatedRieszTransform n μ ε_tr g₂ z =
        ∫ y in B₂ᶜ, g y • rieszLayerKernel n (z - y) ∂μ := by
    intro z hsub
    rw [truncatedRieszTransform_apply]
    have hpt : ∀ y, g₂ y • rieszLayerKernel n (z - y) =
        B₂ᶜ.indicator (fun y ↦ g y • rieszLayerKernel n (z - y)) y := fun y ↦ by
      by_cases hy : y ∈ B₂ᶜ <;> simp [g₂, hy]
    simp_rw [hpt]
    rw [setIntegral_indicator hB₂c_m, Set.inter_eq_right.mpr hsub]
  rw [hrewrite x hsub_x, hrewrite x₀ hsub_x₀]
  have hint_x : IntegrableOn (fun y ↦ g y • rieszLayerKernel n (x - y)) B₂ᶜ μ :=
    (integrableOn_smul_rieszLayerKernel hn hgrow hε_pos hg_memLp x).mono_set hsub_x
  have hint_x₀ : IntegrableOn (fun y ↦ g y • rieszLayerKernel n (x₀ - y)) B₂ᶜ μ :=
    (integrableOn_smul_rieszLayerKernel hn hgrow hε_pos hg_memLp x₀).mono_set hsub_x₀
  rw [← integral_sub hint_x hint_x₀]
  let C_tail : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)
  have hC_pos : 0 < C_tail := by have := hgrow.1; positivity
  refine (ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp ?_
  calc ENNReal.ofReal ‖∫ y in B₂ᶜ,
          (g y • rieszLayerKernel n (x - y) - g y • rieszLayerKernel n (x₀ - y)) ∂μ‖
      = ‖∫ y in B₂ᶜ,
          (g y • rieszLayerKernel n (x - y) - g y • rieszLayerKernel n (x₀ - y)) ∂μ‖ₑ :=
        ofReal_norm _
    _ ≤ ∫⁻ y in B₂ᶜ,
          ‖g y • rieszLayerKernel n (x - y) - g y • rieszLayerKernel n (x₀ - y)‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y in B₂ᶜ, ENNReal.ofReal
          ((((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * r_B) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
        refine setLIntegral_mono' hB₂c_m fun y hy ↦ ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hge : 2 * r_B ≤ ‖x₀ - y‖ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
          exact hy
        have hnorm_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le (by positivity) hge
        have hρ_pos : 0 < ‖x₀ - y‖ / 2 := half_pos hnorm_pos
        have hx_norm : ‖x - x₀‖ ≤ r_B := by
          simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le
        have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖x₀ - y‖ / 2 ≤ ‖((1 - t) • x₀ + t • x) - y‖ := by
          intro t ht
          have hsub : ((1 - t) • x₀ + t • x) - y = (x₀ - y) + t • (x - x₀) := by
            simp only [sub_smul, one_smul, smul_sub]; abel
          rw [hsub]
          have htri : ‖x₀ - y‖ - ‖t • (x - x₀)‖ ≤ ‖(x₀ - y) + t • (x - x₀)‖ := by
            simpa [sub_neg_eq_add] using norm_sub_norm_le (x₀ - y) (-(t • (x - x₀)))
          have hsm : ‖t • (x - x₀)‖ = t * ‖x - x₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
          have hle1 : t * ‖x - x₀‖ ≤ r_B :=
            (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx_norm
          linarith
        have hmv := norm_rieszLayerKernel_sub_le_of_segment_dist hρ_pos hseg
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        calc |g y| * ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (x₀ - y)‖
            ≤ 1 * (((n : ℝ) + 2) * (‖x₀ - y‖ / 2) ^ (-(n : ℝ) - 1) * ‖x - x₀‖) :=
              mul_le_mul (hg_bound y) hmv (norm_nonneg _) zero_le_one
          _ ≤ 1 * (((n : ℝ) + 2) * (‖x₀ - y‖ / 2) ^ (-(n : ℝ) - 1) * r_B) := by gcongr
          _ = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * r_B) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hnorm_pos.le (by positivity),
                show (2⁻¹ : ℝ) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (n + 1) by
                  rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
                    Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv]]
              ring
    _ ≤ ENNReal.ofReal C_tail := by
        simp_rw [ENNReal.ofReal_mul
          (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * r_B)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right
          (setLIntegral_rpow_neg_succ_le hgrow x₀ (by positivity)) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [C_tail]
        field_simp [hr_B.ne']

private lemma norm_setMean_sq_le {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hSm : MeasurableSet S) (hS_pos : 0 < μ.real S)
    {f : EuclideanSpace ℝ (Fin m) → F} (hf_int : IntegrableOn f S μ)
    (hf_sq_int : IntegrableOn (fun y ↦ ‖f y‖ ^ 2) S μ) :
    ‖setMean μ S f‖ ^ 2 ≤ (μ.real S)⁻¹ * ∫ y in S, ‖f y‖ ^ 2 ∂μ := by
  have hS_fin : μ S ≠ ⊤ := fun htop ↦ hS_pos.ne' (by simp [Measure.real, htop])
  let I₁ : ℝ := ∫ y in S, ‖f y‖ ∂μ
  let I₂ : ℝ := ∫ y in S, ‖f y‖ ^ 2 ∂μ
  set t : ℝ := I₁ / μ.real S
  have hpt : ∀ y ∈ S, 2 * t * ‖f y‖ ≤ t ^ 2 + ‖f y‖ ^ 2 := fun y _ ↦ by
    nlinarith [sq_nonneg (‖f y‖ - t)]
  have hint_lhs : IntegrableOn (fun y ↦ 2 * t * ‖f y‖) S μ := hf_int.norm.const_mul (2 * t)
  have hint_rhs : IntegrableOn (fun y ↦ t ^ 2 + ‖f y‖ ^ 2) S μ :=
    (integrableOn_const hS_fin).add hf_sq_int
  have hmono := setIntegral_mono_on hint_lhs hint_rhs hSm hpt
  rw [integral_const_mul, integral_add (integrableOn_const hS_fin) hf_sq_int,
    setIntegral_const, smul_eq_mul] at hmono
  have hcs_I₁ : I₁ ^ 2 ≤ μ.real S * I₂ := by
    have hmul := mul_le_mul_of_nonneg_left hmono hS_pos.le
    have ht_eq : μ.real S * (2 * (I₁ / μ.real S) * I₁) = 2 * I₁ ^ 2 := by
      field_simp [hS_pos.ne']
    have ht_rhs : μ.real S * (μ.real S * (I₁ / μ.real S) ^ 2 + I₂) =
        I₁ ^ 2 + μ.real S * I₂ := by
      field_simp [hS_pos.ne']
    dsimp only [t] at hmul
    rw [ht_eq, ht_rhs] at hmul
    linarith
  have hnorm_le : ‖∫ y in S, f y ∂μ‖ ≤ I₁ := norm_integral_le_integral_norm _
  have hnorm_sq : ‖∫ y in S, f y ∂μ‖ ^ 2 ≤ I₁ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∫ y in S, f y ∂μ)]) hnorm_le
  rw [setMean_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), mul_pow]
  calc ((μ.real S)⁻¹) ^ 2 * ‖∫ y in S, f y ∂μ‖ ^ 2
      ≤ ((μ.real S)⁻¹) ^ 2 * (μ.real S * I₂) :=
        mul_le_mul_of_nonneg_left (hnorm_sq.trans hcs_I₁) (sq_nonneg _)
    _ = (μ.real S)⁻¹ * I₂ := by field_simp [hS_pos.ne']

/-- Local two-term $L^\infty \to \mathrm{BMO}$ $L^2$-oscillation bound for the truncated
$n$-Riesz transform on `Metric.ball x₀ r_B` relative to the normalized mean on `S ⊆ ball x₀ r_B`. -/
theorem setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le_two_term
    {n : ℕ} {A C_R r_B ε_tr : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hn : 1 ≤ n) (hgrow : HasUpperGrowth n A μ) (hRiesz : HasL2BoundedRieszTransformWith n C_R μ)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ x, |g x| ≤ 1) (hg_memLp : MemLp g 2 μ)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (hr_B : 0 < r_B) (hε_pos : 0 < ε_tr) (hε_lt : ε_tr < r_B)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hSm : MeasurableSet S) (hS_sub : S ⊆ Metric.ball x₀ r_B)
    (hS_pos : 0 < μ.real S) (hB_fin : μ (Metric.ball x₀ r_B) ≠ ⊤) :
    ∫ x in Metric.ball x₀ r_B,
        ‖truncatedRieszTransform n μ ε_tr g x -
          setMean μ S (truncatedRieszTransform n μ ε_tr g)‖ ^ 2 ∂μ ≤
      4 * (1 + μ.real (Metric.ball x₀ r_B) / μ.real S) *
        (C_R ^ 2 * A * (2 * r_B) ^ n +
          (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2 *
            μ.real (Metric.ball x₀ r_B)) := by
  let B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ r_B
  let B₂ : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (2 * r_B)
  let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := B₂.indicator g
  let g₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := B₂ᶜ.indicator g
  have hB₁m : MeasurableSet B₁ := measurableSet_ball
  have hB₂m : MeasurableSet B₂ := measurableSet_ball
  have hg₁_memLp : MemLp g₁ 2 μ := hg_memLp.indicator hB₂m.nullMeasurableSet
  have hg₂_memLp : MemLp g₂ 2 μ := hg_memLp.indicator hB₂m.compl.nullMeasurableSet
  have hg_split : g = g₁ + g₂ := (Set.indicator_self_add_compl B₂ g).symm
  let T := truncatedRieszTransform n μ ε_tr g
  let T₁ := truncatedRieszTransform n μ ε_tr g₁
  let T₂ := truncatedRieszTransform n μ ε_tr g₂
  let c₀ : EuclideanSpace ℝ (Fin (n + 1)) := T₂ x₀
  let f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ T x - c₀
  let C_tail : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)
  have hT_split : ∀ x, T x = T₁ x + T₂ x := fun x ↦ by
    dsimp only [T, T₁, T₂]
    rw [hg_split]
    exact truncatedRieszTransform_add
      (integrableOn_smul_rieszLayerKernel hn hgrow hε_pos hg₁_memLp x)
      (integrableOn_smul_rieszLayerKernel hn hgrow hε_pos hg₂_memLp x)
  have htail_bd : ∀ x ∈ B₁, ‖T₂ x - c₀‖ ≤ C_tail := fun x hx ↦
    norm_truncatedRieszTransform_tail_sub_le hn hgrow hg_bound hg_memLp hr_B hε_pos hε_lt hx
  have hB₂_meas : μ B₂ ≤ ENNReal.ofReal (A * (2 * r_B) ^ n) :=
    hgrow.2 x₀ (2 * r_B) (by positivity)
  have hB₂_fin : μ B₂ ≠ ⊤ := (hB₂_meas.trans_lt ENNReal.ofReal_lt_top).ne
  have hg₁_sq_le : ∫ x, g₁ x ^ 2 ∂μ ≤ A * (2 * r_B) ^ n := by
    have hpt : ∀ x, g₁ x ^ 2 = B₂.indicator (fun x ↦ g x ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ B₂ <;> simp [g₁, hx]
    have hgsq_le : ∀ x, g x ^ 2 ≤ 1 := fun x ↦ by
      rw [← sq_abs]
      nlinarith [abs_nonneg (g x), hg_bound x]
    have hint_one_B₂ : Integrable (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ))
        (μ.restrict B₂) := integrableOn_const hB₂_fin
    have hgsq_meas : Measurable (fun x ↦ g x ^ 2) := hg_meas.pow_const 2
    have hint_gsq : IntegrableOn (fun x ↦ g x ^ 2) B₂ μ :=
      hint_one_B₂.mono' hgsq_meas.aestronglyMeasurable.restrict
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgsq_le x)
    calc ∫ x, g₁ x ^ 2 ∂μ
        = ∫ x, B₂.indicator (fun x ↦ g x ^ 2) x ∂μ := integral_congr_ae (ae_of_all _ hpt)
      _ = ∫ x in B₂, g x ^ 2 ∂μ := integral_indicator hB₂m
      _ ≤ ∫ _ in B₂, (1 : ℝ) ∂μ := setIntegral_mono_on hint_gsq hint_one_B₂ hB₂m
          fun x _ ↦ hgsq_le x
      _ = μ.real B₂ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ A * (2 * r_B) ^ n := by
          have hnn : 0 ≤ A * (2 * r_B) ^ n := by have := hgrow.1; positivity
          rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hB₂_meas
  have hT₁_B₁_le : ∫ x in B₁, ‖T₁ x‖ ^ 2 ∂μ ≤ C_R ^ 2 * A * (2 * r_B) ^ n := by
    have hT₁_int : Integrable (fun x ↦ ‖T₁ x‖ ^ 2) μ :=
      (hRiesz.memLp hε_pos hg₁_memLp).integrable_norm_pow two_ne_zero
    calc ∫ x in B₁, ‖T₁ x‖ ^ 2 ∂μ
        ≤ ∫ x, ‖T₁ x‖ ^ 2 ∂μ := setIntegral_le_integral hT₁_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ C_R ^ 2 * ∫ x, g₁ x ^ 2 ∂μ := hRiesz.integral_norm_sq_le hε_pos hg₁_memLp
      _ ≤ C_R ^ 2 * (A * (2 * r_B) ^ n) :=
          mul_le_mul_of_nonneg_left hg₁_sq_le (sq_nonneg C_R)
      _ = C_R ^ 2 * A * (2 * r_B) ^ n := by ring
  have hB₁_fin_inst : IsFiniteMeasure (μ.restrict B₁) := isFiniteMeasure_restrict.2 hB_fin
  have hT_memLp_B₁ : MemLp T 2 (μ.restrict B₁) := (hRiesz.memLp hε_pos hg_memLp).restrict B₁
  have hT_int_B₁ : IntegrableOn T B₁ μ := hT_memLp_B₁.integrable one_le_two
  have hf_memLp_B₁ : MemLp f 2 (μ.restrict B₁) := hT_memLp_B₁.sub (memLp_const c₀)
  have hf_int_B₁ : IntegrableOn f B₁ μ := hf_memLp_B₁.integrable one_le_two
  have hf_sq_int_B₁ : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) B₁ μ :=
    hf_memLp_B₁.integrable_norm_pow two_ne_zero
  have hf_B₁_le : ∫ x in B₁, ‖f x‖ ^ 2 ∂μ ≤
      2 * (C_R ^ 2 * A * (2 * r_B) ^ n + C_tail ^ 2 * μ.real B₁) := by
    have hpt : ∀ x ∈ B₁, ‖f x‖ ^ 2 ≤ 2 * ‖T₁ x‖ ^ 2 + 2 * C_tail ^ 2 := by
      intro x hx
      have hfeq : f x = T₁ x + (T₂ x - c₀) := by
        dsimp only [f]
        rw [hT_split x]
        abel
      have hnorm : ‖f x‖ ≤ ‖T₁ x‖ + C_tail := by
        rw [hfeq]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (htail_bd x hx))
      have hsq : ‖f x‖ ^ 2 ≤ (‖T₁ x‖ + C_tail) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (f x)]) hnorm
      nlinarith [sq_nonneg (‖T₁ x‖ - C_tail)]
    have hT₁_int_B₁ : IntegrableOn (fun x ↦ ‖T₁ x‖ ^ 2) B₁ μ :=
      ((hRiesz.memLp hε_pos hg₁_memLp).integrable_norm_pow two_ne_zero).integrableOn
    have hint_rhs : IntegrableOn (fun x ↦ 2 * ‖T₁ x‖ ^ 2 + 2 * C_tail ^ 2) B₁ μ :=
      (hT₁_int_B₁.const_mul 2).add (integrableOn_const hB_fin)
    calc ∫ x in B₁, ‖f x‖ ^ 2 ∂μ
        ≤ ∫ x in B₁, (2 * ‖T₁ x‖ ^ 2 + 2 * C_tail ^ 2) ∂μ :=
          setIntegral_mono_on hf_sq_int_B₁ hint_rhs hB₁m hpt
      _ = 2 * ∫ x in B₁, ‖T₁ x‖ ^ 2 ∂μ + 2 * C_tail ^ 2 * μ.real B₁ := by
          rw [integral_add (hT₁_int_B₁.const_mul 2) (integrableOn_const hB_fin),
            integral_const_mul, setIntegral_const, smul_eq_mul]
          ring
      _ ≤ 2 * (C_R ^ 2 * A * (2 * r_B) ^ n) + 2 * C_tail ^ 2 * μ.real B₁ := by
          gcongr
      _ = 2 * (C_R ^ 2 * A * (2 * r_B) ^ n + C_tail ^ 2 * μ.real B₁) := by ring
  have hmean_sub : ∀ x, T x - setMean μ S T = f x - setMean μ S f := by
    intro x
    have hsub : setMean μ S f = setMean μ S T - setMean μ S (fun _ ↦ c₀) :=
      setMean_sub (hT_int_B₁.mono_set hS_sub) ((integrableOn_const hB_fin).mono_set hS_sub)
    have hconst : setMean μ S (fun _ ↦ c₀) = c₀ := by
      rw [setMean_apply, setIntegral_const, ← mul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul]
    rw [hsub, hconst]
    dsimp only [f]
    abel
  have hmean_f_sq : ‖setMean μ S f‖ ^ 2 ≤ (μ.real S)⁻¹ * ∫ y in B₁, ‖f y‖ ^ 2 ∂μ := by
    have hcs := norm_setMean_sq_le hSm hS_pos (hf_int_B₁.mono_set hS_sub)
      (hf_sq_int_B₁.mono_set hS_sub)
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS_pos.le))
    exact setIntegral_mono_set hf_sq_int_B₁ (ae_of_all _ fun _ ↦ sq_nonneg _)
      hS_sub.eventuallySubset
  have hosc_int0 : IntegrableOn (fun x ↦ ‖f x - setMean μ S f‖ ^ 2) B₁ μ :=
    (hf_memLp_B₁.sub (memLp_const (setMean μ S f))).integrable_norm_pow two_ne_zero
  have hosc_int : IntegrableOn (fun x ↦ ‖T x - setMean μ S T‖ ^ 2) B₁ μ :=
    IntegrableOn.congr_fun hosc_int0 (fun x _ ↦ by rw [hmean_sub x]) hB₁m
  have hosc_pt : ∀ x ∈ B₁,
      ‖T x - setMean μ S T‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖setMean μ S f‖ ^ 2 := by
    intro x _
    rw [hmean_sub x]
    have hnorm : ‖f x - setMean μ S f‖ ≤ ‖f x‖ + ‖setMean μ S f‖ := norm_sub_le _ _
    have hsq : ‖f x - setMean μ S f‖ ^ 2 ≤ (‖f x‖ + ‖setMean μ S f‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (f x - setMean μ S f)]) hnorm
    nlinarith [sq_nonneg (‖f x‖ - ‖setMean μ S f‖)]
  have hint_osc_rhs : IntegrableOn (fun x ↦ 2 * ‖f x‖ ^ 2 + 2 * ‖setMean μ S f‖ ^ 2) B₁ μ :=
    (hf_sq_int_B₁.const_mul 2).add (integrableOn_const hB_fin)
  calc ∫ x in B₁, ‖T x - setMean μ S T‖ ^ 2 ∂μ
      ≤ ∫ x in B₁, (2 * ‖f x‖ ^ 2 + 2 * ‖setMean μ S f‖ ^ 2) ∂μ :=
        setIntegral_mono_on hosc_int hint_osc_rhs hB₁m hosc_pt
    _ = 2 * ∫ x in B₁, ‖f x‖ ^ 2 ∂μ + 2 * ‖setMean μ S f‖ ^ 2 * μ.real B₁ := by
        rw [integral_add (hf_sq_int_B₁.const_mul 2) (integrableOn_const hB_fin),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 2 * ∫ x in B₁, ‖f x‖ ^ 2 ∂μ +
          2 * ((μ.real S)⁻¹ * ∫ y in B₁, ‖f y‖ ^ 2 ∂μ) * μ.real B₁ := by
        gcongr
    _ = 2 * (1 + μ.real B₁ / μ.real S) * ∫ x in B₁, ‖f x‖ ^ 2 ∂μ := by
        rw [div_eq_mul_inv]; ring
    _ ≤ 2 * (1 + μ.real B₁ / μ.real S) *
          (2 * (C_R ^ 2 * A * (2 * r_B) ^ n + C_tail ^ 2 * μ.real B₁)) := by
        refine mul_le_mul_of_nonneg_left hf_B₁_le ?_
        have h1 : 0 ≤ μ.real B₁ / μ.real S := div_nonneg ENNReal.toReal_nonneg hS_pos.le
        linarith
    _ = 4 * (1 + μ.real B₁ / μ.real S) *
          (C_R ^ 2 * A * (2 * r_B) ^ n + C_tail ^ 2 * μ.real B₁) := by ring

/-- Local $L^\infty \to \mathrm{BMO}$ $L^2$-oscillation bound for `truncatedRieszTransform`
with a scale- and function-independent constant when `B(x₀, r_B)` and `S ⊆ B(x₀, r_B)` satisfy
lower measure density bounds. -/
theorem setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le
    {n : ℕ} {A C_R c_low c_S r_B ε_tr : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hn : 1 ≤ n) (hgrow : HasUpperGrowth n A μ) (hRiesz : HasL2BoundedRieszTransformWith n C_R μ)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ x, |g x| ≤ 1) (hg_memLp : MemLp g 2 μ)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (hr_B : 0 < r_B) (hε_pos : 0 < ε_tr) (hε_lt : ε_tr < r_B)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hSm : MeasurableSet S) (hS_sub : S ⊆ Metric.ball x₀ r_B)
    (hB_fin : μ (Metric.ball x₀ r_B) ≠ ⊤)
    (hc_low : 0 < c_low) (hlow_ball : c_low * r_B ^ n ≤ μ.real (Metric.ball x₀ r_B))
    (hc_S : 0 < c_S) (hlow_S : c_S * μ.real (Metric.ball x₀ r_B) ≤ μ.real S) :
    ∫ x in Metric.ball x₀ r_B,
        ‖truncatedRieszTransform n μ ε_tr g x -
          setMean μ S (truncatedRieszTransform n μ ε_tr g)‖ ^ 2 ∂μ ≤
      (4 * (1 + c_S⁻¹) *
        (C_R ^ 2 * A * (2 : ℝ) ^ n * c_low⁻¹ +
          (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2)) *
        μ.real (Metric.ball x₀ r_B) := by
  have hB_pos : 0 < μ.real (Metric.ball x₀ r_B) :=
    lt_of_lt_of_le (by positivity) hlow_ball
  have hS_pos : 0 < μ.real S :=
    lt_of_lt_of_le (by positivity) hlow_S
  have hraw := setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le_two_term
    hn hgrow hRiesz hg_meas hg_bound hg_memLp x₀ hr_B hε_pos hε_lt hSm hS_sub hS_pos hB_fin
  have hratio : μ.real (Metric.ball x₀ r_B) / μ.real S ≤ c_S⁻¹ := by
    rw [div_le_iff₀ hS_pos, inv_mul_eq_div, le_div_iff₀ hc_S]
    linarith
  have hrpow_le : (2 * r_B) ^ n ≤ (2 : ℝ) ^ n * c_low⁻¹ * μ.real (Metric.ball x₀ r_B) := by
    rw [mul_pow]
    have hrn : r_B ^ n ≤ c_low⁻¹ * μ.real (Metric.ball x₀ r_B) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc_low]
      linarith
    calc (2 : ℝ) ^ n * r_B ^ n
        ≤ (2 : ℝ) ^ n * (c_low⁻¹ * μ.real (Metric.ball x₀ r_B)) :=
          mul_le_mul_of_nonneg_left hrn (by positivity)
      _ = (2 : ℝ) ^ n * c_low⁻¹ * μ.real (Metric.ball x₀ r_B) := by ring
  have hA_nn : 0 ≤ A := hgrow.1.le
  have hinner : C_R ^ 2 * A * (2 * r_B) ^ n +
        (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2 *
          μ.real (Metric.ball x₀ r_B) ≤
      (C_R ^ 2 * A * (2 : ℝ) ^ n * c_low⁻¹ +
        (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2) *
        μ.real (Metric.ball x₀ r_B) := by
    calc C_R ^ 2 * A * (2 * r_B) ^ n +
          (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2 *
            μ.real (Metric.ball x₀ r_B)
        ≤ C_R ^ 2 * A * ((2 : ℝ) ^ n * c_low⁻¹ * μ.real (Metric.ball x₀ r_B)) +
            (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2 *
              μ.real (Metric.ball x₀ r_B) := by gcongr
      _ = (C_R ^ 2 * A * (2 : ℝ) ^ n * c_low⁻¹ +
            (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2) *
            μ.real (Metric.ball x₀ r_B) := by ring
  refine hraw.trans ?_
  calc 4 * (1 + μ.real (Metric.ball x₀ r_B) / μ.real S) *
        (C_R ^ 2 * A * (2 * r_B) ^ n +
          (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2 *
            μ.real (Metric.ball x₀ r_B))
      ≤ 4 * (1 + c_S⁻¹) *
          ((C_R ^ 2 * A * (2 : ℝ) ^ n * c_low⁻¹ +
            (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2) *
            μ.real (Metric.ball x₀ r_B)) := by
        have h1 : 0 ≤ 1 + μ.real (Metric.ball x₀ r_B) / μ.real S := by positivity
        have h2 : 0 ≤ C_R ^ 2 * A * (2 * r_B) ^ n +
            (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2 *
              μ.real (Metric.ball x₀ r_B) := by positivity
        gcongr
    _ = (4 * (1 + c_S⁻¹) *
          (C_R ^ 2 * A * (2 : ℝ) ^ n * c_low⁻¹ +
            (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2)) *
          μ.real (Metric.ball x₀ r_B) := by ring

end RieszOscillation

end Papers.arxiv_2509_26547
