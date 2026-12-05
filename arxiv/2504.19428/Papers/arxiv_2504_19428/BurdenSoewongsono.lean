/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.ConditionalAncestors
public import Papers.arxiv_2504_19428.FellerSemigroup
public import Papers.arxiv_2504_19428.MuBetaAsymptotics

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Distributions.CompoundPoisson.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Burden–Soewongsono Coordinate Maps and Shifted Supercritical Limits

This module formalizes the Burden–Soewongsono coordinate maps $u(s, z \mid x)$ and $v(s, z \mid x)$
and their supercritical $x \to \infty$ shifted limits under standard Lean axioms, following Burden
and Griffiths, *The Feller diffusion conditioned on a single ancestral founder*
(`arXiv:2504.19428`):

1. **Coordinate maps and unit-interval bounds**: `bsSurfaceU`, `bsSurfaceV`, exact modified Bessel
   and transition-density integral evaluations (`bsSurfaceU_eq`, `bsSurfaceV_eq`), and unit-interval
   membership (`bsSurfaceU_lt_one`, `bsSurfaceU_mem_Ioc`, `bsSurfaceV_mem_Icc`).
2. **Supercritical $x \to \infty$ shifted limits**: `tendsto_bsSurfaceU_shifted` and
   `tendsto_bsSurfaceV_shifted`, evaluating $\tilde{u}(\tilde{s}, z)$ and $\tilde{v}(\tilde{s}, z)$
   along $s = \tilde{s} + \alpha^{-1} \log(2\alpha x)$ in terms of `Real.besselI 1` and
   `TauCeti.Probability.compoundPoissonMeasure`.

## Main declarations

* `Papers.«arxiv-2504.19428».bsSurfaceU`, `Papers.«arxiv-2504.19428».bsSurfaceU_eq`,
  `Papers.«arxiv-2504.19428».bsSurfaceU_lt_one`, `Papers.«arxiv-2504.19428».bsSurfaceU_mem_Ioc`
* `Papers.«arxiv-2504.19428».bsSurfaceV`, `Papers.«arxiv-2504.19428».bsSurfaceV_eq`,
  `Papers.«arxiv-2504.19428».bsSurfaceV_mem_Icc`
* `Papers.«arxiv-2504.19428».tendsto_bsSurfaceU_shifted`,
  `Papers.«arxiv-2504.19428».tendsto_bsSurfaceV_shifted`

## Source correspondence

* Appendix D.2 (`\label{sec:MRCAfromBSandBS}`) of
  `paper_SingleFounder_v56_arxiv.tex` (`arXiv:2504.19428`,
  comparing with Burden and Soewongsono (2019), Proposition 1):
  - Coordinate maps $u(s, z \mid x)$ and $v(s, z \mid x)$: `bsSurfaceU`, `bsSurfaceU_eq`,
    `bsSurfaceU_lt_one`, `bsSurfaceU_mem_Ioc`, `bsSurfaceV`, `bsSurfaceV_eq`,
    `bsSurfaceV_mem_Icc`.
  - Shifted $x \to \infty$ limits $\tilde{u}(\tilde{s}, z)$ and $\tilde{v}(\tilde{s}, z)$:
    `tendsto_bsSurfaceU_shifted`, `tendsto_bsSurfaceV_shifted`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2504_19428

/-! ### Coordinate Maps $u(s, z \mid x)$ and $v(s, z \mid x)$ -/

/-- The Burden–Soewongsono coordinate map
$u(s, z \mid x) := \mathbb{P}(A_\infty(s) = 1 \mid X(0) = z, X(s) = x)$. -/
def bsSurfaceU (α s z x : ℝ) : ℝ :=
  ancestorsGivenX0XProb α z x s 1

/-- Definitional unfolding of `bsSurfaceU`. -/
theorem bsSurfaceU_def (α s z x : ℝ) :
    bsSurfaceU α s z x = ancestorsGivenX0XProb α z x s 1 :=
  (rfl)

/-- The Burden–Soewongsono coordinate map
$v(s, z \mid x) := \mathbb{P}(X(s) \le x \mid X(0) = z) = P_s(z, (-\infty, x])$. -/
def bsSurfaceV (α s z x : ℝ) : ℝ :=
  (fellerTransitionMeasure α z s).real (Set.Iic x)

/-- Definitional unfolding of `bsSurfaceV`. -/
theorem bsSurfaceV_def (α s z x : ℝ) :
    bsSurfaceV α s z x = (fellerTransitionMeasure α z s).real (Set.Iic x) :=
  (rfl)

/-- Closed-form modified Bessel formula for `bsSurfaceU`: for $\alpha \in \mathbb{R}$ and
$s, z, x > 0$, $u(s, z \mid x) = w / I_1(2w)$ where
$w = \sqrt{x z \mu(s; \alpha) / \beta(s; \alpha)}$. -/
theorem bsSurfaceU_eq (α : ℝ) {s z x : ℝ} (hs : 0 < s) (hz : 0 < z) (hx : 0 < x) :
    bsSurfaceU α s z x =
      fellerBesselW α z x s / Real.besselI 1 (2 * fellerBesselW α z x s) :=
  ancestorsGivenX0XProb_one α hz hx hs

/-- Strict upper bound $u(s, z \mid x) < 1$ for $\alpha \in \mathbb{R}$ and $s, z, x > 0$. -/
theorem bsSurfaceU_lt_one (α : ℝ) {s z x : ℝ} (hs : 0 < s) (hz : 0 < z) (hx : 0 < x) :
    bsSurfaceU α s z x < 1 := by
  have hsum := hasSum_ancestorsGivenX0XProb α hz hx hs
  have h2_pos : 0 < ancestorsGivenX0XProb α z x s 2 := by
    rw [theorem_ancestorsGivenX0X α hz hx hs (by norm_num)]
    have hw := fellerBesselW_pos α hz hx hs
    have hI1 : 0 < Real.besselI 1 (2 * fellerBesselW α z x s) :=
      Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) (by positivity)
    positivity
  have hle : ancestorsGivenX0XProb α z x s 1 + ancestorsGivenX0XProb α z x s 2 ≤ 1 := by
    have h := sum_le_hasSum ({1, 2} : Finset ℕ)
      (fun l _ ↦ ancestorsGivenX0XProb_nonneg α hz.le x hs l) hsum
    simpa [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] using h
  rw [bsSurfaceU_def]
  linarith

/-- Half-open unit-interval membership `bsSurfaceU α s z x ∈ Set.Ioc 0 1` for
$\alpha \in \mathbb{R}$ and $s, z, x > 0$. -/
theorem bsSurfaceU_mem_Ioc (α : ℝ) {s z x : ℝ} (hs : 0 < s) (hz : 0 < z) (hx : 0 < x) :
    bsSurfaceU α s z x ∈ Set.Ioc 0 1 := by
  refine ⟨?_, (bsSurfaceU_lt_one α hs hz hx).le⟩
  rw [bsSurfaceU_eq α hs hz hx]
  have hw := fellerBesselW_pos α hz hx hs
  have hI1 : 0 < Real.besselI 1 (2 * fellerBesselW α z x s) :=
    Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) (by positivity)
  positivity

/-- Integral decomposition for `bsSurfaceV`: for $\alpha \in \mathbb{R}$, $s > 0$, $z \ge 0$, and
$x > 0$, $v(s, z \mid x) = e^{-z \mu(s; \alpha)} + \int_0^x f(z, \xi; s)\,d\xi$. -/
theorem bsSurfaceV_eq (α : ℝ) {s z x : ℝ} (hs : 0 < s) (hz : 0 ≤ z) (hx : 0 < x) :
    bsSurfaceV α s z x =
      Real.exp (-z * fellerMu α s) + ∫ ξ in Set.Ioc 0 x, fellerRegularDensity α z ξ s := by
  have hsplit : Set.Iic x = Set.Iio 0 ∪ ({0} ∪ Set.Ioc 0 x) := by
    ext ξ
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hξ
      rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, hξ⟩)
    · rintro (hlt | rfl | ⟨_, hle⟩)
      · exact (hlt.trans hx).le
      · exact hx.le
      · exact hle
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioc 0 x) := by
    rw [Set.disjoint_left]
    rintro ξ hξ (rfl | ⟨hgt, _⟩)
    · exact lt_irrefl _ hξ
    · exact lt_asymm hξ hgt
  have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioc 0 x) := by
    rw [Set.disjoint_singleton_left]
    simp
  let _ := isProbabilityMeasure_fellerTransitionMeasure α hz hs.le
  rw [bsSurfaceV_def, hsplit, measureReal_union hdisj1
      ((measurableSet_singleton 0).union measurableSet_Ioc),
    measureReal_union hdisj2 measurableSet_Ioc,
    measureReal_def, fellerTransitionMeasure_Iio_zero α hz hs.le, ENNReal.toReal_zero, zero_add,
    measureReal_def, fellerTransitionMeasure_singleton_zero α hz hs,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1
  rw [fellerTransitionMeasure_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hz, hs⟩).elim),
    measureReal_def, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc,
    Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ Set.Ioc 0 x), mul_zero, zero_add,
    withDensity_apply _ measurableSet_Ioc]
  have hcongr : ∫⁻ ξ in Set.Ioc 0 x,
      ENNReal.ofReal (if 0 < ξ then fellerRegularDensity α z ξ s else 0) =
      ∫⁻ ξ in Set.Ioc 0 x, ENNReal.ofReal (fellerRegularDensity α z ξ s) :=
    setLIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ by simp [hξ.1]
  have hint_Ioc : IntegrableOn (fun ξ ↦ fellerRegularDensity α z ξ s) (Set.Ioc 0 x) := by
    have hint_Ioi := integrableOn_exp_mul_fellerRegularDensity α hz hs le_rfl
    have hIoi' : IntegrableOn (fun ξ ↦ fellerRegularDensity α z ξ s) (Set.Ioi 0) := by
      refine hint_Ioi.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
      simp
    exact hIoi'.mono_set Set.Ioc_subset_Ioi_self
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_Ioc
    (Filter.Eventually.of_forall fun ξ ↦ fellerRegularDensity_nonneg α hz ξ hs)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun ξ _ ↦
    fellerRegularDensity_nonneg α hz ξ hs)

/-- Closed unit-interval membership `bsSurfaceV α s z x ∈ Set.Icc 0 1` for $\alpha \in \mathbb{R}$,
$s \ge 0$, $z \ge 0$, and $x \in \mathbb{R}$. -/
theorem bsSurfaceV_mem_Icc (α : ℝ) {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (x : ℝ) :
    bsSurfaceV α s z x ∈ Set.Icc 0 1 := by
  let _ := isProbabilityMeasure_fellerTransitionMeasure α hz hs
  rw [bsSurfaceV_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-! ### Supercritical $x \to \infty$ Shifted Limits -/

private lemma expMeasure_convolutionPower_eq_gammaMeasure (n : ℕ) :
    (expMeasure 1).convolutionPower (n + 1) = gammaMeasure ((n + 1 : ℕ) : ℝ) 1 := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  induction n with
  | zero =>
    rw [Measure.convolutionPower_one, Nat.cast_one]
    rfl
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, show expMeasure 1 = gammaMeasure 1 1 from rfl,
      TauCeti.Probability.gammaMeasure_conv_gammaMeasure
        (by positivity : (0 : ℝ) < (k + 1 : ℕ)) zero_lt_one zero_lt_one]
    congr 1
    push_cast
    ring

private lemma bsSurfaceV_eq_compoundPoissonMeasure (α : ℝ) {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z)
    (x : ℝ) :
    bsSurfaceV α s z x =
      (TauCeti.Probability.compoundPoissonMeasure
        (z * fellerMu α s).toNNReal (expMeasure 1)).real (Set.Iic (x / fellerBeta α s)) := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hbeta := fellerBeta_pos α hs
  have hcp := fellerTransitionMeasure_eq_compoundPoissonMeasure α hz hs
  have hscale : expMeasure (fellerBeta α s)⁻¹ = (expMeasure 1).map (fellerBeta α s * ·) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hbeta, one_div]
  let f : ℝ →+ ℝ := (LinearMap.mul ℝ ℝ (fellerBeta α s)).toAddMonoidHom
  have hf_eq : (f : ℝ → ℝ) = fun u ↦ fellerBeta α s * u := by ext u; simp [f]
  have hmap : fellerTransitionMeasure α z s =
      (TauCeti.Probability.compoundPoissonMeasure
        (z * fellerMu α s).toNNReal (expMeasure 1)).map (fellerBeta α s * ·) := by
    rw [hcp, hscale, ← hf_eq,
      ← TauCeti.Probability.map_compoundPoissonMeasure _ _ f (measurable_const.mul measurable_id)]
  rw [bsSurfaceV_def, hmap,
    MeasureTheory.map_measureReal_apply (measurable_const_mul (fellerBeta α s)) measurableSet_Iic]
  congr 1
  ext u
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact (le_div_iff₀' hbeta).symm

private lemma tendsto_shiftedS_atTop {α : ℝ} (hα : 0 < α) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ sTilde + α⁻¹ * Real.log (2 * α * x)) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 * α * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (2 * α * x)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun x : ℝ ↦ α⁻¹ * Real.log (2 * α * x)) atTop atTop :=
    h2.const_mul_atTop (inv_pos.mpr hα)
  exact tendsto_const_nhds.add_atTop h3

private lemma tendsto_fellerMu_shifted {α : ℝ} (hα : 0 < α) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ fellerMu α (sTilde + α⁻¹ * Real.log (2 * α * x))) atTop (𝓝 (2 * α)) :=
  (tendsto_fellerMu_atTop_of_nonneg hα.le).comp (tendsto_shiftedS_atTop hα sTilde)

private lemma tendsto_fellerBeta_div_x_shifted {α : ℝ} (hα : 0 < α) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ fellerBeta α (sTilde + α⁻¹ * Real.log (2 * α * x)) / x) atTop
      (𝓝 (Real.exp (α * sTilde))) := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (α * sTilde) - (2 * α * x)⁻¹) atTop
      (𝓝 (Real.exp (α * sTilde))) := by
    have hinv : Tendsto (fun x : ℝ ↦ (2 * α * x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [fellerBeta_of_ne_zero hα.ne']
  have harg : α * (sTilde + α⁻¹ * Real.log (2 * α * x)) = α * sTilde + Real.log (2 * α * x) := by
    field_simp [hα.ne']
  have hexp_pos : 0 < 2 * α * x := by positivity
  rw [harg, Real.exp_add, Real.exp_log hexp_pos]
  field_simp [hα.ne', hx.ne']

/-- Shifted $x \to \infty$ limit $\tilde{u}(\tilde{s}, z)$ of `bsSurfaceU` for supercritical
$\alpha > 0$, $\tilde{s} \in \mathbb{R}$, and $z > 0$:
$$\lim_{x \to \infty} u(\tilde{s} + \alpha^{-1} \log(2\alpha x), z \mid x) =
\frac{\sqrt{2\alpha z e^{-\alpha \tilde{s}}}}
{I_1\bigl(2\sqrt{2\alpha z e^{-\alpha \tilde{s}}}\bigr)}.$$ -/
theorem tendsto_bsSurfaceU_shifted {α : ℝ} (hα : 0 < α) (sTilde : ℝ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun x ↦ bsSurfaceU α (sTilde + α⁻¹ * Real.log (2 * α * x)) z x) atTop
      (𝓝 (Real.sqrt (2 * α * z * Real.exp (-α * sTilde)) /
        Real.besselI 1 (2 * Real.sqrt (2 * α * z * Real.exp (-α * sTilde))))) := by
  let wLim : ℝ := Real.sqrt (2 * α * z * Real.exp (-α * sTilde))
  have hwLim_pos : 0 < wLim := by positivity
  have hw_tend : Tendsto
      (fun x ↦ fellerBesselW α z x (sTilde + α⁻¹ * Real.log (2 * α * x))) atTop (𝓝 wLim) := by
    have hmu := tendsto_fellerMu_shifted hα sTilde
    have hbeta := tendsto_fellerBeta_div_x_shifted hα sTilde
    have hsq_tend : Tendsto (fun x ↦ z * fellerMu α (sTilde + α⁻¹ * Real.log (2 * α * x)) /
        (fellerBeta α (sTilde + α⁻¹ * Real.log (2 * α * x)) / x)) atTop
        (𝓝 (z * (2 * α) / Real.exp (α * sTilde))) :=
      (hmu.const_mul z).div hbeta (Real.exp_pos _).ne'
    have hval : z * (2 * α) / Real.exp (α * sTilde) = 2 * α * z * Real.exp (-α * sTilde) := by
      rw [show -α * sTilde = -(α * sTilde) by ring, Real.exp_neg, div_eq_mul_inv]
      ring
    rw [hval] at hsq_tend
    have hsqrt_tend : Tendsto (fun x ↦ Real.sqrt (z * fellerMu α
        (sTilde + α⁻¹ * Real.log (2 * α * x)) /
        (fellerBeta α (sTilde + α⁻¹ * Real.log (2 * α * x)) / x))) atTop (𝓝 wLim) :=
      (Real.continuous_sqrt.tendsto _).comp hsq_tend
    refine hsqrt_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [fellerBesselW_def]
    congr 1
    field_simp [hx.ne']
  have hI1_cont : Continuous (fun w : ℝ ↦ Real.besselI 1 (2 * w)) := by
    have hB : Continuous (fun w : ℝ ↦ Real.besselI (1 : ℕ) (2 * w)) :=
      (Real.continuous_besselI_natCast 1).comp (continuous_const.mul continuous_id)
    simpa only [Nat.cast_one] using hB
  have hI1_tend : Tendsto
      (fun x ↦ Real.besselI 1 (2 * fellerBesselW α z x (sTilde + α⁻¹ * Real.log (2 * α * x))))
      atTop (𝓝 (Real.besselI 1 (2 * wLim))) :=
    (hI1_cont.tendsto wLim).comp hw_tend
  have hI1_ne : Real.besselI 1 (2 * wLim) ≠ 0 :=
    (Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) (by positivity)).ne'
  have hdiv := hw_tend.div hI1_tend hI1_ne
  refine hdiv.congr' ?_
  filter_upwards [(tendsto_shiftedS_atTop hα sTilde).eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with x hs hx
  exact (bsSurfaceU_eq α hs hz hx).symm

/-- Shifted $x \to \infty$ limit $\tilde{v}(\tilde{s}, z)$ of `bsSurfaceV` for supercritical
$\alpha > 0$, $\tilde{s} \in \mathbb{R}$, and $z > 0$:
$$\lim_{x \to \infty} v(\tilde{s} + \alpha^{-1} \log(2\alpha x), z \mid x) =
\mathbb{P}\!\left(\sum_{i = 1}^L U_i \le e^{-\alpha \tilde{s}}\right),$$
where $L \sim \mathrm{Poisson}(2\alpha z)$ and $U_i \stackrel{\mathrm{i.i.d.}}{\sim}
\mathrm{Exp}(1)$. -/
theorem tendsto_bsSurfaceV_shifted {α : ℝ} (hα : 0 < α) (sTilde : ℝ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun x ↦ bsSurfaceV α (sTilde + α⁻¹ * Real.log (2 * α * x)) z x) atTop
      (𝓝 ((TauCeti.Probability.compoundPoissonMeasure
        (2 * α * z).toNNReal (expMeasure 1)).real (Set.Iic (Real.exp (-α * sTilde))))) := by
  let s : ℝ → ℝ := fun x ↦ sTilde + α⁻¹ * Real.log (2 * α * x)
  have hs_top : Tendsto s atTop atTop := tendsto_shiftedS_atTop hα sTilde
  have hmu : Tendsto (fun x ↦ fellerMu α (s x)) atTop (𝓝 (2 * α)) :=
    tendsto_fellerMu_shifted hα sTilde
  have hbeta_div : Tendsto (fun x ↦ fellerBeta α (s x) / x) atTop (𝓝 (Real.exp (α * sTilde))) :=
    tendsto_fellerBeta_div_x_shifted hα sTilde
  have hu_tend : Tendsto (fun x ↦ x / fellerBeta α (s x)) atTop (𝓝 (Real.exp (-α * sTilde))) := by
    have hinv := hbeta_div.inv₀ (Real.exp_pos _).ne'
    have hexp_inv : (Real.exp (α * sTilde))⁻¹ = Real.exp (-α * sTilde) := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp_inv] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [inv_div]
  let r : ℝ → ℝ := fun x ↦ z * fellerMu α (s x)
  have hr_tend : Tendsto r atTop (𝓝 (2 * α * z)) := by
    simpa [r, mul_comm z (2 * α)] using hmu.const_mul z
  have hterm0 : Tendsto (fun x ↦ Real.exp (-r x)) atTop (𝓝 (Real.exp (-(2 * α * z)))) :=
    (Real.continuous_exp.comp continuous_neg).tendsto (2 * α * z) |>.comp hr_tend
  let F : ℝ → ℕ → ℝ := fun x n ↦
    Real.exp (-r x) * r x ^ (n + 1) / ((n + 1)! : ℝ) *
      TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) (x / fellerBeta α (s x))
  let F₀ : ℕ → ℝ := fun n ↦
    Real.exp (-(2 * α * z)) * (2 * α * z) ^ (n + 1) / ((n + 1)! : ℝ) *
      TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) (Real.exp (-α * sTilde))
  have hF_lim : ∀ n : ℕ, Tendsto (fun x ↦ F x n) atTop (𝓝 (F₀ n)) := by
    intro n
    have hpow : Tendsto (fun x ↦ r x ^ (n + 1)) atTop (𝓝 ((2 * α * z) ^ (n + 1))) :=
      (continuous_pow (n + 1)).tendsto _ |>.comp hr_tend
    have hgam : Tendsto
        (fun x ↦ TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) (x / fellerBeta α (s x)))
        atTop (𝓝 (TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) (Real.exp (-α * sTilde)))) :=
      (TauCeti.continuous_regularizedGamma ((n + 1 : ℕ) : ℝ)).tendsto _ |>.comp hu_tend
    exact ((hterm0.mul hpow).div_const ((n + 1)! : ℝ)).mul hgam
  let M : ℝ := 2 * α * z + 1
  have hM_pos : 0 < M := by positivity
  let g : ℕ → ℝ := fun n ↦ M ^ (n + 1) / ((n + 1)! : ℝ)
  have hg_sum : Summable g := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) M).summable
    exact (summable_nat_add_iff 1).mpr hexp
  have hbound : ∀ᶠ x in atTop, ∀ n : ℕ, ‖F x n‖ ≤ g n := by
    have hr_le : ∀ᶠ x in atTop, r x ≤ M := hr_tend.eventually (ge_mem_nhds (by linarith))
    have hs_pos : ∀ᶠ x in atTop, 0 < s x := hs_top.eventually (eventually_gt_atTop 0)
    filter_upwards [hr_le, hs_pos] with x hrx hsx
    intro n
    have hr_nn : 0 ≤ r x := mul_nonneg hz.le (fellerMu_pos α hsx).le
    have hF_nn : 0 ≤ F x n :=
      mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr_nn _)) (by positivity))
        (TauCeti.regularizedGamma_nonneg _ _)
    rw [Real.norm_of_nonneg hF_nn]
    have hexp_le : Real.exp (-r x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hgam_le : TauCeti.regularizedGamma ((n + 1 : ℕ) : ℝ) (x / fellerBeta α (s x)) ≤ 1 :=
      TauCeti.regularizedGamma_le_one _ _
    have hpow_le : r x ^ (n + 1) ≤ M ^ (n + 1) := pow_le_pow_left₀ hr_nn hrx (n + 1)
    have hcoeff_nn : 0 ≤ Real.exp (-r x) * r x ^ (n + 1) / ((n + 1)! : ℝ) := by positivity
    calc
      F x n ≤ Real.exp (-r x) * r x ^ (n + 1) / ((n + 1)! : ℝ) :=
          mul_le_of_le_one_right hcoeff_nn hgam_le
      _ ≤ 1 * M ^ (n + 1) / ((n + 1)! : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc
            Real.exp (-r x) * r x ^ (n + 1) ≤ 1 * r x ^ (n + 1) :=
                mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hr_nn _)
            _ ≤ 1 * M ^ (n + 1) := mul_le_mul_of_nonneg_left hpow_le zero_le_one
      _ = g n := by simp [g]
  have hsum_tend := tendsto_tsum_of_dominated_convergence hg_sum hF_lim hbound
  have htot_tend : Tendsto (fun x ↦ Real.exp (-r x) + ∑' n : ℕ, F x n) atTop
      (𝓝 (Real.exp (-(2 * α * z)) + ∑' n : ℕ, F₀ n)) :=
    hterm0.add hsum_tend
  have heq_target : Real.exp (-(2 * α * z)) + ∑' n : ℕ, F₀ n =
      (TauCeti.Probability.compoundPoissonMeasure
        (2 * α * z).toNNReal (expMeasure 1)).real (Set.Iic (Real.exp (-α * sTilde))) := by
    let _ := isProbabilityMeasure_expMeasure zero_lt_one
    rw [← cdf_eq_real, TauCeti.Probability.cdf_compoundPoissonMeasure,
      ite_eq_left_iff.mpr (fun h ↦ (h (Real.exp_pos _).le).elim),
      Real.coe_toNNReal _ (by positivity)]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [expMeasure_convolutionPower_eq_gammaMeasure n,
      TauCeti.Probability.cdf_gammaMeasure_eq (by positivity) zero_lt_one, one_mul]
  rw [heq_target] at htot_tend
  refine htot_tend.congr' ?_
  filter_upwards [hs_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0 : ℝ)]
    with x hsx hx
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  rw [bsSurfaceV_eq_compoundPoissonMeasure α hsx hz.le x, ← cdf_eq_real,
    TauCeti.Probability.cdf_compoundPoissonMeasure,
    ite_eq_left_iff.mpr (fun h ↦ (h (div_nonneg hx.le (fellerBeta_pos α hsx).le)).elim),
    Real.coe_toNNReal _ (mul_nonneg hz.le (fellerMu_pos α hsx).le)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [expMeasure_convolutionPower_eq_gammaMeasure n,
    TauCeti.Probability.cdf_gammaMeasure_eq (by positivity) zero_lt_one, one_mul]

end Papers.arxiv_2504_19428

end
