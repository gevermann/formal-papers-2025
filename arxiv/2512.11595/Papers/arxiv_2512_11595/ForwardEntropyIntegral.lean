module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rokhlin Entropy Integral and Dilogarithm Identity (`arXiv:2512.11595`)

Formalizes the dilogarithm and Spence-integral identity for the Rokhlin entropy formula of
the $x$-Gauss map $T_x$ in Proposition 2.1(2) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`,
`FirstDraft.tex:300-310`), proved under standard Lean axioms, together with an explicit
counterexample at $x = 1$ refuting the printed constant $\pi^2 / 3$ (Erratum #1).

## Main declarations

* `paperLi2`: Spence dilogarithm $\mathrm{Li}_2(y) = \int_0^y \frac{\log t}{1 - t}\,dt$
  (`FirstDraft.tex:310`), with `_def`, `_apply`, `_zero`, `paperLi2_one`, and `paperLi2_two`.
* `forwardEntropy`: Exact Rokhlin entropy formula for $T_x$, with `_def`, `_apply`,
  `forwardEntropy_eq_integral_div`, and `forwardEntropy_pos`.
* `paperLi2_add_one_eq_re_polylog`, `integral_log_div_one_sub_one_add`: Connection to the
  principal complex dilogarithm `TauCeti.Polylog.polylog 2 (-x)`.
* `integral_log_div_one_add_eq`, `integral_log_div_add_eq_re_polylog_inv`: Evaluation of
  $\int_0^1 \frac{\log t}{x + t}\,dt = \mathrm{Re}\,\mathrm{Li}_2(-x^{-1})$ for $x > 0$.
* `integral_log_div_sq_div_add_eq`, `integral_log_div_sq_div_add_eq_Icc_one`,
  `integral_log_div_sq_div_add_pos`: Exact integral identity for
  $\int_0^1 \frac{\log(x / t^2)}{x + t}\,dt$ and positivity for $x \ge 1$.
* `printed_entropy_formula_false_at_one`: Explicit disproof at $x = 1$ of the printed
  $\pi^2 / 3$ term in Proposition 2.1(2).
-/

public section

namespace Papers.arxiv_2512_11595

open MeasureTheory Filter Set
open scoped Topology

/-! ### Definitions -/

/-- Spence dilogarithm as defined in Proposition 2.1(2):
$\mathrm{Li}_2(y) = \int_0^y \frac{\log t}{1 - t}\,dt$. -/
noncomputable def paperLi2 (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, Real.log t / (1 - t)

theorem paperLi2_def :
    paperLi2 = fun y ↦ ∫ t in (0 : ℝ)..y, Real.log t / (1 - t) := by rfl

@[simp] theorem paperLi2_apply (y : ℝ) :
    paperLi2 y = ∫ t in (0 : ℝ)..y, Real.log t / (1 - t) := by rfl

theorem paperLi2_zero : paperLi2 0 = 0 := by
  simp [paperLi2_apply]

/-- Exact Rokhlin entropy $h(T_x)$ of the $x$-Gauss map on $[0, 1]$ for $x > 0$:
$\frac{1}{\log((x+1)/x)} \left(\frac{2\pi^2}{3} + 2\,\mathrm{Li}_2(x+1) + \log(x+1)\log x\right)$.
-/
noncomputable def forwardEntropy (x : ℝ) : ℝ :=
  (1 / Real.log ((x + 1) / x)) *
    (2 * Real.pi ^ 2 / 3 + 2 * paperLi2 (x + 1) + Real.log (x + 1) * Real.log x)

theorem forwardEntropy_def :
    forwardEntropy = fun x ↦ (1 / Real.log ((x + 1) / x)) *
      (2 * Real.pi ^ 2 / 3 + 2 * paperLi2 (x + 1) + Real.log (x + 1) * Real.log x) := by rfl

@[simp] theorem forwardEntropy_apply (x : ℝ) :
    forwardEntropy x = (1 / Real.log ((x + 1) / x)) *
      (2 * Real.pi ^ 2 / 3 + 2 * paperLi2 (x + 1) + Real.log (x + 1) * Real.log x) := by rfl

/-! ### Continuous Spence Integrand and Integrability -/

private noncomputable def spenceIntegrand (t : ℝ) : ℝ :=
  if t = 1 then -1 else Real.log t / (1 - t)

private lemma spenceIntegrand_ae_eq :
    spenceIntegrand =ᵐ[volume] fun t : ℝ ↦ Real.log t / (1 - t) := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht
  simp [spenceIntegrand, ht]

private lemma continuousAt_spenceIntegrand {t : ℝ} (ht : 0 < t) :
    ContinuousAt spenceIntegrand t := by
  by_cases ht1 : t = 1
  · subst ht1
    have hlog : HasDerivAt Real.log 1 1 := by
      simpa using Real.hasDerivAt_log one_ne_zero
    have hslope : Tendsto (fun s : ℝ ↦ Real.log s / (1 - s)) (𝓝[≠] 1) (𝓝 (-1)) := by
      have htend := (hasDerivAt_iff_tendsto_slope.mp hlog).neg
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [slope_def_field, Real.log_one, sub_zero]
      rw [show 1 - s = -(s - 1) by ring, div_neg]
    have hwithin : Tendsto spenceIntegrand (𝓝[≠] 1) (𝓝 (-1)) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : s ≠ 1 := hs
      simp [spenceIntegrand, hs1]
    rw [ContinuousAt, show spenceIntegrand 1 = (-1 : ℝ) by simp [spenceIntegrand]]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hwithin ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
    by_cases hs1 : s = 1
    · subst hs1
      simp [spenceIntegrand, hε]
    · exact hball hs1 hs
  · have heq : spenceIntegrand =ᶠ[𝓝 t] fun s ↦ Real.log s / (1 - s) := by
      filter_upwards [isOpen_ne.mem_nhds ht1] with s hs
      simp [spenceIntegrand, hs]
    have hcont : ContinuousAt (fun s : ℝ ↦ Real.log s / (1 - s)) t :=
      (Real.continuousAt_log ht.ne').div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (Ne.symm ht1))
    exact hcont.congr_of_eventuallyEq heq

private lemma continuousOn_spenceIntegrand :
    ContinuousOn spenceIntegrand (Set.Ioi (0 : ℝ)) :=
  fun _ ht ↦ (continuousAt_spenceIntegrand ht).continuousWithinAt

private lemma intervalIntegrable_log_div_one_sub_unit :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t / (1 - t)) volume 0 1 := by
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ 2 * |Real.log t| + 2) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_log'.norm).const_mul 2).add intervalIntegrable_const
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.log t / (1 - t))
      (volume.restrict (Set.uIoc 0 1)) :=
    (Real.measurable_log.div (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine hbound_int.mono_fun hmeas ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  by_cases hhalf : t ≤ 1 / 2
  · have h1t : 1 / 2 ≤ 1 - t := by linarith
    have h1t_pos : 0 < 1 - t := by linarith
    calc |Real.log t / (1 - t)|
        = |Real.log t| / |1 - t| := abs_div _ _
      _ = |Real.log t| / (1 - t) := by rw [abs_of_pos h1t_pos]
      _ ≤ |Real.log t| / (1 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h1t
      _ = 2 * |Real.log t| := by ring
      _ ≤ 2 * |Real.log t| + 2 := by linarith
  · push Not at hhalf
    by_cases ht1 : t = 1
    · subst ht1
      simp
    · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
      have hlog_le : -Real.log t ≤ 1 / t - 1 := by
        rw [← Real.log_inv, inv_eq_one_div]
        exact Real.log_le_sub_one_of_pos (one_div_pos.mpr ht.1)
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
      have hdiv_le : 1 / t - 1 ≤ 2 * (1 - t) := by
        rw [show 1 / t - 1 = (1 - t) / t by field_simp [ht.1.ne']]
        calc (1 - t) / t
            ≤ (1 - t) / (1 / 2) :=
              div_le_div_of_nonneg_left h1t_pos.le (by norm_num) hhalf.le
          _ = 2 * (1 - t) := by ring
      have habs : |Real.log t / (1 - t)| = (-Real.log t) / (1 - t) := by
        rw [abs_div, abs_of_nonpos hlog_nonpos, abs_of_pos h1t_pos]
      rw [habs]
      calc (-Real.log t) / (1 - t)
          ≤ (2 * (1 - t)) / (1 - t) :=
            div_le_div_of_nonneg_right (hlog_le.trans hdiv_le) h1t_pos.le
        _ = 2 := by field_simp [h1t_pos.ne']
        _ ≤ 2 * |Real.log t| + 2 := by linarith [abs_nonneg (Real.log t)]

/-! ### Basel Value and Connection to Complex Dilogarithm -/

/-- The Basel value of the paper's dilogarithm: $\mathrm{Li}_2(1) = -\pi^2 / 6$. -/
theorem paperLi2_one : paperLi2 1 = -Real.pi ^ 2 / 6 := by
  have hsub : paperLi2 1 = ∫ u : ℝ in (0 : ℝ)..1, Real.log (1 - u) / u := by
    rw [paperLi2_apply]
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun t : ℝ ↦ Real.log t / (1 - t)) 1
    simpa only [sub_self, sub_zero, sub_sub_cancel] using h.symm
  have hint_real : IntervalIntegrable (fun u : ℝ ↦ -(Real.log (1 - u) / u)) volume 0 1 := by
    have h := (intervalIntegrable_log_div_one_sub_unit.comp_sub_left 1).symm
    have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u) / u) volume 0 1 := by
      simpa only [sub_self, sub_zero, sub_sub_cancel] using h
    exact h1.neg
  have hint_cast : IntervalIntegrable (fun u : ℝ ↦ ((-Real.log (1 - u) / u : ℝ) : ℂ))
      volume 0 1 := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ ((-(Real.log (1 - u) / u) : ℝ) : ℂ))
        volume 0 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hint_real.1,
        Complex.ofRealCLM.integrable_comp hint_real.2⟩
    simpa only [neg_div] using h0
  have hint_complex :
      IntervalIntegrable (fun u : ℝ ↦ (-Complex.log (1 - (u : ℂ) * 1)) / (u : ℂ))
        volume 0 1 := by
    refine hint_cast.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
    have hpos : 0 ≤ 1 - u := by linarith
    rw [mul_one, show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hpos]
    push_cast; ring
  have hre : (TauCeti.Polylog.polylog 2 1).re = -paperLi2 1 := by
    have hcomm : (TauCeti.Polylog.polylog 2 1).re =
        ∫ u : ℝ in (0 : ℝ)..1, ((-Complex.log (1 - (u : ℂ) * 1)) / (u : ℂ)).re := by
      rw [TauCeti.Polylog.polylog_two_eq_integral]
      simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint_complex).symm
    rw [hcomm, hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
    have hpos : 0 ≤ 1 - u := by linarith
    change ((-Complex.log (1 - (u : ℂ) * 1)) / (u : ℂ)).re = -(Real.log (1 - u) / u)
    rw [mul_one, show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hpos]
    have hcast : (-((Real.log (1 - u) : ℝ) : ℂ)) / (u : ℂ) =
        ((-(Real.log (1 - u) / u) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [TauCeti.Polylog.polylog_two_one] at hre
  have hpi : ((Real.pi ^ 2 / 6 : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hpi] at hre
  linarith

private lemma hasDerivAt_re_polylog_two_neg {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ (TauCeti.Polylog.polylog 2 (-(u : ℂ))).re)
      (-Real.log (s + 1) / s) s := by
  have h1z : 1 - (-(s : ℂ)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hz0 : -(s : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs.ne')
  have hpoly := TauCeti.Polylog.hasDerivAt_polylog_two h1z hz0
  have hneg : HasDerivAt (fun u : ℝ ↦ -(u : ℂ)) (-1) s :=
    Complex.ofRealCLM.hasDerivAt.neg
  have hcomp := hpoly.comp s hneg
  have hre : HasDerivAt (fun u : ℝ ↦ (TauCeti.Polylog.polylog 2 (-(u : ℂ))).re)
      (Complex.reCLM ((-Complex.log (1 - (-(s : ℂ))) / -(s : ℂ)) * (-1))) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hcomp
  refine hre.congr_deriv ?_
  have hs1 : 0 ≤ s + 1 := by linarith
  have hlog : Complex.log (1 - (-(s : ℂ))) = ((Real.log (s + 1) : ℝ) : ℂ) := by
    rw [show 1 - (-(s : ℂ)) = ((s + 1 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_log hs1]
  have hval : (-Complex.log (1 - (-(s : ℂ))) / -(s : ℂ)) * (-1) =
      ((-Real.log (s + 1) / s : ℝ) : ℂ) := by
    rw [hlog]; push_cast; ring
  rw [hval, Complex.reCLM_apply, Complex.ofReal_re]

private lemma continuousOn_re_polylog_two_neg :
    ContinuousOn (fun u : ℝ ↦ (TauCeti.Polylog.polylog 2 (-(u : ℂ))).re) (Set.Ici (0 : ℝ)) := by
  refine Complex.reCLM.continuous.comp_continuousOn ?_
  refine TauCeti.Polylog.continuousOn_polylog_two_slit.comp
    (Complex.continuous_ofReal.neg.continuousOn) fun u hu ↦ ?_
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [Set.mem_Ici.mp hu]))

/-- Connection between the integral from $1$ to $x + 1$ and the principal complex dilogarithm
at $-x$ for $x \ge 0$:
$\int_1^{x+1} \frac{\log t}{1 - t}\,dt = \mathrm{Re}\,\mathrm{Li}_2(-x)$. -/
theorem integral_log_div_one_sub_one_add {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (1 : ℝ)..(x + 1), Real.log t / (1 - t) =
      (TauCeti.Polylog.polylog 2 (-(x : ℂ))).re := by
  have heq_spence : ∀ u : ℝ,
      ∫ t in (1 : ℝ)..(u + 1), Real.log t / (1 - t) =
        ∫ t in (1 : ℝ)..(u + 1), spenceIntegrand t := fun u ↦
    intervalIntegral.integral_congr_ae (spenceIntegrand_ae_eq.symm.mono fun _ h _ ↦ h)
  rw [heq_spence x]
  let F : ℝ → ℝ := fun u ↦ ∫ t in (1 : ℝ)..(u + 1), spenceIntegrand t
  let G : ℝ → ℝ := fun u ↦ (TauCeti.Polylog.polylog 2 (-(u : ℂ))).re
  have hF_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt F (spenceIntegrand (u + 1)) u := by
    intro u hu
    have hu1_ge : (1 : ℝ) ≤ u + 1 := by linarith
    have hu1_pos : (0 : ℝ) < u + 1 := by linarith
    have hI_int : IntervalIntegrable spenceIntegrand volume 1 (u + 1) :=
      (continuousOn_spenceIntegrand.mono fun t ht ↦ by
        rw [Set.uIcc_of_le hu1_ge] at ht
        exact zero_lt_one.trans_le ht.1).intervalIntegrable
    have hI_meas : StronglyMeasurableAtFilter spenceIntegrand (𝓝 (u + 1)) volume :=
      continuousOn_spenceIntegrand.stronglyMeasurableAtFilter isOpen_Ioi (u + 1) hu1_pos
    have hI_cont : ContinuousAt spenceIntegrand (u + 1) :=
      continuousAt_spenceIntegrand hu1_pos
    have hI := intervalIntegral.integral_hasDerivAt_right hI_int hI_meas hI_cont
    have hadd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 u := (hasDerivAt_id u).add_const 1
    simpa only [Function.comp_def, mul_one] using hI.comp u hadd
  have hdiff_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ F s - G s) 0 u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hu1 : u + 1 ≠ 1 := by linarith
    have hF' : HasDerivAt F (-Real.log (u + 1) / u) u := by
      refine (hF_deriv u hu_pos.le).congr_deriv ?_
      simp [spenceIntegrand, hu1, show 1 - (u + 1) = -u by ring, div_neg, neg_div]
    simpa only [sub_self] using hF'.fun_sub (hasDerivAt_re_polylog_two_neg hu_pos)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [TauCeti.Polylog.polylog_zero]
  · have hconst : ∀ y ∈ Set.Ioi (0 : ℝ), F y - G y = F x - G x := fun y hy ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun u hu ↦ (hdiff_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hdiff_deriv u hu).deriv) hy hx_pos
    have hlim_const : Tendsto (fun y : ℝ ↦ F y - G y) (𝓝[>] 0) (𝓝 (F x - G x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hconst y hy).symm
    have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt F 0 := (hF_deriv 0 le_rfl).continuousAt
      rw [ContinuousAt, show F 0 = 0 by simp [F]] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousWithinAt G (Set.Ici 0) 0 := continuousOn_re_polylog_two_neg 0 le_rfl
      rw [ContinuousWithinAt, show G 0 = 0 by simp [G, TauCeti.Polylog.polylog_zero]] at h0
      exact h0.mono_left (nhdsWithin_mono 0 fun _ hy ↦ le_of_lt hy)
    have heq := tendsto_nhds_unique hlim_const (by simpa only [sub_zero] using hF_lim.sub hG_lim)
    linarith

/-- Relationship between `paperLi2 (x + 1)` and the principal complex dilogarithm for $x \ge 0$:
$\mathrm{Li}_2(x + 1) = \mathrm{Re}\,\mathrm{Li}_2(-x) - \pi^2 / 6$. -/
theorem paperLi2_add_one_eq_re_polylog {x : ℝ} (hx : 0 ≤ x) :
    paperLi2 (x + 1) = (TauCeti.Polylog.polylog 2 (-(x : ℂ))).re - Real.pi ^ 2 / 6 := by
  have hint_left : IntervalIntegrable (fun t : ℝ ↦ Real.log t / (1 - t)) volume 0 1 :=
    intervalIntegrable_log_div_one_sub_unit
  have hint_right : IntervalIntegrable (fun t : ℝ ↦ Real.log t / (1 - t)) volume 1 (x + 1) := by
    refine ((continuousOn_spenceIntegrand.mono fun t ht ↦ ?_).intervalIntegrable).congr_ae
      (ae_restrict_of_ae spenceIntegrand_ae_eq)
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact zero_lt_one.trans_le ht.1
  rw [paperLi2_apply, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    ← paperLi2_apply, paperLi2_one, integral_log_div_one_sub_one_add hx]
  ring

/-! ### Evaluation of $\int_0^1 \frac{\log t}{x + t}\,dt$ -/

private lemma intervalIntegrable_log_div_one_add {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun u : ℝ ↦ Real.log u / (1 + u)) volume 0 y := by
  have hbound : IntervalIntegrable (fun u : ℝ ↦ |Real.log u|) volume 0 y :=
    intervalIntegral.intervalIntegrable_log'.norm
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.log u / (1 + u))
      (volume.restrict (Set.uIoc 0 y)) :=
    (Real.measurable_log.div (measurable_const.add measurable_id)).aestronglyMeasurable
  refine hbound.mono_fun hmeas ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with u hu
  rw [Set.uIoc_of_le hy] at hu
  have h1u_pos : 0 < 1 + u := by linarith [hu.1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos h1u_pos]
  exact div_le_self (abs_nonneg _) (by linarith [hu.1])

private lemma tendsto_log_mul_log_one_add_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ Real.log y * Real.log (1 + y)) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun y : ℝ ↦ y * Real.log y) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) (𝓝[>] 0) (𝓝 1) := by
    have hderiv : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).log
        (by norm_num)).congr_deriv (by norm_num)
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hy ↦ ne_of_gt (Set.mem_Ioi.mp hy))).congr fun y ↦ ?_
    simp [div_eq_inv_mul]
  have hprod : Tendsto (fun y : ℝ ↦ (y * Real.log y) * (Real.log (1 + y) / y))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hmul.mul hslope
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  field_simp [ne_of_gt hy]

/-- Evaluation of $\int_0^y \frac{\log u}{1 + u}\,du$ for $y \ge 0$:
$\int_0^y \frac{\log u}{1 + u}\,du = \log y \log(1 + y) + \mathrm{Re}\,\mathrm{Li}_2(-y)$. -/
theorem integral_log_div_one_add_eq {y : ℝ} (hy : 0 ≤ y) :
    ∫ u in (0 : ℝ)..y, Real.log u / (1 + u) =
      Real.log y * Real.log (1 + y) + (TauCeti.Polylog.polylog 2 (-(y : ℂ))).re := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [TauCeti.Polylog.polylog_zero]
  let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, Real.log u / (1 + u)
  let G : ℝ → ℝ := fun s ↦
    Real.log s * Real.log (1 + s) + (TauCeti.Polylog.polylog 2 (-(s : ℂ))).re
  have hdiff_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u ↦ F u - G u) 0 s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.log u / (1 + u)) (Set.Ioi 0) := by
      intro u hu
      have hu_pos : 0 < u := hu
      have hden : ContinuousAt (fun v : ℝ ↦ 1 + v) u := continuousAt_const.add continuousAt_id
      exact ((Real.continuousAt_log hu_pos.ne').div hden (by linarith)).continuousWithinAt
    have hF : HasDerivAt F (Real.log s / (1 + s)) s :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_log_div_one_add hs_pos.le)
        (hcont.stronglyMeasurableAtFilter isOpen_Ioi s hs_pos)
        (hcont.continuousAt (isOpen_Ioi.mem_nhds hs_pos))
    have hlog1 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs_pos.ne'
    have hlog2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + s)⁻¹) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := (hasDerivAt_id s).const_add 1
      simpa using hlin.log (by linarith)
    have hmul : HasDerivAt (fun u : ℝ ↦ Real.log u * Real.log (1 + u))
        (s⁻¹ * Real.log (1 + s) + Real.log s * (1 + s)⁻¹) s := hlog1.mul hlog2
    have hG : HasDerivAt G (Real.log s / (1 + s)) s := by
      refine (hmul.add (hasDerivAt_re_polylog_two_neg hs_pos)).congr_deriv ?_
      rw [show s + 1 = 1 + s by ring]
      field_simp [hs_pos.ne', (by linarith : 1 + s ≠ 0)]
      ring
    simpa only [sub_self] using hF.fun_sub hG
  have hconst : ∀ s ∈ Set.Ioi (0 : ℝ), F s - G s = F y - G y := fun s hs ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu ↦ (hdiff_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hdiff_deriv u hu).deriv) hs hy_pos
  have hlim_const : Tendsto (fun s : ℝ ↦ F s - G s) (𝓝[>] 0) (𝓝 (F y - G y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hconst s hs).symm
  have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖F s‖ ≤ s - s * Real.log s := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hnorm : ‖F s‖ ≤ ∫ u in (0 : ℝ)..s, |Real.log u| := by
        refine (intervalIntegral.norm_integral_le_integral_norm hs.1.le).trans
          (intervalIntegral.integral_mono_on hs.1.le
            (intervalIntegrable_log_div_one_add hs.1.le).norm
            intervalIntegral.intervalIntegrable_log'.norm fun u hu ↦ ?_)
        have h1u_pos : 0 < 1 + u := by linarith [hu.1]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos h1u_pos]
        exact div_le_self (abs_nonneg _) (by linarith [hu.1])
      have hint_abs : ∫ u in (0 : ℝ)..s, |Real.log u| = s - s * Real.log s := by
        have hcongr : ∫ u in (0 : ℝ)..s, |Real.log u| = ∫ u in (0 : ℝ)..s, (-Real.log u) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with u hu
          rw [Set.uIoc_of_le hs.1.le] at hu
          exact abs_of_nonpos (Real.log_nonpos hu.1.le (hu.2.trans hs.2.le))
        rw [hcongr, intervalIntegral.integral_neg, integral_log]
        simp only [zero_mul, sub_zero]
        ring
      exact hnorm.trans_eq hint_abs
    have hupper : Tendsto (fun s : ℝ ↦ s - s * Real.log s) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun s : ℝ ↦ s * Real.log s) (𝓝[>] 0) (𝓝 0) := by
        have h := Real.continuous_mul_log.continuousAt (x := 0)
        rw [ContinuousAt, zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      simpa only [id_eq, sub_zero] using
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).sub hmul
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hre_lim : Tendsto (fun s : ℝ ↦ (TauCeti.Polylog.polylog 2 (-(s : ℂ))).re)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := continuousOn_re_polylog_two_neg 0 le_rfl
      rw [ContinuousWithinAt, Complex.ofReal_zero, neg_zero, TauCeti.Polylog.polylog_zero,
        Complex.zero_re] at h0
      exact h0.mono_left (nhdsWithin_mono 0 fun _ hs ↦ le_of_lt hs)
    simpa only [add_zero] using tendsto_log_mul_log_one_add_nhdsGT_zero.add hre_lim
  have heq := tendsto_nhds_unique hlim_const (by simpa only [sub_zero] using hF_lim.sub hG_lim)
  linarith

/-- Evaluation of $\int_0^1 \frac{\log t}{x + t}\,dt$ for $x > 0$:
$\int_0^1 \frac{\log t}{x + t}\,dt = \mathrm{Re}\,\mathrm{Li}_2(-x^{-1})$. -/
theorem integral_log_div_add_eq_re_polylog_inv {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, Real.log t / (x + t) =
      (TauCeti.Polylog.polylog 2 (-(x⁻¹ : ℂ))).re := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hsub : ∫ t in (0 : ℝ)..1, Real.log t / (x + t) =
      x * ∫ u in (0 : ℝ)..x⁻¹, Real.log (x * u) / (x + x * u) := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ Real.log t / (x + t)) hx_ne (a := (0 : ℝ)) (b := x⁻¹)
    rw [mul_zero, mul_inv_cancel₀ hx_ne, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul]
  have hcongr : x * ∫ u in (0 : ℝ)..x⁻¹, Real.log (x * u) / (x + x * u) =
      ∫ u in (0 : ℝ)..x⁻¹, (Real.log x * (1 + u)⁻¹ + Real.log u / (1 + u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le (inv_nonneg.mpr hx.le)] at hu
    have hu_pos : 0 < u := hu.1
    rw [Real.log_mul hx_ne hu_pos.ne', show x + x * u = x * (1 + u) by ring]
    have h1u : 1 + u ≠ 0 := by linarith
    field_simp [hx_ne, h1u]
  have hint_const : IntervalIntegrable (fun u : ℝ ↦ Real.log x * (1 + u)⁻¹) volume 0 x⁻¹ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
      fun u hu ↦ ?_)
    rw [Set.uIcc_of_le (inv_nonneg.mpr hx.le)] at hu
    linarith [hu.1]
  have hint_log : IntervalIntegrable (fun u : ℝ ↦ Real.log u / (1 + u)) volume 0 x⁻¹ :=
    intervalIntegrable_log_div_one_add (inv_nonneg.mpr hx.le)
  have hfirst : ∫ u in (0 : ℝ)..x⁻¹, (1 + u)⁻¹ = Real.log (1 + x⁻¹) := by
    have h := intervalIntegral.integral_comp_add_left (fun v : ℝ ↦ v⁻¹) 1
      (a := (0 : ℝ)) (b := x⁻¹)
    rw [add_zero] at h
    rw [h, integral_inv_of_pos zero_lt_one (by positivity), div_one]
  rw [hsub, hcongr, intervalIntegral.integral_add hint_const hint_log,
    intervalIntegral.integral_const_mul, hfirst,
    integral_log_div_one_add_eq (inv_nonneg.mpr hx.le), Real.log_inv, Complex.ofReal_inv]
  ring

/-! ### Main Entropy Integral Identity, Positivity, and Erratum #1 -/

private lemma intervalIntegrable_log_div_add {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t / (x + t)) volume 0 1 := by
  have hbound : IntervalIntegrable (fun t : ℝ ↦ x⁻¹ * |Real.log t|) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.norm.const_mul x⁻¹
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.log t / (x + t))
      (volume.restrict (Set.uIoc 0 1)) :=
    (Real.measurable_log.div (measurable_const.add measurable_id)).aestronglyMeasurable
  refine hbound.mono_fun hmeas ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hxt_pos : 0 < x + t := by linarith [ht.1]
  have hbound_nonneg : 0 ≤ x⁻¹ * |Real.log t| := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbound_nonneg, abs_div,
    abs_of_pos hxt_pos, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hx (by linarith [ht.1])

private lemma intervalIntegrable_log_div_sq_div_add {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (x / t ^ 2) / (x + t)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.log x * (x + t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
      fun t ht ↦ ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    linarith [ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ ↦ 2 * (Real.log t / (x + t))) volume 0 1 :=
    (intervalIntegrable_log_div_add hx).const_mul 2
  have hcongr : (fun t : ℝ ↦ Real.log x * (x + t)⁻¹ - 2 * (Real.log t / (x + t)))
      =ᵐ[volume.restrict (Set.uIoc 0 1)] fun t : ℝ ↦ Real.log (x / t ^ 2) / (x + t) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.log_div hx.ne' (pow_ne_zero 2 ht.1.ne'), Real.log_pow, Nat.cast_ofNat]
    ring
  exact (h1.sub h2).congr_ae hcongr

/-- Exact evaluation of the Rokhlin entropy integral for all $x > 0$:
$\int_0^1 \frac{\log(x / t^2)}{x + t}\,dt =
\frac{2\pi^2}{3} + 2\,\mathrm{Li}_2(x + 1) + \log(x + 1)\log x$. -/
theorem integral_log_div_sq_div_add_eq {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t) =
      2 * Real.pi ^ 2 / 3 + 2 * paperLi2 (x + 1) + Real.log (x + 1) * Real.log x := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.log x * (x + t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
      fun t ht ↦ ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    linarith [ht.1]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 * (Real.log t / (x + t))) volume 0 1 :=
    (intervalIntegrable_log_div_add hx).const_mul 2
  have hsplit : ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t) =
      ∫ t in (0 : ℝ)..1, (Real.log x * (x + t)⁻¹ - 2 * (Real.log t / (x + t))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_pos : 0 < t := ht.1
    rw [Real.log_div hx.ne' (pow_ne_zero 2 ht_pos.ne'), Real.log_pow, Nat.cast_ofNat]
    ring
  have hfirst : ∫ t in (0 : ℝ)..1, (x + t)⁻¹ = Real.log (x + 1) - Real.log x := by
    have h := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u⁻¹) x (a := (0 : ℝ)) (b := 1)
    rw [add_zero] at h
    rw [h, integral_inv_of_pos hx (by linarith), Real.log_div (by linarith) hx.ne']
  rw [hsplit, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hfirst, integral_log_div_add_eq_re_polylog_inv hx]
  have hslit : -(-(x : ℂ)) ∈ Complex.slitPlane := by
    rw [neg_neg, Complex.mem_slitPlane_iff]
    exact Or.inl hx
  have hinv := TauCeti.Polylog.polylog_two_add_polylog_two_inv (z := -(x : ℂ)) hslit
  have hinv_rhs : -(Real.pi ^ 2 / 6 : ℂ) - (1 / 2 : ℂ) * (Complex.log (-(-(x : ℂ)))) ^ 2 =
      ((-Real.pi ^ 2 / 6 - 1 / 2 * Real.log x ^ 2 : ℝ) : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_log hx.le]
    push_cast; ring
  rw [hinv_rhs] at hinv
  have hre_inv := congrArg Complex.re hinv
  have hinv_neg : (-(x : ℂ))⁻¹ = -(x⁻¹ : ℂ) := by rw [inv_neg]
  rw [Complex.add_re, hinv_neg, Complex.ofReal_re] at hre_inv
  have hli := paperLi2_add_one_eq_re_polylog hx.le
  linarith

/-- Equivalent $\int_1^{x+1}$ formulation of the Rokhlin entropy integral for $x > 0$, explaining
how the $\pi^2 / 3$ constant arises before shifting the lower limit of $\mathrm{Li}_2$ to $0$:
$\int_0^1 \frac{\log(x / t^2)}{x + t}\,dt =
\frac{\pi^2}{3} + 2 \int_1^{x+1} \frac{\log t}{1 - t}\,dt + \log(x + 1)\log x$. -/
theorem integral_log_div_sq_div_add_eq_Icc_one {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t) =
      Real.pi ^ 2 / 3 + 2 * (∫ t in (1 : ℝ)..(x + 1), Real.log t / (1 - t)) +
        Real.log (x + 1) * Real.log x := by
  rw [integral_log_div_sq_div_add_eq hx, paperLi2_add_one_eq_re_polylog hx.le,
    ← integral_log_div_one_sub_one_add hx.le]
  ring

/-- The normalized formula `forwardEntropy x` equals the Rokhlin integral
$\frac{1}{\log((x+1)/x)} \int_0^1 \frac{\log(x / t^2)}{x + t}\,dt$ for all $x > 0$. -/
theorem forwardEntropy_eq_integral_div {x : ℝ} (hx : 0 < x) :
    forwardEntropy x =
      (1 / Real.log ((x + 1) / x)) * ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t) := by
  rw [forwardEntropy_apply, integral_log_div_sq_div_add_eq hx]

/-- Positivity of the Rokhlin entropy integral for $x \ge 1$. -/
theorem integral_log_div_sq_div_add_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let f : ℝ → ℝ := fun t ↦ Real.log (x / t ^ 2) / (x + t)
  have hf_int : IntervalIntegrable f volume 0 1 := intervalIntegrable_log_div_sq_div_add hx_pos
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [f]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have harg : 1 ≤ x / t ^ 2 := (one_le_div (sq_pos_of_pos ht_pos)).mpr (htsq.trans hx)
      exact div_nonneg (Real.log_nonneg harg) (by linarith)
  have hleft : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), f t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ hnonneg t ⟨ht.1, by linarith [ht.2]⟩
  have hcont_right : ContinuousOn f (Set.Icc (1 / 2) 1) := by
    refine ContinuousOn.div ?_ (continuousOn_const.add continuousOn_id) fun t ht ↦ by
      linarith [ht.1]
    refine ContinuousOn.log ?_ fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      exact div_ne_zero hx_pos.ne' (pow_ne_zero 2 ht_pos.ne')
    exact continuousOn_const.div (continuousOn_pow 2) fun t ht ↦
      pow_ne_zero 2 (by linarith [ht.1])
  have hpos_mid : 0 < f (1 / 2) := by
    dsimp only [f]
    have harg : 1 < x / (1 / 2 : ℝ) ^ 2 := by
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_div_eq_mul_div, div_one]
      linarith
    exact div_pos (Real.log_pos harg) (by linarith)
  have hright : 0 < ∫ t in (1 / 2 : ℝ)..1, f t :=
    intervalIntegral.integral_pos (by norm_num) hcont_right
      (fun t ht ↦ hnonneg t ⟨by linarith [ht.1], ht.2⟩) ⟨1 / 2, by norm_num, hpos_mid⟩
  have hmid : (1 / 2 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    norm_num
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (Set.uIcc_subset_uIcc_left hmid))
    (hf_int.mono_set (Set.uIcc_subset_uIcc_right hmid))
  change (∫ t in (0 : ℝ)..(1 / 2), f t) + (∫ t in (1 / 2 : ℝ)..1, f t) =
    ∫ t in (0 : ℝ)..1, f t at hsplit
  linarith

/-- Positivity of the Rokhlin entropy $h(T_x)$ for $x \ge 1$. -/
theorem forwardEntropy_pos {x : ℝ} (hx : 1 ≤ x) : 0 < forwardEntropy x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [forwardEntropy_eq_integral_div hx_pos]
  have hlog : 0 < Real.log ((x + 1) / x) :=
    Real.log_pos ((one_lt_div hx_pos).mpr (by linarith))
  exact mul_pos (one_div_pos.mpr hlog) (integral_log_div_sq_div_add_pos hx)

/-- Exact evaluation at $y = 2$: $\mathrm{Li}_2(2) = -\pi^2 / 4$. -/
theorem paperLi2_two : paperLi2 2 = -Real.pi ^ 2 / 4 := by
  have h := paperLi2_add_one_eq_re_polylog zero_le_one
  rw [show (1 + 1 : ℝ) = 2 by norm_num, Complex.ofReal_one,
    TauCeti.Polylog.polylog_two_neg_one] at h
  have hre : (-(Real.pi ^ 2 / 12 : ℂ)).re = -Real.pi ^ 2 / 12 := by
    rw [show -(Real.pi ^ 2 / 12 : ℂ) = ((-Real.pi ^ 2 / 12 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [hre] at h
  linarith

/-- Explicit counterexample at $x = 1$ refuting the printed $\pi^2 / 3$ coefficient in
Proposition 2.1(2) (`FirstDraft.tex:305`, Erratum #1): for the classical Gauss map ($x = 1$),
the printed formula yields $-\pi^2 / (6 \log 2) < 0$, whereas the true Rokhlin entropy is
$\pi^2 / (6 \log 2) > 0$. -/
theorem printed_entropy_formula_false_at_one :
    paperLi2 (1 + 1) = -Real.pi ^ 2 / 4 ∧
    ((Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
      Real.log ((1 + 1) / 1)) = -(Real.pi ^ 2 / (6 * Real.log 2)) ∧
    ((Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
      Real.log ((1 + 1) / 1)) < 0 ∧
    ((2 * Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
      Real.log ((1 + 1) / 1)) = Real.pi ^ 2 / (6 * Real.log 2) ∧
    ((Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
      Real.log ((1 + 1) / 1)) ≠
    (1 / Real.log ((1 + 1) / 1)) * ∫ t in (0 : ℝ)..1, Real.log (1 / t ^ 2) / (1 + t) := by
  have h2 : paperLi2 (1 + 1) = -Real.pi ^ 2 / 4 := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    exact paperLi2_two
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hprinted :
      ((Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
        Real.log ((1 + 1) / 1)) = -(Real.pi ^ 2 / (6 * Real.log 2)) := by
    rw [h2, Real.log_one, mul_zero, add_zero, show ((1 + 1 : ℝ) / 1) = 2 by norm_num]
    field_simp [hlog2_pos.ne']
    ring
  have hneg :
      ((Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
        Real.log ((1 + 1) / 1)) < 0 := by
    rw [hprinted]
    exact neg_lt_zero.mpr (div_pos hpi2_pos (by positivity))
  have htrue :
      ((2 * Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
        Real.log ((1 + 1) / 1)) = Real.pi ^ 2 / (6 * Real.log 2) := by
    rw [h2, Real.log_one, mul_zero, add_zero, show ((1 + 1 : ℝ) / 1) = 2 by norm_num]
    field_simp [hlog2_pos.ne']
    ring
  have hne :
      ((Real.pi ^ 2 / 3 + 2 * paperLi2 (1 + 1) + Real.log (1 + 1) * Real.log 1) /
        Real.log ((1 + 1) / 1)) ≠
      (1 / Real.log ((1 + 1) / 1)) * ∫ t in (0 : ℝ)..1, Real.log (1 / t ^ 2) / (1 + t) := by
    rw [← forwardEntropy_eq_integral_div zero_lt_one, forwardEntropy_apply, one_div_mul_eq_div,
      hprinted, htrue]
    have hpos : 0 < Real.pi ^ 2 / (6 * Real.log 2) := div_pos hpi2_pos (by positivity)
    linarith
  exact ⟨h2, hprinted, hneg, htrue, hne⟩

end Papers.arxiv_2512_11595
