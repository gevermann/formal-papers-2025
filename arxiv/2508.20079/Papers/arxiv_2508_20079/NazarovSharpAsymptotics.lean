module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Caleb Pascale, "On the
   Maximal Gaussian Perimeter of Convex Sets, Revisited", arXiv:2508.20079v1,
   https://arxiv.org/abs/2508.20079v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20079.GaussianTails
public import Papers.arxiv_2508_20079.NazarovAsymptotics
public import Papers.arxiv_2508_20079.SphericalCap

import PaperLib.Probability.Distributions.ChiSquaredLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Sharp `e^{-5/4}` Asymptotic Lower Bound for Nazarov's Polytope

This module proves the sharp `e^{-5/4}` lower bound (`eq:broadsheet`) from Subsection 3.2 of
Nadimpalli and Pascale (*On the Maximal Gaussian Perimeter of Convex Sets, Revisited*,
`arXiv:2508.20079`) unconditionally under standard Lean axioms:

1. **Sharp FTC spherical cap bound** (`uniformSphereMeasure_inner_gt_le_sharp` and
   `uniformSphereMeasure_inner_le_ge_sharp`): for `n ≥ 3` and `0 < r ≤ ‖x‖`,
   `Pr_{v ~ S^{n-1}}[⟪x, v⟫ ≤ r] ≥ 1 - τ_n · (‖x‖ / (r (n - 1))) · (1 - r^2 / ‖x‖^2)^{(n-1)/2}`.
2. **Sharp halfspace count** (`nazarovSharpS`):
   `s_n = ⌊(17/20) √(2π) r_n exp(√n / 2 + 1/4)⌋` for `r_n = n^{1/4}`.
3. **Unconditional sharp lower bound** (`eventually_nazarovExpectedInfluenceRHS_sharp_ge`):
   eventually `e^{-5/4} √n ≤ nazarovExpectedInfluenceRHS n (nazarovSharpS n) (nazarovRadius n)`,
   via uniform log-asymptotics on `|(‖x‖^2 - n) / (2√n)| ≤ 2`, the chi-squared central limit
   theorem, and a certified 14-interval lower bound on the Gaussian limit integral.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction InnerProductSpace NNReal Topology

namespace Papers.arxiv_2508_20079

/-! ### 1. Sharp FTC Spherical Cap Bound -/

/-- Sharp FTC upper tail bound for spherical caps: for `n ≥ 3` and `0 < r ≤ ‖x‖`,
`Pr_{v ~ S^{n-1}}[r < ⟪x, v⟫] ≤ τ_n · (‖x‖ / (r (n - 1))) · (1 - r^2 / ‖x‖^2)^{(n - 1) / 2}`. -/
theorem uniformSphereMeasure_inner_gt_le_sharp {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hxr : r ≤ ‖x‖) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        r < inner ℝ x (v : EuclideanSpace ℝ (Fin n))} ≤
      sphereCapNormConst n * (‖x‖ / (r * ((n : ℝ) - 1))) *
        (1 - r ^ 2 / ‖x‖ ^ 2) ^ (((n : ℝ) - 1) / 2) := by
  have hx_pos : 0 < ‖x‖ := hr.trans_le hxr
  have hx : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp_nonneg : 0 ≤ ((n : ℝ) - 3) / 2 := by linarith
  have hp1_ge1 : (1 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by linarith
  have hp1_pos : 0 < ((n : ℝ) - 1) / 2 := by linarith
  set u : ℝ := r / ‖x‖
  have hu_pos : 0 < u := div_pos hr hx_pos
  have hu_le1 : u ≤ 1 := (div_le_one hx_pos).mpr hxr
  have htau_nonneg : 0 ≤ sphereCapNormConst n := (sphereCapNormConst_pos (by omega)).le
  rw [uniformSphereMeasure_inner_gt_eq (by omega) hx hr.le, min_eq_left hu_le1]
  let f : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)
  let g : ℝ → ℝ := fun z ↦ u⁻¹ * (z * f z)
  let F : ℝ → ℝ := fun z ↦ -((1 - z ^ 2) ^ (((n : ℝ) - 1) / 2)) / ((n : ℝ) - 1)
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hp_nonneg
  have hg_cont : Continuous g := continuous_const.mul (continuous_id.mul hf_cont)
  have hderiv : ∀ z ∈ uIcc u (1 : ℝ), HasDerivAt F (z * f z) z := by
    intro z _
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
      convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z) using 1
      ring
    have hrpow :
        HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2))
          ((((n : ℝ) - 1) / 2) * (1 - z ^ 2) ^ (((n : ℝ) - 1) / 2 - 1) * (-2 * z)) z :=
      (Real.hasDerivAt_rpow_const (Or.inr hp1_ge1)).comp z hbase
    have hneg_div :
        HasDerivAt F
          (-((((n : ℝ) - 1) / 2) * (1 - z ^ 2) ^ (((n : ℝ) - 1) / 2 - 1) * (-2 * z)) /
            ((n : ℝ) - 1)) z :=
      hrpow.neg.div_const ((n : ℝ) - 1)
    refine hneg_div.congr_deriv ?_
    have hexp : (((n : ℝ) - 1) / 2 - 1) = ((n : ℝ) - 3) / 2 := by ring
    rw [hexp]
    dsimp [f]
    field_simp [hn1_pos.ne']
  have hint_f : IntervalIntegrable f volume u 1 := hf_cont.intervalIntegrable u 1
  have hint_zf : IntervalIntegrable (fun z ↦ z * f z) volume u 1 :=
    (continuous_id.mul hf_cont).intervalIntegrable u 1
  have hint_g : IntervalIntegrable g volume u 1 := hg_cont.intervalIntegrable u 1
  have hftc : ∫ z in u..(1 : ℝ), z * f z = F 1 - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_zf
  have hF1 : F 1 = 0 := by
    simp only [F, one_pow, sub_self, Real.zero_rpow hp1_pos.ne', neg_zero, zero_div]
  have hmono : ∫ z in u..(1 : ℝ), f z ≤ ∫ z in u..(1 : ℝ), g z := by
    refine intervalIntegral.integral_mono_on hu_le1 hint_f hint_g fun z hz ↦ ?_
    have h1_le : 1 ≤ u⁻¹ * z := by
      rw [inv_mul_eq_div, one_le_div hu_pos]
      exact hz.1
    have hf_nonneg : 0 ≤ f z := Real.rpow_nonneg (by nlinarith [hz.1, hz.2, hu_pos]) _
    calc f z = 1 * f z := (one_mul _).symm
      _ ≤ (u⁻¹ * z) * f z := mul_le_mul_of_nonneg_right h1_le hf_nonneg
      _ = g z := by dsimp [g]; ring
  have hg_val :
      ∫ z in u..(1 : ℝ), g z =
        (‖x‖ / (r * ((n : ℝ) - 1))) * (1 - r ^ 2 / ‖x‖ ^ 2) ^ (((n : ℝ) - 1) / 2) := by
    have hpull : ∫ z in u..(1 : ℝ), g z = u⁻¹ * ∫ z in u..(1 : ℝ), z * f z := by
      dsimp [g]; rw [intervalIntegral.integral_const_mul]
    rw [hpull, hftc, hF1, zero_sub]
    have hF_neg : -F u = (1 - u ^ 2) ^ (((n : ℝ) - 1) / 2) / ((n : ℝ) - 1) := by
      dsimp [F]; ring
    rw [hF_neg]
    simp only [u, div_pow]
    field_simp [hr.ne', hx_pos.ne', hn1_pos.ne']
  calc sphereCapNormConst n * ∫ z in u..(1 : ℝ), f z
      ≤ sphereCapNormConst n * ∫ z in u..(1 : ℝ), g z :=
        mul_le_mul_of_nonneg_left hmono htau_nonneg
    _ = sphereCapNormConst n * (‖x‖ / (r * ((n : ℝ) - 1))) *
          (1 - r ^ 2 / ‖x‖ ^ 2) ^ (((n : ℝ) - 1) / 2) := by
        rw [hg_val, mul_assoc]

/-- Sharp FTC lower bound for spherical caps: for `n ≥ 3` and `0 < r ≤ ‖x‖`,
`1 - τ_n · (‖x‖ / (r (n - 1))) · (1 - r^2 / ‖x‖^2)^{(n - 1) / 2} ≤ Pr_{v ~ S^{n-1}}[⟪x, v⟫ ≤ r]`.
-/
theorem uniformSphereMeasure_inner_le_ge_sharp {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hxr : r ≤ ‖x‖) :
    1 - sphereCapNormConst n * (‖x‖ / (r * ((n : ℝ) - 1))) *
        (1 - r ^ 2 / ‖x‖ ^ 2) ^ (((n : ℝ) - 1) / 2) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hmeas_le : MeasurableSet
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} :=
    isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
  have hcompl :
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        r < inner ℝ x (v : EuclideanSpace ℝ (Fin n))} =
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}ᶜ := by
    ext v; simp
  have hgt := uniformSphereMeasure_inner_gt_le_sharp hn hr hxr
  have hcompl_add :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} +
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmeas_le.compl, union_compl_self, probReal_univ]
  rw [hcompl] at hgt
  linarith

/-! ### 2. Sharp Halfspace Count and Uniform Shell Asymptotics -/

/-- Sharp halfspace count `s_n = ⌊(17/20) · √(2π) · r_n · exp(√n / 2 + 1/4)⌋`, achieving expected
total convex influence at least `e^{-5/4} √n`. -/
def nazarovSharpS (n : ℕ) : ℕ :=
  Nat.floor ((17 / 20 : ℝ) * Real.sqrt (2 * Real.pi) * nazarovRadius n *
    Real.exp (Real.sqrt n / 2 + 1 / 4))

/-- Definitional unfolding lemma for `nazarovSharpS`. -/
theorem nazarovSharpS_def :
    nazarovSharpS = fun n : ℕ ↦
      Nat.floor ((17 / 20 : ℝ) * Real.sqrt (2 * Real.pi) * nazarovRadius n *
        Real.exp (Real.sqrt n / 2 + 1 / 4)) := by
  delta nazarovSharpS; rfl

/-- Evaluation formula for `nazarovSharpS`. -/
@[simp] theorem nazarovSharpS_apply (n : ℕ) :
    nazarovSharpS n =
      Nat.floor ((17 / 20 : ℝ) * Real.sqrt (2 * Real.pi) * nazarovRadius n *
        Real.exp (Real.sqrt n / 2 + 1 / 4)) := by
  delta nazarovSharpS; rfl

private def nazarovSharpSIdeal (n : ℕ) : ℝ :=
  (17 / 20 : ℝ) * Real.sqrt (2 * Real.pi) * nazarovRadius n *
    Real.exp (Real.sqrt n / 2 + 1 / 4)

private lemma tendsto_nazarovSharpSIdeal_atTop :
    Tendsto nazarovSharpSIdeal atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.sqrt n / 2 + 1 / 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((hsqrt.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds)
  have hr_ge1 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ nazarovRadius n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [nazarovRadius_apply]
    exact Real.one_le_rpow hn1 (by norm_num)
  have hpref : 0 < (17 / 20 : ℝ) * Real.sqrt (2 * Real.pi) := by positivity
  refine tendsto_atTop_mono' atTop ?_ (hexp.const_mul_atTop hpref)
  filter_upwards [hr_ge1] with n hn
  dsimp [nazarovSharpSIdeal]
  have he : 0 ≤ Real.exp (Real.sqrt n / 2 + 1 / 4) := (Real.exp_pos _).le
  calc (17 / 20 : ℝ) * Real.sqrt (2 * Real.pi) * Real.exp (Real.sqrt n / 2 + 1 / 4)
      = ((17 / 20 : ℝ) * Real.sqrt (2 * Real.pi)) * 1 *
          Real.exp (Real.sqrt n / 2 + 1 / 4) := by ring
    _ ≤ ((17 / 20 : ℝ) * Real.sqrt (2 * Real.pi)) * nazarovRadius n *
          Real.exp (Real.sqrt n / 2 + 1 / 4) := by gcongr

/-- `nazarovSharpS n → ∞` as `n → ∞`. -/
theorem tendsto_nazarovSharpS_atTop : Tendsto nazarovSharpS atTop atTop := by
  have hdef : nazarovSharpS = fun n : ℕ ↦ Nat.floor (nazarovSharpSIdeal n) := by
    ext n; simp [nazarovSharpS_apply, nazarovSharpSIdeal]
  rw [hdef]
  exact tendsto_nat_floor_atTop.comp tendsto_nazarovSharpSIdeal_atTop

/-- Eventually `1 ≤ nazarovSharpS n`. -/
theorem eventually_nazarovSharpS_pos :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ nazarovSharpS n :=
  tendsto_nazarovSharpS_atTop.eventually_ge_atTop 1

private lemma log_one_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Real.log (1 - a) ≤ -a - a ^ 2 / 2 := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2
  let f' : ℝ → ℝ := fun x ↦ -(x ^ 2 / (1 - x))
  have hderiv : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f (f' x) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).congr_deriv (by ring)
    exact ((hd_log.fun_add (hasDerivAt_id x)).fun_add h2).congr_deriv
      (by dsimp [f']; field_simp [h1x.ne']; ring)
  have hanti : AntitoneOn f (Icc (0 : ℝ) a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hmem : x ∈ Icc (0 : ℝ) a := interior_subset hx
    rw [(hderiv x hmem).deriv]
    have h1x : 0 < 1 - x := by linarith [hmem.2]
    dsimp [f']
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) h1x.le)
  have h0a := hanti ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  dsimp [f] at h0a; simp at h0a; linarith

private def sharpW (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖x‖ ^ 2 - (n : ℝ)) / (2 * Real.sqrt n)

private lemma sharp_norm_sq_eq {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = Real.sqrt n * (Real.sqrt n + 2 * sharpW n x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  dsimp [sharpW]
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  field_simp [hsn_ne]
  nlinarith [hsq]

private lemma sharp_log_one_sub_lower_bound {n : ℕ} (hn : 64 ≤ n) {w : ℝ} (hw : |w| ≤ 2) :
    -Real.sqrt n / 2 - 1 / 4 + w - 25 / Real.sqrt n ≤
      (((n : ℝ) - 3) / 2) * Real.log (1 - 1 / (Real.sqrt n + 2 * w)) := by
  have hn_real : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsn_ge8 : (8 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsn_ne : Real.sqrt n ≠ 0 := by linarith
  have hw_le : -2 ≤ w ∧ w ≤ 2 := abs_le.mp hw
  have hden_ge : Real.sqrt n / 2 ≤ Real.sqrt n + 2 * w := by linarith
  have hden_pos : 0 < Real.sqrt n + 2 * w := by linarith
  set u : ℝ := 1 / (Real.sqrt n + 2 * w)
  have hu0 : 0 ≤ u := by positivity
  have hu_half : u ≤ 1 / 2 := by rw [one_div_le hden_pos (by norm_num)]; linarith
  have hlog := mul_le_mul_of_nonneg_left (log_one_sub_ge hu0 hu_half)
    (by linarith : 0 ≤ ((n : ℝ) - 3) / 2)
  have hsn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hid1 :
      -(((n : ℝ) - 3) / 2) * u =
        -Real.sqrt n / 2 + w + (3 - 4 * w ^ 2) / (2 * (Real.sqrt n + 2 * w)) := by
    dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsn_sq]
  have hid2 :
      -(((n : ℝ) - 3) / 2) * (u ^ 2 / 2) =
        -(1 : ℝ) / 4 + (4 * w * Real.sqrt n + 4 * w ^ 2 + 3) /
          (4 * (Real.sqrt n + 2 * w) ^ 2) := by
    dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsn_sq]
  have hw_sq : w ^ 2 ≤ 4 := by nlinarith [hw_le.1, hw_le.2]
  have h_e1 : -(13 : ℝ) / Real.sqrt n ≤ (3 - 4 * w ^ 2) / (2 * (Real.sqrt n + 2 * w)) := by
    have h1 : -(13 : ℝ) / (2 * (Real.sqrt n + 2 * w)) ≤
        (3 - 4 * w ^ 2) / (2 * (Real.sqrt n + 2 * w)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : -(13 : ℝ) / Real.sqrt n ≤ -(13 : ℝ) / (2 * (Real.sqrt n + 2 * w)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact h2.trans h1
  have h_e2 : -(8 : ℝ) / Real.sqrt n ≤
      (4 * w * Real.sqrt n + 4 * w ^ 2 + 3) / (4 * (Real.sqrt n + 2 * w) ^ 2) := by
    have hnum : -(8 : ℝ) * Real.sqrt n ≤ 4 * w * Real.sqrt n + 4 * w ^ 2 + 3 := by
      nlinarith [sq_nonneg w]
    have hden_sq : (n : ℝ) ≤ 4 * (Real.sqrt n + 2 * w) ^ 2 := by nlinarith [hsn_sq]
    have h1 : (-(8 : ℝ) * Real.sqrt n) / (4 * (Real.sqrt n + 2 * w) ^ 2) ≤
        (4 * w * Real.sqrt n + 4 * w ^ 2 + 3) / (4 * (Real.sqrt n + 2 * w) ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have heq : -(8 : ℝ) / Real.sqrt n = -(8 * Real.sqrt n) / (n : ℝ) := by
      rw [div_eq_div_iff hsn_ne hn_pos.ne']
      nlinarith [hsn_sq]
    have h2 : -(8 * Real.sqrt n) / (n : ℝ) ≤
        (-(8 * Real.sqrt n)) / (4 * (Real.sqrt n + 2 * w) ^ 2) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hn_pos hden_sq
    have h1' : -(8 * Real.sqrt n) / (4 * (Real.sqrt n + 2 * w) ^ 2) ≤
        (4 * w * Real.sqrt n + 4 * w ^ 2 + 3) / (4 * (Real.sqrt n + 2 * w) ^ 2) := by
      simpa [neg_mul] using h1
    exact heq.trans_le (h2.trans h1')
  have h_e3 : -(4 : ℝ) / Real.sqrt n ≤ -((((n : ℝ) - 3) / 2) * u ^ 3) := by
    have hden_cub : (n : ℝ) * Real.sqrt n / 8 ≤ (Real.sqrt n + 2 * w) ^ 3 := by
      have h1 : (Real.sqrt n / 2) ^ 3 ≤ (Real.sqrt n + 2 * w) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hden_ge 3
      calc (n : ℝ) * Real.sqrt n / 8 = (Real.sqrt n / 2) ^ 3 := by
            rw [div_pow, show (Real.sqrt n) ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n by ring,
              hsn_sq]; norm_num
        _ ≤ (Real.sqrt n + 2 * w) ^ 3 := h1
    have hle : (((n : ℝ) - 3) / 2) * u ^ 3 ≤ 4 / Real.sqrt n := by
      dsimp [u]
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      have h1 : ((n : ℝ) - 3) / 2 / (Real.sqrt n + 2 * w) ^ 3 ≤
          ((n : ℝ) / 2) / ((n : ℝ) * Real.sqrt n / 8) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden_cub
      have heq : ((n : ℝ) / 2) / ((n : ℝ) * Real.sqrt n / 8) = 4 / Real.sqrt n := by
        field_simp [hn_pos.ne', hsn_ne]; ring
      exact h1.trans_eq heq
    linarith [show -(4 : ℝ) / Real.sqrt n = -(4 / Real.sqrt n) from neg_div _ _]
  calc -Real.sqrt n / 2 - 1 / 4 + w - 25 / Real.sqrt n
      = (-Real.sqrt n / 2 + w + -(13 : ℝ) / Real.sqrt n) +
          (-(1 : ℝ) / 4 + -(8 : ℝ) / Real.sqrt n) + (-(4 : ℝ) / Real.sqrt n) := by ring
    _ ≤ (-Real.sqrt n / 2 + w + (3 - 4 * w ^ 2) / (2 * (Real.sqrt n + 2 * w))) +
          (-(1 : ℝ) / 4 + (4 * w * Real.sqrt n + 4 * w ^ 2 + 3) /
            (4 * (Real.sqrt n + 2 * w) ^ 2)) +
          (-((((n : ℝ) - 3) / 2) * u ^ 3)) :=
        add_le_add (add_le_add (add_le_add le_rfl h_e1) (add_le_add le_rfl h_e2)) h_e3
    _ = (((n : ℝ) - 3) / 2) * (-u - u ^ 2 / 2 - u ^ 3) := by rw [← hid1, ← hid2]; ring
    _ ≤ (((n : ℝ) - 3) / 2) * Real.log (1 - u) := hlog

private lemma sharp_log_one_sub_upper_bound {n : ℕ} (hn : 64 ≤ n) {w : ℝ} (hw : |w| ≤ 2) :
    (((n : ℝ) - 1) / 2) * Real.log (1 - 1 / (Real.sqrt n + 2 * w)) ≤
      -Real.sqrt n / 2 - 1 / 4 + w + 12 / Real.sqrt n := by
  have hn_real : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsn_ge8 : (8 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsn_ne : Real.sqrt n ≠ 0 := by linarith
  have hw_le : -2 ≤ w ∧ w ≤ 2 := abs_le.mp hw
  have hden_pos : 0 < Real.sqrt n + 2 * w := by linarith
  set u : ℝ := 1 / (Real.sqrt n + 2 * w)
  have hu0 : 0 ≤ u := by positivity
  have hu_lt1 : u < 1 := by rw [one_div_lt hden_pos zero_lt_one]; linarith
  have hlog := mul_le_mul_of_nonneg_left (log_one_sub_le hu0 hu_lt1)
    (by linarith : 0 ≤ ((n : ℝ) - 1) / 2)
  have hsn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hid1 :
      -(((n : ℝ) - 1) / 2) * u =
        -Real.sqrt n / 2 + w + (1 - 4 * w ^ 2) / (2 * (Real.sqrt n + 2 * w)) := by
    dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsn_sq]
  have hid2 :
      -(((n : ℝ) - 1) / 2) * (u ^ 2 / 2) =
        -(1 : ℝ) / 4 + (4 * w * Real.sqrt n + 4 * w ^ 2 + 1) /
          (4 * (Real.sqrt n + 2 * w) ^ 2) := by
    dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsn_sq]
  have h_e1 : (1 - 4 * w ^ 2) / (2 * (Real.sqrt n + 2 * w)) ≤ 1 / Real.sqrt n := by
    have h1 : (1 - 4 * w ^ 2) / (2 * (Real.sqrt n + 2 * w)) ≤ 1 / (2 * (Real.sqrt n + 2 * w)) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg w]) (by positivity)
    have h2 : 1 / (2 * (Real.sqrt n + 2 * w)) ≤ 1 / Real.sqrt n :=
      div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    exact h1.trans h2
  have h_e2 :
      (4 * w * Real.sqrt n + 4 * w ^ 2 + 1) / (4 * (Real.sqrt n + 2 * w) ^ 2) ≤
        11 / Real.sqrt n := by
    have hw_sq : w ^ 2 ≤ 4 := by nlinarith [hw_le.1, hw_le.2]
    have hnum : 4 * w * Real.sqrt n + 4 * w ^ 2 + 1 ≤ 11 * Real.sqrt n := by nlinarith
    have hden_sq : (n : ℝ) ≤ 4 * (Real.sqrt n + 2 * w) ^ 2 := by nlinarith [hsn_sq]
    have h1 : (4 * w * Real.sqrt n + 4 * w ^ 2 + 1) / (4 * (Real.sqrt n + 2 * w) ^ 2) ≤
        (11 * Real.sqrt n) / (4 * (Real.sqrt n + 2 * w) ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hle : (11 * Real.sqrt n) / (4 * (Real.sqrt n + 2 * w) ^ 2) ≤
        (11 * Real.sqrt n) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos hden_sq
    have heq : (11 * Real.sqrt n) / (n : ℝ) = 11 / Real.sqrt n := by
      rw [div_eq_div_iff hn_pos.ne' hsn_ne]
      nlinarith [hsn_sq]
    exact h1.trans (hle.trans_eq heq)
  have hsum :
      (((n : ℝ) - 1) / 2) * (-u - u ^ 2 / 2) =
        (-(((n : ℝ) - 1) / 2) * u) + (-(((n : ℝ) - 1) / 2) * (u ^ 2 / 2)) := by ring
  rw [hsum, hid1, hid2] at hlog
  linarith [show (1 : ℝ) / Real.sqrt n + 11 / Real.sqrt n = 12 / Real.sqrt n by ring]

private lemma eventually_nazarovInfluenceIntegrand_sharp_uniform_ge :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) ≤ 1 - δ n ∧
        ∀ x : EuclideanSpace ℝ (Fin n), |sharpW n x| ≤ 2 →
          (1 - δ n) *
              ((17 / 20 : ℝ) * Real.exp (sharpW n x - (17 / 20 : ℝ) * Real.exp (sharpW n x))) ≤
            nazarovInfluenceIntegrand n (nazarovSharpS n) (nazarovRadius n) x / Real.sqrt n := by
  let α : ℝ := 17 / 20
  let cFront : ℕ → ℝ := fun n ↦
    ((nazarovSharpS n : ℝ) / nazarovSharpSIdeal n) *
      Real.sqrt (1 - 2 / (n : ℝ)) *
      Real.sqrt (1 / (1 + 4 / Real.sqrt n)) *
      Real.exp (-25 / Real.sqrt n)
  let mMult : ℕ → ℝ := fun n ↦
    ((n : ℝ) / ((n : ℝ) - 1)) *
      Real.sqrt (1 + 4 / Real.sqrt n) *
      Real.exp (12 / Real.sqrt n)
  let cPow : ℕ → ℝ := fun n ↦
    Real.exp (-(mMult n - 1) * (α * Real.exp 2)) *
      (1 - (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 / (nazarovSharpS n : ℝ))
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmMult : Tendsto mMult atTop (𝓝 1) := by
    have hn_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have heq : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / ((n : ℝ) - 1) = (1 - 1 / (n : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv_n
      exact (by simpa using hsub.inv₀ (by norm_num : (1 - 0 : ℝ) ≠ 0))
    have hsqrt3 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 4 / Real.sqrt n)) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ 1 + 4 / Real.sqrt n) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt)
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp harg
      simpa [Function.comp_def] using h
    have hexp2 : Tendsto (fun n : ℕ ↦ Real.exp (12 / Real.sqrt n)) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ (12 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt
      have h := Real.continuous_exp.continuousAt.tendsto.comp harg
      simpa [Function.comp_def] using h
    simpa [mMult] using (hn_div.mul hsqrt3).mul hexp2
  have hnum_lim : Tendsto (fun n ↦ (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1) atTop
      (𝓝 ((1 * (α * Real.exp 2)) ^ 2 * Real.exp 1)) :=
    ((hmMult.mul_const _).pow 2).mul_const _
  have hs_real : Tendsto (fun n : ℕ ↦ (nazarovSharpS n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nazarovSharpS_atTop
  have hdiv_lim : Tendsto
      (fun n ↦ (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 / (nazarovSharpS n : ℝ))
      atTop (𝓝 0) :=
    hnum_lim.div_atTop hs_real
  refine ⟨fun n ↦ 1 - cFront n * cPow n, ?_, ?_⟩
  · have hratio :
        Tendsto (fun n : ℕ ↦ (nazarovSharpS n : ℝ) / nazarovSharpSIdeal n) atTop (𝓝 1) := by
      have hsand : Tendsto (fun n : ℕ ↦ 1 - 1 / nazarovSharpSIdeal n) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_nazarovSharpSIdeal_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsand)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [tendsto_nazarovSharpSIdeal_atTop.eventually_gt_atTop 0] with n hS
        have hfl := Nat.sub_one_lt_floor (nazarovSharpSIdeal n)
        have hs_eq : (nazarovSharpS n : ℝ) = (Nat.floor (nazarovSharpSIdeal n) : ℝ) := by
          simp [nazarovSharpS_apply, nazarovSharpSIdeal]
        rw [hs_eq, show 1 - (nazarovSharpSIdeal n)⁻¹ =
            (nazarovSharpSIdeal n - 1) / nazarovSharpSIdeal n by field_simp [hS.ne']]
        exact div_le_div_of_nonneg_right hfl.le hS.le
      · filter_upwards [tendsto_nazarovSharpSIdeal_atTop.eventually_gt_atTop 0] with n hS
        have hs_eq : (nazarovSharpS n : ℝ) = (Nat.floor (nazarovSharpSIdeal n) : ℝ) := by
          simp [nazarovSharpS_apply, nazarovSharpSIdeal]
        rw [hs_eq, div_le_one hS]
        exact Nat.floor_le hS.le
    have hsqrt1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - 2 / (n : ℝ))) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp harg
    have hsqrt2 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (1 + 4 / Real.sqrt n))) atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ ↦ 1 + 4 / Real.sqrt n) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt)
      have harg : Tendsto (fun n : ℕ ↦ 1 / (1 + 4 / Real.sqrt n)) atTop (𝓝 (1 / (1 + 0))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp harg
    have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (-25 / Real.sqrt n)) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ (-25 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
    have hfront : Tendsto cFront atTop (𝓝 1) := by
      simpa [cFront] using ((hratio.mul hsqrt1).mul hsqrt2).mul hexp1
    have hcp1 : Tendsto (fun n ↦ Real.exp (-(mMult n - 1) * (α * Real.exp 2))) atTop (𝓝 1) := by
      have harg : Tendsto (fun n ↦ -(mMult n - 1) * (α * Real.exp 2)) atTop (𝓝 0) := by
        have h := ((hmMult.sub (tendsto_const_nhds (x := (1 : ℝ)))).neg).mul_const (α * Real.exp 2)
        simpa using h
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
    have hcp2 :
        Tendsto (fun n ↦ 1 - (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 / (nazarovSharpS n : ℝ))
          atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_lim
    have hpow : Tendsto cPow atTop (𝓝 1) := by simpa [cPow] using hcp1.mul hcp2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hfront.mul hpow)
  · have hsmall :
        ∀ᶠ n : ℕ in Filter.atTop,
          (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 / (nazarovSharpS n : ℝ) ≤ 1 :=
      (hdiv_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop 64, eventually_nazarovSharpS_pos,
      tendsto_nazarovSharpSIdeal_atTop.eventually_gt_atTop 0, hsmall] with
      n hn hs_pos hS_pos hsmall_n
    have hn_real : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hcFront_nonneg : 0 ≤ cFront n := by dsimp [cFront]; positivity
    have hmMult_ge1 : 1 ≤ mMult n := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := (one_le_div (by linarith)).mpr (by linarith)
      have h2 : (1 : ℝ) ≤ Real.sqrt (1 + 4 / Real.sqrt n) :=
        Real.sqrt_one.symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ 4 / Real.sqrt n by positivity]))
      have h3 : (1 : ℝ) ≤ Real.exp (12 / Real.sqrt n) := Real.one_le_exp (by positivity)
      dsimp [mMult]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hcPow_nonneg : 0 ≤ cPow n := by
      dsimp [cPow]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
    refine ⟨by simp only [sub_sub_cancel]; exact mul_nonneg hcFront_nonneg hcPow_nonneg, ?_⟩
    simp only [sub_sub_cancel]
    intro x hw_abs
    set w : ℝ := sharpW n x
    have hw_le : -2 ≤ w ∧ w ≤ 2 := abs_le.mp hw_abs
    have hsn_ge8 : (8 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by linarith)
    have hden_pos : 0 < Real.sqrt n + 2 * w := by linarith
    have hx_sq : ‖x‖ ^ 2 = Real.sqrt n * (Real.sqrt n + 2 * w) := sharp_norm_sq_eq (by omega) x
    have hx_pos : 0 < ‖x‖ := by
      have : 0 < ‖x‖ ^ 2 := by rw [hx_sq]; positivity
      exact norm_pos_iff.mpr fun hx0 ↦ by simp [hx0] at this
    set r : ℝ := nazarovRadius n
    have hr_pos : 0 < r := nazarovRadius_pos (by omega)
    have hr_sq : r ^ 2 = Real.sqrt n := nazarovRadius_sq n
    have hr_le_x : r ≤ ‖x‖ := by
      have hsq_le : r ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hr_sq, hx_sq]; exact le_mul_of_one_le_right hsn_pos.le (by linarith)
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg x) hsq_le
    set u : ℝ := 1 / (Real.sqrt n + 2 * w)
    have hu_eq : r ^ 2 / ‖x‖ ^ 2 = u := by
      rw [hr_sq, hx_sq]; dsimp [u]; field_simp [hsn_pos.ne', hden_pos.ne']
    have hu_pos : 0 < u := by positivity
    have h1u_pos : 0 < 1 - u := by
      have : u < 1 := by dsimp [u]; rw [one_div_lt hden_pos zero_lt_one]; linarith
      linarith
    have hx_sq_le : ‖x‖ ^ 2 ≤ (n : ℝ) * (1 + 4 / Real.sqrt n) := by
      rw [hx_sq]
      have hsn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have h1 : Real.sqrt n + 2 * w ≤ Real.sqrt n * (1 + 4 / Real.sqrt n) := by
        have : Real.sqrt n * (1 + 4 / Real.sqrt n) = Real.sqrt n + 4 := by
          field_simp [hsn_pos.ne']
        linarith
      calc Real.sqrt n * (Real.sqrt n + 2 * w)
          ≤ Real.sqrt n * (Real.sqrt n * (1 + 4 / Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left h1 hsn_pos.le
        _ = (n : ℝ) * (1 + 4 / Real.sqrt n) := by nlinarith [hsn_sq]
    have hx_le : ‖x‖ ≤ Real.sqrt n * Real.sqrt (1 + 4 / Real.sqrt n) := by
      rw [← Real.sqrt_mul hn_pos.le]
      exact (Real.sqrt_sq (norm_nonneg x)).symm.le.trans (Real.sqrt_le_sqrt hx_sq_le)
    have hsqrt_div_x : Real.sqrt (1 / (1 + 4 / Real.sqrt n)) ≤ Real.sqrt n / ‖x‖ := by
      have h1 : Real.sqrt n / ‖x‖ = Real.sqrt ((n : ℝ) / ‖x‖ ^ 2) := by
        rw [Real.sqrt_div hn_pos.le, Real.sqrt_sq (norm_nonneg x)]
      rw [h1]
      exact Real.sqrt_le_sqrt (by
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hx_pos), one_mul]; exact hx_sq_le)
    have htau_pos : 0 < sphereCapNormConst n := sphereCapNormConst_pos (by omega)
    have htau_ge : Real.sqrt (1 - 2 / (n : ℝ)) ≤ sphereCapNormConst n * Real.sqrt (2 * Real.pi) /
        Real.sqrt n := by
      have h1 := sqrt_sub_two_div_two_pi_le_sphereCapNormConst (by omega : 3 ≤ n)
      have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have h2 : Real.sqrt ((n : ℝ) - 2) ≤ sphereCapNormConst n * Real.sqrt (2 * Real.pi) := by
        rw [Real.sqrt_div (by linarith)] at h1; exact (div_le_iff₀ hpi_pos).mp h1
      have h3 : Real.sqrt ((n : ℝ) - 2) / Real.sqrt n = Real.sqrt (1 - 2 / (n : ℝ)) := by
        rw [← Real.sqrt_div (by linarith)]; congr 1; field_simp [hn_pos.ne']
      rw [← h3]; exact div_le_div_of_nonneg_right h2 hsn_pos.le
    have htau_le : sphereCapNormConst n * Real.sqrt (2 * Real.pi) / Real.sqrt n ≤ 1 := by
      have h1 := sphereCapNormConst_le (by omega : 2 ≤ n)
      have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      rw [Real.sqrt_div hn_pos.le] at h1
      exact (div_le_one hsn_pos).mpr ((le_div_iff₀ hpi_pos).mp h1)
    have hrpow_F :
        Real.exp (-Real.sqrt n / 2 - 1 / 4 + w - 25 / Real.sqrt n) ≤
          (1 - u) ^ (((n : ℝ) - 3) / 2) := by
      rw [Real.rpow_def_of_pos h1u_pos]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact sharp_log_one_sub_lower_bound hn hw_abs)
    have hrpow_G :
        (1 - u) ^ (((n : ℝ) - 1) / 2) ≤
          Real.exp (-Real.sqrt n / 2 - 1 / 4 + w + 12 / Real.sqrt n) := by
      rw [Real.rpow_def_of_pos h1u_pos]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact sharp_log_one_sub_upper_bound hn hw_abs)
    set s : ℕ := nazarovSharpS n
    have hs_pos' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hs_le_ideal : (s : ℝ) ≤ nazarovSharpSIdeal n := by
      have : s = Nat.floor (nazarovSharpSIdeal n) := by
        simp [s, nazarovSharpS_apply, nazarovSharpSIdeal]
      rw [this]; exact Nat.floor_le hS_pos.le
    have hfront_ge :
        cFront n * (α * Real.exp w) ≤
          (s : ℝ) * nazarovF n r x * sphereCapNormConst n / Real.sqrt n := by
      have hF_eq : nazarovF n r x = (r / ‖x‖) * (1 - u) ^ (((n : ℝ) - 3) / 2) := by
        rw [nazarovF_apply, hu_eq, max_eq_left h1u_pos.le]
      have hE_ge :
          Real.exp (-25 / Real.sqrt n) * Real.exp w ≤
            Real.exp (Real.sqrt n / 2 + 1 / 4) * (1 - u) ^ (((n : ℝ) - 3) / 2) := by
        have hrew : Real.exp (-25 / Real.sqrt n) * Real.exp w =
            Real.exp (Real.sqrt n / 2 + 1 / 4) *
              Real.exp (-Real.sqrt n / 2 - 1 / 4 + w - 25 / Real.sqrt n) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hrpow_F (Real.exp_pos _).le
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      have hid_front :
          ((s : ℝ) / nazarovSharpSIdeal n) *
              (sphereCapNormConst n * Real.sqrt (2 * Real.pi) / Real.sqrt n) *
              (Real.sqrt n / ‖x‖) *
              (Real.exp (Real.sqrt n / 2 + 1 / 4) * (1 - u) ^ (((n : ℝ) - 3) / 2)) * α =
            (s : ℝ) * nazarovF n r x * sphereCapNormConst n / Real.sqrt n := by
        rw [hF_eq]; dsimp [nazarovSharpSIdeal, α]
        rw [show nazarovRadius n = r from rfl]
        have hS_ne : (17 / 20 : ℝ) * Real.sqrt (2 * Real.pi) * r *
            Real.exp (Real.sqrt n / 2 + 1 / 4) ≠ 0 := by positivity
        field_simp [hS_ne, hsn_pos.ne', hx_pos.ne', hr_pos.ne', hpi_ne]
        exact hr_sq.symm
      calc cFront n * (α * Real.exp w)
          = ((s : ℝ) / nazarovSharpSIdeal n) * Real.sqrt (1 - 2 / (n : ℝ)) *
              Real.sqrt (1 / (1 + 4 / Real.sqrt n)) *
              (Real.exp (-25 / Real.sqrt n) * Real.exp w) * α := by
            dsimp [cFront]; ring
        _ ≤ ((s : ℝ) / nazarovSharpSIdeal n) *
              (sphereCapNormConst n * Real.sqrt (2 * Real.pi) / Real.sqrt n) *
              (Real.sqrt n / ‖x‖) *
              (Real.exp (Real.sqrt n / 2 + 1 / 4) * (1 - u) ^ (((n : ℝ) - 3) / 2)) * α := by
            gcongr
        _ = (s : ℝ) * nazarovF n r x * sphereCapNormConst n / Real.sqrt n := hid_front
    set gSharp : ℝ :=
      sphereCapNormConst n * (‖x‖ / (r * ((n : ℝ) - 1))) * (1 - u) ^ (((n : ℝ) - 1) / 2)
    have hg_pos : 0 < gSharp := by
      dsimp [gSharp]
      exact mul_pos (mul_pos htau_pos (div_pos hx_pos (mul_pos hr_pos (by linarith))))
        (Real.rpow_pos_of_pos h1u_pos _)
    have hSg_le : (s : ℝ) * gSharp ≤ mMult n * (α * Real.exp w) := by
      have hideal_g :
          nazarovSharpSIdeal n * gSharp =
            α * (sphereCapNormConst n * Real.sqrt (2 * Real.pi) / Real.sqrt n) *
              (Real.sqrt n * ‖x‖ / ((n : ℝ) - 1)) *
              (Real.exp (Real.sqrt n / 2 + 1 / 4) * (1 - u) ^ (((n : ℝ) - 1) / 2)) := by
        dsimp [nazarovSharpSIdeal, gSharp, α]
        rw [show nazarovRadius n = r from rfl]
        field_simp [hr_pos.ne', hsn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]
      have hx_ratio :
          Real.sqrt n * ‖x‖ / ((n : ℝ) - 1) ≤
            ((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt (1 + 4 / Real.sqrt n) := by
        have h1 : Real.sqrt n * ‖x‖ ≤ (n : ℝ) * Real.sqrt (1 + 4 / Real.sqrt n) := by
          calc Real.sqrt n * ‖x‖
              ≤ Real.sqrt n * (Real.sqrt n * Real.sqrt (1 + 4 / Real.sqrt n)) :=
                mul_le_mul_of_nonneg_left hx_le hsn_pos.le
            _ = (n : ℝ) * Real.sqrt (1 + 4 / Real.sqrt n) := by
                rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le]
        calc Real.sqrt n * ‖x‖ / ((n : ℝ) - 1)
            ≤ ((n : ℝ) * Real.sqrt (1 + 4 / Real.sqrt n)) / ((n : ℝ) - 1) :=
              div_le_div_of_nonneg_right h1 (by linarith)
          _ = ((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt (1 + 4 / Real.sqrt n) := by ring
      have hE_le :
          Real.exp (Real.sqrt n / 2 + 1 / 4) * (1 - u) ^ (((n : ℝ) - 1) / 2) ≤
            Real.exp (12 / Real.sqrt n) * Real.exp w := by
        have hrew : Real.exp (12 / Real.sqrt n) * Real.exp w =
            Real.exp (Real.sqrt n / 2 + 1 / 4) *
              Real.exp (-Real.sqrt n / 2 - 1 / 4 + w + 12 / Real.sqrt n) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hrpow_G (Real.exp_pos _).le
      have h12_le :
          α * (sphereCapNormConst n * Real.sqrt (2 * Real.pi) / Real.sqrt n) *
              (Real.sqrt n * ‖x‖ / ((n : ℝ) - 1)) ≤
            α * 1 * (((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt (1 + 4 / Real.sqrt n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left htau_le (by norm_num)) hx_ratio
          (div_nonneg (mul_nonneg hsn_pos.le (norm_nonneg x)) (by linarith))
          (by norm_num : 0 ≤ α * 1)
      calc (s : ℝ) * gSharp ≤ nazarovSharpSIdeal n * gSharp :=
            mul_le_mul_of_nonneg_right hs_le_ideal hg_pos.le
        _ = α * (sphereCapNormConst n * Real.sqrt (2 * Real.pi) / Real.sqrt n) *
              (Real.sqrt n * ‖x‖ / ((n : ℝ) - 1)) *
              (Real.exp (Real.sqrt n / 2 + 1 / 4) * (1 - u) ^ (((n : ℝ) - 1) / 2)) := hideal_g
        _ ≤ (α * 1 * (((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt (1 + 4 / Real.sqrt n))) *
              (Real.exp (12 / Real.sqrt n) * Real.exp w) :=
            mul_le_mul h12_le hE_le (by positivity)
              (mul_nonneg (by norm_num : 0 ≤ α * 1)
                (mul_nonneg (div_nonneg hn_pos.le (by linarith)) (Real.sqrt_nonneg _)))
        _ = mMult n * (α * Real.exp w) := by dsimp [mMult]; ring
    have hexp_w_le : α * Real.exp w ≤ α * Real.exp 2 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_le.2) (by norm_num)
    have hSg_le_B : (s : ℝ) * gSharp ≤ mMult n * (α * Real.exp 2) :=
      hSg_le.trans (mul_le_mul_of_nonneg_left hexp_w_le (by linarith))
    have hg_div : gSharp ≤ mMult n * (α * Real.exp 2) / (s : ℝ) :=
      (le_div_iff₀ hs_pos').mpr (by linarith [hSg_le_B])
    have hg_le1 : gSharp ≤ 1 := by
      have h1_le_B : (1 : ℝ) ≤ mMult n * (α * Real.exp 2) := by
        have hαe : (1 : ℝ) ≤ α * Real.exp 2 := by
          dsimp [α]; linarith [Real.add_one_le_exp (2 : ℝ)]
        exact one_le_mul_of_one_le_of_one_le hmMult_ge1 hαe
      have hB_le : mMult n * (α * Real.exp 2) ≤ (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 := by
        have hsq := mul_le_mul_of_nonneg_left h1_le_B (by linarith : 0 ≤ mMult n * (α * Real.exp 2))
        rw [mul_one, ← sq] at hsq
        simpa only [mul_one] using
          mul_le_mul hsq (Real.one_le_exp zero_le_one) zero_le_one (sq_nonneg _)
      exact hg_div.trans ((div_le_div_of_nonneg_right hB_le hs_pos'.le).trans hsmall_n)
    set cap : ℝ :=
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}
    have hcap_ge : 1 - gSharp ≤ cap := by
      simpa [cap, gSharp, hu_eq] using
        uniformSphereMeasure_inner_le_ge_sharp (by omega) hr_pos hr_le_x
    have h1g_nonneg : 0 ≤ 1 - gSharp := by linarith
    have hpow_ge : cPow n * Real.exp (-α * Real.exp w) ≤ cap ^ (s - 1) := by
      have h1 : (1 - gSharp) ^ s ≤ cap ^ (s - 1) := by
        have hsub : (1 - gSharp) ^ s ≤ (1 - gSharp) ^ (s - 1) := by
          rw [show s = (s - 1) + 1 by omega, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg h1g_nonneg _) (by linarith)
        exact hsub.trans (pow_le_pow_left₀ h1g_nonneg hcap_ge (s - 1))
      have h2 := one_sub_pow_ge_exp_neg_mul s hg_pos.le hg_le1
      have hquad :
          (s : ℝ) * gSharp ^ 2 * Real.exp gSharp ≤
            (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 / (s : ℝ) := by
        calc (s : ℝ) * gSharp ^ 2 * Real.exp gSharp
            = ((s : ℝ) * gSharp) * gSharp * Real.exp gSharp := by ring
          _ ≤ (mMult n * (α * Real.exp 2)) * (mMult n * (α * Real.exp 2) / (s : ℝ)) *
                Real.exp 1 := by gcongr
          _ = (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 / (s : ℝ) := by ring
      have hexp_sg :
          Real.exp (-(mMult n - 1) * (α * Real.exp 2)) * Real.exp (-α * Real.exp w) ≤
            Real.exp (-(s : ℝ) * gSharp) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiff : (mMult n - 1) * (α * Real.exp w) ≤ (mMult n - 1) * (α * Real.exp 2) :=
          mul_le_mul_of_nonneg_left hexp_w_le (by linarith)
        linarith
      calc cPow n * Real.exp (-α * Real.exp w)
          = (Real.exp (-(mMult n - 1) * (α * Real.exp 2)) * Real.exp (-α * Real.exp w)) *
              (1 - (mMult n * (α * Real.exp 2)) ^ 2 * Real.exp 1 / (s : ℝ)) := by
            dsimp [cPow]; ring
        _ ≤ Real.exp (-(s : ℝ) * gSharp) * (1 - (s : ℝ) * gSharp ^ 2 * Real.exp gSharp) :=
            mul_le_mul hexp_sg (sub_le_sub_left hquad 1) (sub_nonneg.mpr hsmall_n)
              (Real.exp_pos _).le
        _ ≤ (1 - gSharp) ^ s := h2
        _ ≤ cap ^ (s - 1) := h1
    have h_exp_split : Real.exp (w - α * Real.exp w) = Real.exp w * Real.exp (-α * Real.exp w) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow_nonneg : 0 ≤ cPow n * Real.exp (-α * Real.exp w) :=
      mul_nonneg hcPow_nonneg (Real.exp_pos _).le
    rw [nazarovInfluenceIntegrand_apply]
    calc (cFront n * cPow n) * (α * Real.exp (w - α * Real.exp w))
        = (cFront n * (α * Real.exp w)) * (cPow n * Real.exp (-α * Real.exp w)) := by
          rw [h_exp_split]; ring
      _ ≤ ((s : ℝ) * nazarovF n r x * sphereCapNormConst n / Real.sqrt n) * cap ^ (s - 1) :=
          mul_le_mul hfront_ge hpow_ge hpow_nonneg
            (div_nonneg (mul_nonneg (mul_nonneg hs_pos'.le (nazarovF_nonneg hr_pos.le x))
              htau_pos.le) hsn_pos.le)
      _ = (s : ℝ) * nazarovF n r x * sphereCapNormConst n * cap ^ (s - 1) / Real.sqrt n := by ring

/-! ### 3. Chi-Squared CLT and Cutoff Expectation Convergence -/

private def sharpCutoff (w : ℝ) : ℝ := max 0 (min 1 (8 - 4 * |w|))

private lemma continuous_sharpCutoff : Continuous sharpCutoff := by
  unfold sharpCutoff; fun_prop

private lemma sharpCutoff_nonneg (w : ℝ) : 0 ≤ sharpCutoff w := le_max_left _ _

private lemma sharpCutoff_le_one (w : ℝ) : sharpCutoff w ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma sharpCutoff_eq_one_of_mem_Icc {w : ℝ} (hw : w ∈ Icc (-7 / 4 : ℝ) (7 / 4 : ℝ)) :
    sharpCutoff w = 1 := by
  rw [mem_Icc] at hw
  have habs : |w| ≤ 7 / 4 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
  have h1 : (1 : ℝ) ≤ 8 - 4 * |w| := by linarith
  simp only [sharpCutoff, min_eq_left h1, max_eq_right zero_le_one]

private lemma sharpCutoff_eq_zero_of_two_le_abs {w : ℝ} (hw : 2 ≤ |w|) :
    sharpCutoff w = 0 := by
  have h1 : 8 - 4 * |w| ≤ 0 := by linarith
  have h2 : min 1 (8 - 4 * |w|) ≤ 0 := (min_le_right _ _).trans h1
  simp only [sharpCutoff, max_eq_left h2]

private def sharpTestFun (z : ℝ) : ℝ :=
  sharpCutoff (z / Real.sqrt 2) *
    ((17 / 20 : ℝ) * Real.exp (z / Real.sqrt 2 - (17 / 20 : ℝ) * Real.exp (z / Real.sqrt 2)))

private lemma continuous_sharpTestFun : Continuous sharpTestFun := by
  unfold sharpTestFun
  exact (continuous_sharpCutoff.comp (continuous_id.div_const _)).mul (by fun_prop)

private lemma sharpTestFun_nonneg (z : ℝ) : 0 ≤ sharpTestFun z := by
  dsimp [sharpTestFun]
  exact mul_nonneg (sharpCutoff_nonneg _) (mul_nonneg (by norm_num) (Real.exp_pos _).le)

private lemma sharpTestFun_le (z : ℝ) : ‖sharpTestFun z‖ ≤ (17 / 20 : ℝ) * Real.exp 2 := by
  rw [Real.norm_of_nonneg (sharpTestFun_nonneg z)]
  set w : ℝ := z / Real.sqrt 2
  rcases le_or_gt 2 |w| with hge | hlt
  · have hcut : sharpCutoff w = 0 := sharpCutoff_eq_zero_of_two_le_abs hge
    simp only [sharpTestFun, show z / Real.sqrt 2 = w from rfl, hcut, zero_mul]
    positivity
  · have hw_le : w ≤ 2 := (abs_lt.mp hlt).2.le
    have hcut : sharpCutoff w ≤ 1 := sharpCutoff_le_one w
    have hexp : Real.exp (w - (17 / 20 : ℝ) * Real.exp w) ≤ Real.exp 2 := by
      refine Real.exp_le_exp.mpr ?_
      have he : 0 ≤ (17 / 20 : ℝ) * Real.exp w := by positivity
      linarith
    dsimp [sharpTestFun]
    calc sharpCutoff w * ((17 / 20 : ℝ) * Real.exp (w - (17 / 20 : ℝ) * Real.exp w))
        ≤ 1 * ((17 / 20 : ℝ) * Real.exp 2) :=
          mul_le_mul hcut (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity) zero_le_one
      _ = (17 / 20 : ℝ) * Real.exp 2 := one_mul _

private def sharpTestBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup sharpTestFun continuous_sharpTestFun
    ((17 / 20 : ℝ) * Real.exp 2) sharpTestFun_le

private lemma map_norm_sq_stdGaussian_eq_chiSquared (n : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure n := by
  have hpi : (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map (WithLp.toLp 2) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    ProbabilityTheory.map_pi_eq_stdGaussian
  have hcont_toLp : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
  have hmeas_norm_sq : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by fun_prop
  rw [← hpi, Measure.map_map hmeas_norm_sq hcont_toLp.measurable]
  have hcomp :
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ∘ (WithLp.toLp 2)) =
        fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2 := by
    ext y; simp [EuclideanSpace.real_norm_sq_eq]
  rw [hcomp]
  have hchi := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) (1 : ℝ≥0)
  simpa [Fintype.card_fin] using hchi

private lemma tendsto_integral_sharpTestBCF :
    Tendsto
      (fun n : ℕ ↦
        ∫ x : EuclideanSpace ℝ (Fin n),
          sharpTestBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      atTop (𝓝 (∫ z : ℝ, sharpTestBCF z ∂ProbabilityTheory.gaussianReal 0 1)) := by
  let k : ℕ → ℝ := fun n ↦ ((max 1 n : ℕ) : ℝ)
  have hk_pos : ∀ n, 0 < k n := fun n ↦ by dsimp [k]; exact_mod_cast (by omega : 0 < max 1 n)
  have hk_top : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_right 1 n) tendsto_id)
  have hclt := ProbabilityTheory.tendsto_chiSquaredMeasure_standardized hk_pos hk_top
  have hint_lim :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hclt) sharpTestBCF
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      ∫ x : EuclideanSpace ℝ (Fin n),
          sharpTestBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
        ∫ z : ℝ, sharpTestBCF z
          ∂((@Measure.toProbabilityMeasure ℝ _
            ((TauCeti.Probability.chiSquaredMeasure (k n)).map
              (fun s : ℝ ↦ (s - k n) / Real.sqrt (2 * k n)))
            (ProbabilityTheory.isProbabilityMeasure_chiSquaredMeasure_standardized
              (hk_pos n).le)) : Measure ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_eq : k n = (n : ℝ) := by dsimp [k]; simp [max_eq_right hn]
    rw [Measure.coe_toProbabilityMeasure, hk_eq, ← map_norm_sq_stdGaussian_eq_chiSquared n]
    rw [Measure.map_map
      (by fun_prop : Measurable fun s : ℝ ↦ (s - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)]
    exact (MeasureTheory.integral_map
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))).aemeasurable
      sharpTestBCF.continuous.aestronglyMeasurable).symm
  exact Tendsto.congr' (EventuallyEq.symm heq) (by simpa using hint_lim)

private lemma integral_sharpTestBCF_ge :
    ∫ w in (-7 / 4 : ℝ)..(7 / 4 : ℝ),
        ((17 / 20 : ℝ) / Real.sqrt Real.pi) *
          Real.exp (w - w ^ 2 - (17 / 20 : ℝ) * Real.exp w) ≤
      ∫ z : ℝ, sharpTestBCF z ∂ProbabilityTheory.gaussianReal 0 1 := by
  have h1 :
      ∫ z : ℝ, sharpTestBCF z ∂ProbabilityTheory.gaussianReal 0 1 =
        ∫ z : ℝ, gaussianPDFReal 0 1 z * sharpTestFun z := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, sharpTestBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  have hsub :
      ∫ z : ℝ, gaussianPDFReal 0 1 z * sharpTestFun z =
        Real.sqrt 2 * ∫ w : ℝ, gaussianPDFReal 0 1 (Real.sqrt 2 * w) *
          sharpTestFun (Real.sqrt 2 * w) := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun z : ℝ ↦ gaussianPDFReal 0 1 z * sharpTestFun z) (Real.sqrt 2)
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs2_pos)] at hcomp
    calc ∫ z : ℝ, gaussianPDFReal 0 1 z * sharpTestFun z
        = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ *
            ∫ z : ℝ, gaussianPDFReal 0 1 z * sharpTestFun z) := by field_simp [hs2_ne]
      _ = Real.sqrt 2 * ∫ w : ℝ, gaussianPDFReal 0 1 (Real.sqrt 2 * w) *
            sharpTestFun (Real.sqrt 2 * w) := by rw [← hcomp]
  let F : ℝ → ℝ := fun w ↦
    sharpCutoff w * ((17 / 20 : ℝ) / Real.sqrt Real.pi) *
      Real.exp (w - w ^ 2 - (17 / 20 : ℝ) * Real.exp w)
  have hrew :
      (fun w : ℝ ↦ Real.sqrt 2 * (gaussianPDFReal 0 1 (Real.sqrt 2 * w) *
        sharpTestFun (Real.sqrt 2 * w))) = F := by
    ext w
    have hpdf :
        gaussianPDFReal 0 1 (Real.sqrt 2 * w) =
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-w ^ 2) := by
      rw [gaussianPDFReal]
      have hsq : (Real.sqrt 2 * w) ^ 2 = 2 * w ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
      simp only [sub_zero, NNReal.coe_one, mul_one, one_div, hsq]
      congr 1; ring_nf
    have htest :
        sharpTestFun (Real.sqrt 2 * w) =
          sharpCutoff w * ((17 / 20 : ℝ) * Real.exp (w - (17 / 20 : ℝ) * Real.exp w)) := by
      simp only [sharpTestFun, mul_div_cancel_left₀ _ hs2_ne]
    have hpi_rt : Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi)) = 1 / Real.sqrt Real.pi := by
      rw [Real.sqrt_mul zero_le_two]
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hs2_ne, hpi_ne]
    rw [hpdf, htest]; dsimp [F]
    calc Real.sqrt 2 * (((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-w ^ 2)) *
            (sharpCutoff w * ((17 / 20 : ℝ) * Real.exp (w - (17 / 20 : ℝ) * Real.exp w))))
        = (Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi))) * sharpCutoff w * (17 / 20 : ℝ) *
            (Real.exp (-w ^ 2) * Real.exp (w - (17 / 20 : ℝ) * Real.exp w)) := by ring
      _ = sharpCutoff w * ((17 / 20 : ℝ) / Real.sqrt Real.pi) *
            Real.exp (w - w ^ 2 - (17 / 20 : ℝ) * Real.exp w) := by
          rw [hpi_rt, ← Real.exp_add]; ring_nf
  have hF_nonneg : ∀ w : ℝ, 0 ≤ F w := fun w ↦ by
    dsimp [F]
    exact mul_nonneg (mul_nonneg (sharpCutoff_nonneg w) (by positivity)) (Real.exp_pos _).le
  have hF_int : Integrable F volume := by
    have hle : ∀ z : ℝ, |gaussianPDFReal 0 1 z * sharpTestFun z| ≤
        ((17 / 20 : ℝ) * Real.exp 2) * gaussianPDFReal 0 1 z := fun z ↦ by
      rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z), ← Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (sharpTestFun_le z) (gaussianPDFReal_nonneg 0 1 z)
    have hgs_int : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * sharpTestFun z) volume := by
      refine ((integrable_gaussianPDFReal 0 1).const_mul ((17 / 20 : ℝ) * Real.exp 2)).mono' ?_ ?_
      · exact ((measurable_gaussianPDFReal 0 1).mul
          continuous_sharpTestFun.measurable).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hle z
    have hcomp_int :
        Integrable (fun w : ℝ ↦ gaussianPDFReal 0 1 (Real.sqrt 2 * w) *
          sharpTestFun (Real.sqrt 2 * w)) volume :=
      (MeasureTheory.integrable_comp_mul_left_iff _ hs2_ne).mpr hgs_int
    simpa [hrew] using hcomp_int.const_mul (Real.sqrt 2)
  have hset_le : ∫ w in Ioc (-7 / 4 : ℝ) (7 / 4 : ℝ), F w ≤ ∫ w : ℝ, F w :=
    setIntegral_le_integral hF_int (Filter.Eventually.of_forall hF_nonneg)
  have hint_eq :
      ∫ w in (-7 / 4 : ℝ)..(7 / 4 : ℝ),
          ((17 / 20 : ℝ) / Real.sqrt Real.pi) *
            Real.exp (w - w ^ 2 - (17 / 20 : ℝ) * Real.exp w) =
        ∫ w in Ioc (-7 / 4 : ℝ) (7 / 4 : ℝ), F w := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    dsimp [F]
    rw [sharpCutoff_eq_one_of_mem_Icc (Ioc_subset_Icc_self hw), one_mul]
  rw [h1, hsub, ← MeasureTheory.integral_const_mul, hrew]
  exact hint_eq.trans_le hset_le

/-! ### 4. Concave-Exponent Midpoint Lower Bound and Certified 14-Interval Estimate -/

private lemma intervalIntegral_exp_concave_ge {a b : ℝ} (hab : a ≤ b) :
    (b - a) *
        Real.exp (((a - a ^ 2 - (17 / 20 : ℝ) * Real.exp a) +
          (b - b ^ 2 - (17 / 20 : ℝ) * Real.exp b)) / 2) ≤
      ∫ w in a..b, Real.exp (w - w ^ 2 - (17 / 20 : ℝ) * Real.exp w) := by
  let h : ℝ → ℝ := fun w ↦ w - w ^ 2 - (17 / 20 : ℝ) * Real.exp w
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  have hsub :
      ∫ w in a..b, Real.exp (h w) =
        (b - a) * ∫ t in (0 : ℝ)..1, Real.exp (h ((1 - t) * a + t * b)) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun w ↦ Real.exp (h w)) (a := (0 : ℝ)) (b := 1) (c := b - a) hba_pos.ne' a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
    have hcongr :
        ∫ t in (0 : ℝ)..1, Real.exp (h ((b - a) * t + a)) =
          ∫ t in (0 : ℝ)..1, Real.exp (h ((1 - t) * a + t * b)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 2; ring
    have hcomp' : (b - a) * ∫ t in (0 : ℝ)..1, Real.exp (h ((b - a) * t + a)) =
        ∫ w in a..b, Real.exp (h w) := by
      rw [hcomp]; field_simp [hba_pos.ne']
    rw [← hcomp', hcongr]
  have hconc : ∀ t ∈ Icc (0 : ℝ) 1,
      (h a + h b) / 2 + (t - 1 / 2) * (h b - h a) ≤ h ((1 - t) * a + t * b) := by
    intro t ht
    have hexp_cvx : Real.exp ((1 - t) * a + t * b) ≤ (1 - t) * Real.exp a + t * Real.exp b :=
      convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith [ht.2]) ht.1 (by ring)
    have hsq_cvx : ((1 - t) * a + t * b) ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 := by
      have hsq_id :
          ((1 - t) * a + t * b) ^ 2 + t * (1 - t) * (b - a) ^ 2 =
            (1 - t) * a ^ 2 + t * b ^ 2 := by ring
      have hrem : 0 ≤ t * (1 - t) * (b - a) ^ 2 :=
        mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (sq_nonneg _)
      linarith
    have hcomb : (1 - t) * h a + t * h b = (h a + h b) / 2 + (t - 1 / 2) * (h b - h a) := by ring
    rw [← hcomb]; dsimp [h]; nlinarith
  let M : ℝ := Real.exp ((h a + h b) / 2)
  have hint_lhs :
      IntervalIntegrable (fun t : ℝ ↦ M * (1 + (t - 1 / 2) * (h b - h a))) volume 0 1 :=
    (by fun_prop :
      Continuous fun t : ℝ ↦ M * (1 + (t - 1 / 2) * (h b - h a))).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ Real.exp (h ((1 - t) * a + t * b))) volume 0 1 :=
    (by dsimp [h]; fun_prop : Continuous fun t : ℝ ↦
      Real.exp (h ((1 - t) * a + t * b))).intervalIntegrable 0 1
  have hmono :
      ∫ t in (0 : ℝ)..1, M * (1 + (t - 1 / 2) * (h b - h a)) ≤
        ∫ t in (0 : ℝ)..1, Real.exp (h ((1 - t) * a + t * b)) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t ht ↦ ?_
    have h1 : 1 + (t - 1 / 2) * (h b - h a) ≤ Real.exp ((t - 1 / 2) * (h b - h a)) := by
      linarith [Real.add_one_le_exp ((t - 1 / 2) * (h b - h a))]
    have h2 : M * (1 + (t - 1 / 2) * (h b - h a)) ≤ M * Real.exp ((t - 1 / 2) * (h b - h a)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have h3 : M * Real.exp ((t - 1 / 2) * (h b - h a)) ≤ Real.exp (h ((1 - t) * a + t * b)) := by
      dsimp [M]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hconc t ht)
    exact h2.trans h3
  have hlin_val : ∫ t in (0 : ℝ)..1, M * (1 + (t - 1 / 2) * (h b - h a)) = M := by
    rw [intervalIntegral.integral_const_mul]
    have hlin_int : ∫ t in (0 : ℝ)..1, (1 + (t - 1 / 2) * (h b - h a)) = 1 := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s + ((s - 1 / 2) ^ 2 / 2) * (h b - h a))
            (1 + (t - 1 / 2) * (h b - h a)) t := by
        intro t _
        have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        have hd2 : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2) (t - 1 / 2) t :=
          ((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 2).div_const (2 : ℝ)).congr_deriv
            (by dsimp; ring)
        exact (hd1.add (hd2.mul_const (h b - h a))).congr_deriv rfl
      have hcont : Continuous (fun t : ℝ ↦ 1 + (t - 1 / 2) * (h b - h a)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      norm_num
    rw [hlin_int, mul_one]
  rw [hsub]
  exact mul_le_mul_of_nonneg_left (hlin_val.symm.trans_le hmono) hba_pos.le

private lemma exp_one_quarter_gt : (321 / 250 : ℝ) < Real.exp (1 / 4) := by
  have h1 : (321 / 250 : ℝ) ^ 4 < 2.7182818283 := by norm_num
  have h2 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h3 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le (by linarith)

private lemma exp_one_quarter_lt : Real.exp (1 / 4) < (257 / 200 : ℝ) := by
  have h1 : (2.7182818286 : ℝ) < (257 / 200 : ℝ) ^ 4 := by norm_num
  have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by linarith)

private lemma sqrt_pi_lt_rat : Real.sqrt Real.pi < (1773 / 1000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  linarith [Real.pi_lt_d4, show (3.1416 : ℝ) < (1773 / 1000 : ℝ) ^ 2 by norm_num]

private def expQubNum (j : ℤ) : ℤ :=
  if 0 ≤ j then 257 ^ j.toNat else 250 ^ (-j).toNat

private def expQubDen (j : ℤ) : ℤ :=
  if 0 ≤ j then 200 ^ j.toNat else 321 ^ (-j).toNat

private lemma expQubDen_pos (j : ℤ) : (0 : ℝ) < (expQubDen j : ℝ) := by
  by_cases hj : 0 ≤ j <;> simp only [expQubDen, hj, ↓reduceIte] <;> positivity

private lemma exp_div_four_le_expQub (j : ℤ) :
    Real.exp ((j : ℝ) / 4) ≤ (expQubNum j : ℝ) / (expQubDen j : ℝ) := by
  by_cases hj : 0 ≤ j
  · have hjm : (j : ℝ) = (j.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj).symm
    have harg : (j : ℝ) / 4 = (j.toNat : ℝ) * (1 / 4 : ℝ) := by rw [hjm]; ring
    simp only [expQubNum, expQubDen, hj, ↓reduceIte]
    push_cast
    rw [harg, Real.exp_nat_mul, ← div_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_one_quarter_lt.le _
  · have hjm : (j : ℝ) = -((-j).toNat : ℝ) := by
      have h1 : j = -((-j).toNat : ℤ) := by omega
      exact_mod_cast h1
    have harg : (j : ℝ) / 4 = -(((-j).toNat : ℝ) * (1 / 4 : ℝ)) := by rw [hjm]; ring
    have hinv : (Real.exp (1 / 4 : ℝ))⁻¹ ≤ (250 / 321 : ℝ) :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 321 / 250) exp_one_quarter_gt.le).trans_eq
        (by norm_num)
    simp only [expQubNum, expQubDen, hj, ↓reduceIte]
    push_cast
    rw [harg, Real.exp_neg, Real.exp_nat_mul, ← inv_pow, ← div_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv _

private def sharpTupleOK (t : ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let k : ℤ := t.1
  let yn : ℤ := (t.2.1 : ℤ)
  let x0 : ℤ := (t.2.2.1 : ℤ)
  let x1 : ℤ := (t.2.2.2.1 : ℤ)
  let x2 : ℤ := (t.2.2.2.2.1 : ℤ)
  let x3 : ℤ := (t.2.2.2.2.2 : ℤ)
  let dk : ℤ := expQubDen k
  let dk1 : ℤ := expQubDen (k + 1)
  let nk : ℤ := expQubNum k
  let nk1 : ℤ := expQubNum (k + 1)
  let ezNum : ℤ :=
    4320 * 800 ^ 6 + 4320 * 800 ^ 5 * yn + 2160 * 800 ^ 4 * yn ^ 2 +
      720 * 800 ^ 3 * yn ^ 3 + 180 * 800 ^ 2 * yn ^ 4 + 36 * 800 * yn ^ 5 + 7 * yn ^ 6
  decide (50 * (k ^ 2 + (k + 1) ^ 2 - 8 * k - 4) * dk * dk1 + 680 * (nk * dk1 + nk1 * dk) ≤
      16 * yn * dk * dk1) &&
    decide (yn ≤ 800) &&
    decide (x0 * ezNum ≤ 10000 * (4320 * 800 ^ 6)) &&
    decide (10000 * x1 ≤ x0 * x0) &&
    decide (10000 * x2 ≤ x1 * x1) &&
    decide (10000 * x3 ≤ x2 * x2)

private def sharpIntervals : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (-7, 445, 5733, 3286, 1079, 116), (-6, 350, 6456, 4167, 1736, 301),
    (-5, 269, 7144, 5103, 2604, 678), (-4, 202, 7768, 6034, 3640, 1324),
    (-3, 149, 8300, 6889, 4745, 2251), (-2, 113, 8682, 7537, 5680, 3226),
    (-1, 92, 8913, 7944, 6310, 3981),  (0, 88, 8958, 8024, 6438, 4144),
    (1, 103, 8791, 7728, 5972, 3566),  (2, 139, 8405, 7064, 4990, 2490),
    (3, 197, 7817, 6110, 3733, 1393),  (4, 281, 7038, 4953, 2453, 601),
    (5, 394, 6110, 3733, 1393, 194),   (6, 541, 5085, 2585, 668, 44) ]

private def sharpCheckOK : Bool :=
  decide (sharpIntervals.map Prod.fst = [-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6]) &&
    sharpIntervals.all sharpTupleOK &&
    decide ((250 : ℤ) ^ 5 * 80 * 1773 * 10000 <
      (321 : ℤ) ^ 5 * 17 * 1000 * ((sharpIntervals.map fun t ↦ (t.2.2.2.2.2 : ℤ)).sum))

private lemma sharpCheckOK_true : sharpCheckOK = true := by decide

private lemma sharpTuple_exp_le {t : ℤ × ℕ × ℕ × ℕ × ℕ × ℕ} (ht : sharpTupleOK t = true) :
    ((t.2.2.2.2.2 : ℝ) / 10000) ≤
      Real.exp ((((t.1 : ℝ) / 4 - ((t.1 : ℝ) / 4) ^ 2 -
          (17 / 20 : ℝ) * Real.exp ((t.1 : ℝ) / 4)) +
        (((t.1 + 1 : ℤ) : ℝ) / 4 - (((t.1 + 1 : ℤ) : ℝ) / 4) ^ 2 -
          (17 / 20 : ℝ) * Real.exp (((t.1 + 1 : ℤ) : ℝ) / 4))) / 2) := by
  simp only [sharpTupleOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨h_y_ge, h_y_le⟩, hx0_ez⟩, hx1_le⟩, hx2_le⟩, hx3_le⟩
  set k : ℤ := t.1
  set y : ℝ := (t.2.1 : ℝ) / 100
  set z : ℝ := y / 8
  set x0 : ℝ := (t.2.2.1 : ℝ) / 10000
  set x1 : ℝ := (t.2.2.2.1 : ℝ) / 10000
  set x2 : ℝ := (t.2.2.2.2.1 : ℝ) / 10000
  set x3 : ℝ := (t.2.2.2.2.2 : ℝ) / 10000
  have hz0 : 0 ≤ z := by dsimp [z, y]; positivity
  have hz1 : z ≤ 1 := by
    have hy800 : (t.2.1 : ℝ) ≤ 800 := by exact_mod_cast h_y_le
    dsimp [z, y]; linarith
  let ez : ℝ := (∑ m ∈ Finset.range 6, z ^ m / (m.factorial : ℝ)) + z ^ 6 * 7 / (720 * 6)
  have hexp_z : Real.exp z ≤ ez := by
    have hb := Real.exp_bound' hz0 hz1 (n := 6) (by norm_num)
    refine hb.trans_eq ?_
    dsimp [ez]; norm_num [Nat.factorial]
  have hez_eq :
      ((4320 * 800 ^ 6 + 4320 * 800 ^ 5 * (t.2.1 : ℝ) +
          2160 * 800 ^ 4 * (t.2.1 : ℝ) ^ 2 + 720 * 800 ^ 3 * (t.2.1 : ℝ) ^ 3 +
          180 * 800 ^ 2 * (t.2.1 : ℝ) ^ 4 + 36 * 800 * (t.2.1 : ℝ) ^ 5 +
          7 * (t.2.1 : ℝ) ^ 6) / ((4320 : ℝ) * 800 ^ 6)) = ez := by
    dsimp [ez, z, y]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    norm_num; ring
  have hx0_nonneg : 0 ≤ x0 := by dsimp [x0]; positivity
  have hx1_nonneg : 0 ≤ x1 := by dsimp [x1]; positivity
  have hx2_nonneg : 0 ≤ x2 := by dsimp [x2]; positivity
  have hx0_le : x0 ≤ Real.exp (-z) := by
    have hx0_ez_r : x0 * ez ≤ 1 := by
      have hr : ((t.2.2.1 : ℝ) * (4320 * 800 ^ 6 + 4320 * 800 ^ 5 * (t.2.1 : ℝ) +
          2160 * 800 ^ 4 * (t.2.1 : ℝ) ^ 2 + 720 * 800 ^ 3 * (t.2.1 : ℝ) ^ 3 +
          180 * 800 ^ 2 * (t.2.1 : ℝ) ^ 4 + 36 * 800 * (t.2.1 : ℝ) ^ 5 +
          7 * (t.2.1 : ℝ) ^ 6)) ≤ 10000 * (4320 * 800 ^ 6) := by
        exact_mod_cast hx0_ez
      rw [← hez_eq]
      dsimp [x0]
      rw [div_mul_div_comm, div_le_one (by norm_num)]
      linarith
    have hmul : x0 * Real.exp z ≤ 1 := (mul_le_mul_of_nonneg_left hexp_z hx0_nonneg).trans hx0_ez_r
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hx1_le' : x1 ≤ Real.exp (-(2 * z)) := by
    have h1 : x1 ≤ x0 ^ 2 := by
      have : 10000 * (t.2.2.2.1 : ℝ) ≤ (t.2.2.1 : ℝ) * (t.2.2.1 : ℝ) := by exact_mod_cast hx1_le
      dsimp [x1, x0]; nlinarith
    exact h1.trans ((pow_le_pow_left₀ hx0_nonneg hx0_le 2).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring))
  have hx2_le' : x2 ≤ Real.exp (-(4 * z)) := by
    have h1 : x2 ≤ x1 ^ 2 := by
      have : 10000 * (t.2.2.2.2.1 : ℝ) ≤ (t.2.2.2.1 : ℝ) * (t.2.2.2.1 : ℝ) := by
        exact_mod_cast hx2_le
      dsimp [x2, x1]; nlinarith
    exact h1.trans ((pow_le_pow_left₀ hx1_nonneg hx1_le' 2).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring))
  have hx3_le' : x3 ≤ Real.exp (-y) := by
    have h1 : x3 ≤ x2 ^ 2 := by
      have : 10000 * (t.2.2.2.2.2 : ℝ) ≤ (t.2.2.2.2.1 : ℝ) * (t.2.2.2.2.1 : ℝ) := by
        exact_mod_cast hx3_le
      dsimp [x3, x2]; nlinarith
    exact h1.trans ((pow_le_pow_left₀ hx2_nonneg hx2_le' 2).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; dsimp [z]; ring))
  have hy_real :
      -((((k : ℝ) / 4 - ((k : ℝ) / 4) ^ 2 - (17 / 20 : ℝ) * Real.exp ((k : ℝ) / 4)) +
          (((k + 1 : ℤ) : ℝ) / 4 - (((k + 1 : ℤ) : ℝ) / 4) ^ 2 -
            (17 / 20 : ℝ) * Real.exp (((k + 1 : ℤ) : ℝ) / 4))) / 2) ≤ y := by
    have hdk : 0 < (expQubDen k : ℝ) := expQubDen_pos k
    have hdk1 : 0 < (expQubDen (k + 1) : ℝ) := expQubDen_pos (k + 1)
    have hr :
        50 * ((k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2 - 8 * (k : ℝ) - 4) *
            (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ) +
          680 * ((expQubNum k : ℝ) * (expQubDen (k + 1) : ℝ) +
            (expQubNum (k + 1) : ℝ) * (expQubDen k : ℝ)) ≤
        16 * (t.2.1 : ℝ) * (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ) := by
      exact_mod_cast h_y_ge
    have hdiv :
        (50 * ((k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2 - 8 * (k : ℝ) - 4) *
            (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ) +
          680 * ((expQubNum k : ℝ) * (expQubDen (k + 1) : ℝ) +
            (expQubNum (k + 1) : ℝ) * (expQubDen k : ℝ))) /
            (1600 * (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ)) ≤
          (16 * (t.2.1 : ℝ) * (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ)) /
            (1600 * (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ)) :=
      div_le_div_of_nonneg_right hr (by positivity)
    have hlhs_eq :
        (50 * ((k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2 - 8 * (k : ℝ) - 4) *
            (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ) +
          680 * ((expQubNum k : ℝ) * (expQubDen (k + 1) : ℝ) +
            (expQubNum (k + 1) : ℝ) * (expQubDen k : ℝ))) /
            (1600 * (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ)) =
          -((((k : ℝ) / 4 - ((k : ℝ) / 4) ^ 2) +
            (((k + 1 : ℤ) : ℝ) / 4 - (((k + 1 : ℤ) : ℝ) / 4) ^ 2)) / 2) +
            (17 / 40 : ℝ) * ((expQubNum k : ℝ) / (expQubDen k : ℝ) +
              (expQubNum (k + 1) : ℝ) / (expQubDen (k + 1) : ℝ)) := by
      push_cast; field_simp [hdk.ne', hdk1.ne']; ring
    have hrhs_eq :
        (16 * (t.2.1 : ℝ) * (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ)) /
            (1600 * (expQubDen k : ℝ) * (expQubDen (k + 1) : ℝ)) = y := by
      dsimp [y]; field_simp [hdk.ne', hdk1.ne']; ring
    rw [hlhs_eq, hrhs_eq] at hdiv
    have he1 := exp_div_four_le_expQub k
    have he2 := exp_div_four_le_expQub (k + 1)
    linarith
  have hexp_mon : Real.exp (-y) ≤
      Real.exp ((((k : ℝ) / 4 - ((k : ℝ) / 4) ^ 2 - (17 / 20 : ℝ) * Real.exp ((k : ℝ) / 4)) +
        (((k + 1 : ℤ) : ℝ) / 4 - (((k + 1 : ℤ) : ℝ) / 4) ^ 2 -
          (17 / 20 : ℝ) * Real.exp (((k + 1 : ℤ) : ℝ) / 4))) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  exact hx3_le'.trans hexp_mon

private lemma exp_neg_five_fourths_lt_limitIntegral :
    Real.exp (-(5 : ℝ) / 4) < ∫ z : ℝ, sharpTestBCF z ∂ProbabilityTheory.gaussianReal 0 1 := by
  have hchk := sharpCheckOK_true
  simp only [sharpCheckOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hk_eq, hall⟩, hrat_ineq⟩
  let f : ℝ → ℝ := fun w ↦ Real.exp (w - w ^ 2 - (17 / 20 : ℝ) * Real.exp w)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  let S_int : ℤ := (sharpIntervals.map fun t ↦ (t.2.2.2.2.2 : ℤ)).sum
  have hsum_real : (1 / 4 : ℝ) * ((S_int : ℝ) / 10000) ≤ ∫ w in (-7 / 4 : ℝ)..(7 / 4 : ℝ), f w := by
    have h_each : ∀ t ∈ sharpIntervals,
        (1 / 4 : ℝ) * ((t.2.2.2.2.2 : ℝ) / 10000) ≤
          ∫ w in ((t.1 : ℝ) / 4)..(((t.1 + 1 : ℤ) : ℝ) / 4), f w := by
      intro t ht
      have hsub := intervalIntegral_exp_concave_ge (a := (t.1 : ℝ) / 4)
        (b := ((t.1 + 1 : ℤ) : ℝ) / 4) (by push_cast; linarith)
      have hlen : (((t.1 + 1 : ℤ) : ℝ) / 4) - ((t.1 : ℝ) / 4) = 1 / 4 := by push_cast; ring
      rw [hlen] at hsub
      exact (mul_le_mul_of_nonneg_left (sharpTuple_exp_le (hall t ht)) (by norm_num)).trans hsub
    have hlist_sum := List.sum_le_sum h_each
    have hsplit :
        (sharpIntervals.map fun t ↦
            ∫ w in ((t.1 : ℝ) / 4)..(((t.1 + 1 : ℤ) : ℝ) / 4), f w).sum =
          ∫ w in (-7 / 4 : ℝ)..(7 / 4 : ℝ), f w := by
      have h1 :
          (sharpIntervals.map fun t ↦
              ∫ w in ((t.1 : ℝ) / 4)..(((t.1 + 1 : ℤ) : ℝ) / 4), f w) =
            (([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List ℤ).map fun k : ℤ ↦
              ∫ w in ((k : ℝ) / 4)..(((k + 1 : ℤ) : ℝ) / 4), f w) := by
        rw [← hk_eq, List.map_map]; rfl
      rw [h1]
      let a : ℕ → ℝ := fun i ↦ ((i : ℝ) - 7) / 4
      have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
        (f := f) (μ := volume) (a := a) (n := 14) fun i _ ↦ hf_cont.intervalIntegrable _ _
      rw [show a 0 = -7 / 4 by dsimp [a]; norm_num,
        show a 14 = 7 / 4 by dsimp [a]; norm_num] at hsum_adj
      rw [← hsum_adj]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, a]
      norm_num; ring
    have hsum_eq :
        (1 / 4 : ℝ) * ((S_int : ℝ) / 10000) =
          (sharpIntervals.map fun t ↦ (1 / 4 : ℝ) * ((t.2.2.2.2.2 : ℝ) / 10000)).sum := by
      have hS_real : (S_int : ℝ) = (sharpIntervals.map fun t ↦ (t.2.2.2.2.2 : ℝ)).sum := by
        simp only [S_int, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_natCast]
      have hmap :
          (sharpIntervals.map fun t ↦ (1 / 4 : ℝ) * ((t.2.2.2.2.2 : ℝ) / 10000)) =
            (sharpIntervals.map fun t ↦ (t.2.2.2.2.2 : ℝ)).map
              (fun z : ℝ ↦ (1 / 40000 : ℝ) * z) := by
        rw [List.map_map]; congr 1; ext t; dsimp; ring
      rw [hmap, List.sum_map_mul_left,
        show List.map (fun z : ℝ ↦ z) (sharpIntervals.map fun t ↦ (t.2.2.2.2.2 : ℝ)) =
          sharpIntervals.map fun t ↦ (t.2.2.2.2.2 : ℝ) from List.map_id _, ← hS_real]
      ring
    exact hsum_eq.trans_le (hlist_sum.trans_eq hsplit)
  have hexp54_lt : Real.exp (-(5 : ℝ) / 4) < (250 / 321 : ℝ) ^ 5 := by
    have hpow : Real.exp (-(5 : ℝ) / 4) = (Real.exp (1 / 4 : ℝ))⁻¹ ^ 5 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; norm_num
    have hinv : (Real.exp (1 / 4 : ℝ))⁻¹ < (250 / 321 : ℝ) := by
      have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 321 / 250) exp_one_quarter_gt
      exact h.trans_eq (by norm_num)
    rw [hpow]
    exact pow_lt_pow_left₀ hinv (inv_nonneg.mpr (Real.exp_pos _).le) (by norm_num)
  have hrat_real :
      (250 / 321 : ℝ) ^ 5 <
        (1 / 4 : ℝ) * ((17 / 20 : ℝ) / (1773 / 1000 : ℝ)) * ((S_int : ℝ) / 10000) := by
    have hr : (250 : ℝ) ^ 5 * 80 * 1773 * 10000 < (321 : ℝ) ^ 5 * 17 * 1000 * (S_int : ℝ) := by
      exact_mod_cast hrat_ineq
    have hdiv := div_lt_div_of_pos_right hr
      (by positivity : (0 : ℝ) < (321 : ℝ) ^ 5 * 80 * 1773 * 10000)
    linarith [
      show ((250 : ℝ) ^ 5 * 80 * 1773 * 10000) / ((321 : ℝ) ^ 5 * 80 * 1773 * 10000) =
        (250 / 321 : ℝ) ^ 5 by ring,
      show ((321 : ℝ) ^ 5 * 17 * 1000 * (S_int : ℝ)) / ((321 : ℝ) ^ 5 * 80 * 1773 * 10000) =
        (1 / 4 : ℝ) * ((17 / 20 : ℝ) / (1773 / 1000 : ℝ)) * ((S_int : ℝ) / 10000) by ring]
  have hpi_le : (17 / 20 : ℝ) / (1773 / 1000 : ℝ) ≤ (17 / 20 : ℝ) / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos) sqrt_pi_lt_rat.le
  have hS_nonneg : 0 ≤ (S_int : ℝ) := by
    have : 0 ≤ S_int := List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; positivity
    exact_mod_cast this
  calc Real.exp (-(5 : ℝ) / 4)
      < (250 / 321 : ℝ) ^ 5 := hexp54_lt
    _ < (1 / 4 : ℝ) * ((17 / 20 : ℝ) / (1773 / 1000 : ℝ)) * ((S_int : ℝ) / 10000) := hrat_real
    _ = ((17 / 20 : ℝ) / (1773 / 1000 : ℝ)) * ((1 / 4 : ℝ) * ((S_int : ℝ) / 10000)) := by ring
    _ ≤ ((17 / 20 : ℝ) / Real.sqrt Real.pi) * ∫ w in (-7 / 4 : ℝ)..(7 / 4 : ℝ), f w :=
        mul_le_mul hpi_le hsum_real (by positivity) (by positivity)
    _ = ∫ w in (-7 / 4 : ℝ)..(7 / 4 : ℝ), ((17 / 20 : ℝ) / Real.sqrt Real.pi) * f w :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ z : ℝ, sharpTestBCF z ∂ProbabilityTheory.gaussianReal 0 1 := integral_sharpTestBCF_ge

/-! ### 5. Main Sharp Asymptotic Lower Bound -/

/-- Unconditional sharp asymptotic lower bound: with `s_n = nazarovSharpS n` and
`r_n = nazarovRadius n`, eventually
`e^{-5/4} √n ≤ nazarovExpectedInfluenceRHS n (nazarovSharpS n) (nazarovRadius n)`. -/
theorem eventually_nazarovExpectedInfluenceRHS_sharp_ge :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(5 : ℝ) / 4) * Real.sqrt (n : ℝ) ≤
        nazarovExpectedInfluenceRHS n (nazarovSharpS n) (nazarovRadius n) := by
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := eventually_nazarovInfluenceIntegrand_sharp_uniform_ge
  have hlim_prod :
      Tendsto
        (fun n : ℕ ↦
          (1 - δ n) * ∫ x : EuclideanSpace ℝ (Fin n),
            sharpTestBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
        atTop (𝓝 (∫ z : ℝ, sharpTestBCF z ∂ProbabilityTheory.gaussianReal 0 1)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - δ n) atTop (𝓝 ((1 : ℝ) - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim
    simpa using h1.mul tendsto_integral_sharpTestBCF
  filter_upwards [eventually_ge_atTop 4, hδ_ev,
    hlim_prod.eventually (Ioi_mem_nhds exp_neg_five_fourths_lt_limitIntegral)] with
    n hn ⟨h1δ_nonneg, hpt⟩ hlim_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hint_RHS :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        nazarovInfluenceIntegrand n (nazarovSharpS n) (nazarovRadius n) x / Real.sqrt n)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_nazarovInfluenceIntegrand hn (nazarovSharpS n) (nazarovRadius_nonneg n)).div_const _
  have hcoe : ∀ y : ℝ, sharpTestBCF y = sharpTestFun y := fun _ ↦ rfl
  have hint_test :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 - δ n) * sharpTestBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine Integrable.of_bound ?_ ((1 - δ n) * ((17 / 20 : ℝ) * Real.exp 2)) ?_
    · have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 - δ n) * sharpTestBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))) :=
        measurable_const.mul (sharpTestBCF.continuous.measurable.comp (by fun_prop))
      exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [hcoe, Real.norm_of_nonneg (mul_nonneg h1δ_nonneg (sharpTestFun_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_of_nonneg (sharpTestFun_nonneg _)] using
          sharpTestFun_le ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))))
        h1δ_nonneg
  have h_ae :
      ∀ x : EuclideanSpace ℝ (Fin n),
        (1 - δ n) * sharpTestBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))) ≤
          nazarovInfluenceIntegrand n (nazarovSharpS n) (nazarovRadius n) x / Real.sqrt n := by
    intro x
    have hdiv_eq :
        ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))) / Real.sqrt 2 = sharpW n x := by
      have hs2n : Real.sqrt (2 * (n : ℝ)) * Real.sqrt 2 = 2 * Real.sqrt n := by
        rw [Real.sqrt_mul zero_le_two, mul_right_comm, Real.mul_self_sqrt zero_le_two, mul_comm]
      dsimp [sharpW]; rw [div_div, hs2n]
    rw [hcoe]; dsimp [sharpTestFun]; rw [hdiv_eq]
    by_cases hw : |sharpW n x| ≤ 2
    · have hcut := mul_le_mul_of_nonneg_right (sharpCutoff_le_one (sharpW n x))
        (by positivity : 0 ≤ (17 / 20 : ℝ) *
          Real.exp (sharpW n x - (17 / 20 : ℝ) * Real.exp (sharpW n x)))
      rw [one_mul] at hcut
      exact (mul_le_mul_of_nonneg_left hcut h1δ_nonneg).trans (hpt x hw)
    · push Not at hw
      rw [sharpCutoff_eq_zero_of_two_le_abs hw.le, zero_mul, mul_zero]
      exact div_nonneg
        (nazarovInfluenceIntegrand_nonneg (by omega) (nazarovSharpS n) (nazarovRadius_nonneg n) x)
        hsn_pos.le
  have hint_le :
      (1 - δ n) * ∫ x : EuclideanSpace ℝ (Fin n),
          sharpTestBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        nazarovExpectedInfluenceRHS n (nazarovSharpS n) (nazarovRadius n) / Real.sqrt n := by
    rw [← MeasureTheory.integral_const_mul, nazarovExpectedInfluenceRHS_apply,
      ← MeasureTheory.integral_div]
    exact MeasureTheory.integral_mono hint_test hint_RHS h_ae
  have hdiv_ge :
      Real.exp (-(5 : ℝ) / 4) ≤
        nazarovExpectedInfluenceRHS n (nazarovSharpS n) (nazarovRadius n) / Real.sqrt n :=
    hlim_gt.le.trans hint_le
  exact (le_div_iff₀ hsn_pos).mp hdiv_ge

/-- Epsilon-relaxed sharp asymptotic lower bound corollary: for every `ε > 0`, eventually
`(e^{-5/4} - ε) √n ≤ nazarovExpectedInfluenceRHS n (nazarovSharpS n) (nazarovRadius n)`. -/
theorem eventually_nazarovExpectedInfluenceRHS_sharp_eps_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.exp (-(5 : ℝ) / 4) - ε) * Real.sqrt (n : ℝ) ≤
        nazarovExpectedInfluenceRHS n (nazarovSharpS n) (nazarovRadius n) := by
  filter_upwards [eventually_nazarovExpectedInfluenceRHS_sharp_ge] with n hn
  have hle : (Real.exp (-(5 : ℝ) / 4) - ε) * Real.sqrt (n : ℝ) ≤
      Real.exp (-(5 : ℝ) / 4) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)
  exact hle.trans hn

end Papers.arxiv_2508_20079
