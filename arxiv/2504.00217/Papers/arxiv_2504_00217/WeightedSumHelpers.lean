module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.LMixingBridge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Auxiliary Calculus, Hölder, and Interpolation Helpers for Weighted $L$-Mixing Sums

Internal helper definitions and analytic lemmas supporting the proof of Theorem 1
(`thm:L_mixing_sum`, `arXiv:2504.00217v2`) in `Papers.arxiv_2504_00217.WeightedSumBound`,
including real inner-product derivatives, the radial polynomial map `polyG`, a triple Hölder
estimate, and fundamental-theorem-of-calculus identities along piecewise-linear partial-sum
segments.
-/

public section

namespace Papers.arxiv_2504_00217.WeightedSumInternal

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Real part of the complex inner product on `E`. -/
def reInner (x y : E) : ℝ := (inner ℂ x y).re

lemma reInner_def (x y : E) : reInner x y = (inner ℂ x y).re := by rfl

private lemma reInner_self (x : E) : reInner x x = ‖x‖ ^ 2 := by
  simp only [reInner, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re]

lemma reInner_symm (x y : E) : reInner x y = reInner y x := by
  simp only [reInner, ← inner_conj_symm x y, Complex.conj_re]

lemma reInner_add_left (x y z : E) : reInner (x + y) z = reInner x z + reInner y z := by
  simp only [reInner, inner_add_left, Complex.add_re]

private lemma reInner_add_right (x y z : E) : reInner x (y + z) = reInner x y + reInner x z := by
  rw [reInner_symm, reInner_add_left, reInner_symm y x, reInner_symm z x]

lemma reInner_sub_right (x y z : E) : reInner x (y - z) = reInner x y - reInner x z := by
  simp only [reInner, inner_sub_right, Complex.sub_re]

lemma reInner_sub_left (x y z : E) : reInner (x - y) z = reInner x z - reInner y z := by
  rw [reInner_symm, reInner_sub_right, reInner_symm z x, reInner_symm z y]

lemma reInner_smul_real_left (r : ℝ) (x y : E) : reInner (r • x) y = r * reInner x y := by
  rw [reInner, ← algebraMap_smul ℂ r x, inner_smul_left, Complex.coe_algebraMap,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  rfl

private lemma reInner_smul_real_right (r : ℝ) (x y : E) : reInner x (r • y) = r * reInner x y := by
  rw [reInner_symm, reInner_smul_real_left, reInner_symm]

lemma abs_reInner_le (x y : E) : |reInner x y| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm (inner ℂ x y)).trans (norm_inner_le_norm x y)

private lemma hasDerivAt_norm_sq_add_smul (u v : E) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖u + t • v‖ ^ 2) (2 * reInner (u + r • v) v) r := by
  have hfun : (fun t : ℝ ↦ ‖u + t • v‖ ^ 2) =
      fun t : ℝ ↦ ‖u‖ ^ 2 + 2 * t * reInner u v + t ^ 2 * ‖v‖ ^ 2 := funext fun t ↦ by
    rw [← reInner_self (u + t • v), reInner_add_left, reInner_add_right, reInner_add_right,
      reInner_smul_real_right, reInner_smul_real_left, reInner_smul_real_right,
      reInner_smul_real_left, reInner_self, reInner_self, reInner_symm v u]
    ring
  rw [hfun]
  have h1 := (((hasDerivAt_id r).const_mul 2).mul_const (reInner u v)).const_add (‖u‖ ^ 2)
  have h2 := ((hasDerivAt_id r).pow 2).mul_const (‖v‖ ^ 2)
  refine (h1.add h2).congr_deriv ?_
  rw [reInner_add_left, reInner_smul_real_left, reInner_self]; simp; ring

/-- Radial homogeneity-$(2q - 1)$ map $x \mapsto \|x\|^{2(q-1)} x$ on `E`. -/
noncomputable def polyG (q : ℝ≥0) (x : E) : E :=
  if q ≤ 1 then x else (‖x‖ ^ 2) ^ ((q : ℝ) - 1) • x

lemma polyG_def (q : ℝ≥0) (x : E) :
    polyG q x = if q ≤ 1 then x else (‖x‖ ^ 2) ^ ((q : ℝ) - 1) • x := by rfl

/-- Directional derivative of `polyG q` at `x` along direction `v`. -/
noncomputable def polyGDeriv (q : ℝ≥0) (x v : E) : E :=
  if q ≤ 1 then v
  else (‖x‖ ^ 2) ^ ((q : ℝ) - 1) • v +
    (2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * reInner x v) • x

lemma polyGDeriv_def (q : ℝ≥0) (x v : E) :
    polyGDeriv q x v =
      if q ≤ 1 then v
      else (‖x‖ ^ 2) ^ ((q : ℝ) - 1) • v +
        (2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * reInner x v) • x := by rfl

lemma hasDerivAt_polyG (u v : E) (q : ℝ≥0) (_hq : 1 ≤ q) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polyG q (u + t • v)) (polyGDeriv q (u + r • v) v) r := by
  classical
  have hlin : HasDerivAt (fun t : ℝ ↦ u + t • v) v r := by
    simpa only [id, one_smul] using ((hasDerivAt_id r).smul_const v).const_add u
  by_cases hq1 : q ≤ 1
  · simpa only [polyG, polyGDeriv, hq1, ↓reduceIte] using hlin
  · have hqgt : (1 : ℝ) < (q : ℝ) := by
      exact_mod_cast lt_of_not_ge hq1
    by_cases hx0 : u + r • v = 0
    · have hderiv0 : polyGDeriv q (u + r • v) v = 0 := by
        simp only [polyGDeriv, hq1, ↓reduceIte]
        rw [hx0, norm_zero, zero_pow two_ne_zero,
          Real.zero_rpow (by linarith : (q : ℝ) - 1 ≠ 0), zero_smul, smul_zero, add_zero]
      rw [hderiv0]
      simp only [polyG, hq1, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto]
      have hsub : ∀ t : ℝ, u + t • v = (t - r) • v := fun t ↦ by
        calc u + t • v = (u + r • v) + (t - r) • v := by rw [sub_smul]; abel
          _ = (t - r) • v := by rw [hx0, zero_add]
      have h0 : (‖u + r • v‖ ^ 2) ^ ((q : ℝ) - 1) • (u + r • v) = 0 := by
        rw [hx0, smul_zero]
      have hbound : ∀ t : ℝ,
          ‖t - r‖⁻¹ * ‖(‖u + t • v‖ ^ 2) ^ ((q : ℝ) - 1) • (u + t • v) -
              (‖u + r • v‖ ^ 2) ^ ((q : ℝ) - 1) • (u + r • v) - (t - r) • (0 : E)‖ ≤
            ((‖t - r‖ * ‖v‖) ^ 2) ^ ((q : ℝ) - 1) * ‖v‖ := fun t ↦ by
        rw [h0, smul_zero, sub_zero, sub_zero, hsub t, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), norm_smul]
        by_cases htr : t = r
        · subst htr; simp [Real.zero_rpow (by linarith : (q : ℝ) - 1 ≠ 0)]
        · have hne : ‖t - r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr htr)
          have heq : ‖t - r‖⁻¹ * (((‖t - r‖ * ‖v‖) ^ 2) ^ ((q : ℝ) - 1) * (‖t - r‖ * ‖v‖)) =
              ((‖t - r‖ * ‖v‖) ^ 2) ^ ((q : ℝ) - 1) * ‖v‖ := by
            field_simp [hne]
          exact heq.le
      have hcont : Continuous (fun t : ℝ ↦ ((‖t - r‖ * ‖v‖) ^ 2) ^ ((q : ℝ) - 1) * ‖v‖) :=
        ((((continuous_id.sub continuous_const).norm.mul continuous_const).pow 2).rpow_const
          fun _ ↦ Or.inr (by linarith)).mul continuous_const
      have htend : Tendsto (fun t : ℝ ↦ ((‖t - r‖ * ‖v‖) ^ 2) ^ ((q : ℝ) - 1) * ‖v‖)
          (𝓝 r) (𝓝 0) := by
        simpa [sub_self, Real.zero_rpow (by linarith : (q : ℝ) - 1 ≠ 0)] using
          hcont.tendsto r
      exact squeeze_zero (fun _ ↦ by positivity) hbound htend
    · have hsq_ne : ‖u + r • v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
      have hpow : HasDerivAt (fun t : ℝ ↦ (‖u + t • v‖ ^ 2) ^ ((q : ℝ) - 1))
          (2 * ((q : ℝ) - 1) * (‖u + r • v‖ ^ 2) ^ ((q : ℝ) - 2) * reInner (u + r • v) v) r := by
        have hd := (Real.hasDerivAt_rpow_const (p := (q : ℝ) - 1) (Or.inl hsq_ne)).comp r
          (hasDerivAt_norm_sq_add_smul u v r)
        refine hd.congr_deriv ?_
        rw [show ((q : ℝ) - 1) - 1 = (q : ℝ) - 2 by ring]; ring
      simp only [polyG, polyGDeriv, hq1, ↓reduceIte]
      convert (hpow.smul hlin) using 1

lemma norm_polyGDeriv_le (q : ℝ≥0) (hq : 1 ≤ q) (x v : E) :
    ‖polyGDeriv q x v‖ ≤ (2 * (q : ℝ) - 1) * ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := by
  classical
  by_cases hq1 : q ≤ 1
  · obtain rfl : q = 1 := le_antisymm hq1 hq
    simp only [polyGDeriv, le_refl, ↓reduceIte, NNReal.coe_one]
    norm_num
  · have hqgt : (1 : ℝ) < (q : ℝ) := by
      exact_mod_cast lt_of_not_ge hq1
    by_cases hx0 : x = 0
    · simp only [polyGDeriv, hq1, ↓reduceIte]
      rw [hx0, norm_zero, zero_pow two_ne_zero,
        Real.zero_rpow (by linarith : (q : ℝ) - 1 ≠ 0), zero_smul, smul_zero, add_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)) (norm_nonneg _)
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      simp only [polyGDeriv, hq1, ↓reduceIte]
      have h1 : ‖(‖x‖ ^ 2) ^ ((q : ℝ) - 1) • v‖ = ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _),
          ← Real.rpow_two ‖x‖, ← Real.rpow_mul hxpos.le]
        congr 2; ring
      have h2 : ‖(2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * reInner x v) • x‖ ≤
          2 * ((q : ℝ) - 1) * ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
        have hexp : (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * (‖x‖ * ‖v‖) * ‖x‖ =
            ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := by
          calc (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * (‖x‖ * ‖v‖) * ‖x‖
              = ((‖x‖ ^ (2 : ℝ)) ^ ((q : ℝ) - 2) * ‖x‖ ^ (2 : ℝ)) * ‖v‖ := by
                rw [Real.rpow_two]; ring
            _ = (‖x‖ ^ (2 * ((q : ℝ) - 2)) * ‖x‖ ^ (2 : ℝ)) * ‖v‖ := by
                rw [← Real.rpow_mul hxpos.le]
            _ = ‖x‖ ^ (2 * ((q : ℝ) - 2) + 2) * ‖v‖ := by rw [← Real.rpow_add hxpos]
            _ = ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := by congr 2; ring
        calc 2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * |reInner x v| * ‖x‖
            ≤ 2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * (‖x‖ * ‖v‖) * ‖x‖ := by
              have hnn : 0 ≤ 2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) :=
                mul_nonneg (by linarith) (Real.rpow_nonneg (sq_nonneg _) _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (abs_reInner_le x v) hnn) hxpos.le
          _ = 2 * ((q : ℝ) - 1) * ((‖x‖ ^ 2) ^ ((q : ℝ) - 2) * (‖x‖ * ‖v‖) * ‖x‖) := by ring
          _ = 2 * ((q : ℝ) - 1) * (‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖) := by rw [hexp]
          _ = 2 * ((q : ℝ) - 1) * ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := by ring
      calc ‖(‖x‖ ^ 2) ^ ((q : ℝ) - 1) • v +
            (2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * reInner x v) • x‖
          ≤ ‖(‖x‖ ^ 2) ^ ((q : ℝ) - 1) • v‖ +
            ‖(2 * ((q : ℝ) - 1) * (‖x‖ ^ 2) ^ ((q : ℝ) - 2) * reInner x v) • x‖ :=
              norm_add_le _ _
        _ ≤ ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ +
            2 * ((q : ℝ) - 1) * ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := add_le_add h1.le h2
        _ = (2 * (q : ℝ) - 1) * ‖x‖ ^ (2 * (q : ℝ) - 2) * ‖v‖ := by ring

lemma stronglyMeasurable_polyG {α : Type*} {m : MeasurableSpace α}
    (q : ℝ≥0) {f : α → E} (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun a ↦ polyG q (f a)) := by
  by_cases hq1 : q ≤ 1
  · simpa only [polyG, hq1, ↓reduceIte] using hf
  · simp only [polyG, hq1, ↓reduceIte]
    exact (((hf.norm.pow 2).measurable.pow_const ((q : ℝ) - 1)).stronglyMeasurable).smul hf

lemma stronglyMeasurable_polyGDeriv {α : Type*} {m : MeasurableSpace α}
    (q : ℝ≥0) {f g : α → E}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun a ↦ polyGDeriv q (f a) (g a)) := by
  by_cases hq1 : q ≤ 1
  · simpa only [polyGDeriv, hq1, ↓reduceIte] using hg
  · simp only [polyGDeriv, hq1, ↓reduceIte]
    have hp1 : StronglyMeasurable[m] (fun a ↦ (‖f a‖ ^ 2) ^ ((q : ℝ) - 1)) :=
      ((hf.norm.pow 2).measurable.pow_const ((q : ℝ) - 1)).stronglyMeasurable
    have hp2 : StronglyMeasurable[m] (fun a ↦ (‖f a‖ ^ 2) ^ ((q : ℝ) - 2)) :=
      ((hf.norm.pow 2).measurable.pow_const ((q : ℝ) - 2)).stronglyMeasurable
    exact (hp1.smul hg).add
      (((stronglyMeasurable_const.mul hp2).mul
        (Complex.continuous_re.comp_stronglyMeasurable (hf.inner hg))).smul hf)

lemma mul_pow_le_add_pow {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {q : ℝ≥0} (hq : 1 ≤ q) :
    a ^ (2 * (q : ℝ) - 2) * b * c ≤ (a + b + c) ^ (2 * (q : ℝ)) := by
  set D := a + b + c
  have hD : 0 ≤ D := by positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rcases hD.eq_or_lt with hD0 | hDpos
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    rw [hb0, hc0, mul_zero]
    exact Real.rpow_nonneg hD _
  · calc a ^ (2 * (q : ℝ) - 2) * b * c
        ≤ D ^ (2 * (q : ℝ) - 2) * D * D := by
          have haD : a ^ (2 * (q : ℝ) - 2) ≤ D ^ (2 * (q : ℝ) - 2) :=
            Real.rpow_le_rpow ha (by linarith) (by linarith)
          exact mul_le_mul (mul_le_mul haD (by linarith) hb (Real.rpow_nonneg hD _))
            (by linarith) hc (mul_nonneg (Real.rpow_nonneg hD _) hD)
      _ = D ^ (2 * (q : ℝ) - 2) * D ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      _ = D ^ ((2 * (q : ℝ) - 2) + 2) := (Real.rpow_add hDpos _ _).symm
      _ = D ^ (2 * (q : ℝ)) := by congr 1; ring

lemma integral_reInner_eq_zero_of_indep [FiniteDimensional ℂ E]
    {μ : Measure Ω} {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ μ)
    {U V : Ω → E} (hUm : StronglyMeasurable[m₁] U) (hVm : StronglyMeasurable[m₂] V)
    (hVint : Integrable V μ) (hUV : Integrable (fun ω ↦ ‖U ω‖ * ‖V ω‖) μ)
    (hVzero : ∫ ω, V ω ∂μ = 0) :
    ∫ ω, reInner (U ω) (V ω) ∂μ = 0 := by
  have := FiniteDimensional.completeSpace ℂ E
  let b := stdOrthonormalBasis ℂ E
  have hexp : ∀ ω, reInner (U ω) (V ω) =
      ∑ i, ((inner ℂ (U ω) (b i)).re * (inner ℂ (b i) (V ω)).re -
        (inner ℂ (U ω) (b i)).im * (inner ℂ (b i) (V ω)).im) := fun ω ↦ by
    rw [reInner, ← b.sum_inner_mul_inner (U ω) (V ω), Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_re]
  simp_rw [hexp]
  have h1 : ∀ i, Continuous fun x : E ↦ (inner ℂ x (b i)).re := fun i ↦
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have h2 : ∀ i, Continuous fun x : E ↦ (inner ℂ (b i) x).re := fun i ↦
    Complex.continuous_re.comp (innerSL ℂ (b i)).continuous
  have h3 : ∀ i, Continuous fun x : E ↦ (inner ℂ x (b i)).im := fun i ↦
    Complex.continuous_im.comp (continuous_id.inner continuous_const)
  have h4 : ∀ i, Continuous fun x : E ↦ (inner ℂ (b i) x).im := fun i ↦
    Complex.continuous_im.comp (innerSL ℂ (b i)).continuous
  have hterm : ∀ i,
      Integrable (fun ω ↦ (inner ℂ (U ω) (b i)).re * (inner ℂ (b i) (V ω)).re) μ ∧
      Integrable (fun ω ↦ (inner ℂ (U ω) (b i)).im * (inner ℂ (b i) (V ω)).im) μ := fun i ↦ by
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    refine ⟨hUV.mono' (((h1 i).comp_stronglyMeasurable (hUm.mono hm₁)).mul
        ((h2 i).comp_stronglyMeasurable (hVm.mono hm₂))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_),
      hUV.mono' (((h3 i).comp_stronglyMeasurable (hUm.mono hm₁)).mul
        ((h4 i).comp_stronglyMeasurable (hVm.mono hm₂))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)⟩
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        (by simpa [hbi] using (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (U ω) (b i)))
        (by simpa [hbi] using (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (b i) (V ω)))
        (abs_nonneg _) (norm_nonneg _)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        (by simpa [hbi] using (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (U ω) (b i)))
        (by simpa [hbi] using (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (b i) (V ω)))
        (abs_nonneg _) (norm_nonneg _)
  have hsub_int : ∀ i, Integrable (fun ω ↦
      (inner ℂ (U ω) (b i)).re * (inner ℂ (b i) (V ω)).re -
      (inner ℂ (U ω) (b i)).im * (inner ℂ (b i) (V ω)).im) μ :=
    fun i ↦ (hterm i).1.sub (hterm i).2
  rw [integral_finsetSum Finset.univ fun i _ ↦ hsub_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_sub (hterm i).1 (hterm i).2]
  have hi_int : Integrable (fun ω ↦ inner ℂ (b i) (V ω)) μ :=
    (innerSL ℂ (b i)).integrable_comp hVint
  have hi_zero : ∫ ω, inner ℂ (b i) (V ω) ∂μ = 0 := by
    rw [integral_inner hVint (b i), hVzero, inner_zero_right]
  have hre0 : ∫ ω, (inner ℂ (b i) (V ω)).re ∂μ = 0 := by
    have hc := by
      let _ : MeasurableSpace Ω := mΩ
      exact Complex.reCLM.integral_comp_comm hi_int
    change ∫ ω, (inner ℂ (b i) (V ω)).re ∂μ = (∫ ω, inner ℂ (b i) (V ω) ∂μ).re at hc
    rw [hc, hi_zero, Complex.zero_re]
  have him0 : ∫ ω, (inner ℂ (b i) (V ω)).im ∂μ = 0 := by
    have hc := by
      let _ : MeasurableSpace Ω := mΩ
      exact Complex.imCLM.integral_comp_comm hi_int
    change ∫ ω, (inner ℂ (b i) (V ω)).im ∂μ = (∫ ω, inner ℂ (b i) (V ω) ∂μ).im at hc
    rw [hc, hi_zero, Complex.zero_im]
  have hUm1 : @Measurable Ω ℝ m₁ _ (fun ω ↦ (inner ℂ (U ω) (b i)).re) :=
    @StronglyMeasurable.measurable Ω ℝ _ m₁ _ _ _ _ ((h1 i).comp_stronglyMeasurable hUm)
  have hVm1 : @Measurable Ω ℝ m₂ _ (fun ω ↦ (inner ℂ (b i) (V ω)).re) :=
    @StronglyMeasurable.measurable Ω ℝ _ m₂ _ _ _ _ ((h2 i).comp_stronglyMeasurable hVm)
  have hUm2 : @Measurable Ω ℝ m₁ _ (fun ω ↦ (inner ℂ (U ω) (b i)).im) :=
    @StronglyMeasurable.measurable Ω ℝ _ m₁ _ _ _ _ ((h3 i).comp_stronglyMeasurable hUm)
  have hVm2 : @Measurable Ω ℝ m₂ _ (fun ω ↦ (inner ℂ (b i) (V ω)).im) :=
    @StronglyMeasurable.measurable Ω ℝ _ m₂ _ _ _ _ ((h4 i).comp_stronglyMeasurable hVm)
  have hind1 : IndepFun (fun ω ↦ (inner ℂ (U ω) (b i)).re) (fun ω ↦ (inner ℂ (b i) (V ω)).re) μ :=
    indep_of_indep_of_le hind (@Measurable.comap_le Ω ℝ m₁ _ _ hUm1)
      (@Measurable.comap_le Ω ℝ m₂ _ _ hVm1)
  have hind2 : IndepFun (fun ω ↦ (inner ℂ (U ω) (b i)).im) (fun ω ↦ (inner ℂ (b i) (V ω)).im) μ :=
    indep_of_indep_of_le hind (@Measurable.comap_le Ω ℝ m₁ _ _ hUm2)
      (@Measurable.comap_le Ω ℝ m₂ _ _ hVm2)
  have hm_re := hind1.integral_mul_eq_mul_integral
    (hUm1.mono hm₁ le_rfl).aestronglyMeasurable (hVm1.mono hm₂ le_rfl).aestronglyMeasurable
  have hm_im := hind2.integral_mul_eq_mul_integral
    (hUm2.mono hm₁ le_rfl).aestronglyMeasurable (hVm2.mono hm₂ le_rfl).aestronglyMeasurable
  change ∫ ω, ((fun ω ↦ (inner ℂ (U ω) (b i)).re) * (fun ω ↦ (inner ℂ (b i) (V ω)).re)) ω ∂μ -
    ∫ ω, ((fun ω ↦ (inner ℂ (U ω) (b i)).im) * (fun ω ↦ (inner ℂ (b i) (V ω)).im)) ω ∂μ = 0
  rw [hm_re, hm_im, hre0, him0, mul_zero, mul_zero, sub_self]

lemma one_le_two_mul_nnreal {q : ℝ≥0} (hq : 1 ≤ q) : (1 : ℝ≥0) ≤ 2 * q :=
  hq.trans (le_mul_of_one_le_left' (by norm_num))

private lemma two_mul_coe_ne_zero {q : ℝ≥0} (hq : 1 ≤ q) : ((2 * q : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
  have hpos : (0 : ℝ≥0) < 2 * q := lt_of_lt_of_le zero_lt_one (one_le_two_mul_nnreal hq)
  exact ENNReal.coe_ne_zero.mpr hpos.ne'

omit [InnerProductSpace ℂ E] in
lemma integrable_norm_rpow_two_mul {μ : Measure Ω} {f : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hf : MemLp f ((2 * q : ℝ≥0) : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ (2 * (q : ℝ))) μ := by
  simpa only [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat] using
    hf.integrable_norm_rpow (two_mul_coe_ne_zero hq) ENNReal.coe_ne_top

omit [InnerProductSpace ℂ E] in
lemma integrable_triple_norm_pow {μ : Measure Ω} {S A B : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hS : MemLp S ((2 * q : ℝ≥0) : ℝ≥0∞) μ) (hA : MemLp A ((2 * q : ℝ≥0) : ℝ≥0∞) μ)
    (hB : MemLp B ((2 * q : ℝ≥0) : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ ‖S ω‖ ^ (2 * (q : ℝ) - 2) * ‖A ω‖ * ‖B ω‖) μ := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hD_int : Integrable (fun ω ↦ (‖S ω‖ + ‖A ω‖ + ‖B ω‖) ^ (2 * (q : ℝ))) μ :=
    (integrable_norm_rpow_two_mul hq ((hS.norm.add hA.norm).add hB.norm)).congr
      (Eventually.of_forall fun ω ↦ by
        change ‖‖S ω‖ + ‖A ω‖ + ‖B ω‖‖ ^ (2 * (q : ℝ)) = _
        rw [Real.norm_of_nonneg (by positivity)])
  have hS_pow : AEStronglyMeasurable (fun ω ↦ ‖S ω‖ ^ (2 * (q : ℝ) - 2)) μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      hS.aestronglyMeasurable.norm
  refine hD_int.mono' ((hS_pow.mul hA.aestronglyMeasurable.norm).mul hB.aestronglyMeasurable.norm)
      (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (norm_nonneg _)) (norm_nonneg _))]
  exact mul_pow_le_add_pow (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hq

omit [InnerProductSpace ℂ E] in
lemma eLpNorm_toReal_eq_integral_rpow {μ : Measure Ω} {f : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hf : MemLp f ((2 * q : ℝ≥0) : ℝ≥0∞) μ) :
    (eLpNorm f ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal =
      (∫ ω, ‖f ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ ((2 * (q : ℝ))⁻¹) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (two_mul_coe_ne_zero hq) ENNReal.coe_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun ω ↦
      Real.rpow_nonneg (norm_nonneg _) _) _),
    ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat]

omit [InnerProductSpace ℂ E] in
lemma holder_triple_bound {μ : Measure Ω} {S A B : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hS : MemLp S ((2 * q : ℝ≥0) : ℝ≥0∞) μ) (hA : MemLp A ((2 * q : ℝ≥0) : ℝ≥0∞) μ)
    (hB : MemLp B ((2 * q : ℝ≥0) : ℝ≥0∞) μ) :
    ∫ ω, ‖S ω‖ ^ (2 * (q : ℝ) - 2) * ‖A ω‖ * ‖B ω‖ ∂μ ≤
      (∫ ω, ‖S ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (((q : ℝ) - 1) / (q : ℝ)) *
        (eLpNorm A ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
        (eLpNorm B ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hmk2 : ∀ {f : Ω → E}, MemLp f ((2 * q : ℝ≥0) : ℝ≥0∞) μ →
      MemLp (fun ω ↦ ‖f ω‖ ^ (q : ℝ)) 2 μ := fun {f} hf ↦
    (memLp_two_iff_integrable_sq_norm
      ((continuous_id.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg q)).comp_aestronglyMeasurable
        hf.aestronglyMeasurable.norm)).mpr
      ((integrable_norm_rpow_two_mul hq hf).congr (Eventually.of_forall fun ω ↦ by
        change ‖f ω‖ ^ (2 * (q : ℝ)) = ‖‖f ω‖ ^ (q : ℝ)‖ ^ 2
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_two,
          ← Real.rpow_mul (norm_nonneg _), mul_comm]))
  have hA2 := hmk2 hA
  have hB2 := hmk2 hB
  have h22 : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hAB_pow : ∫ ω, (‖A ω‖ * ‖B ω‖) ^ (q : ℝ) ∂μ ≤
      (∫ ω, ‖A ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ ω, ‖B ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / 2 : ℝ) := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by simpa using hA2) (by simpa using hB2)
    have hL : ∫ ω, ((fun x ↦ ‖A x‖ ^ (q : ℝ)) * (fun x ↦ ‖B x‖ ^ (q : ℝ))) ω ∂μ =
        ∫ ω, (‖A ω‖ * ‖B ω‖) ^ (q : ℝ) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦
        (Real.mul_rpow (norm_nonneg _) (norm_nonneg _)).symm)
    have hRA : ∫ ω, (‖A ω‖ ^ (q : ℝ)) ^ (2 : ℝ) ∂μ = ∫ ω, ‖A ω‖ ^ (2 * (q : ℝ)) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [← Real.rpow_mul (norm_nonneg _), mul_comm])
    have hRB : ∫ ω, (‖B ω‖ ^ (q : ℝ)) ^ (2 : ℝ) ∂μ = ∫ ω, ‖B ω‖ ^ (2 * (q : ℝ)) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [← Real.rpow_mul (norm_nonneg _), mul_comm])
    have hcs' : ∫ ω, ((fun x ↦ ‖A x‖ ^ (q : ℝ)) * (fun x ↦ ‖B x‖ ^ (q : ℝ))) ω ∂μ ≤
        (∫ ω, (‖A ω‖ ^ (q : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫ ω, (‖B ω‖ ^ (q : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hcs
    rwa [hL, hRA, hRB] at hcs'
  have hAB_int_q : Integrable (fun ω ↦ (‖A ω‖ * ‖B ω‖) ^ (q : ℝ)) μ :=
    (hA2.integrable_mul hB2).congr (Eventually.of_forall fun ω ↦
      (Real.mul_rpow (norm_nonneg _) (norm_nonneg _)).symm)
  have hAB_rpow : (∫ ω, (‖A ω‖ * ‖B ω‖) ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) ≤
      (eLpNorm A ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
        (eLpNorm B ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
    have hnnA : 0 ≤ ∫ ω, ‖A ω‖ ^ (2 * (q : ℝ)) ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hnnB : 0 ≤ ∫ ω, ‖B ω‖ ^ (2 * (q : ℝ)) ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hnnAB : 0 ≤ ∫ ω, (‖A ω‖ * ‖B ω‖) ^ (q : ℝ) ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
    rw [eLpNorm_toReal_eq_integral_rpow hq hA, eLpNorm_toReal_eq_integral_rpow hq hB]
    calc (∫ ω, (‖A ω‖ * ‖B ω‖) ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ))
        ≤ ((∫ ω, ‖A ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / 2 : ℝ) *
            (∫ ω, ‖B ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / (q : ℝ)) :=
          Real.rpow_le_rpow hnnAB hAB_pow (by positivity)
      _ = ((∫ ω, ‖A ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / (q : ℝ)) *
            ((∫ ω, ‖B ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / (q : ℝ)) :=
          Real.mul_rpow (Real.rpow_nonneg hnnA _) (Real.rpow_nonneg hnnB _)
      _ = (∫ ω, ‖A ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ ((2 * (q : ℝ))⁻¹) *
            (∫ ω, ‖B ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ ((2 * (q : ℝ))⁻¹) := by
          rw [← Real.rpow_mul hnnA, ← Real.rpow_mul hnnB]; congr 2 <;> ring
  by_cases hqle : q ≤ 1
  · obtain rfl : q = 1 := le_antisymm hqle hq
    simpa using hAB_rpow
  · have hqgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_not_ge hqle
    set p₁ : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    set p₂ : ℝ := (q : ℝ)
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hconj : p₁.HolderConjugate p₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp only [p₁]; rw [one_lt_div hqm1_pos]; linarith, ?_⟩
      dsimp only [p₁, p₂]; rw [inv_div]; field_simp [hq_pos.ne']; ring
    have hexp_p1 : ∀ x : ℝ, 0 ≤ x → (x ^ (2 * (q : ℝ) - 2)) ^ p₁ = x ^ (2 * (q : ℝ)) :=
      fun x hx ↦ by
        rw [← Real.rpow_mul hx]; congr 1
        dsimp only [p₁]; field_simp [hqm1_pos.ne']
    have hS_pow : MemLp (fun ω ↦ ‖S ω‖ ^ (2 * (q : ℝ) - 2)) (ENNReal.ofReal p₁) μ := by
      have hp1_pos : 0 < p₁ := div_pos hq_pos hqm1_pos
      have hS_meas : AEStronglyMeasurable (fun ω ↦ ‖S ω‖ ^ (2 * (q : ℝ) - 2)) μ :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
          hS.aestronglyMeasurable.norm
      refine (integrable_norm_rpow_iff hS_meas
        (ENNReal.ofReal_ne_zero_iff.mpr hp1_pos) ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hp1_pos.le]
      exact (integrable_norm_rpow_two_mul hq hS).congr (Eventually.of_forall fun ω ↦ by
        change ‖S ω‖ ^ (2 * (q : ℝ)) = ‖‖S ω‖ ^ (2 * (q : ℝ) - 2)‖ ^ p₁
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          hexp_p1 ‖S ω‖ (norm_nonneg _)])
    have hAB_mem : MemLp (fun ω ↦ ‖A ω‖ * ‖B ω‖) (ENNReal.ofReal p₂) μ := by
      refine (integrable_norm_rpow_iff
        (hA.aestronglyMeasurable.norm.mul hB.aestronglyMeasurable.norm)
        (ENNReal.ofReal_ne_zero_iff.mpr hq_pos) ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hq_pos.le]
      exact hAB_int_q.congr (Eventually.of_forall fun ω ↦ by
        change (‖A ω‖ * ‖B ω‖) ^ (q : ℝ) = ‖‖A ω‖ * ‖B ω‖‖ ^ p₂
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hS_pow hAB_mem
    have hS_eq : (∫ ω, ((fun x ↦ ‖S x‖ ^ (2 * (q : ℝ) - 2)) ω) ^ p₁ ∂μ) ^ (1 / p₁) =
        (∫ ω, ‖S ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (((q : ℝ) - 1) / (q : ℝ)) := by
      rw [show 1 / p₁ = ((q : ℝ) - 1) / (q : ℝ) by dsimp only [p₁]; rw [one_div_div]]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ hexp_p1 ‖S ω‖ (norm_nonneg _))
    simp_rw [mul_assoc]
    calc ∫ ω, ‖S ω‖ ^ (2 * (q : ℝ) - 2) * (‖A ω‖ * ‖B ω‖) ∂μ
        ≤ (∫ ω, ‖S ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (((q : ℝ) - 1) / (q : ℝ)) *
            (∫ ω, (‖A ω‖ * ‖B ω‖) ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) := by
          rw [← hS_eq]; exact hhold
      _ ≤ (∫ ω, ‖S ω‖ ^ (2 * (q : ℝ)) ∂μ) ^ (((q : ℝ) - 1) / (q : ℝ)) *
            ((eLpNorm A ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
              (eLpNorm B ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) :=
          mul_le_mul_of_nonneg_left hAB_rpow
            (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _) _)

/-- Weighted partial sum $\sum_{i < k} w_i Y_i(\omega)$. -/
def partialSum (w : ℕ → ℂ) (Y : ℕ → Ω → E) (k : ℕ) (ω : Ω) : E :=
  ∑ i ∈ Finset.range k, w i • Y i ω

omit mΩ in
lemma partialSum_def (w : ℕ → ℂ) (Y : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    partialSum w Y k ω = ∑ i ∈ Finset.range k, w i • Y i ω := by rfl

/-- Linear interpolation between `partialSum w Y k` and `partialSum w Y (k + 1)`. -/
noncomputable def segSum (w : ℕ → ℂ) (Y : ℕ → Ω → E) (k : ℕ) (r : ℝ) (ω : Ω) : E :=
  partialSum w Y k ω + r • (w k • Y k ω)

omit mΩ in
lemma segSum_def (w : ℕ → ℂ) (Y : ℕ → Ω → E) (k : ℕ) (r : ℝ) (ω : Ω) :
    segSum w Y k r ω = partialSum w Y k ω + r • (w k • Y k ω) := by rfl

/-- $2q$-th moment $\mathbb{E}[\|\mathrm{segSum}(w, Y, k, r)\|^{2q}]$ along segment `k`. -/
noncomputable def phiSeg (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (k : ℕ) (r : ℝ) : ℝ :=
  ∫ ω, ‖segSum w Y k r ω‖ ^ (2 * (q : ℝ)) ∂μ

lemma phiSeg_def (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (k : ℕ) (r : ℝ) :
    phiSeg μ w Y q k r = ∫ ω, ‖segSum w Y k r ω‖ ^ (2 * (q : ℝ)) ∂μ := by rfl

/-- Derivative integrand of `phiSeg` with respect to the interpolation parameter `r`. -/
noncomputable def dSeg (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (k : ℕ) (r : ℝ) : ℝ :=
  (2 * (q : ℝ)) *
    ∫ ω, (‖segSum w Y k r ω‖ ^ 2) ^ ((q : ℝ) - 1) * reInner (segSum w Y k r ω) (w k • Y k ω) ∂μ

lemma dSeg_def (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (k : ℕ) (r : ℝ) :
    dSeg μ w Y q k r =
      (2 * (q : ℝ)) *
        ∫ ω, (‖segSum w Y k r ω‖ ^ 2) ^ ((q : ℝ) - 1) *
          reInner (segSum w Y k r ω) (w k • Y k ω) ∂μ := by rfl

lemma intervalIntegrable_of_continuousOn_Icc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b :=
  (hf.mono (by rw [Set.uIcc_of_le hab]; exact fun u hu ↦ ⟨ha.trans hu.1,
    hu.2.trans hb⟩)).intervalIntegrable

private lemma stronglyMeasurable_partialSum {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (partialSum w Y k) := by
  classical
  induction k with
  | zero =>
      have h0 : partialSum w Y 0 = fun _ ↦ (0 : E) := by ext ω; simp [partialSum]
      rw [h0]; exact stronglyMeasurable_const
  | succ k ih =>
      have hfun : partialSum w Y (k + 1) = fun ω ↦ partialSum w Y k ω + w k • Y k ω := by
        ext ω; simp [partialSum, Finset.sum_range_succ]
      rw [hfun]
      exact (ih.mono (hY.pastFuture.mono_past (Nat.le_succ k))).add
        (((hY.stronglyMeasurable k).mono (hY.pastFuture.mono_past (Nat.le_succ k))).const_smul
          (w k))

lemma stronglyMeasurable_segSum {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) (k : ℕ) (r : ℝ) :
    StronglyMeasurable[ℱ k] (segSum w Y k r) :=
  (stronglyMeasurable_partialSum hY w k).add
    (((hY.stronglyMeasurable k).const_smul (w k)).const_smul r)

lemma stronglyMeasurable_segSum_prod {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) (k : ℕ) :
    StronglyMeasurable (fun p : ℝ × Ω ↦ segSum w Y k p.1 p.2) := by
  have h1 : StronglyMeasurable (fun p : ℝ × Ω ↦ partialSum w Y k p.2) :=
    ((stronglyMeasurable_partialSum hY w k).mono (hY.pastFuture.past_le k)).comp_measurable
      measurable_snd
  have hYk : StronglyMeasurable (fun p : ℝ × Ω ↦ w k • Y k p.2) :=
    (((hY.stronglyMeasurable k).mono (hY.pastFuture.past_le k)).const_smul
      (w k)).comp_measurable measurable_snd
  have hFst : StronglyMeasurable (fun p : ℝ × Ω ↦ p.1) :=
    continuous_id.stronglyMeasurable.comp_measurable measurable_fst
  have h2 : StronglyMeasurable (fun p : ℝ × Ω ↦ p.1 • (w k • Y k p.2)) :=
    (continuous_fst.smul continuous_snd).comp_stronglyMeasurable (hFst.prodMk hYk)
  exact h1.add h2

lemma memLp_partialSum {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) :
    MemLp (partialSum w Y k) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
  memLp_finsetSum _ fun i _ ↦ (hY.memLp (one_le_two_mul_nnreal hq) i).const_smul (w i)

lemma memLp_segSum {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q)
    (k : ℕ) (r : ℝ) :
    MemLp (segSum w Y k r) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
  (memLp_partialSum hY w hq k).add
    (((hY.memLp (one_le_two_mul_nnreal hq) k).const_smul (w k)).const_smul r)

lemma integrable_prod_uIoc_of_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℝ → Ω → ℝ} {g : Ω → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hmeas : StronglyMeasurable (Function.uncurry F))
    (hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ω, ‖F u ω‖ ≤ g ω) (hg : Integrable g μ) :
    Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 r)).prod μ) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) r)) :=
    isFiniteMeasure_restrict.mpr (by rw [Set.uIoc_of_le hr0, Real.volume_Ioc]; simp)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  have hsub : Set.uIoc (0 : ℝ) r ⊆ Set.Icc 0 1 := by
    rw [Set.uIoc_of_le hr0]; exact fun u hu ↦ ⟨hu.1.le, hu.2.trans hr1⟩
  have hae : ∀ᵐ u ∂volume.restrict (Set.uIoc 0 r), u ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu using hsub hu
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with u hu
    exact hg.mono'
      (hmeas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hbound u hu))
  · refine (integrable_const (∫ ω, g ω ∂μ)).mono'
      hmeas.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hae] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _)]
    have hint_u : Integrable (fun ω ↦ ‖F u ω‖) μ :=
      hg.mono'
        (hmeas.comp_measurable (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [norm_norm]; exact hbound u hu ω)
    exact integral_mono hint_u hg (hbound u hu)

private lemma segDom_integrable {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) :
    Integrable (fun ω ↦ (‖partialSum w Y k ω‖ + ‖w k • Y k ω‖) ^ (2 * (q : ℝ))) μ := by
  have hmem : MemLp (fun ω ↦ ‖partialSum w Y k ω‖ + ‖w k • Y k ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    (memLp_partialSum hY w hq k).norm.add
      ((hY.memLp (one_le_two_mul_nnreal hq) k).const_smul (w k)).norm
  exact (integrable_norm_rpow_two_mul hq hmem).congr (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (by positivity)])

omit [MeasurableSpace Ω] in
lemma norm_segSum_le_dom (w : ℕ → ℂ) (Y : ℕ → Ω → E) (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    ‖segSum w Y k u ω‖ ≤ ‖partialSum w Y k ω‖ + ‖w k • Y k ω‖ := by
  calc ‖segSum w Y k u ω‖ ≤ ‖partialSum w Y k ω‖ + ‖u • (w k • Y k ω)‖ := norm_add_le _ _
    _ = ‖partialSum w Y k ω‖ + u * ‖w k • Y k ω‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1]
    _ ≤ ‖partialSum w Y k ω‖ + 1 * ‖w k • Y k ω‖ := by gcongr; exact hu.2
    _ = ‖partialSum w Y k ω‖ + ‖w k • Y k ω‖ := by rw [one_mul]

omit [MeasurableSpace Ω] in
private lemma norm_dSeg_integrand_le (w : ℕ → ℂ) (Y : ℕ → Ω → E) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    ‖(‖segSum w Y k u ω‖ ^ 2) ^ ((q : ℝ) - 1) * reInner (segSum w Y k u ω) (w k • Y k ω)‖ ≤
      (‖partialSum w Y k ω‖ + ‖w k • Y k ω‖) ^ (2 * (q : ℝ)) := by
  set B := ‖partialSum w Y k ω‖ + ‖w k • Y k ω‖
  have hSB : ‖segSum w Y k u ω‖ ≤ B := norm_segSum_le_dom w Y k hu ω
  have hYB : ‖w k • Y k ω‖ ≤ B := le_add_of_nonneg_left (norm_nonneg _)
  have hB0 : 0 ≤ B := by positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
  rcases hB0.eq_or_lt with hBzero | hBpos
  · have hS0 : ‖segSum w Y k u ω‖ = 0 := le_antisymm (hSB.trans hBzero.symm.le) (norm_nonneg _)
    have hY0 : ‖w k • Y k ω‖ = 0 := le_antisymm (hYB.trans hBzero.symm.le) (norm_nonneg _)
    have hre0 : |reInner (segSum w Y k u ω) (w k • Y k ω)| = 0 :=
      le_antisymm ((abs_reInner_le _ _).trans_eq (by rw [hS0, hY0, mul_zero])) (abs_nonneg _)
    rw [hre0, mul_zero]
    exact Real.rpow_nonneg hB0 _
  · calc (‖segSum w Y k u ω‖ ^ 2) ^ ((q : ℝ) - 1) * |reInner (segSum w Y k u ω) (w k • Y k ω)|
        ≤ (‖segSum w Y k u ω‖ ^ 2) ^ ((q : ℝ) - 1) * (‖segSum w Y k u ω‖ * ‖w k • Y k ω‖) :=
          mul_le_mul_of_nonneg_left (abs_reInner_le _ _) (Real.rpow_nonneg (sq_nonneg _) _)
      _ ≤ (B ^ 2) ^ ((q : ℝ) - 1) * (B * B) :=
          mul_le_mul
            (Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hSB 2) (by linarith))
            (mul_le_mul hSB hYB (norm_nonneg _) hB0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Real.rpow_nonneg (sq_nonneg _) _)
      _ = (B ^ (2 : ℝ)) ^ ((q : ℝ) - 1) * B ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      _ = B ^ (2 * ((q : ℝ) - 1)) * B ^ (2 : ℝ) := by rw [← Real.rpow_mul hB0]
      _ = B ^ (2 * ((q : ℝ) - 1) + 2) := (Real.rpow_add hBpos _ _).symm
      _ = B ^ (2 * (q : ℝ)) := by congr 1; ring

omit [MeasurableSpace Ω] in
private lemma hasDerivAt_norm_rpow_two_mul (u v : E) {q : ℝ≥0} (hq : 1 ≤ q) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖u + t • v‖ ^ (2 * (q : ℝ)))
      (2 * (q : ℝ) * (‖u + r • v‖ ^ 2) ^ ((q : ℝ) - 1) * reInner (u + r • v) v) r := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  by_cases hx0 : u + r • v = 0
  · have hre0 : reInner (u + r • v) v = 0 := by rw [hx0]; simp [reInner]
    have hval0 : ‖u + r • v‖ ^ (2 * (q : ℝ)) = 0 := by
      rw [hx0, norm_zero, Real.zero_rpow (by linarith)]
    rw [hre0, mul_zero, hasDerivAt_iff_tendsto]
    have hsub : ∀ t : ℝ, u + t • v = (t - r) • v := fun t ↦ by
      calc u + t • v = (u + r • v) + (t - r) • v := by rw [sub_smul]; abel
        _ = (t - r) • v := by rw [hx0, zero_add]
    have hbound : ∀ t : ℝ,
        ‖t - r‖⁻¹ * ‖‖u + t • v‖ ^ (2 * (q : ℝ)) - ‖u + r • v‖ ^ (2 * (q : ℝ)) -
            (t - r) • (0 : ℝ)‖ ≤
          ‖t - r‖ ^ (2 * (q : ℝ) - 1) * ‖v‖ ^ (2 * (q : ℝ)) := fun t ↦ by
      rw [hval0, smul_zero, sub_zero, sub_zero, hsub t, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      by_cases htr : t = r
      · subst htr; simp [Real.zero_rpow (by linarith : 2 * (q : ℝ) - 1 ≠ 0)]
      · have hpos : 0 < ‖t - r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htr)
        have heq : ‖t - r‖⁻¹ * (‖t - r‖ ^ (2 * (q : ℝ)) * ‖v‖ ^ (2 * (q : ℝ))) =
            ‖t - r‖ ^ (2 * (q : ℝ) - 1) * ‖v‖ ^ (2 * (q : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hpos]
          congr 2; ring
        exact heq.le
    have hcont : Continuous (fun t : ℝ ↦ ‖t - r‖ ^ (2 * (q : ℝ) - 1) * ‖v‖ ^ (2 * (q : ℝ))) :=
      (((continuous_id.sub continuous_const).norm).rpow_const
        fun _ ↦ Or.inr (by linarith)).mul continuous_const
    have htend : Tendsto (fun t : ℝ ↦ ‖t - r‖ ^ (2 * (q : ℝ) - 1) * ‖v‖ ^ (2 * (q : ℝ)))
        (𝓝 r) (𝓝 0) := by
      simpa [sub_self, Real.zero_rpow (by linarith : 2 * (q : ℝ) - 1 ≠ 0)] using hcont.tendsto r
    exact squeeze_zero (fun _ ↦ by positivity) hbound htend
  · have hpow : (fun t : ℝ ↦ ‖u + t • v‖ ^ (2 * (q : ℝ))) =
        fun t : ℝ ↦ (‖u + t • v‖ ^ 2) ^ (q : ℝ) := funext fun t ↦ by
      rw [← Real.rpow_two ‖u + t • v‖, ← Real.rpow_mul (norm_nonneg _)]
    rw [hpow]
    have hsq_ne : ‖u + r • v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
    have hd := (Real.hasDerivAt_rpow_const (p := (q : ℝ)) (Or.inl hsq_ne)).comp r
      (hasDerivAt_norm_sq_add_smul u v r)
    exact hd.congr_deriv (by ring)

lemma phiSeg_sub_eq_integral_dSeg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q)
    (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    phiSeg μ w Y q k r - phiSeg μ w Y q k 0 = ∫ u in (0 : ℝ)..r, dSeg μ w Y q k u := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let F : ℝ → Ω → ℝ := fun u ω ↦
    2 * (q : ℝ) * (‖segSum w Y k u ω‖ ^ 2) ^ ((q : ℝ) - 1) *
      reInner (segSum w Y k u ω) (w k • Y k ω)
  have hS_m := stronglyMeasurable_segSum_prod hY w k
  have hYk_m : StronglyMeasurable (fun p : ℝ × Ω ↦ w k • Y k p.2) :=
    (((hY.stronglyMeasurable k).mono (hY.pastFuture.past_le k)).const_smul (w k)).comp_measurable
      measurable_snd
  have hF_m : StronglyMeasurable (Function.uncurry F) :=
    (stronglyMeasurable_const.mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
        (hS_m.norm.pow 2))).mul
      (Complex.continuous_re.comp_stronglyMeasurable (hS_m.inner hYk_m))
  have hF_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ω,
      ‖F u ω‖ ≤ (2 * (q : ℝ)) * (‖partialSum w Y k ω‖ + ‖w k • Y k ω‖) ^ (2 * (q : ℝ)) :=
    fun u hu ω ↦ by
      dsimp only [F]; rw [mul_assoc, norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_dSeg_integrand_le w Y hq k hu ω) (by positivity)
  have hprod := integrable_prod_uIoc_of_bound hr0 hr1 hF_m hF_bound
    ((segDom_integrable hY w hq k).const_mul (2 * (q : ℝ)))
  have hftc : ∀ ω, ‖segSum w Y k r ω‖ ^ (2 * (q : ℝ)) - ‖segSum w Y k 0 ω‖ ^ (2 * (q : ℝ)) =
      ∫ u in (0 : ℝ)..r, F u ω := fun ω ↦ by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ ‖segSum w Y k t ω‖ ^ (2 * (q : ℝ)))
      (fun t _ ↦ hasDerivAt_norm_rpow_two_mul (partialSum w Y k ω) (w k • Y k ω) hq t) ?_
    have hsc : Continuous (fun t : ℝ ↦ segSum w Y k t ω) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hre : Continuous (fun t : ℝ ↦ (inner ℂ (segSum w Y k t ω) (w k • Y k ω)).re) :=
      Complex.continuous_re.comp (hsc.inner continuous_const)
    exact ((continuous_const.mul
      ((hsc.norm.pow 2).rpow_const fun _ ↦ Or.inr (by linarith))).mul hre).intervalIntegrable 0 r
  calc phiSeg μ w Y q k r - phiSeg μ w Y q k 0
      = ∫ ω, (‖segSum w Y k r ω‖ ^ (2 * (q : ℝ)) - ‖segSum w Y k 0 ω‖ ^ (2 * (q : ℝ))) ∂μ :=
        (integral_sub (integrable_norm_rpow_two_mul hq (memLp_segSum hY w hq k r))
          (integrable_norm_rpow_two_mul hq (memLp_segSum hY w hq k 0))).symm
    _ = ∫ ω, (∫ u in (0 : ℝ)..r, F u ω) ∂μ := by simp_rw [hftc]
    _ = ∫ u in (0 : ℝ)..r, (∫ ω, F u ω ∂μ) := (intervalIntegral_integral_swap hprod).symm
    _ = ∫ u in (0 : ℝ)..r, dSeg μ w Y q k u :=
        intervalIntegral.integral_congr fun u _ ↦ by
          dsimp only [F, dSeg]
          simp_rw [mul_assoc]
          exact (integral_const_mul (2 : ℝ) _).trans (by
            rw [integral_const_mul (q : ℝ) _, ← mul_assoc])

lemma continuousOn_dSeg {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) :
    ContinuousOn (dSeg μ w Y q k) (Set.Icc 0 1) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine continuousOn_const.mul (continuousOn_of_dominated
    (bound := fun ω ↦ (‖partialSum w Y k ω‖ + ‖w k • Y k ω‖) ^ (2 * (q : ℝ)))
    (fun u _ ↦ ?_) (fun u hu ↦ Eventually.of_forall (norm_dSeg_integrand_le w Y hq k hu))
    (segDom_integrable hY w hq k) (Eventually.of_forall fun ω ↦ ?_))
  · have hsm := (stronglyMeasurable_segSum hY w k u).mono (hY.pastFuture.past_le k)
    have hYm := ((hY.stronglyMeasurable k).mono (hY.pastFuture.past_le k)).const_smul (w k)
    exact (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
      (hsm.norm.pow 2)).mul
      (Complex.continuous_re.comp_stronglyMeasurable (hsm.inner hYm))).aestronglyMeasurable
  · have hsc : Continuous (fun t : ℝ ↦ segSum w Y k t ω) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hre : Continuous (fun t : ℝ ↦ (inner ℂ (segSum w Y k t ω) (w k • Y k ω)).re) :=
      Complex.continuous_re.comp (hsc.inner continuous_const)
    exact (((hsc.norm.pow 2).rpow_const fun _ ↦ Or.inr (by linarith)).mul hre).continuousOn

lemma continuousOn_phiSeg {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) :
    ContinuousOn (phiSeg μ w Y q k) (Set.Icc 0 1) := by
  refine continuousOn_of_dominated
    (bound := fun ω ↦ (‖partialSum w Y k ω‖ + ‖w k • Y k ω‖) ^ (2 * (q : ℝ)))
    (fun u _ ↦ ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_stronglyMeasurable
      ((stronglyMeasurable_segSum hY w k u).mono
        (hY.pastFuture.past_le k)).norm).aestronglyMeasurable)
    (fun u hu ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_segSum_le_dom w Y k hu ω) (by positivity))
    (segDom_integrable hY w hq k)
    (Eventually.of_forall fun ω ↦
      (((continuous_const.add (continuous_id.smul continuous_const)).norm).rpow_const
        fun _ ↦ Or.inr (by positivity)).continuousOn)

end Papers.arxiv_2504_00217.WeightedSumInternal
