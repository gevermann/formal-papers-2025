module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrabet Becher, Maher Boudabra, Fathi
   Haggui, "A Numerical scheme to approximate the solution of the planar Skorokhod embedding
   problem", arXiv:2504.21531, https://arxiv.org/abs/2504.21531. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2504_21531.AlphaConvergence
public import Papers.arxiv_2504_21531.GrossDomain
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Exponential.Quantile
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Worked Distributional Example and Proposition 7 Counterexample

This module formalizes Example 4 and the Proposition 7 exponent counterexample from Section 1 of
Becher, Boudabra, and Haggui (`arXiv:2504.21531`):

* **Example 4** (`scaledMinUniformRV`, `scaledMinUniformMeasure`, `cdf_scaledMinUniformMeasure`,
  `weaklyConvergesTo_scaledMinUniformMeasure`, `scaledMinUniformQuantile`,
  `quantile_scaledMinUniformMeasure`, `tendsto_scaledMinUniformQuantile`,
  `tendsto_integral_abs_quantile_sub_scaledMinUniformMeasure`,
  `tendstoUniformlyOn_grossMap_scaledMinUniformMeasure`): starting from the product law
  `Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)` of i.i.d. `Uniform(0, 1)` random
  variables, the scaled minimum `ξ_{n+1} = (n + 1) min(U_1, ..., U_{n+1})` has exact CDF
  `1 - (1 - x / (n + 1))^{n + 1}` on `(0, n + 1)`, converges weakly to `expMeasure 1`, has exact
  quantile `q_{n+1}(u) = (n + 1)(1 - (1 - u)^{1/(n + 1)})` converging pointwise and in `L¹(0, 1)`
  to `-log(1 - u)`, and satisfies compactly uniform convergence of Gross's conformal maps `G_n` on
  `Metric.ball (0 : ℂ) 1`.
* **Proposition 7 exponent counterexample** (`spikeSeq`, `erratum_prop7_alphaConvergesTo`,
  `erratum_prop7_lp_norm_eq_one`, `erratum_prop7_l1_tail_vanishes`): for every `p > 1`, the spike
  sequence `f_n(x) = (n + 1)^{1/p} 1_{(0, 1/(n+1))}(x)` on `(0, 1)` is `α_p`-convergent to `0` and
  satisfies `∫_{E_n} |f_n| → 0` whenever `λ(E_n) → 0`, yet `∫_{(0, 1)} |f_n|^p = 1`.

## Main declarations

* `Papers.«arxiv-2504.21531».scaledMinUniformRV`
* `Papers.«arxiv-2504.21531».scaledMinUniformMeasure`
* `Papers.«arxiv-2504.21531».cdf_scaledMinUniformMeasure`
* `Papers.«arxiv-2504.21531».weaklyConvergesTo_scaledMinUniformMeasure`
* `Papers.«arxiv-2504.21531».scaledMinUniformQuantile`
* `Papers.«arxiv-2504.21531».quantile_scaledMinUniformMeasure`
* `Papers.«arxiv-2504.21531».tendsto_scaledMinUniformQuantile`
* `Papers.«arxiv-2504.21531».tendsto_integral_abs_quantile_sub_scaledMinUniformMeasure`
* `Papers.«arxiv-2504.21531».tendstoUniformlyOn_grossMap_scaledMinUniformMeasure`
* `Papers.«arxiv-2504.21531».spikeSeq`
* `Papers.«arxiv-2504.21531».erratum_prop7_alphaConvergesTo`
* `Papers.«arxiv-2504.21531».erratum_prop7_lp_norm_eq_one`
* `Papers.«arxiv-2504.21531».erratum_prop7_l1_tail_vanishes`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Section 1):
* Example 4 (`\label{example}`: `scaledMinUniformRV`, `scaledMinUniformMeasure`,
  `cdf_scaledMinUniformMeasure`, `weaklyConvergesTo_scaledMinUniformMeasure`,
  `scaledMinUniformQuantile`, `quantile_scaledMinUniformMeasure`,
  `tendsto_scaledMinUniformQuantile`, `tendsto_integral_abs_quantile_sub_scaledMinUniformMeasure`,
  `tendstoUniformlyOn_grossMap_scaledMinUniformMeasure`)
* Proposition 7 (`\label{extra condition}` counterexample: `spikeSeq`,
  `erratum_prop7_alphaConvergesTo`, `erratum_prop7_lp_norm_eq_one`,
  `erratum_prop7_l1_tail_vanishes`)

## Formalization notes

In Proposition 7 (`NumericalApproach.tex`, eq. `\label{extra condition}`), the displayed condition
`\int_{E_n} |f_n - f| d\lambda → 0` omits the exponent `p`; for every `p > 1`, `spikeSeq p`
satisfies `AlphaConvergesTo` and the `L¹` tail condition while failing `L^p` convergence.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_21531

/-! ### Example 4: Scaled minimum of i.i.d. `Uniform(0, 1)` random variables -/

/-- The random variable `ξ_{n+1} = (n + 1) min(U_1, ..., U_{n+1})` on `Fin (n + 1) → ℝ`
(`arXiv:2504.21531`, Section 1, Example 4). -/
def scaledMinUniformRV (n : ℕ) (U : Fin (n + 1) → ℝ) : ℝ :=
  (n + 1 : ℝ) * Finset.univ.inf' Finset.univ_nonempty U

/-- Unfolding lemma for `scaledMinUniformRV`. -/
lemma scaledMinUniformRV_def (n : ℕ) (U : Fin (n + 1) → ℝ) :
    scaledMinUniformRV n U = (n + 1 : ℝ) * Finset.univ.inf' Finset.univ_nonempty U :=
  rfl

private lemma measurable_finset_inf'_apply {ι : Type*} (s : Finset ι) (hs : s.Nonempty) :
    Measurable (fun U : ι → ℝ ↦ s.inf' hs U) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using measurable_pi_apply i
  | cons i t hi ht ih =>
    have heq : (fun U : ι → ℝ ↦ (Finset.cons i t hi).inf' ⟨i, Finset.mem_cons.mpr (Or.inl rfl)⟩ U) =
        fun U ↦ min (U i) (t.inf' ht U) :=
      funext fun U ↦ Finset.inf'_cons ht U
    rw [heq]
    exact (measurable_pi_apply i).min ih

/-- Measurability of `scaledMinUniformRV n`. -/
lemma measurable_scaledMinUniformRV (n : ℕ) : Measurable (scaledMinUniformRV n) :=
  measurable_const.mul (measurable_finset_inf'_apply Finset.univ Finset.univ_nonempty)

/-- The law `μ_{n+1}` of `ξ_{n+1} = (n + 1) min(U_1, ..., U_{n+1})` for i.i.d. `Uniform(0, 1)`
random variables `U_1, ..., U_{n+1}` (`arXiv:2504.21531`, Section 1, Example 4). -/
def scaledMinUniformMeasure (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)).map (scaledMinUniformRV n)

/-- Unfolding lemma for `scaledMinUniformMeasure`. -/
lemma scaledMinUniformMeasure_def (n : ℕ) :
    scaledMinUniformMeasure n =
      (Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)).map (scaledMinUniformRV n) :=
  rfl

/-- `scaledMinUniformMeasure n` is a probability measure. -/
instance isProbabilityMeasure_scaledMinUniformMeasure (n : ℕ) :
    IsProbabilityMeasure (scaledMinUniformMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaledMinUniformRV n).aemeasurable).mpr
    inferInstance

/-- Exact CDF of `ξ_{n+1} = (n + 1) min(U_1, ..., U_{n+1})`, derived directly from the i.i.d.
product law via `Measure.pi_pi` (`arXiv:2504.21531`, Section 1, Example 4). -/
theorem cdf_scaledMinUniformMeasure (n : ℕ) (x : ℝ) :
    cdf (scaledMinUniformMeasure n) x =
      if x ≤ 0 then 0
      else if x < (n + 1 : ℝ) then 1 - (1 - x / (n + 1 : ℝ)) ^ (n + 1)
      else 1 := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcdf_eq : cdf (scaledMinUniformMeasure n) x =
      1 - (scaledMinUniformMeasure n).real (Ioi x) := by
    linarith [Measure.measureReal_Ioi_eq_one_sub_cdf (scaledMinUniformMeasure n) x]
  rw [hcdf_eq, scaledMinUniformMeasure_def, measureReal_def,
    Measure.map_apply (measurable_scaledMinUniformRV n) measurableSet_Ioi]
  have hpre : scaledMinUniformRV n ⁻¹' Ioi x =
      Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioi (x / (n + 1 : ℝ))) := by
    ext U
    simp only [mem_preimage, scaledMinUniformRV_def, mem_Ioi, Set.mem_univ_pi]
    rw [← div_lt_iff₀' hn, Finset.lt_inf'_iff]
    simp
  rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def,
    Measure.measureReal_Ioi_eq_one_sub_cdf (uniformMeasure 0 1),
    cdf_uniformMeasure zero_lt_one]
  simp only [sub_zero, div_one]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hdiv0 : x / (n + 1 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 hn.le
    simp [hx0, hdiv0]
  · have hdiv_pos : 0 < x / (n + 1 : ℝ) := div_pos hx0 hn
    rcases lt_or_ge x (n + 1 : ℝ) with hxn | hxn
    · have hdiv_lt : x / (n + 1 : ℝ) < 1 := (div_lt_one hn).mpr hxn
      simp [not_le.mpr hx0, not_le.mpr hdiv_pos, hxn, not_le.mpr hdiv_lt]
    · have hdiv_ge : 1 ≤ x / (n + 1 : ℝ) := (one_le_div hn).mpr hxn
      simp [not_le.mpr hx0, not_le.mpr hdiv_pos, not_lt.mpr hxn, hdiv_ge]

/-- Weak convergence of `scaledMinUniformMeasure` to `expMeasure 1`
(`arXiv:2504.21531`, Section 1, Example 4). -/
theorem weaklyConvergesTo_scaledMinUniformMeasure :
    WeaklyConvergesTo scaledMinUniformMeasure (expMeasure 1) := by
  intro x _
  rw [cdf_expMeasure_eq zero_lt_one x]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hcdf : ∀ n : ℕ, cdf (scaledMinUniformMeasure n) x = 0 := fun n ↦ by
      rw [cdf_scaledMinUniformMeasure n x]
      simp [hx0]
    simp_rw [hcdf]
    rcases eq_or_lt_of_le hx0 with rfl | hlt
    · simp
    · simp [not_le.mpr hlt]
  · simp only [hx0.le, ↓reduceIte, one_mul]
    have hpow : Tendsto (fun n : ℕ ↦ (1 - x / (n + 1 : ℝ)) ^ (n + 1))
        atTop (𝓝 (Real.exp (-x))) := by
      have h1 := (Real.tendsto_one_add_div_pow_exp (-x)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (1 - x / (n + 1 : ℝ)) ^ (n + 1))
        atTop (𝓝 (1 - Real.exp (-x))) :=
      tendsto_const_nhds.sub hpow
    refine hlim.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : x < (n + 1 : ℝ) := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [cdf_scaledMinUniformMeasure n x]
    simp only [not_le.mpr hx0, hxn, ↓reduceIte]

/-- The quantile function `q_n(u) = n(1 - (1 - u)^{1/n})` from Example 4 of `arXiv:2504.21531`. -/
def scaledMinUniformQuantile (n : ℕ) (u : ℝ) : ℝ :=
  (n : ℝ) * (1 - (1 - u) ^ ((1 : ℝ) / (n : ℝ)))

/-- Unfolding lemma for `scaledMinUniformQuantile`. -/
lemma scaledMinUniformQuantile_def (n : ℕ) (u : ℝ) :
    scaledMinUniformQuantile n u = (n : ℝ) * (1 - (1 - u) ^ ((1 : ℝ) / (n : ℝ))) :=
  rfl

/-- Exact quantile formula of `ξ_{n+1} = (n + 1) min(U_1, ..., U_{n+1})` on `(0, 1)`
(`arXiv:2504.21531`, Section 1, Example 4): `q_{n+1}(u) = (n + 1)(1 - (1 - u)^{1/(n + 1)})`. -/
theorem quantile_scaledMinUniformMeasure (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (scaledMinUniformMeasure n).quantile u = scaledMinUniformQuantile (n + 1) u := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  set q := scaledMinUniformQuantile (n + 1) u
  have hq_pos : 0 < q := by
    simp only [q, scaledMinUniformQuantile_def, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - u) ^ ((1 : ℝ) / (n + 1 : ℝ)) < 1 :=
      Real.rpow_lt_one (sub_nonneg.mpr hu.2.le) (sub_lt_self 1 hu.1) (one_div_pos.mpr hn)
    exact mul_pos hn (sub_pos.mpr h1)
  have hq_lt : q < (n + 1 : ℝ) := by
    simp only [q, scaledMinUniformQuantile_def, Nat.cast_add, Nat.cast_one]
    have h1 : 0 < (1 - u) ^ ((1 : ℝ) / (n + 1 : ℝ)) :=
      Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _
    nlinarith
  have hcdf_eq : cdf (scaledMinUniformMeasure n) q = u := by
    rw [cdf_scaledMinUniformMeasure n q]
    simp only [not_le.mpr hq_pos, hq_lt, ↓reduceIte]
    simp only [q, scaledMinUniformQuantile_def, Nat.cast_add, Nat.cast_one]
    have hdiv : ((n + 1 : ℝ) * (1 - (1 - u) ^ ((1 : ℝ) / (n + 1 : ℝ)))) / (n + 1 : ℝ) =
        1 - (1 - u) ^ ((1 : ℝ) / (n + 1 : ℝ)) := by
      field_simp [hn.ne']
    rw [hdiv, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hu.2.le),
      Nat.cast_add, Nat.cast_one, one_div_mul_cancel hn.ne', Real.rpow_one]
    ring
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr hcdf_eq.ge) ?_
  by_contra hlt
  push Not at hlt
  have hle_u := (scaledMinUniformMeasure n).le_cdf_quantile hu.2
  set x := (scaledMinUniformMeasure n).quantile u
  rw [cdf_scaledMinUniformMeasure n x] at hle_u
  split_ifs at hle_u with hx0 hxn
  · linarith [hu.1]
  · push Not at hx0
    have hlt_pow : (1 - q / (n + 1 : ℝ)) ^ (n + 1) < (1 - x / (n + 1 : ℝ)) ^ (n + 1) := by
      refine pow_lt_pow_left₀ ?_ ?_ (Nat.succ_ne_zero n)
      · exact sub_lt_sub_left (div_lt_div_of_pos_right hlt hn) 1
      · rw [sub_nonneg, div_le_one hn]
        exact hq_lt.le
    have hcdf_eq' : 1 - (1 - q / (n + 1 : ℝ)) ^ (n + 1) = u := by
      rw [← hcdf_eq, cdf_scaledMinUniformMeasure n q]
      simp only [not_le.mpr hq_pos, hq_lt, ↓reduceIte]
    linarith
  · exact hxn (hlt.trans hq_lt)

/-- Pointwise convergence `n(1 - (1 - u)^{1/n}) → -log(1 - u)` for `u ∈ (0, 1)`
(`arXiv:2504.21531`, Section 1, Example 4). -/
theorem tendsto_scaledMinUniformQuantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ scaledMinUniformQuantile (n + 1) u) atTop (𝓝 (-Real.log (1 - u))) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hexp_eq : (fun t : ℝ ↦ (1 - u) ^ t) = fun t ↦ Real.exp (Real.log (1 - u) * t) :=
    funext fun t ↦ Real.rpow_def_of_pos h1u t
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.log (1 - u) * t) (Real.log (1 - u)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.log (1 - u))
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - u) ^ t) (Real.log (1 - u)) 0 := by
    rw [hexp_eq]
    have h := hlin.exp
    simpa [mul_zero, Real.exp_zero, one_mul] using h
  rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
  have hcomp := hderiv.comp hinv
  simp only [Function.comp_def, zero_add, Real.rpow_zero, smul_eq_mul, inv_inv] at hcomp
  have hneg := hcomp.neg
  refine hneg.congr fun n ↦ ?_
  simp only [scaledMinUniformQuantile_def, Nat.cast_add, Nat.cast_one, one_div]
  ring

private lemma scaledMinUniformQuantile_bounds (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ scaledMinUniformQuantile (n + 1) u ∧
      scaledMinUniformQuantile (n + 1) u ≤ -Real.log (1 - u) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  simp only [scaledMinUniformQuantile_def, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · have h1 : (1 - u) ^ ((1 : ℝ) / (n + 1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one h1u.le (sub_le_self 1 hu.1.le) (one_div_nonneg.mpr hn.le)
    exact mul_nonneg hn.le (sub_nonneg.mpr h1)
  · have hexp : Real.log (1 - u) / (n + 1 : ℝ) + 1 ≤
        Real.exp (Real.log (1 - u) / (n + 1 : ℝ)) :=
      Real.add_one_le_exp _
    have hrpow : (1 - u) ^ ((1 : ℝ) / (n + 1 : ℝ)) =
        Real.exp (Real.log (1 - u) / (n + 1 : ℝ)) := by
      rw [Real.rpow_def_of_pos h1u]
      ring_nf
    rw [hrpow]
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 - Real.exp (Real.log (1 - u) / (n + 1 : ℝ)) ≤
        -(Real.log (1 - u) / (n + 1 : ℝ)) by linarith) hn.le
    have hcancel : (n + 1 : ℝ) * (-(Real.log (1 - u) / (n + 1 : ℝ))) = -Real.log (1 - u) := by
      field_simp [hn.ne']
    linarith

/-- `L¹(0, 1)` convergence of `q_{n+1}` to `(expMeasure 1).quantile`
(`arXiv:2504.21531`, Section 1, Example 4). -/
theorem tendsto_integral_abs_quantile_sub_scaledMinUniformMeasure :
    Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1,
        |(scaledMinUniformMeasure n).quantile u - (expMeasure 1).quantile u|)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hq_exp_int : IntegrableOn (expMeasure 1).quantile (Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff (expMeasure 1)).mpr
      ((memLp_id_expMeasure zero_lt_one).integrable one_le_two)
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun u ↦
        |(scaledMinUniformMeasure n).quantile u - (expMeasure 1).quantile u|) ν :=
    fun n ↦ ((Measure.measurable_quantile (scaledMinUniformMeasure n)).sub
      (Measure.measurable_quantile (expMeasure 1))).norm.aestronglyMeasurable
  have hdom : ∀ n : ℕ, ∀ᵐ u ∂ν,
      ‖|(scaledMinUniformMeasure n).quantile u - (expMeasure 1).quantile u|‖ ≤
        2 * |(expMeasure 1).quantile u| := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_abs, quantile_scaledMinUniformMeasure n hu,
      quantile_expMeasure zero_lt_one hu, div_one]
    obtain ⟨hlo, hhi⟩ := scaledMinUniformQuantile_bounds n hu
    have hlog_nonneg : 0 ≤ -Real.log (1 - u) := hlo.trans hhi
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hlog_nonneg]
    linarith
  have hae_lim : ∀ᵐ u ∂ν,
      Tendsto (fun n ↦ |(scaledMinUniformMeasure n).quantile u - (expMeasure 1).quantile u|)
        atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have heq : (fun n ↦ |(scaledMinUniformMeasure n).quantile u - (expMeasure 1).quantile u|) =
        fun n ↦ |scaledMinUniformQuantile (n + 1) u - (-Real.log (1 - u))| := by
      ext n
      rw [quantile_scaledMinUniformMeasure n hu, quantile_expMeasure zero_lt_one hu, div_one]
    rw [heq]
    have hsub := (tendsto_scaledMinUniformQuantile hu).sub
      (tendsto_const_nhds (x := -Real.log (1 - u)))
    rw [sub_self] at hsub
    simpa [abs_zero] using hsub.abs
  simpa using tendsto_integral_of_dominated_convergence (fun u ↦ 2 * |(expMeasure 1).quantile u|)
    hmeas (hq_exp_int.abs.const_mul 2) hdom hae_lim

/-- Compactly uniform convergence of Gross's conformal maps `G_n → G` on `Metric.ball (0 : ℂ) 1`
for Example 4 (`arXiv:2504.21531`, Section 1, confirming Theorem 3 for Example 4). -/
theorem tendstoUniformlyOn_grossMap_scaledMinUniformMeasure
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n ↦ grossMap (scaledMinUniformMeasure n).quantile)
      (grossMap (expMeasure 1).quantile) atTop K := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hq : IntegrableOn (expMeasure 1).quantile (Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff (expMeasure 1)).mpr
      ((memLp_id_expMeasure zero_lt_one).integrable one_le_two)
  have hqs : ∀ n : ℕ, IntegrableOn (scaledMinUniformMeasure n).quantile (Ioo (0 : ℝ) 1) := by
    intro n
    refine hq.mono' (Measure.measurable_quantile (scaledMinUniformMeasure n)).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, quantile_scaledMinUniformMeasure n hu,
      quantile_expMeasure zero_lt_one hu, div_one]
    obtain ⟨hlo, hhi⟩ := scaledMinUniformQuantile_bounds n hu
    rwa [abs_of_nonneg hlo]
  exact tendstoUniformlyOn_grossMap hqs hq
    tendsto_integral_abs_quantile_sub_scaledMinUniformMeasure hK hKsub

/-! ### Proposition 7 (`\label{extra condition}`) exponent counterexample -/

/-- The spike sequence `f_n(x) = (n + 1)^{1/p} 1_{(0, 1/(n+1))}(x)` on `(0, 1)` demonstrating that
for `p > 1`, `α_p`-convergence together with `∀ E_n, λ(E_n) → 0 ⇒ ∫_{E_n} |f_n - f| → 0` (without
the exponent `p` inside the integral) does not imply `L^p` convergence. -/
def spikeSeq (p : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹) then ((n + 1 : ℝ)) ^ (1 / p) else 0

/-- Unfolding lemma for `spikeSeq`. -/
lemma spikeSeq_def (p : ℝ) (n : ℕ) (x : ℝ) :
    spikeSeq p n x =
      if x ∈ Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹) then ((n + 1 : ℝ)) ^ (1 / p) else 0 :=
  rfl

/-- For every `p > 1`, `spikeSeq p` is `α_p`-convergent to `0` on `(0, 1)`. -/
theorem erratum_prop7_alphaConvergesTo {p : ℝ} (hp : 1 < p) :
    AlphaConvergesTo (volume.restrict (Ioo (0 : ℝ) 1)) p (spikeSeq p) (fun _ ↦ 0) := by
  let B : ℕ → Set ℝ := fun n ↦ Ico ((n + 1 : ℝ)⁻¹) 1
  refine ⟨B, fun _ ↦ measurableSet_Ico, ?_, ?_⟩
  · have hsub : ∀ n : ℕ, (B n)ᶜ ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹) := by
      intro n
      ext x
      simp only [B, mem_inter_iff, mem_compl_iff, mem_Ico, mem_Ioo, not_and_or, not_le, not_lt]
      constructor
      · rintro ⟨h1 | h2, hx0, hx1⟩
        · exact ⟨hx0, h1⟩
        · linarith
      · rintro ⟨hx0, hx1⟩
        refine ⟨Or.inl hx1, hx0, hx1.trans_le ?_⟩
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmeas : ∀ n : ℕ, (volume.restrict (Ioo (0 : ℝ) 1)) (B n)ᶜ =
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      intro n
      rw [Measure.restrict_apply measurableSet_Ico.compl, hsub n, Real.volume_Ioo, sub_zero]
    simp_rw [hmeas]
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ENNReal.tendsto_ofReal h1
  · have hzero : ∀ n : ℕ,
        ∫⁻ x in B n, ENNReal.ofReal (|spikeSeq p n x - 0| ^ p)
          ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 0 := by
      intro n
      have hcongr : EqOn (fun x ↦ ENNReal.ofReal (|spikeSeq p n x - 0| ^ p))
          (fun _ ↦ 0) (B n) := by
        intro x hx
        simp only [B, mem_Ico] at hx
        have hnot : x ∉ Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹) := fun h ↦ h.2.not_ge hx.1
        simp [spikeSeq_def, hnot, Real.zero_rpow (by linarith : p ≠ 0)]
      rw [setLIntegral_congr_fun measurableSet_Ico hcongr, lintegral_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- For every `p > 1` and `n : ℕ`, `∫_{(0, 1)} |spikeSeq p n x - 0|^p dx = 1`, so `spikeSeq p`
does not converge to `0` in `L^p(0, 1)`. -/
theorem erratum_prop7_lp_norm_eq_one {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, |spikeSeq p n x - 0| ^ p = 1 := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hinv_lt : (n + 1 : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hval : ∀ x ∈ Ioo (0 : ℝ) 1,
      |spikeSeq p n x - 0| ^ p =
        (Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹)).indicator (fun _ ↦ (n + 1 : ℝ)) x := by
    intro x _
    simp only [spikeSeq_def, sub_zero, indicator_apply]
    split_ifs with hx
    · rw [abs_of_nonneg (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le,
        one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  rw [setIntegral_congr_fun measurableSet_Ioo hval,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right hinv_lt), setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne']

/-- For every `p > 1` and every sequence of measurable sets `E_n` with `λ(E_n ∩ (0, 1)) → 0`,
the `L¹` tail integrals `∫_{E_n} |spikeSeq p n x - 0|` converge to `0`. -/
theorem erratum_prop7_l1_tail_vanishes {p : ℝ} (hp : 1 < p)
    (E : ℕ → Set ℝ) (hEm : ∀ n, MeasurableSet (E n))
    (hE : Tendsto (fun n ↦ (volume.restrict (Ioo (0 : ℝ) 1)) (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in E n, |spikeSeq p n x - 0| ∂(volume.restrict (Ioo (0 : ℝ) 1)))
      atTop (𝓝 0) := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hνfin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hbound : ∀ n : ℕ,
      ∫ x in E n, |spikeSeq p n x - 0| ∂ν ≤
        ((n + 1 : ℝ)) ^ (1 / p) * min ((n + 1 : ℝ)⁻¹) (ν.real (E n)) := by
    intro n
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hinv_lt : (n + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let S : Set ℝ := E n ∩ Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹)
    have hSm : MeasurableSet S := (hEm n).inter measurableSet_Ioo
    have heq : ∫ x in E n, |spikeSeq p n x - 0| ∂ν =
        ∫ _ in S, ((n + 1 : ℝ)) ^ (1 / p) ∂ν := by
      have h1 : ∫ x in E n, |spikeSeq p n x - 0| ∂ν =
          ∫ x in E n, S.indicator (fun _ ↦ ((n + 1 : ℝ)) ^ (1 / p)) x ∂ν := by
        refine setIntegral_congr_fun (hEm n) fun x hx ↦ ?_
        by_cases hxI : x ∈ Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹)
        · have hxS : x ∈ S := ⟨hx, hxI⟩
          rw [spikeSeq_def, sub_zero, indicator_of_mem hxS]
          simp only [hxI, ↓reduceIte, abs_of_nonneg (Real.rpow_nonneg hn.le _)]
        · have hxS : x ∉ S := fun h ↦ hxI h.2
          rw [spikeSeq_def, sub_zero, indicator_of_notMem hxS]
          simp only [hxI, ↓reduceIte, abs_zero]
      rw [h1, setIntegral_indicator hSm, inter_eq_right.mpr inter_subset_left]
    rw [heq, setIntegral_const, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le _)
    refine le_min ?_ (measureReal_mono inter_subset_left (measure_ne_top ν _))
    have hmono := measureReal_mono (μ := ν)
      (inter_subset_right (s := E n) (t := Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹))) (measure_ne_top ν _)
    have hS_val : ν.real (Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹)) = (n + 1 : ℝ)⁻¹ := by
      simp [ν, Measure.real, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right hinv_lt), Real.volume_Ioo,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hn.le)]
    linarith
  have hrhs_le : ∀ n : ℕ,
      ((n + 1 : ℝ)) ^ (1 / p) * min ((n + 1 : ℝ)⁻¹) (ν.real (E n)) ≤
        (ν.real (E n)) ^ (1 - 1 / p) := by
    intro n
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hν0 : 0 ≤ ν.real (E n) := measureReal_nonneg
    rcases eq_or_lt_of_le hν0 with h0 | hνpos
    · rw [← h0, min_eq_right (inv_nonneg.mpr hn.le), mul_zero, Real.zero_rpow hq0.ne']
    · rcases le_or_gt (ν.real (E n)) ((n + 1 : ℝ)⁻¹) with hle | hgt
      · rw [min_eq_right hle]
        have h1 : (n + 1 : ℝ) ≤ (ν.real (E n))⁻¹ := (le_inv_comm₀ hνpos hn).mp hle
        have h2 : ((n + 1 : ℝ)) ^ (1 / p) ≤ ((ν.real (E n))⁻¹) ^ (1 / p) :=
          Real.rpow_le_rpow hn.le h1 (one_div_nonneg.mpr hp0.le)
        calc
          ((n + 1 : ℝ)) ^ (1 / p) * ν.real (E n)
              ≤ ((ν.real (E n))⁻¹) ^ (1 / p) * ν.real (E n) :=
                mul_le_mul_of_nonneg_right h2 hν0
          _ = (ν.real (E n)) ^ (-(1 / p)) * (ν.real (E n)) ^ (1 : ℝ) := by
                rw [Real.inv_rpow hν0, ← Real.rpow_neg hν0, Real.rpow_one]
          _ = (ν.real (E n)) ^ (1 - 1 / p) := by
                rw [← Real.rpow_add hνpos]
                ring_nf
      · rw [min_eq_left hgt.le]
        have h1 : ((n + 1 : ℝ)) ^ (1 / p) * (n + 1 : ℝ)⁻¹ =
            ((n + 1 : ℝ)⁻¹) ^ (1 - 1 / p) := by
          calc
            ((n + 1 : ℝ)) ^ (1 / p) * (n + 1 : ℝ)⁻¹
                = ((n + 1 : ℝ)) ^ (1 / p) * ((n + 1 : ℝ)) ^ (-1 : ℝ) := by
                    rw [Real.rpow_neg_one]
            _ = ((n + 1 : ℝ)) ^ (-(1 - 1 / p)) := by
                    rw [← Real.rpow_add hn]
                    ring_nf
            _ = ((n + 1 : ℝ)⁻¹) ^ (1 - 1 / p) := by
                    rw [Real.rpow_neg hn.le, Real.inv_rpow hn.le]
        rw [h1]
        exact Real.rpow_le_rpow (inv_nonneg.mpr hn.le) hgt.le hq0.le
  have hν_lim : Tendsto (fun n ↦ ν.real (E n)) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hE
    simpa [Function.comp_def, ν, Measure.real] using h1
  have hrhs_lim : Tendsto (fun n ↦ (ν.real (E n)) ^ (1 - 1 / p)) atTop (𝓝 0) := by
    have hc := ((Real.continuous_rpow_const hq0.le).tendsto 0).comp hν_lim
    have hz : (0 : ℝ) ^ (1 - 1 / p) = 0 := Real.zero_rpow hq0.ne'
    simpa only [Function.comp_def, hz] using hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun n ↦ setIntegral_nonneg (hEm n) fun _ _ ↦ abs_nonneg _)
    (fun n ↦ (hbound n).trans (hrhs_le n))

end Papers.arxiv_2504_21531
