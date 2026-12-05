module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Probability.Kernel.ConditionalDensity
public import Papers.arxiv_2501_10815.Defs

/-!
# Clayton Copula Density and Predictive Dependence Behavior

This module formalizes the bivariate Clayton copula probability density `claytonPDF θ` for
`θ > 0` on `(0, 1)²`, verifies its marginal unit integrals and bivariate probability measure
`claytonMeasure θ hθ` recovering `Copula.clayton θ hθ`, identifies its conditional density
`condPDF (claytonPDF θ)`, proves that the conditional quadratic Rényi integral diverges to `⊤`
for every `θ > 0` (so `condPredRateENN (claytonPDF θ) = ⊤` and `predepENN (claytonPDF θ) = 1`),
and contrasts this saturation with the `θ = 0` independence copula limit (`unitSquareMeasure`,
`unitSquarePDF`, `Copula.indep`), where `predep unitSquarePDF = 0` and
`predepENN unitSquarePDF = 0`. All results are verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.10815».claytonPDF`, `Papers.«arxiv-2501.10815».claytonPDF_def`,
  `Papers.«arxiv-2501.10815».claytonPDF_apply`, `Papers.«arxiv-2501.10815».claytonPDF_nonneg`,
  `Papers.«arxiv-2501.10815».claytonPDF_symm`: bivariate Clayton copula density on `(0, 1)²`,
  nonnegativity, and symmetry.
* `Papers.«arxiv-2501.10815».integral_claytonPDF_right`,
  `Papers.«arxiv-2501.10815».integral_claytonPDF_left`: unit marginal integrals of `claytonPDF θ`
  for `θ > 0`.
* `Papers.«arxiv-2501.10815».claytonMeasure`, `Papers.«arxiv-2501.10815».claytonMeasure_def`,
  `Papers.«arxiv-2501.10815».hasBivariatePDF_claytonMeasure`,
  `Papers.«arxiv-2501.10815».instIsProbabilityMeasureClaytonMeasure`,
  `Papers.«arxiv-2501.10815».isProbabilityMeasure_claytonMeasure`,
  `Papers.«arxiv-2501.10815».toReal_measure_le_claytonMeasure`: joint probability measure
  realization of `Copula.clayton θ hθ` with bivariate density `claytonPDF θ`.
* `Papers.«arxiv-2501.10815».condPDF_claytonPDF`,
  `Papers.«arxiv-2501.10815».lintegral_claytonPDF_sq_eq_top`: conditional density and divergence
  to `⊤` of the conditional quadratic Rényi integral of `claytonPDF θ` for all `θ > 0`.
* `Papers.«arxiv-2501.10815».marginalDensityY_claytonPDF`,
  `Papers.«arxiv-2501.10815».marginalDensityX_claytonPDF`,
  `Papers.«arxiv-2501.10815».marginalPredRateY_claytonPDF`,
  `Papers.«arxiv-2501.10815».marginalPredRateYENN_claytonPDF`,
  `Papers.«arxiv-2501.10815».condPredRateENN_claytonPDF`,
  `Papers.«arxiv-2501.10815».predepENN_claytonPDF`: marginal densities, rates, and saturation
  `predepENN (claytonPDF θ) = 1` for every `θ > 0`.
* `Papers.«arxiv-2501.10815».toReal_measure_le_unitSquareMeasure`,
  `Papers.«arxiv-2501.10815».marginalDensityY_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».marginalDensityX_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».condPDF_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».marginalPredRateY_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».condPredRate_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».predep_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».marginalPredRateYENN_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».condPredRateENN_unitSquarePDF`,
  `Papers.«arxiv-2501.10815».predepENN_unitSquarePDF`: the `θ = 0` independence copula
  realization and vanishing theoretical PREDEP (`0`).

## Source correspondence

* Appendix D (`\section{Performance with copula models}`, `\label{fig:copula}`) and Section 3
  (`\eqref{eq:SY}`, `\eqref{eq:SYX}`, `\eqref{eq:alpha}`) of
  `main.tex` (`arXiv:2501.10815v1`).

## Mathematical remark

* In Appendix D of `arXiv:2501.10815v1`, finite-sample bootstrap kernel density estimates of the
  predictive dependence measure on Clayton copula samples are observed to approach `0` near
  `θ = 0` and `1` as `θ > 0` increases. At the `θ = 0` independence copula (`unitSquarePDF`),
  theoretical PREDEP vanishes (`0`), whereas for the exact continuous Clayton density with
  `θ > 0`, the conditional quadratic Rényi integral `S_{V | U}` already diverges to `+∞` (`⊤`)
  for every `θ > 0`, so `predepENN` saturates at `1` across all `θ > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_10815

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### 1. Clayton Copula Density -/

/-- Bivariate probability density function of the Clayton copula with parameter `θ > 0` on
`(0, 1)²`, extended by `0` outside `(0, 1) × (0, 1)`. -/
def claytonPDF (θ u v : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ioo (0 : ℝ) 1 then
    (1 + θ) * (u * v) ^ (-θ - 1) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ)
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2501.10815».claytonPDF`. -/
theorem claytonPDF_def (θ : ℝ) :
    claytonPDF θ = fun u v ↦
      if u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ioo (0 : ℝ) 1 then
        (1 + θ) * (u * v) ^ (-θ - 1) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ)
      else 0 := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2501.10815».claytonPDF`. -/
@[simp, grind =]
theorem claytonPDF_apply (θ u v : ℝ) :
    claytonPDF θ u v =
      if u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ioo (0 : ℝ) 1 then
        (1 + θ) * (u * v) ^ (-θ - 1) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ)
      else 0 := by rfl

private lemma one_lt_rpow_neg_of_mem_Ioo {θ u : ℝ} (hθ : 0 < θ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    1 < u ^ (-θ) := by
  simpa using Real.rpow_lt_rpow_of_neg hu.1 hu.2 (neg_neg_of_pos hθ)

private lemma one_le_rpow_neg_of_mem_Ioc {θ u : ℝ} (hθ : 0 < θ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    1 ≤ u ^ (-θ) := by
  simpa using Real.rpow_le_rpow_of_nonpos hu.1 hu.2 (neg_nonpos.mpr hθ.le)

/-- Nonnegativity of `claytonPDF θ u v` for all `θ > 0` and `u, v ∈ ℝ`. -/
theorem claytonPDF_nonneg {θ : ℝ} (hθ : 0 < θ) (u v : ℝ) : 0 ≤ claytonPDF θ u v := by
  by_cases h : u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ioo (0 : ℝ) 1
  · rw [claytonPDF_apply, ite_eq_left h]
    have hu1 := one_lt_rpow_neg_of_mem_Ioo hθ h.1
    have hv1 := one_lt_rpow_neg_of_mem_Ioo hθ h.2
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (mul_pos h.1.1 h.2.1).le _))
      (Real.rpow_nonneg (by linarith) _)
  · rw [claytonPDF_apply, ite_eq_right h]

/-- Symmetry of the Clayton copula density: `claytonPDF θ u v = claytonPDF θ v u`. -/
theorem claytonPDF_symm (θ u v : ℝ) : claytonPDF θ u v = claytonPDF θ v u := by
  simp only [claytonPDF_apply, and_comm, mul_comm u v, add_comm (u ^ (-θ)) (v ^ (-θ))]

private lemma measurable_uncurry_claytonPDF (θ : ℝ) :
    Measurable (Function.uncurry (claytonPDF θ)) := by
  have hset : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hbody : Measurable (fun p : ℝ × ℝ ↦
      (1 + θ) * (p.1 * p.2) ^ (-θ - 1) * (p.1 ^ (-θ) + p.2 ^ (-θ) - 1) ^ (-2 - 1 / θ)) :=
    (measurable_const.mul ((measurable_fst.mul measurable_snd).pow_const _)).mul
      (((measurable_fst.pow_const _).add (measurable_snd.pow_const _)).sub_const 1 |>.pow_const _)
  have heq : Function.uncurry (claytonPDF θ) =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1).indicator (fun p : ℝ × ℝ ↦
        (1 + θ) * (p.1 * p.2) ^ (-θ - 1) * (p.1 ^ (-θ) + p.2 ^ (-θ) - 1) ^ (-2 - 1 / θ)) := by
    ext p
    by_cases hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hp, Function.uncurry_apply_pair, claytonPDF_apply,
        ite_eq_left (Set.mem_prod.mp hp)]
    · rw [indicator_of_notMem hp, Function.uncurry_apply_pair, claytonPDF_apply,
        ite_eq_right (fun h ↦ hp (Set.mem_prod.mpr h))]
  rw [heq]
  exact hbody.indicator hset

/-! ### 2. Marginal Integrals and Conditional Density -/

private lemma hasDerivAt_rpow_neg_add_sub {θ c p t : ℝ} (hθ : 0 < θ) (hc : 1 ≤ c)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (x ^ (-θ) + c - 1) ^ p)
      (p * (t ^ (-θ) + c - 1) ^ (p - 1) * ((-θ) * t ^ (-θ - 1))) t := by
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ (-θ) + c - 1) ((-θ) * t ^ (-θ - 1)) t := by
    convert ((Real.hasDerivAt_rpow_const (p := -θ) (Or.inl ht.1.ne')).add_const c).sub_const 1
      using 1
  have hpos : 0 < t ^ (-θ) + c - 1 := by
    have := one_lt_rpow_neg_of_mem_Ioo hθ ht
    linarith
  exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).comp t hbase

private lemma tendsto_rpow_neg_add_sub_nhdsGT_zero {θ c p : ℝ} (hθ : 0 < θ) (hp : p < 0) :
    Tendsto (fun t : ℝ ↦ (t ^ (-θ) + c - 1) ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ (-θ)) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop hθ).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp_apply, Real.inv_rpow (Set.mem_Ioi.mp ht).le,
      Real.rpow_neg (Set.mem_Ioi.mp ht).le]
  have hbase : Tendsto (fun t : ℝ ↦ t ^ (-θ) + c - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_atTop_add_const_right _ c hpow)
  have houter : Tendsto (fun w : ℝ ↦ w ^ p) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp)
  exact houter.comp hbase

private lemma continuousAt_rpow_neg_add_sub {θ c p b : ℝ} (hθ : 0 < θ) (hc : 1 ≤ c)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousAt (fun t : ℝ ↦ (t ^ (-θ) + c - 1) ^ p) b := by
  have hbase : ContinuousAt (fun t : ℝ ↦ t ^ (-θ) + c - 1) b :=
    ((continuousAt_id.rpow_const (p := -θ) (Or.inl hb.1.ne')).add_const c).sub_const 1
  have hpos : 0 < b ^ (-θ) + c - 1 := by
    have := one_le_rpow_neg_of_mem_Ioc hθ hb
    linarith
  exact hbase.rpow_const (p := p) (Or.inl hpos.ne')

private lemma rpow_neg_add_sub_le {θ c p t : ℝ} (hc : 1 ≤ c) (hp : p ≤ 0) (ht : 0 < t) :
    (t ^ (-θ) + c - 1) ^ p ≤ t ^ (-θ * p) := by
  have hpow : 0 < t ^ (-θ) := Real.rpow_pos_of_pos ht _
  calc (t ^ (-θ) + c - 1) ^ p
      ≤ (t ^ (-θ)) ^ p := Real.rpow_le_rpow_of_nonpos hpow (by linarith) hp
    _ = t ^ (-θ * p) := by rw [← Real.rpow_mul ht.le]

private lemma integrable_claytonPDF_right {θ : ℝ} (hθ : 0 < θ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : Integrable (claytonPDF θ u) volume := by
  have hmeas : Measurable (claytonPDF θ u) :=
    (measurable_uncurry_claytonPDF θ).comp (measurable_const.prodMk measurable_id)
  have hu1 : 1 ≤ u ^ (-θ) := (one_lt_rpow_neg_of_mem_Ioo hθ hu).le
  have hexp : -2 - 1 / θ ≤ 0 := by
    have : 0 < 1 / θ := one_div_pos.mpr hθ
    linarith
  have hbound : ∀ v ∈ Set.Ioo (0 : ℝ) 1, ‖claytonPDF θ u v‖ ≤ (1 + θ) * u ^ (-θ - 1) := by
    intro v hv
    rw [Real.norm_of_nonneg (claytonPDF_nonneg hθ u v), claytonPDF_apply, ite_eq_left ⟨hu, hv⟩,
      Real.mul_rpow hu.1.le hv.1.le]
    have hle1 : (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ) ≤ v ^ (2 * θ + 1) := by
      rw [add_comm (u ^ (-θ)) (v ^ (-θ))]
      convert rpow_neg_add_sub_le hu1 hexp hv.1 using 2
      field_simp [hθ.ne']
      ring
    have hmul : v ^ (-θ - 1) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ) ≤ 1 := by
      calc v ^ (-θ - 1) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ)
          ≤ v ^ (-θ - 1) * v ^ (2 * θ + 1) :=
            mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hv.1.le _)
        _ = v ^ θ := by
            rw [← Real.rpow_add hv.1, show (-θ - 1) + (2 * θ + 1) = θ by ring]
        _ ≤ 1 := Real.rpow_le_one hv.1.le hv.2.le hθ.le
    calc (1 + θ) * (u ^ (-θ - 1) * v ^ (-θ - 1)) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ)
        = (1 + θ) * u ^ (-θ - 1) * (v ^ (-θ - 1) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ)) := by
          ring
      _ ≤ (1 + θ) * u ^ (-θ - 1) * 1 :=
          mul_le_mul_of_nonneg_left hmul
            (mul_nonneg (by linarith) (Real.rpow_nonneg hu.1.le _))
      _ = (1 + θ) * u ^ (-θ - 1) := mul_one _
  have hfin : volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by simp
  have hint_on : IntegrableOn (claytonPDF θ u) (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable ((1 + θ) * u ^ (-θ - 1))
      (ae_restrict_of_forall_mem measurableSet_Ioo hbound)
  have hind : (Set.Ioo (0 : ℝ) 1).indicator (claytonPDF θ u) = claytonPDF θ u := by
    ext v
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, claytonPDF_apply, ite_eq_right (fun h ↦ hv h.2)]
  rw [← hind, integrable_indicator_iff measurableSet_Ioo]
  exact hint_on

private lemma intervalIntegral_claytonPDF_right {θ : ℝ} (hθ : 0 < θ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ v in (0 : ℝ)..b, claytonPDF θ u v =
      (u ^ (-θ) + b ^ (-θ) - 1) ^ (-1 - 1 / θ) * u ^ (-θ - 1) := by
  let F : ℝ → ℝ := fun v ↦ (v ^ (-θ) + u ^ (-θ) - 1) ^ (-1 - 1 / θ) * u ^ (-θ - 1)
  have hu1 : 1 ≤ u ^ (-θ) := (one_lt_rpow_neg_of_mem_Ioo hθ hu).le
  have hp : -1 - 1 / θ < 0 := by
    have : 0 < 1 / θ := one_div_pos.mpr hθ
    linarith
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) b, HasDerivAt F (claytonPDF θ u v) v := by
    intro v hv
    have hv1 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_le hb.2⟩
    have hd := (hasDerivAt_rpow_neg_add_sub (p := -1 - 1 / θ) hθ hu1 hv1).mul_const
      (u ^ (-θ - 1))
    convert hd using 1
    rw [claytonPDF_apply, ite_eq_left ⟨hu, hv1⟩, Real.mul_rpow hu.1.le hv1.1.le,
      add_comm (u ^ (-θ)) (v ^ (-θ))]
    have hcoeff : (-1 - 1 / θ) * (-θ) = 1 + θ := by
      field_simp [hθ.ne']
      ring
    rw [show (-1 - 1 / θ) - 1 = -2 - 1 / θ by ring]
    calc (1 + θ) * (u ^ (-θ - 1) * v ^ (-θ - 1)) * (v ^ (-θ) + u ^ (-θ) - 1) ^ (-2 - 1 / θ)
        = ((-1 - 1 / θ) * (-θ)) * (v ^ (-θ) + u ^ (-θ) - 1) ^ (-2 - 1 / θ) *
            v ^ (-θ - 1) * u ^ (-θ - 1) := by rw [hcoeff]; ring
      _ = (-1 - 1 / θ) * (v ^ (-θ) + u ^ (-θ) - 1) ^ (-2 - 1 / θ) *
            ((-θ) * v ^ (-θ - 1)) * u ^ (-θ - 1) := by ring
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa [F] using (tendsto_rpow_neg_add_sub_nhdsGT_zero hθ hp).mul_const (u ^ (-θ - 1))
  have hb_lim : Tendsto F (𝓝[<] b) (𝓝 (F b)) :=
    ((continuousAt_rpow_neg_add_sub hθ hu1 hb).mul continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb.1 hderiv
    (integrable_claytonPDF_right hθ hu).intervalIntegrable ha hb_lim, sub_zero]
  simp [F, add_comm]

/-- For every `θ > 0` and `u ∈ (0, 1)`, the second-coordinate marginal integral of
`claytonPDF θ u` over `ℝ` equals `1`. -/
theorem integral_claytonPDF_right {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ v, claytonPDF θ u v = 1 := by
  have hIoo : ∫ v, claytonPDF θ u v = ∫ v in Set.Ioo (0 : ℝ) 1, claytonPDF θ u v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
      simp [claytonPDF_apply, hv]).symm
  rw [hIoo, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_claytonPDF_right hθ hu ⟨zero_lt_one, le_rfl⟩]
  simp only [Real.one_rpow, add_sub_cancel_right]
  rw [← Real.rpow_mul hu.1.le, show (-θ) * (-1 - 1 / θ) = θ + 1 by
    field_simp [hθ.ne']; ring, ← Real.rpow_add hu.1,
    show (θ + 1) + (-θ - 1) = 0 by ring, Real.rpow_zero]

/-- For every `θ > 0` and `v ∈ (0, 1)`, the first-coordinate marginal integral of
`claytonPDF θ · v` over `ℝ` equals `1`. -/
theorem integral_claytonPDF_left {θ : ℝ} (hθ : 0 < θ) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u, claytonPDF θ u v = 1 := by
  simp_rw [claytonPDF_symm θ _ v]
  exact integral_claytonPDF_right hθ hv

/-! ### 3. Bivariate Clayton Measure and Copula CDF Identity -/

/-- Bivariate Borel probability measure on `ℝ × ℝ` with joint Lebesgue density `claytonPDF θ`. -/
def claytonMeasure (θ : ℝ) (_hθ : 0 < θ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (claytonPDF θ p.1 p.2))

/-- Definitional unfolding of `Papers.«arxiv-2501.10815».claytonMeasure`. -/
theorem claytonMeasure_def (θ : ℝ) (hθ : 0 < θ) :
    claytonMeasure θ hθ =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (claytonPDF θ p.1 p.2)) := by rfl

/-- The coordinate projections on `(ℝ × ℝ, claytonMeasure θ hθ)` admit `claytonPDF θ` as their
bivariate joint Lebesgue density. -/
theorem hasBivariatePDF_claytonMeasure {θ : ℝ} (hθ : 0 < θ) :
    HasBivariatePDF Prod.fst Prod.snd (claytonMeasure θ hθ) (claytonPDF θ) := by
  rw [hasBivariatePDF_iff]
  exact ⟨measurable_fst, measurable_snd, measurable_uncurry_claytonPDF θ,
    claytonPDF_nonneg hθ, by rw [Measure.map_id', claytonMeasure_def]⟩

/-- `claytonMeasure θ hθ` is a probability measure on `ℝ × ℝ` for every `θ > 0`. -/
instance instIsProbabilityMeasureClaytonMeasure (θ : ℝ) (hθ : 0 < θ) :
    IsProbabilityMeasure (claytonMeasure θ hθ) where
  measure_univ := by
    rw [claytonMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.volume_eq_prod]
    rw [lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (claytonPDF θ p.1 p.2))
      (measurable_uncurry_claytonPDF θ).ennreal_ofReal.aemeasurable]
    have hinner : (fun u : ℝ ↦ ∫⁻ v : ℝ, ENNReal.ofReal (claytonPDF θ u v)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) := by
      ext u
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hu, ← ofReal_integral_eq_lintegral_ofReal
          (integrable_claytonPDF_right hθ hu) (ae_of_all _ (claytonPDF_nonneg hθ u)),
          integral_claytonPDF_right hθ hu, ENNReal.ofReal_one]
      · rw [indicator_of_notMem hu]
        simp [claytonPDF_apply, hu]
    rw [hinner, lintegral_indicator measurableSet_Ioo]
    simp

/-- `claytonMeasure θ hθ` satisfies `IsProbabilityMeasure` for every `θ > 0`. -/
theorem isProbabilityMeasure_claytonMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (claytonMeasure θ hθ) := inferInstance

private lemma setIntegral_Iic_eq_intervalIntegral_of_Ioc {g : ℝ → ℝ}
    (hzero : ∀ x ∉ Set.Ioo (0 : ℝ) 1, g x = 0) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ x in Set.Iic a, g x = ∫ x in (0 : ℝ)..a, g x := by
  have hsub : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) a := by
    rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · have : Set.Iic (1 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le, h⟩⟩
      rw [this]
      exact Ioo_ae_eq_Ioc
    · have : Set.Iic a ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) a := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt ha1⟩⟩
      rw [this]
  have h1 : ∫ x in Set.Iic a, g x = ∫ x in Set.Iic a ∩ Set.Ioo (0 : ℝ) 1, g x := by
    rw [← integral_indicator measurableSet_Iic,
      ← integral_indicator (measurableSet_Iic.inter measurableSet_Ioo)]
    congr 1; ext x
    by_cases hx1 : x ∈ Set.Iic a <;> by_cases hx2 : x ∈ Set.Ioo (0 : ℝ) 1 <;>
      simp [hx1, hx2, hzero]
  rw [h1, setIntegral_congr_set hsub, ← intervalIntegral.integral_of_le ha.1.le]

/-- For every `θ > 0` and `u, v ∈ [0, 1]`, the joint lower-orthant probability under
`claytonMeasure θ hθ` equals `Copula.clayton θ hθ u v`. -/
theorem toReal_measure_le_claytonMeasure {θ : ℝ} (hθ : 0 < θ) (u v : unitInterval) :
    (claytonMeasure θ hθ {p | p.1 ≤ u ∧ p.2 ≤ v}).toReal = Copula.clayton θ hθ u v := by
  rw [(hasBivariatePDF_claytonMeasure hθ).toReal_measure_le_and_le (u : ℝ) (v : ℝ)]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu' : u = 0 := Subtype.ext hu0.symm
    subst hu'
    simp only [Copula.zero_left]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    have hx0 : ¬ (0 < x) := by simpa using hx
    simp [hx0]
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv' : v = 0 := Subtype.ext hv0.symm
    subst hv'
    simp only [Copula.zero_right]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy0 : ¬ (0 < y) := by simpa using hy
    simp [hy0]
  have hu_mem : (u : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, u.2.2⟩
  have hv_mem : (v : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hv, v.2.2⟩
  have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) (u : ℝ),
      (∫ y in Set.Iic (v : ℝ), claytonPDF θ x y) =
        (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1) := by
    intro x hx
    have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le u.2.2⟩
    rw [setIntegral_Iic_eq_intervalIntegral_of_Ioc
      (fun y hy ↦ by simp [claytonPDF_apply, hy]) hv_mem,
      intervalIntegral_claytonPDF_right hθ hx1 hv_mem]
  have houter_eq : (∫ x in Set.Iic (u : ℝ), ∫ y in Set.Iic (v : ℝ), claytonPDF θ x y) =
      ∫ x in (0 : ℝ)..(u : ℝ),
        (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1) := by
    have hzero_out : ∀ x ∉ Set.Ioo (0 : ℝ) 1,
        (∫ y in Set.Iic (v : ℝ), claytonPDF θ x y) = 0 := fun x hx ↦
      integral_eq_zero_of_ae (ae_of_all _ fun y ↦ by simp [claytonPDF_apply, hx])
    rw [setIntegral_Iic_eq_intervalIntegral_of_Ioc hzero_out hu_mem]
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff]
    have hsub : {x | ¬ (x ∈ Set.uIoc (0 : ℝ) (u : ℝ) →
        (∫ y in Set.Iic (v : ℝ), claytonPDF θ x y) =
          (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1))} ⊆
        {(u : ℝ)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hu.le] at hx
      rcases eq_or_lt_of_le hx.1.2 with rfl | hlt
      · rfl
      · exact False.elim (hx.2 (hinner x ⟨hx.1.1, hlt⟩))
    exact measure_mono_null hsub (measure_singleton _)
  rw [houter_eq]
  let H : ℝ → ℝ := fun x ↦ (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 / θ)
  have hv1 : 1 ≤ (v : ℝ) ^ (-θ) := one_le_rpow_neg_of_mem_Ioc hθ hv_mem
  have hp : -1 / θ < 0 := div_neg_of_neg_of_pos (by norm_num) hθ
  have hp2 : -1 - 1 / θ ≤ 0 := by
    have : 0 < 1 / θ := one_div_pos.mpr hθ
    linarith
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (u : ℝ),
      HasDerivAt H ((x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1)) x := by
    intro x hx
    have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le u.2.2⟩
    have hd := hasDerivAt_rpow_neg_add_sub (p := -1 / θ) hθ hv1 hx1
    convert hd using 1
    rw [show -1 / θ - 1 = -1 - 1 / θ by ring]
    have hcoeff : (-1 / θ) * (-θ) = 1 := by field_simp [hθ.ne']
    calc (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1)
        = ((-1 / θ) * (-θ)) * (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) *
            x ^ (-θ - 1) := by rw [hcoeff, one_mul]
      _ = (-1 / θ) * (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) *
            ((-θ) * x ^ (-θ - 1)) := by ring
  have hint_on : IntervalIntegrable
      (fun x ↦ (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1)) volume 0 (u : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le]
    have hmeas : Measurable
        (fun x : ℝ ↦ (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1)) :=
      (((measurable_id.pow_const _).add_const _).sub_const 1 |>.pow_const _).mul
        (measurable_id.pow_const _)
    have hfin : volume (Set.Ioo (0 : ℝ) (u : ℝ)) < ⊤ := by simp
    refine IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    have hpos_b : 0 < x ^ (-θ) + (v : ℝ) ^ (-θ) - 1 := by
      have := one_lt_rpow_neg_of_mem_Ioo hθ ⟨hx.1, hx.2.trans_le u.2.2⟩
      linarith
    have hnn : 0 ≤ (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1) :=
      mul_nonneg (Real.rpow_nonneg hpos_b.le _) (Real.rpow_nonneg hx.1.le _)
    rw [Real.norm_of_nonneg hnn]
    have hle := rpow_neg_add_sub_le (θ := θ) (c := (v : ℝ) ^ (-θ)) (p := -1 - 1 / θ)
      hv1 hp2 hx.1
    rw [show -θ * (-1 - 1 / θ) = θ + 1 by field_simp [hθ.ne']; ring] at hle
    calc (x ^ (-θ) + (v : ℝ) ^ (-θ) - 1) ^ (-1 - 1 / θ) * x ^ (-θ - 1)
        ≤ x ^ (θ + 1) * x ^ (-θ - 1) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx.1.le _)
      _ = 1 := by rw [← Real.rpow_add hx.1, show (θ + 1) + (-θ - 1) = 0 by ring, Real.rpow_zero]
  have ha : Tendsto H (𝓝[>] 0) (𝓝 0) := tendsto_rpow_neg_add_sub_nhdsGT_zero hθ hp
  have hb_lim : Tendsto H (𝓝[<] (u : ℝ)) (𝓝 (H (u : ℝ))) :=
    (continuousAt_rpow_neg_add_sub hθ hv1 hu_mem).tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu hderiv hint_on ha hb_lim,
    sub_zero, Copula.clayton_apply_of_pos hθ hu hv]

/-! ### 4. Conditional Density and Divergence of Conditional Quadratic Rényi Integral -/

/-- For every `θ > 0` and `u ∈ (0, 1)`, the normalized conditional density
`condPDF (claytonPDF θ) u v` agrees everywhere with `claytonPDF θ u v`. -/
theorem condPDF_claytonPDF {θ : ℝ} (hθ : 0 < θ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (v : ℝ) :
    condPDF (claytonPDF θ) u v = claytonPDF θ u v := by
  rw [condPDF_of_integrable_of_integral_ne_zero (integrable_claytonPDF_right hθ hu)
    (by rw [integral_claytonPDF_right hθ hu]; exact one_ne_zero),
    integral_claytonPDF_right hθ hu, div_one]

private lemma claytonPDF_ge_of_lt {θ u v : ℝ} (hθ : 0 < θ) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv0 : 0 < v) (hvu : v < u) :
    (1 + θ) * (2 : ℝ) ^ (-2 - 1 / θ) * u ^ (-θ - 1) * v ^ θ ≤ claytonPDF θ u v := by
  have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv0, hvu.trans hu.2⟩
  rw [claytonPDF_apply, ite_eq_left ⟨hu, hv⟩, Real.mul_rpow hu.1.le hv.1.le]
  have huv_pow : u ^ (-θ) < v ^ (-θ) := Real.rpow_lt_rpow_of_neg hv.1 hvu (neg_neg_of_pos hθ)
  have hbase_pos : 0 < u ^ (-θ) + v ^ (-θ) - 1 := by
    have := one_lt_rpow_neg_of_mem_Ioo hθ hu
    linarith
  have hbase_le : u ^ (-θ) + v ^ (-θ) - 1 ≤ 2 * v ^ (-θ) := by linarith
  have hexp : -2 - 1 / θ ≤ 0 := by
    have : 0 < 1 / θ := one_div_pos.mpr hθ
    linarith
  have hrpow_ge : (2 : ℝ) ^ (-2 - 1 / θ) * v ^ (2 * θ + 1) ≤
      (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le hexp
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hv.1.le _), ← Real.rpow_mul hv.1.le,
      show (-θ) * (-2 - 1 / θ) = 2 * θ + 1 by field_simp [hθ.ne']; ring] at h1
    exact h1
  have hpref_nn : 0 ≤ (1 + θ) * (u ^ (-θ - 1) * v ^ (-θ - 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hv.1.le _))
  have hvpow : v ^ (-θ - 1) * v ^ (2 * θ + 1) = v ^ θ := by
    rw [← Real.rpow_add hv.1, show (-θ - 1) + (2 * θ + 1) = θ by ring]
  calc (1 + θ) * (2 : ℝ) ^ (-2 - 1 / θ) * u ^ (-θ - 1) * v ^ θ
      = (1 + θ) * (2 : ℝ) ^ (-2 - 1 / θ) * u ^ (-θ - 1) *
          (v ^ (-θ - 1) * v ^ (2 * θ + 1)) := by rw [hvpow]
    _ = (1 + θ) * (u ^ (-θ - 1) * v ^ (-θ - 1)) * ((2 : ℝ) ^ (-2 - 1 / θ) * v ^ (2 * θ + 1)) := by
          ring
    _ ≤ (1 + θ) * (u ^ (-θ - 1) * v ^ (-θ - 1)) * (u ^ (-θ) + v ^ (-θ) - 1) ^ (-2 - 1 / θ) :=
          mul_le_mul_of_nonneg_left hrpow_ge hpref_nn

private lemma lintegral_inv_Ioo_zero_one :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal u⁻¹ = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal u⁻¹ < ⊤ := lt_top_iff_ne_top.mpr hne
  have hint_on : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖u⁻¹‖ₑ = ENNReal.ofReal u⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hu.1.le)]
    rwa [lintegral_congr_ae hcongr]
  have hint_ivl : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_on
  simp [intervalIntegrable_inv_iff] at hint_ivl

/-- For every `θ > 0`, the conditional quadratic Rényi integral
`∫⁻ u, (∫⁻ v, ENNReal.ofReal (condPDF (claytonPDF θ) u v) ^ 2) * ENNReal.ofReal (∫ v, ...)`
equals `⊤`. -/
theorem lintegral_claytonPDF_sq_eq_top {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ u, (∫⁻ v, ENNReal.ofReal (condPDF (claytonPDF θ) u v) ^ 2) *
      ENNReal.ofReal (∫ v, claytonPDF θ u v) = ⊤ := by
  let k : ℝ := (1 + θ) * (2 : ℝ) ^ (-2 - 1 / θ)
  let c : ℝ := k ^ 2 / (2 * θ + 1)
  have hk_nn : 0 ≤ k := mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hc_pos : 0 < c := div_pos
    (sq_pos_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _))) (by linarith)
  have h_lower : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal c * ENNReal.ofReal u⁻¹ ≤
      (∫⁻ v, ENNReal.ofReal (condPDF (claytonPDF θ) u v) ^ 2) *
        ENNReal.ofReal (∫ v, claytonPDF θ u v) := by
    intro u hu
    rw [integral_claytonPDF_right hθ hu, ENNReal.ofReal_one, mul_one]
    simp_rw [condPDF_claytonPDF hθ hu]
    let A : ℝ := k * u ^ (-θ - 1)
    have hA_nn : 0 ≤ A := mul_nonneg hk_nn (Real.rpow_nonneg hu.1.le _)
    have h_ivl : ∫ v in Set.Ioo (0 : ℝ) u, A ^ 2 * v ^ (2 * θ) = c * u⁻¹ := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.1.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < 2 * θ)),
        Real.zero_rpow (by linarith), sub_zero]
      dsimp [c, A]
      rw [mul_pow k (u ^ (-θ - 1)), ← Real.rpow_natCast (u ^ (-θ - 1)) 2, ← Real.rpow_mul hu.1.le,
        Nat.cast_ofNat, ← Real.rpow_neg_one u]
      have hmul_pow : u ^ ((-θ - 1) * 2) * u ^ (2 * θ + 1) = u ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hu.1]
        congr 1
        ring
      calc k ^ 2 * u ^ ((-θ - 1) * 2) * (u ^ (2 * θ + 1) / (2 * θ + 1))
          = (k ^ 2 / (2 * θ + 1)) * (u ^ ((-θ - 1) * 2) * u ^ (2 * θ + 1)) := by ring
        _ = (k ^ 2 / (2 * θ + 1)) * u ^ (-1 : ℝ) := by rw [hmul_pow]
    have hint_on : IntegrableOn (fun v : ℝ ↦ A ^ 2 * v ^ (2 * θ)) (Set.Ioo (0 : ℝ) u) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * θ)).const_mul (A ^ 2))
    have hofReal : ENNReal.ofReal (c * u⁻¹) =
        ∫⁻ v in Set.Ioo (0 : ℝ) u, ENNReal.ofReal (A ^ 2 * v ^ (2 * θ)) := by
      rw [← h_ivl, ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
          mul_nonneg (sq_nonneg A) (Real.rpow_nonneg hv.1.le _))]
    rw [← ENNReal.ofReal_mul hc_pos.le, hofReal, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun v ↦ ?_
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) u
    · rw [indicator_of_mem hv]
      have hle : A * v ^ θ ≤ claytonPDF θ u v := claytonPDF_ge_of_lt hθ hu hv.1 hv.2
      have hsq : A ^ 2 * v ^ (2 * θ) ≤ claytonPDF θ u v ^ 2 := by
        have h1 : (A * v ^ θ) ^ 2 ≤ claytonPDF θ u v ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg hA_nn (Real.rpow_nonneg hv.1.le θ)]) hle
        rwa [mul_pow, ← Real.rpow_natCast (v ^ θ) 2, ← Real.rpow_mul hv.1.le,
          Nat.cast_ofNat, mul_comm θ 2] at h1
      rw [← ENNReal.ofReal_pow (claytonPDF_nonneg hθ u v)]
      exact ENNReal.ofReal_le_ofReal hsq
    · rw [indicator_of_notMem hv]
      exact bot_le
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞)
      = ENNReal.ofReal c * ⊤ := (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne').symm
    _ = ENNReal.ofReal c * ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal u⁻¹ := by
        rw [lintegral_inv_Ioo_zero_one]
    _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal c * ENNReal.ofReal u⁻¹ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ u, (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal c * ENNReal.ofReal u⁻¹) u :=
        (lintegral_indicator measurableSet_Ioo _).symm
    _ ≤ ∫⁻ u, (∫⁻ v, ENNReal.ofReal (condPDF (claytonPDF θ) u v) ^ 2) *
          ENNReal.ofReal (∫ v, claytonPDF θ u v) := by
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hu]
          exact h_lower u hu
        · rw [indicator_of_notMem hu]
          exact bot_le

/-! ### 5. Marginal Densities and Theoretical PREDEP Saturation for `claytonPDF` -/

/-- For `θ > 0`, the second marginal density of `claytonPDF θ` is the indicator of `(0, 1)`. -/
theorem marginalDensityY_claytonPDF {θ : ℝ} (hθ : 0 < θ) (v : ℝ) :
    marginalDensityY (claytonPDF θ) v = if v ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0 := by
  rw [marginalDensityY_apply]
  split_ifs with hv
  · exact integral_claytonPDF_left hθ hv
  · exact integral_eq_zero_of_ae (ae_of_all _ fun u ↦ by simp [claytonPDF_apply, hv])

/-- For `θ > 0`, the first marginal density of `claytonPDF θ` is the indicator of `(0, 1)`. -/
theorem marginalDensityX_claytonPDF {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    marginalDensityX (claytonPDF θ) u = if u ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0 := by
  rw [marginalDensityX_apply]
  split_ifs with hu
  · exact integral_claytonPDF_right hθ hu
  · exact integral_eq_zero_of_ae (ae_of_all _ fun v ↦ by simp [claytonPDF_apply, hu])

/-- For every `θ > 0`, the marginal prediction rate `marginalPredRateY (claytonPDF θ)` is `1`. -/
theorem marginalPredRateY_claytonPDF {θ : ℝ} (hθ : 0 < θ) :
    marginalPredRateY (claytonPDF θ) = 1 := by
  rw [marginalPredRateY_def]
  have heq : (fun v ↦ marginalDensityY (claytonPDF θ) v ^ 2) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext v; rw [marginalDensityY_claytonPDF hθ v]; split_ifs with hv <;> simp [hv]
  rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- For every `θ > 0`, `marginalPredRateYENN (claytonPDF θ) = 1`. -/
theorem marginalPredRateYENN_claytonPDF {θ : ℝ} (hθ : 0 < θ) :
    marginalPredRateYENN (claytonPDF θ) = 1 := by
  rw [marginalPredRateYENN_def]
  have heq : (fun v ↦ ENNReal.ofReal (marginalDensityY (claytonPDF θ) v) ^ 2) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext v; rw [marginalDensityY_claytonPDF hθ v]; split_ifs with hv <;> simp [hv]
  rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, one_mul]

/-- For every `θ > 0`, the extended-real conditional prediction rate of `claytonPDF θ`
diverges to `⊤`. -/
theorem condPredRateENN_claytonPDF {θ : ℝ} (hθ : 0 < θ) :
    condPredRateENN (claytonPDF θ) = ⊤ := by
  rw [condPredRateENN_def]
  simp only [marginalDensityX_apply]
  exact lintegral_claytonPDF_sq_eq_top hθ

/-- For every `θ > 0`, the extended-real theoretical PREDEP of `claytonPDF θ` saturates at `1`.
-/
theorem predepENN_claytonPDF {θ : ℝ} (hθ : 0 < θ) :
    predepENN (claytonPDF θ) = 1 :=
  predepENN_eq_one_of_top (condPredRateENN_claytonPDF hθ)

/-! ### 6. Independence Copula (`θ = 0` Limit) via `unitSquareMeasure` and `unitSquarePDF` -/

private lemma unitSquarePDF_eq_indicator_of_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    unitSquarePDF a = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
  ext b; rw [unitSquarePDF_apply]
  by_cases hb : b ∈ Set.Icc (0 : ℝ) 1
  · rw [indicator_of_mem (Set.mem_prod.mpr ⟨ha, hb⟩), indicator_of_mem hb]
  · rw [indicator_of_notMem (fun h ↦ hb (Set.mem_prod.mp h).2), indicator_of_notMem hb]

/-- The joint lower-orthant probability under `unitSquareMeasure` equals `Copula.indep u v`. -/
theorem toReal_measure_le_unitSquareMeasure (u v : unitInterval) :
    (unitSquareMeasure {p | p.1 ≤ (u : ℝ) ∧ p.2 ≤ (v : ℝ)}).toReal = Copula.indep u v := by
  have hIcc : ∀ w : unitInterval, Set.Iic (w : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (w : ℝ) :=
    fun w ↦ by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hw, h0, _⟩ ↦ ⟨h0, hw⟩, fun ⟨h0, hw⟩ ↦ ⟨hw, h0, hw.trans w.2.2⟩⟩
  have hinner : (fun x : ℝ ↦ ∫ y in Set.Iic (v : ℝ), unitSquarePDF x y) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (v : ℝ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, unitSquarePDF_eq_indicator_of_mem hx,
        setIntegral_indicator measurableSet_Icc, hIcc v, setIntegral_const,
        Real.volume_real_Icc_of_le v.2.1, sub_zero, smul_eq_mul, mul_one]
    · rw [indicator_of_notMem hx]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ by
        rw [unitSquarePDF_apply, indicator_of_notMem (fun h ↦ hx (Set.mem_prod.mp h).1)]
  rw [hasBivariatePDF_fst_snd_unitSquareMeasure.toReal_measure_le_and_le (u : ℝ) (v : ℝ),
    hinner, setIntegral_indicator measurableSet_Icc, hIcc u, setIntegral_const,
    Real.volume_real_Icc_of_le u.2.1, sub_zero, smul_eq_mul, Copula.indep_apply]

private lemma unitSquarePDF_symm (x y : ℝ) : unitSquarePDF x y = unitSquarePDF y x := by
  simp only [unitSquarePDF_apply, Set.indicator_apply, Set.mem_prod, and_comm]

private lemma unitSquarePDF_sq (x y : ℝ) : unitSquarePDF x y ^ 2 = unitSquarePDF x y := by
  rw [unitSquarePDF_apply]
  by_cases h : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  · rw [indicator_of_mem h, one_pow]
  · rw [indicator_of_notMem h, zero_pow two_ne_zero]

/-- The second marginal density of `unitSquarePDF` is the indicator of `[0, 1]`. -/
theorem marginalDensityY_unitSquarePDF (y : ℝ) :
    marginalDensityY unitSquarePDF y = if y ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
  rw [marginalDensityY_apply]; simp_rw [unitSquarePDF_symm _ y]
  split_ifs with hy
  · rw [unitSquarePDF_eq_indicator_of_mem hy, integral_indicator measurableSet_Icc,
      setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]
  · exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by
      rw [unitSquarePDF_apply, indicator_of_notMem (fun h ↦ hy (Set.mem_prod.mp h).1)]; rfl)

/-- The first marginal density of `unitSquarePDF` is the indicator of `[0, 1]`. -/
theorem marginalDensityX_unitSquarePDF (x : ℝ) :
    marginalDensityX unitSquarePDF x = if x ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
  rw [marginalDensityX_apply]; simp_rw [unitSquarePDF_symm x _]
  simpa only [marginalDensityY_apply] using marginalDensityY_unitSquarePDF x

/-- Everywhere on `ℝ × ℝ`, the conditional density `condPDF unitSquarePDF` coincides with
`unitSquarePDF`. -/
theorem condPDF_unitSquarePDF (x y : ℝ) :
    condPDF unitSquarePDF x y = unitSquarePDF x y := by
  have hint_eq : ∫ t, unitSquarePDF x t = if x ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
    simpa only [marginalDensityX_apply] using marginalDensityX_unitSquarePDF x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have hint : Integrable (unitSquarePDF x) volume := by
      rw [unitSquarePDF_eq_indicator_of_mem hx]
      exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
        measurableSet_Icc
    have hint1 : ∫ t, unitSquarePDF x t = 1 := by simpa [hx] using hint_eq
    rw [condPDF_of_integrable_of_integral_ne_zero hint (by rw [hint1]; exact one_ne_zero),
      hint1, div_one]
  · have hint0 : ∫ t, unitSquarePDF x t = 0 := by simpa [hx] using hint_eq
    rw [condPDF_of_integral_eq_zero hint0, unitSquarePDF_apply,
      indicator_of_notMem (fun h ↦ hx (Set.mem_prod.mp h).1)]

/-- The marginal prediction rate of `unitSquarePDF` is `1`. -/
theorem marginalPredRateY_unitSquarePDF : marginalPredRateY unitSquarePDF = 1 := by
  rw [marginalPredRateY_def]
  have heq : (fun y ↦ marginalDensityY unitSquarePDF y ^ 2) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; rw [marginalDensityY_unitSquarePDF y]; split_ifs with hy <;> simp [hy]
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]

/-- The conditional prediction rate of `unitSquarePDF` is `1`. -/
theorem condPredRate_unitSquarePDF : condPredRate unitSquarePDF = 1 := by
  rw [condPredRate_def]
  have heq : (fun x ↦ (∫ y, condPDF unitSquarePDF x y ^ 2) * marginalDensityX unitSquarePDF x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp_rw [condPDF_unitSquarePDF x, unitSquarePDF_sq x]
    rw [← marginalDensityX_apply, marginalDensityX_unitSquarePDF x]
    split_ifs with hx <;> simp [hx]
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]

/-- The theoretical PREDEP of the independence density `unitSquarePDF` vanishes (`0`). -/
theorem predep_unitSquarePDF : predep unitSquarePDF = 0 := by
  rw [predep_eq_one_sub (by rw [condPredRate_unitSquarePDF]; exact one_ne_zero),
    marginalPredRateY_unitSquarePDF, condPredRate_unitSquarePDF, div_one, sub_self]

/-- The extended-real marginal prediction rate of `unitSquarePDF` is `1`. -/
theorem marginalPredRateYENN_unitSquarePDF : marginalPredRateYENN unitSquarePDF = 1 := by
  rw [marginalPredRateYENN_def]
  have heq : (fun y ↦ ENNReal.ofReal (marginalDensityY unitSquarePDF y) ^ 2) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext y; rw [marginalDensityY_unitSquarePDF y]; split_ifs with hy <;> simp [hy]
  rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, one_mul]

/-- The extended-real conditional prediction rate of `unitSquarePDF` is `1`. -/
theorem condPredRateENN_unitSquarePDF : condPredRateENN unitSquarePDF = 1 := by
  rw [condPredRateENN_def]
  have heq : (fun x ↦ (∫⁻ y, ENNReal.ofReal (condPDF unitSquarePDF x y) ^ 2) *
        ENNReal.ofReal (marginalDensityX unitSquarePDF x)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; rw [marginalDensityX_unitSquarePDF x]
    split_ifs with hx
    · have hfun : (fun y ↦ ENNReal.ofReal (condPDF unitSquarePDF x y) ^ 2) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y; rw [condPDF_unitSquarePDF x, unitSquarePDF_eq_indicator_of_mem hx]
        by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
      rw [hfun, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one, one_mul, mul_one, indicator_of_mem hx]
    · simp [hx]
  rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, one_mul]

/-- The extended-real theoretical PREDEP of `unitSquarePDF` vanishes (`0`). -/
theorem predepENN_unitSquarePDF : predepENN unitSquarePDF = 0 := by
  rw [predepENN_eq_one_sub (by rw [condPredRateENN_unitSquarePDF]; exact one_ne_zero),
    marginalPredRateYENN_unitSquarePDF, condPredRateENN_unitSquarePDF, div_one, tsub_self]

end Papers.arxiv_2501_10815

end

end
