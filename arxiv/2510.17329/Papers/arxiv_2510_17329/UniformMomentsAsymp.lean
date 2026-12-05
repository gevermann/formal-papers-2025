module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.ExtrapIntegral
public import Papers.arxiv_2510_17329.UniformScaling
import Papers.arxiv_2510_17329.Enhancement
import Papers.arxiv_2510_17329.Factorization
import Papers.arxiv_2510_17329.UniformExtrapAsymp
import Papers.arxiv_2510_17329.UniformExtrapBounds

/-!
# Large-Range Moment and Reduced Variance Asymptotics for Uniform Walks

Formalizes the Section 4.2 large-`K` asymptotics of the enhancement factor (`\ref{easy}`), first
two moments, and reduced variance (`\ref{momasy}`), including the linear `1 / K` corrections, in
`paper.tex` (`arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».enhancementFactor_uniformStepDist_asymptotic`,
  `Papers.«arxiv-2510.17329».enhancementFactor_uniformStepDist_tendsto_one`,
  `Papers.«arxiv-2510.17329».enhancementFactor_uniformStepDist_sub_one_asymptotic`: large-`K`
  asymptotics of `ℰ(K + 1)` (`\ref{easy}`).
* `Papers.«arxiv-2510.17329».uniform_firstMoment_div_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_firstMoment_linear_asymptotic`: leading and `1 / K`
  asymptotics of `ℰ √D` (`⟨H⟩`).
* `Papers.«arxiv-2510.17329».uniform_secondMoment_div_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_secondMoment_linear_asymptotic`: leading and `1 / K`
  asymptotics of `ℰ √D (2 ℓ - 1)` (`⟨H^2⟩`).
* `Papers.«arxiv-2510.17329».uniform_reducedVariance_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_reducedVariance_linear_asymptotic`: leading and `1 / K`
  asymptotics of the reduced variance (`\ref{momasy}`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{uniform}`,
  Subsection 4.2 (`\ref{eint}`--`\ref{easy}`, `\ref{momasy}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Section 4.2: Enhancement Factor Asymptotics -/

/-- Large-`K` logarithmic asymptotic `(2 K + 1) ln ℰ → ω_c` of the enhancement factor for
`uniformStepDist`. -/
theorem enhancementFactor_uniformStepDist_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (2 * ((K + 1 : ℕ) : ℝ) + 1) *
          Real.log (enhancementFactor
            (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1))))
      atTop (nhds omegaCont) := by
  refine (uniformLogIntegral_tendsto.comp (tendsto_add_atTop_nat 1)).congr fun K ↦ ?_
  dsimp only [Function.comp_apply]
  rw [enhancementFactor_eq_exp_integral
      (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)),
    Real.log_exp, intervalIntegral.integral_div]
  ring

/-- Convergence `ℰ(K + 1) → 1` of the uniform enhancement factor as `K → ∞`. -/
theorem enhancementFactor_uniformStepDist_tendsto_one :
    Tendsto
      (fun K : ℕ ↦
        enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)))
      atTop (nhds 1) := by
  have hlog : Tendsto (fun K : ℕ ↦
      Real.log (enhancementFactor
        (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)))) atTop (nhds 0) := by
    refine (enhancementFactor_uniformStepDist_asymptotic.div_atTop tendsto_uniformSpan).congr' ?_
    filter_upwards with K
    have hL_ne : uniformSpan K ≠ 0 := (uniformSpan_pos K).ne'
    rw [uniformSpan_def]; field_simp [hL_ne]
  simpa [Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp hlog).congr fun K ↦
    Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_enhancementFactor _))

/-- First-order linear asymptotic `(K + 1) (ℰ(K + 1) - 1) → ω_c / 2` of the uniform enhancement
factor. -/
theorem enhancementFactor_uniformStepDist_sub_one_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          (enhancementFactor
            (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) - 1))
      atTop (nhds (omegaCont / 2)) := by
  let y : ℕ → ℝ := fun K ↦
    Real.log (enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)))
  have hy_tend : Tendsto y atTop (nhds 0) := by
    refine (enhancementFactor_uniformStepDist_asymptotic.div_atTop tendsto_uniformSpan).congr' ?_
    filter_upwards with K
    have hL_ne : uniformSpan K ≠ 0 := (uniformSpan_pos K).ne'
    dsimp [y]; rw [uniformSpan_def]; field_simp [hL_ne]
  have hy_ne : ∀ᶠ K : ℕ in atTop, y K ≠ 0 := by
    filter_upwards [enhancementFactor_uniformStepDist_asymptotic.eventually
      (Ioi_mem_nhds omegaCont_pos)] with K hK h0
    have hmul : uniformSpan K * y K = 0 := by simp [h0]
    dsimp [y] at hK hmul; rw [uniformSpan_def] at hmul; linarith
  have hderiv : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hslope := hderiv.comp (tendsto_nhdsWithin_iff.mpr ⟨hy_tend, hy_ne⟩)
  have hratio : Tendsto (fun K : ℕ ↦ (K + 1 : ℝ) / uniformSpan K) atTop (nhds (1 / 2)) := by
    have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (K + 1 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv : Tendsto (fun K : ℕ ↦ (2 + 1 / (K + 1 : ℝ))⁻¹) atTop (nhds (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add h0).inv₀ (by norm_num)
    refine hinv.congr' ?_
    filter_upwards with K
    have hK1 : (K + 1 : ℝ) ≠ 0 := by positivity
    have hL_ne : uniformSpan K ≠ 0 := (uniformSpan_pos K).ne'
    rw [uniformSpan_def]; push_cast; field_simp [hK1, hL_ne]
  have hprod := (hratio.mul enhancementFactor_uniformStepDist_asymptotic).mul hslope
  rw [show (1 / 2 : ℝ) * omegaCont * 1 = omegaCont / 2 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hy_ne] with K hKy
  have hexp : Real.exp (y K) =
      enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) :=
    Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_enhancementFactor _))
  have hL_ne : (2 * ((K + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  have hy_eq : Real.log (enhancementFactor
      (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1))) = y K := rfl
  rw [hy_eq, ← hexp, uniformSpan_def]
  field_simp [hL_ne, hKy]

/-! ### Section 4.2: Moments and Reduced Variance Asymptotics -/

private lemma tendsto_sqrt_one_add_inv :
    Tendsto (fun K : ℕ ↦ Real.sqrt (1 + 1 / (K + 1 : ℝ))) atTop (nhds 1) := by
  have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) + 1 / (K + 1 : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h0

private lemma sqrt_diffusionCoeff_uniformStepDist (K : ℕ) :
    Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1))) =
      (K + 1 : ℝ) * Real.sqrt (1 + 1 / (K + 1 : ℝ)) / Real.sqrt 6 := by
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  rw [diffusionCoeff_uniformStepDist]; push_cast
  rw [show ((K : ℝ) + 1) * ((K : ℝ) + 1 + 1) / 6 = ((K : ℝ) + 1) ^ 2 *
      ((1 + 1 / ((K : ℝ) + 1)) / 6) by field_simp [hK1.ne'],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK1.le, Real.sqrt_div (by positivity)]
  ring

/-- Leading asymptotic `⟨H⟩ / K → 1 / √6` for the first positive position under
`uniformStepDist`. -/
theorem uniform_firstMoment_div_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
          Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1)))) / (K + 1 : ℝ))
      atTop (nhds (1 / Real.sqrt 6)) := by
  have h := enhancementFactor_uniformStepDist_tendsto_one.mul
    (tendsto_sqrt_one_add_inv.div_const (Real.sqrt 6))
  rw [one_mul] at h
  refine h.congr fun K ↦ ?_
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  rw [sqrt_diffusionCoeff_uniformStepDist]; field_simp [hK1.ne']

/-- Linear `1 / K` correction `(K + 1) (⟨H⟩ / (K + 1) - 1 / √6) → (ω_c + 1) / (2 √6)` for
`uniformStepDist`. -/
theorem uniform_firstMoment_linear_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          ((enhancementFactor
              (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
            Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1)))) / (K + 1 : ℝ) -
            1 / Real.sqrt 6))
      atTop (nhds ((omegaCont + 1) / (2 * Real.sqrt 6))) := by
  let r : ℕ → ℝ := fun K ↦ Real.sqrt (1 + 1 / (K + 1 : ℝ))
  have hr_lin : Tendsto (fun K : ℕ ↦ (K + 1 : ℝ) * (r K - 1)) atTop (nhds (1 / 2)) := by
    have hdiv : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (r K + 1)) atTop (nhds (1 / 2)) := by
      have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (r K + 1)) atTop (nhds ((1 : ℝ) / (1 + 1))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div
          (tendsto_sqrt_one_add_inv.add (tendsto_const_nhds (x := (1 : ℝ))))
          (by norm_num)).congr (fun _ ↦ rfl)
      rwa [one_add_one_eq_two] at h0
    refine hdiv.congr' ?_
    filter_upwards with K
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have hr_pos : 0 < r K + 1 := by dsimp [r]; positivity
    have hsq : r K ^ 2 - 1 = 1 / (K + 1 : ℝ) := by
      dsimp [r]; rw [Real.sq_sqrt (by positivity)]; ring
    have hmul : (r K - 1) * (r K + 1) = 1 / ((K : ℝ) + 1) := by
      rw [show (r K - 1) * (r K + 1) = r K ^ 2 - 1 by ring, hsq]
    have hr_pos' : r K + 1 ≠ 0 := hr_pos.ne'
    calc
      (1 : ℝ) / (r K + 1) = ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) / (r K + 1) := by
        field_simp [hK1.ne', hr_pos']
      _ = ((K : ℝ) + 1) * ((r K - 1) * (r K + 1)) / (r K + 1) := by rw [← hmul]
      _ = (K + 1 : ℝ) * (r K - 1) := by field_simp [hr_pos']
  have hsum := ((enhancementFactor_uniformStepDist_sub_one_asymptotic.mul
    tendsto_sqrt_one_add_inv).add hr_lin).const_mul (1 / Real.sqrt 6)
  rw [show (1 / Real.sqrt 6) * (omegaCont / 2 * 1 + 1 / 2) =
      (omegaCont + 1) / (2 * Real.sqrt 6) by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards with K
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  rw [sqrt_diffusionCoeff_uniformStepDist]; dsimp [r]; field_simp [hK1.ne']; ring

private lemma uniform_secondFactor_div_asymptotic :
    Tendsto (fun K : ℕ ↦ (2 * uniformExtrapLength (K + 1) (by omega) - 1) / (K + 1 : ℝ))
      atTop (nhds (2 * ellCont)) := by
  have hdiv := extrapolationLength_uniformStepDist_asymptotic.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hinv : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (K + 1 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcomb := (hdiv.const_mul 2).add ((tendsto_const_nhds (x := 2 * ellCont)).add
    (hinv.const_mul ellCont))
  rw [show 2 * (0 : ℝ) + (2 * ellCont + ellCont * 0) = 2 * ellCont by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards with K
  have hK1 : (K + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hK1]; ring

private lemma uniform_secondFactor_linear_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          ((2 * uniformExtrapLength (K + 1) (by omega) - 1) / (K + 1 : ℝ) - 2 * ellCont))
      atTop (nhds ellCont) := by
  have hcomb := (extrapolationLength_uniformStepDist_asymptotic.const_mul 2).add_const ellCont
  rw [mul_zero, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards with K
  have hK1 : (K + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hK1]; ring

/-- Leading asymptotic `⟨H^2⟩ / K^2 → 2 ℓ_c / √6` for `uniformStepDist`. -/
theorem uniform_secondMoment_div_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
          Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1))) *
          (2 * uniformExtrapLength (K + 1) (by omega) - 1)) / (K + 1 : ℝ) ^ 2)
      atTop (nhds (2 * ellCont / Real.sqrt 6)) := by
  have h := uniform_firstMoment_div_asymptotic.mul uniform_secondFactor_div_asymptotic
  rw [show (1 / Real.sqrt 6) * (2 * ellCont) = 2 * ellCont / Real.sqrt 6 by ring] at h
  refine h.congr fun K ↦ ?_
  have hK : (K + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hK]

/-- Linear `1 / K` correction for `⟨H^2⟩ / (K + 1)^2` under `uniformStepDist`. -/
theorem uniform_secondMoment_linear_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          ((enhancementFactor
              (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
            Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1))) *
            (2 * uniformExtrapLength (K + 1) (by omega) - 1)) / (K + 1 : ℝ) ^ 2 -
            2 * ellCont / Real.sqrt 6))
      atTop (nhds ((omegaCont + 2) * ellCont / Real.sqrt 6)) := by
  have hsum := (uniform_firstMoment_linear_asymptotic.mul uniform_secondFactor_div_asymptotic).add
    ((tendsto_const_nhds (x := 1 / Real.sqrt 6)).mul uniform_secondFactor_linear_asymptotic)
  rw [show (omegaCont + 1) / (2 * Real.sqrt 6) * (2 * ellCont) + 1 / Real.sqrt 6 * ellCont =
      (omegaCont + 2) * ellCont / Real.sqrt 6 by ring] at hsum
  refine hsum.congr fun K ↦ ?_
  have hK : (K + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hK]; ring

/-- Leading asymptotic `V → 2 ℓ_c √6 - 1` of the reduced variance for `uniformStepDist`. -/
theorem uniform_reducedVariance_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (2 * uniformExtrapLength (K + 1) (by omega) - 1) /
          (enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
            Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1)))) - 1)
      atTop (nhds (2 * ellCont * Real.sqrt 6 - 1)) := by
  have hdiv := (uniform_secondFactor_div_asymptotic.div uniform_firstMoment_div_asymptotic
    (by positivity)).sub_const 1
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  rw [show 2 * ellCont / (1 / Real.sqrt 6) - 1 = 2 * ellCont * Real.sqrt 6 - 1 by
    field_simp [hs6]] at hdiv
  refine hdiv.congr fun K ↦ ?_
  have hK : (K + 1 : ℝ) ≠ 0 := by positivity
  dsimp only [Pi.div_apply]; field_simp [hK]

/-- Linear `1 / K` correction for the reduced variance `V` under `uniformStepDist`. -/
theorem uniform_reducedVariance_linear_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          (((2 * uniformExtrapLength (K + 1) (by omega) - 1) /
            (enhancementFactor
                (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
              Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1)))) - 1) -
            (2 * ellCont * Real.sqrt 6 - 1)))
      atTop (nhds (-ellCont * Real.sqrt 6 * omegaCont)) := by
  let a : ℕ → ℝ := fun K ↦
    (enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
      Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1)))) / (K + 1 : ℝ)
  let b : ℕ → ℝ := fun K ↦ (2 * uniformExtrapLength (K + 1) (by omega) - 1) / (K + 1 : ℝ)
  have ha0 : 1 / Real.sqrt 6 ≠ 0 := by positivity
  have hnum := (uniform_secondFactor_linear_asymptotic.mul
    (tendsto_const_nhds (x := 1 / Real.sqrt 6))).sub
    ((tendsto_const_nhds (x := 2 * ellCont)).mul uniform_firstMoment_linear_asymptotic)
  have hdiv := hnum.div (uniform_firstMoment_div_asymptotic.mul
    (tendsto_const_nhds (x := 1 / Real.sqrt 6))) (mul_ne_zero ha0 ha0)
  have hlim_eq : (ellCont * (1 / Real.sqrt 6) - 2 * ellCont * ((omegaCont + 1) /
      (2 * Real.sqrt 6))) / ((1 / Real.sqrt 6) * (1 / Real.sqrt 6)) =
      -ellCont * Real.sqrt 6 * omegaCont := by
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hs6 : Real.sqrt 6 ≠ 0 := by positivity
    field_simp [hs6]; nlinarith [h6]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards with K
  have hK : (K + 1 : ℝ) ≠ 0 := by positivity
  have hE : enhancementFactor
      (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_enhancementFactor _)).ne'
  have hD : Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1))) ≠ 0 :=
    (Real.sqrt_pos.mpr (diffusionCoeff_pos
      (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)))).ne'
  have haK : a K ≠ 0 := by dsimp [a]; exact div_ne_zero (mul_ne_zero hE hD) hK
  have hbK_ratio : (2 * uniformExtrapLength (K + 1) (by omega) - 1) /
      (enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) *
        Real.sqrt (diffusionCoeff (K + 1) (uniformStepDist (K + 1)))) = b K / a K := by
    dsimp [a, b]; field_simp [hK]
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  have ha0_ratio : 2 * ellCont * Real.sqrt 6 = (2 * ellCont) / (1 / Real.sqrt 6) := by
    field_simp [hs6]
  rw [hbK_ratio, show (b K / a K - 1) - (2 * ellCont * Real.sqrt 6 - 1) =
      b K / a K - (2 * ellCont) / (1 / Real.sqrt 6) by rw [← ha0_ratio]; ring]
  dsimp [a, b] at haK ⊢
  field_simp [haK, ha0, hK, hE, hD]; ring

end

end Papers.arxiv_2510_17329
