module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Shireen K. Manchingal,
   Fabio Cuzzolin, "Credal and Interval Deep Evidential Classifications", arXiv:2512.05526 (v1),
   https://arxiv.org/abs/2512.05526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic

import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# Dirichlet–Categorical Conjugacy and Normalizing-Flow Evidential Posteriors

This module formalizes Sections 2.1 and 2.2 of Caprio, Manchingal, and Cuzzolin,
*Credal and Interval Deep Evidential Classifications* (`arXiv:2512.05526v1`), on canonical
`TauCeti.Probability` carriers (`categoricalMeasure`, `dirichletMeasure`,
`dirichletMultinomialMeasure`) and `MeasureTheory.Measure.weighted`.

## Main declarations

* `Papers.arxiv_2512_05526.posteriorParams`: conjugate Dirichlet posterior parameter
  $\alpha + c$ for prior concentrations $\alpha$ and observed or virtual counts $c$.
* `Papers.arxiv_2512_05526.posteriorPredictiveSimplex`,
  `Papers.arxiv_2512_05526.posteriorPredictiveMeasure`: posterior predictive Categorical
  distribution $\mathrm{Cat}(\pi')$ with $\pi'_j = (\alpha_j + c_j) / \sum_l (\alpha_l + c_l)$.
* `Papers.arxiv_2512_05526.weighted_dirichletMeasure_prod_rpow`: Bayes' theorem establishing
  Dirichlet–Categorical conjugacy for arbitrary nonnegative real (virtual or integer) counts
  $c_j \ge 0$, returning `dirichletMeasure (posteriorParams α c)`.
* `Papers.arxiv_2512_05526.posteriorPredictiveSimplex_eq_dirichletMean`: identification of
  $\pi'_j$ with the posterior Dirichlet mean $\mathbb{E}_{\mathrm{Dir}(\alpha + c)}[\pi_j]$.
* `Papers.arxiv_2512_05526.map_piSingle_posteriorPredictiveMeasure`: identification of the
  one-hot encoded posterior predictive distribution with `dirichletMultinomialMeasure 1 (α + c)`.
* `Papers.arxiv_2512_05526.virtualCounts`, `Papers.arxiv_2512_05526.uniformDirichletPrior`,
  `Papers.arxiv_2512_05526.nfPredictiveSimplex`,
  `Papers.arxiv_2512_05526.nfPredictiveMeasure`: normalizing-flow evidential counts
  $n_j^{\mathrm{virt}} = n_j \cdot q(\tilde{z} \mid y = j, \phi)$, uniform Dirichlet prior
  $\mathrm{Dir}(\mathbf{1}_k)$, strict positivity $0 < \pi'_j$, and uniform fallback when
  $q \equiv 0$.

## Source correspondence

* `aoas-sample.tex` (`arXiv:2512.05526v1`), Section 2.1:
  `posteriorParams`, `posteriorPredictiveSimplex`, `posteriorPredictiveMeasure`,
  `weighted_dirichletMeasure_prod_rpow`, `posteriorPredictiveSimplex_eq_dirichletMean`,
  `map_piSingle_posteriorPredictiveMeasure`.
* `aoas-sample.tex` (`arXiv:2512.05526v1`), Section 2.2:
  `virtualCounts`, `uniformDirichletPrior`, `nfPredictiveSimplex`, `nfPredictiveMeasure`,
  `nfPredictiveSimplex_pos`, `nfPredictiveSimplex_zero_flow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_05526

section PosteriorParams

variable {Y : Type*}

/-- Posterior Dirichlet concentration parameters `α j + c j` obtained by updating prior
concentrations `α : Y → ℝ` with observed or virtual class counts `c : Y → ℝ`. -/
def posteriorParams (α c : Y → ℝ) : Y → ℝ := fun j ↦ α j + c j

/-- Definitional unfolding of `posteriorParams`. -/
lemma posteriorParams_def (α c : Y → ℝ) :
    posteriorParams α c = fun j ↦ α j + c j := by rfl

/-- Pointwise evaluation of `posteriorParams`. -/
@[simp, grind =] lemma posteriorParams_apply (α c : Y → ℝ) (j : Y) :
    posteriorParams α c j = α j + c j := by rfl

/-- Strictly positive prior concentrations and nonnegative counts produce strictly positive
posterior concentration parameters. -/
lemma posteriorParams_pos {α c : Y → ℝ} (hα : ∀ j, 0 < α j) (hc : ∀ j, 0 ≤ c j) (j : Y) :
    0 < posteriorParams α c j := by
  rw [posteriorParams_apply]
  exact add_pos_of_pos_of_nonneg (hα j) (hc j)

end PosteriorParams

section PosteriorModel

variable {Y : Type*} [Fintype Y]

/-- Sum of `posteriorParams` across all classes is strictly positive on a nonempty label set. -/
lemma sum_posteriorParams_pos [Nonempty Y] {α c : Y → ℝ} (hα : ∀ j, 0 < α j)
    (hc : ∀ j, 0 ≤ c j) : 0 < ∑ j, posteriorParams α c j := by
  exact Finset.sum_pos (fun j _ ↦ posteriorParams_pos hα hc j) Finset.univ_nonempty

/-- Posterior predictive categorical probability vector
$\pi'_j = (\alpha_j + c_j) / \sum_l (\alpha_l + c_l)$ on a finite nonempty class set `Y`. -/
def posteriorPredictiveSimplex [Nonempty Y] (α c : Y → ℝ) (hα : ∀ j, 0 < α j)
    (hc : ∀ j, 0 ≤ c j) : StdSimplex ℝ≥0 Y where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    NNReal.mk (posteriorParams α c j / ∑ l, posteriorParams α c l)
      (div_nonneg (posteriorParams_pos hα hc j).le (sum_posteriorParams_pos hα hc).le)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    simp only [NNReal.coe_mk, ← Finset.sum_div]
    exact div_self (sum_posteriorParams_pos hα hc).ne'

/-- Definitional unfolding of `posteriorPredictiveSimplex` weights. -/
lemma posteriorPredictiveSimplex_weights [Nonempty Y] {α c : Y → ℝ} (hα : ∀ j, 0 < α j)
    (hc : ∀ j, 0 ≤ c j) (j : Y) :
    ((posteriorPredictiveSimplex α c hα hc).weights j : ℝ) =
      (α j + c j) / ∑ l, (α l + c l) := by rfl

/-- Every coordinate of `posteriorPredictiveSimplex` is strictly positive. -/
lemma posteriorPredictiveSimplex_pos [Nonempty Y] {α c : Y → ℝ} (hα : ∀ j, 0 < α j)
    (hc : ∀ j, 0 ≤ c j) (j : Y) :
    0 < (posteriorPredictiveSimplex α c hα hc).weights j := by
  change (0 : ℝ) < (posteriorPredictiveSimplex α c hα hc).weights j
  rw [posteriorPredictiveSimplex_weights]
  exact div_pos (posteriorParams_pos hα hc j) (sum_posteriorParams_pos hα hc)

/-- Posterior predictive Categorical measure $\mathrm{Cat}(\pi')$ on `Y`. -/
def posteriorPredictiveMeasure [Nonempty Y] [MeasurableSpace Y] (α c : Y → ℝ)
    (hα : ∀ j, 0 < α j) (hc : ∀ j, 0 ≤ c j) : Measure Y :=
  categoricalMeasure (posteriorPredictiveSimplex α c hα hc)

/-- Definitional unfolding of `posteriorPredictiveMeasure`. -/
lemma posteriorPredictiveMeasure_def [Nonempty Y] [MeasurableSpace Y] (α c : Y → ℝ)
    (hα : ∀ j, 0 < α j) (hc : ∀ j, 0 ≤ c j) :
    posteriorPredictiveMeasure α c hα hc =
      categoricalMeasure (posteriorPredictiveSimplex α c hα hc) := by rfl

/-- `posteriorPredictiveMeasure` is a probability measure. -/
lemma isProbabilityMeasure_posteriorPredictiveMeasure [Nonempty Y] [MeasurableSpace Y]
    (α c : Y → ℝ) (hα : ∀ j, 0 < α j) (hc : ∀ j, 0 ≤ c j) :
    IsProbabilityMeasure (posteriorPredictiveMeasure α c hα hc) := by
  rw [posteriorPredictiveMeasure_def]; infer_instance

/-- Predictive class probability `(posteriorPredictiveMeasure α c hα hc).real {j}` equals
`(\alpha_j + c_j) / \sum_l (\alpha_l + c_l)`. -/
@[simp] lemma posteriorPredictiveMeasure_real_singleton [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (α c : Y → ℝ) (hα : ∀ j, 0 < α j) (hc : ∀ j, 0 ≤ c j)
    (j : Y) :
    (posteriorPredictiveMeasure α c hα hc).real {j} = (α j + c j) / ∑ l, (α l + c l) := by
  rw [posteriorPredictiveMeasure_def, categoricalMeasure_real_singleton,
    posteriorPredictiveSimplex_weights]

/-- Predictive probability $\pi'_j$ equals the expected class probability under the conjugate
Dirichlet posterior $\mathrm{Dir}(\alpha + c)$. -/
theorem posteriorPredictiveSimplex_eq_dirichletMean [Nonempty Y] (α c : Y → ℝ)
    (hα : ∀ j, 0 < α j) (hc : ∀ j, 0 ≤ c j) (j : Y) :
    ((posteriorPredictiveSimplex α c hα hc).weights j : ℝ) =
      ∫ π, π j ∂dirichletMeasure (posteriorParams α c) := by
  rw [posteriorPredictiveSimplex_weights,
    integral_eval_dirichletMeasure (posteriorParams_pos hα hc) j]
  rfl

/-- One-hot encoding of a single draw from `posteriorPredictiveMeasure` coincides with the
one-trial Dirichlet–multinomial distribution `dirichletMultinomialMeasure 1 (α + c)`. -/
theorem map_piSingle_posteriorPredictiveMeasure [Nonempty Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (α c : Y → ℝ) (hα : ∀ j, 0 < α j)
    (hc : ∀ j, 0 ≤ c j) :
    (posteriorPredictiveMeasure α c hα hc).map (fun j ↦ Pi.single j (1 : ℕ)) =
      dirichletMultinomialMeasure 1 (posteriorParams α c) := by
  rw [posteriorPredictiveMeasure_def, map_piSingle_categoricalMeasure]
  let _ := isProbabilityMeasure_multinomialMeasure 1 (posteriorPredictiveSimplex α c hα hc)
  let _ := isProbabilityMeasure_dirichletMultinomialMeasure (posteriorParams_pos hα hc) 1
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (μ := dirichletMultinomialMeasure _ _) (measure_ne_top _ _)]
  congr 1
  rw [dirichletMultinomialMeasure_real_singleton (posteriorParams_pos hα hc) 1 k]
  by_cases hk : ∑ i, k i = 1
  · rw [ite_eq_left hk]
    have hex : ∃! i₀ : Y, k i₀ = 1 ∧ ∀ j ≠ i₀, k j = 0 := by
      have hne : (Finset.univ.filter fun i ↦ 0 < k i).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hzero : ∀ i, k i = 0 := fun i ↦ by
          by_contra hi
          have hmem : i ∈ Finset.univ.filter (fun i ↦ 0 < k i) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
          rw [h] at hmem; exact Finset.notMem_empty i hmem
        simp [hzero] at hk
      obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_pos : 0 < k i₀ := (Finset.mem_filter.1 hi₀).2
      have hk_le : k i₀ ≤ 1 := hk ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀)
      have hi₀_eq : k i₀ = 1 := le_antisymm hk_le hi₀_pos
      have hrest : ∀ j ≠ i₀, k j = 0 := fun j hj ↦ by
        have hsum := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
        rw [hi₀_eq, hk] at hsum
        have h0 : ∑ x ∈ Finset.univ.erase i₀, k x = 0 := by omega
        exact Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      exact ⟨i₀, ⟨hi₀_eq, hrest⟩, fun j ⟨hj1, _⟩ ↦ by
        by_contra hne; exact absurd (hrest j hne) (by omega)⟩
    obtain ⟨i₀, ⟨hi₀1, hi₀rest⟩, _⟩ := hex
    have hkeq : k = Pi.single i₀ (1 : ℕ) := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp [hi₀1]
      · simp [hi₀rest j hj, hj]
    subst hkeq
    rw [multinomialMeasure_real_singleton, ite_eq_left hk]
    have hprod_k : (∏ i, (((Pi.single i₀ 1 : Y → ℕ) i).factorial : ℝ)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = i₀ <;> simp [hi]
    have hprod_p : (∏ i, ((posteriorPredictiveSimplex α c hα hc).weights i : ℝ) ^
        (Pi.single i₀ (1 : ℕ) i)) =
        ((posteriorPredictiveSimplex α c hα hc).weights i₀ : ℝ) := by
      rw [Finset.prod_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have hgamma_sum :
        Real.Gamma (∑ i, posteriorParams α c i) /
          Real.Gamma ((∑ i, posteriorParams α c i) + 1) =
          (∑ i, posteriorParams α c i)⁻¹ := by
      have hspos := sum_posteriorParams_pos hα hc
      rw [Real.Gamma_add_one hspos.ne']
      field_simp [(Real.Gamma_pos_of_pos hspos).ne', hspos.ne']
    have hgamma_prod :
        (∏ i, Real.Gamma (posteriorParams α c i + ((Pi.single i₀ 1 : Y → ℕ) i : ℝ)) /
          Real.Gamma (posteriorParams α c i)) = posteriorParams α c i₀ := by
      rw [Finset.prod_eq_single i₀]
      · have hpos := posteriorParams_pos hα hc i₀
        simp only [Pi.single_eq_same, Nat.cast_one, Real.Gamma_add_one hpos.ne']
        field_simp [(Real.Gamma_pos_of_pos hpos).ne']
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, Nat.cast_zero, add_zero,
          div_self (Real.Gamma_pos_of_pos (posteriorParams_pos hα hc j)).ne']
      · simp
    rw [hprod_k, hprod_p, posteriorPredictiveSimplex_weights, Nat.cast_one, hgamma_sum,
      hgamma_prod]
    simp [div_eq_mul_inv, mul_comm]
  · rw [ite_eq_right hk, multinomialMeasure_real_singleton, ite_eq_right hk]

/-- **Dirichlet–Categorical Conjugate Bayes Theorem**: weighting the Dirichlet prior
$\mathrm{Dir}(\alpha)$ by the Categorical/virtual-count likelihood
$\pi \mapsto \prod_{j} \pi_j^{c_j}$ (for any nonnegative real or natural counts $c_j \ge 0$)
produces the conjugate posterior `dirichletMeasure (posteriorParams α c)`. -/
theorem weighted_dirichletMeasure_prod_rpow [Nonempty Y] {α c : Y → ℝ}
    (hα : ∀ j, 0 < α j) (hc : ∀ j, 0 ≤ c j) :
    (dirichletMeasure α).weighted (fun π ↦ Real.toNNReal (∏ j, π j ^ c j)) =
      dirichletMeasure (posteriorParams α c) := by
  classical
  let w : EuclideanSpace ℝ Y → ℝ≥0 := fun π ↦ Real.toNNReal (∏ j, π j ^ c j)
  have hpos_post : ∀ j, 0 < posteriorParams α c j := posteriorParams_pos hα hc
  have hm_w : Measurable w := by fun_prop
  have hw_ae : ∀ᵐ π ∂dirichletMeasure α, ((w π : ℝ≥0∞)) = ENNReal.ofReal (∏ j, π j ^ c j) :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hZ : ∫⁻ π, (w π : ℝ≥0∞) ∂dirichletMeasure α =
      ENNReal.ofReal (Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, posteriorParams α c j) *
        ∏ j, Real.Gamma (posteriorParams α c j) / Real.Gamma (α j)) := by
    rw [lintegral_congr_ae hw_ae, lintegral_prod_rpow_dirichletMeasure hα hpos_post]
    rfl
  have hZ_const_pos : 0 < Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, posteriorParams α c j) *
      ∏ j, Real.Gamma (posteriorParams α c j) / Real.Gamma (α j) := by
    refine mul_pos (div_pos (Real.Gamma_pos_of_pos (Finset.sum_pos (fun j _ ↦ hα j)
      Finset.univ_nonempty)) (Real.Gamma_pos_of_pos (sum_posteriorParams_pos hα hc)))
      (Finset.prod_pos fun j _ ↦ div_pos (Real.Gamma_pos_of_pos (hpos_post j))
        (Real.Gamma_pos_of_pos (hα j)))
  have hZ_pos : 0 < ∫⁻ π, (w π : ℝ≥0∞) ∂dirichletMeasure α := by
    rw [hZ]; exact ENNReal.ofReal_pos.mpr hZ_const_pos
  have hZ_ne_top : ∫⁻ π, (w π : ℝ≥0∞) ∂dirichletMeasure α ≠ ⊤ := by
    rw [hZ]; exact ENNReal.ofReal_ne_top
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := Y))) with
      hcard1 | _
  · have hcard : Fintype.card Y = 1 := hcard1.symm
    have hdir_pre := dirichletMeasure_eq_dirac_of_card_eq_one hα hcard
    have hdir_post := dirichletMeasure_eq_dirac_of_card_eq_one hpos_post hcard
    rw [hdir_pre, hdir_post]
    let u : EuclideanSpace ℝ Y := (EuclideanSpace.equiv Y ℝ).symm fun _ ↦ 1
    have hw1 : w u = 1 := by simp [w, u]
    rw [Measure.weighted_def, lintegral_dirac' _ hm_w.coe_nnreal_ennreal, hw1, ENNReal.coe_one,
      inv_one, one_smul]
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_dirac' hm_w.coe_nnreal_ennreal hs,
      Measure.dirac_apply' _ hs]
    change (if u ∈ s then (w u : ℝ≥0∞) else 0) = s.indicator 1 u
    by_cases hmem : u ∈ s <;> simp [hmem, hw1]
  · let i₀ : Y := Classical.arbitrary Y
    rw [Measure.weighted_eq_withDensity _ hm_w.aemeasurable]
    let Z_const : ℝ := Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, posteriorParams α c j) *
      ∏ j, Real.Gamma (posteriorParams α c j) / Real.Gamma (α j)
    have hwt : ((dirichletMeasure α).withDensity fun π ↦
        (∫⁻ y, (w y : ℝ≥0∞) ∂dirichletMeasure α)⁻¹ * (w π : ℝ≥0∞)) =
        (dirichletMeasure α).withDensity fun π ↦
          (ENNReal.ofReal Z_const)⁻¹ * ENNReal.ofReal (∏ j, π j ^ c j) := by
      rw [hZ]
      exact withDensity_congr_ae (hw_ae.mono fun π hπ ↦ by dsimp only; rw [hπ])
    rw [hwt, dirichletMeasure_eq_map_withDensity_dirichletChartPDF hα i₀,
      dirichletMeasure_eq_map_withDensity_dirichletChartPDF hpos_post i₀]
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_map hs (by fun_prop) measurable_dirichletChart,
      Measure.map_apply measurable_dirichletChart hs,
      withDensity_apply _ (measurable_dirichletChart hs),
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_dirichletChartPDF α i₀)
      (by fun_prop) (measurable_dirichletChart hs)]
    refine setLIntegral_congr_fun (measurable_dirichletChart hs) fun x _ ↦ ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_inv_of_pos hZ_const_pos, dirichletChartPDF_eq_ofReal,
      dirichletChartPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_const_pos.le),
      ← ENNReal.ofReal_mul (dirichletChartPDFReal_nonneg hα i₀ x)]
    congr 1
    by_cases hx : x ∈ dirichletChartRegion i₀
    · have hΓa : (∏ i, Real.Gamma (α i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hα i)).ne'
      have hΓp : (∏ i, Real.Gamma (posteriorParams α c i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hpos_post i)).ne'
      have hΓsum : Real.Gamma (∑ i, posteriorParams α c i) ≠ 0 :=
        (Real.Gamma_pos_of_pos (sum_posteriorParams_pos hα hc)).ne'
      have hdensity (b : Y → ℝ) : dirichletChartPDFReal b i₀ x =
          (Real.Gamma (∑ i, b i) / ∏ i, Real.Gamma (b i)) *
            ∏ i, dirichletChart i₀ x i ^ (b i - 1) := by
        have hp := Fintype.prod_eq_mul_prod_subtype_ne
          (fun i ↦ dirichletChart i₀ x i ^ (b i - 1)) i₀
        rw [dirichletChartPDFReal_of_mem b hx, hp]
        simp only [dirichletChart_apply_self, dirichletChart_apply_coe]
        ring
      have hpowers : (∏ i, dirichletChart i₀ x i ^ (α i - 1)) *
          (∏ i, dirichletChart i₀ x i ^ c i) =
          ∏ i, dirichletChart i₀ x i ^ (posteriorParams α c i - 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_add (dirichletChart_pos hx i), posteriorParams_apply]
        congr 1; ring
      have hmul : dirichletChartPDFReal α i₀ x * (∏ i, dirichletChart i₀ x i ^ c i) =
          Z_const * dirichletChartPDFReal (posteriorParams α c) i₀ x := by
        rw [hdensity α, hdensity (posteriorParams α c), mul_assoc, hpowers]
        dsimp only [Z_const]
        rw [Finset.prod_div_distrib]
        field_simp
      rw [mul_left_comm, hmul, ← mul_assoc, inv_mul_cancel₀ hZ_const_pos.ne', one_mul]
    · simp [dirichletChartPDFReal_of_notMem _ hx]

end PosteriorModel

section NormalizingFlow

variable {Y : Type*}

/-- Normalizing-flow weighted virtual counts $n_j^{\mathrm{virt}} = n_j \cdot q(\tilde{z} \mid
y = j, \phi)$. -/
def virtualCounts (n q : Y → ℝ) : Y → ℝ := fun j ↦ n j * q j

/-- Definitional unfolding of `virtualCounts`. -/
lemma virtualCounts_def (n q : Y → ℝ) :
    virtualCounts n q = fun j ↦ n j * q j := by rfl

/-- Pointwise evaluation of `virtualCounts`. -/
@[simp, grind =] lemma virtualCounts_apply (n q : Y → ℝ) (j : Y) :
    virtualCounts n q j = n j * q j := by rfl

/-- Nonnegativity of `virtualCounts` when training counts `n j` and flow densities `q j` are
nonnegative. -/
lemma virtualCounts_nonneg {n q : Y → ℝ} (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j) (j : Y) :
    0 ≤ virtualCounts n q j := by
  rw [virtualCounts_apply]
  exact mul_nonneg (hn j) (hq j)

/-- Agnostic uniform Dirichlet prior concentration vector $\mathbf{1}_k$. -/
def uniformDirichletPrior : Y → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `uniformDirichletPrior`. -/
lemma uniformDirichletPrior_def : uniformDirichletPrior (Y := Y) = fun _ ↦ 1 := by rfl

/-- Pointwise evaluation of `uniformDirichletPrior`. -/
@[simp, grind =] lemma uniformDirichletPrior_apply (j : Y) :
    (uniformDirichletPrior (Y := Y) j) = 1 := by rfl

/-- Every coordinate of `uniformDirichletPrior` is strictly positive. -/
lemma uniformDirichletPrior_pos (j : Y) : 0 < (uniformDirichletPrior (Y := Y) j) := by
  rw [uniformDirichletPrior_apply]
  exact zero_lt_one

/-- Normalizing-flow posterior predictive probability vector
$\pi'_j = (1 + n_j^{\mathrm{virt}}) / \sum_l (1 + n_l^{\mathrm{virt}})$ under the uniform
Dirichlet prior $\mathrm{Dir}(\mathbf{1}_k)$. -/
def nfPredictiveSimplex [Fintype Y] [Nonempty Y] {n q : Y → ℝ} (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ j, 0 ≤ q j) : StdSimplex ℝ≥0 Y :=
  posteriorPredictiveSimplex uniformDirichletPrior (virtualCounts n q)
    uniformDirichletPrior_pos (virtualCounts_nonneg hn hq)

/-- Definitional unfolding of `nfPredictiveSimplex`. -/
lemma nfPredictiveSimplex_def [Fintype Y] [Nonempty Y] {n q : Y → ℝ} (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ j, 0 ≤ q j) :
    nfPredictiveSimplex hn hq =
      posteriorPredictiveSimplex uniformDirichletPrior (virtualCounts n q)
        uniformDirichletPrior_pos (virtualCounts_nonneg hn hq) := by rfl

/-- Pointwise probability weight of `nfPredictiveSimplex`:
$\pi'_j = (1 + n_j \cdot q_j) / \sum_l (1 + n_l \cdot q_l)$. -/
@[simp] lemma nfPredictiveSimplex_weights [Fintype Y] [Nonempty Y] {n q : Y → ℝ}
    (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j) (j : Y) :
    ((nfPredictiveSimplex hn hq).weights j : ℝ) =
      (1 + n j * q j) / ∑ l, (1 + n l * q l) := by
  simp [nfPredictiveSimplex_def, posteriorPredictiveSimplex_weights]

/-- Normalizing-flow posterior predictive Categorical measure `Cat(π')`. -/
def nfPredictiveMeasure [Fintype Y] [Nonempty Y] [MeasurableSpace Y] {n q : Y → ℝ}
    (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j) : Measure Y :=
  categoricalMeasure (nfPredictiveSimplex hn hq)

/-- Definitional unfolding of `nfPredictiveMeasure`. -/
lemma nfPredictiveMeasure_def [Fintype Y] [Nonempty Y] [MeasurableSpace Y] {n q : Y → ℝ}
    (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j) :
    nfPredictiveMeasure hn hq = categoricalMeasure (nfPredictiveSimplex hn hq) := by rfl

/-- Every class probability in `nfPredictiveSimplex` is strictly positive, even on
out-of-distribution inputs where normalizing-flow densities vanish. -/
theorem nfPredictiveSimplex_pos [Fintype Y] [Nonempty Y] {n q : Y → ℝ} (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ j, 0 ≤ q j) (j : Y) : 0 < (nfPredictiveSimplex hn hq).weights j := by
  rw [nfPredictiveSimplex_def]
  exact posteriorPredictiveSimplex_pos uniformDirichletPrior_pos (virtualCounts_nonneg hn hq) j

/-- When normalizing-flow probabilities vanish (`q j = 0` for all `j`), the posterior predictive
distribution collapses to the discrete uniform distribution `1 / |Y|`. -/
theorem nfPredictiveSimplex_zero_flow [Fintype Y] [Nonempty Y] {n q : Y → ℝ} (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ j, 0 ≤ q j) (hzero : ∀ j, q j = 0) (j : Y) :
    ((nfPredictiveSimplex hn hq).weights j : ℝ) = (Fintype.card Y : ℝ)⁻¹ := by
  simp [nfPredictiveSimplex_weights, hzero]

end NormalizingFlow

end Papers.arxiv_2512_05526

end
