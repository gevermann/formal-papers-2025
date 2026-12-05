module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_2509_01424.RenormalizationGroup
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Dirichlet.Aggregation
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Hierarchical Renormalization Flow for Logarithmic Loss and Dirichlet Distributions

This module formalizes Section 5.2 ("Logarithmic Loss Function") of Amir R. Asadi, "Hierarchical
Maximum Entropy via the Renormalization Group" (`arXiv:2509.01424v1`) in Lean with standard
axioms:

1. **Simplex Lebesgue reference measure**: `simplexLebesgue M` pushes forward Lebesgue measure
   on the open simplex chart `TauCeti.Probability.dirichletChartRegion` along the closed
   measurable embedding `TauCeti.Probability.dirichletChart` (`measurableEmbedding_dirichletChart`),
   yielding a finite, nonzero, `σ`-finite reference measure on `EuclideanSpace ℝ (Fin M)`
   (`instIsFiniteMeasureSimplexLebesgue`, `instSigmaFiniteSimplexLebesgue`,
   `instNeZeroSimplexLebesgue`) concentrated on the strictly positive open standard simplex
   (`ae_pos_simplexLebesgue`, `ae_sum_eq_one_simplexLebesgue`), with exact Dirichlet density
   representation `dirichletMeasure_eq_withDensity_simplexLebesgue`.
2. **Dyadic simplex aggregation and hierarchical system**: `dyadicPairIndex`, `dyadicAggMap`,
   `map_dyadicAggMap_dirichletMeasure`, `dirichletStepIndex`, and `dirichletHierarchy d` on state
   spaces `EuclideanSpace ℝ (Fin (2 ^ (d - i)))`, together with the dyadic Dirichlet pushforward
   identity `map_dirichletHierarchy_map_dirichletMeasure`.
3. **Exponential tilting, escort renormalization, and parameter flow**: exponential tilting of
   `simplexLebesgue` by logarithmic potentials (`tilted_simplexLebesgue_eq_dirichlet`), escort
   renormalization of Dirichlet laws (`integrable_rnDeriv_dirichletMeasure_rpow`,
   `renormalizeMeasure_simplexLebesgue_dirichlet`), the repaired parameter recursion
   `dirichletAlphaSeq`, validity of the renormalization schedule
   (`logarithmic_dirichlet_valid_schedule`), the exact levelwise Dirichlet flow
   `logarithmic_dirichlet_parameter_flow`, and explicit counterexamples refuting the sign and
   offset discrepancies in Theorem 13 of `arXiv:2509.01424v1`.

## Main declarations

- **Simplex Lebesgue reference measure**: `simplexLebesgue`, `simplexLebesgue_def`,
  `measurableEmbedding_dirichletChart`, `dirichletMeasure_eq_withDensity_simplexLebesgue`,
  `instIsFiniteMeasureSimplexLebesgue`, `instSigmaFiniteSimplexLebesgue`,
  `instNeZeroSimplexLebesgue`, `ae_pos_simplexLebesgue`, `ae_sum_eq_one_simplexLebesgue`.
- **Dyadic aggregation & hierarchy**: `dyadicPairIndex`, `dyadicPairIndex_surjective`,
  `dyadicAggMap`, `dyadicAggMap_apply`, `measurable_dyadicAggMap`, `dyadicAggMap_surjective`,
  `map_dyadicAggMap_dirichletMeasure`, `dirichletLeftIndex`, `dirichletRightIndex`,
  `dirichletStepIndex`, `dirichletStepIndex_surjective`, `dirichletHierarchy`,
  `map_dirichletHierarchy_map_dirichletMeasure`.
- **Tilting, escort renormalization & parameter flow**:
  `integrable_exp_neg_log_loss_simplexLebesgue`, `tilted_simplexLebesgue_eq_dirichlet`,
  `integrable_rnDeriv_dirichletMeasure_rpow`, `renormalizeMeasure_simplexLebesgue_dirichlet`,
  `dirichletAlphaSeq`, `dirichletAlphaSeq_zero`, `dirichletAlphaSeq_succ`,
  `dirichletAlphaSeq_nonneg`, `logarithmic_dirichlet_parameter_flow`,
  `logarithmic_dirichlet_valid_schedule`, `forwardDist_dirichletHierarchy_two_zero`,
  `dirichletHierarchy_two_backward_levelLaw`.
- **Counterexamples**: `paperDirichletAlphaSeq`, `exists_dirichlet_thm13_sign_false`,
  `exists_dirichlet_thm13_statement_false`, `exists_dirichlet_thm13_proof_false`.

## Source correspondence

- Section 5.2 (`Hierarchical_Maximum_Entropy.tex`, lines 567–574,
  simplex $\mathcal{X}$ and dyadic coarse-graining $T_i$): `simplexLebesgue`,
  `dyadicPairIndex`, `dyadicAggMap`, `dirichletStepIndex`, `dirichletHierarchy`.
- Section 5.2 (lines 575–614, Theorem 13 "Parameter flow" for logarithmic loss
  $L(x) = -\boldsymbol{\alpha}^\top \log x$): `tilted_simplexLebesgue_eq_dirichlet`,
  `renormalizeMeasure_simplexLebesgue_dirichlet`, `dirichletAlphaSeq`,
  `logarithmic_dirichlet_valid_schedule`, `logarithmic_dirichlet_parameter_flow`.

## Formalization Notes

Two algebraic discrepancies appear in Section 5.2 (Theorem 13 and its proof) of
`arXiv:2509.01424v1`:

1. **Exponent sign in Theorem 13 (line 580 vs. line 595)**: Line 580 writes the level-$i$ density
   as $p^{(i)}_{X^{(i)}} \propto \exp(-\boldsymbol{\alpha}_{(i)}^\top \log x^{(i)})$ with a minus
   sign, whereas line 595 correctly computes
   $-\frac{\lambda}{\sigma_1} L(x) = +\frac{\lambda}{\sigma_1}\boldsymbol{\alpha}^\top \log x =
   +\boldsymbol{\alpha}_{(1)}^\top \log x$, which corresponds to the Dirichlet density
   $\mathrm{Dir}(\boldsymbol{\alpha}_{(i)} + \mathbf{1}_{(i)})$ proportional to
   $\exp(+\boldsymbol{\alpha}_{(i)}^\top \log x^{(i)}) = \prod_m (x^{(i)}_m)^{\alpha_{(i), m}}$.
   For $d = 1$, $\boldsymbol{\alpha} = (1/2, 1/2)$, $\sigma_0 = 1$, $\lambda = 1$ at level $0$,
   the positive-exponent formula yields $\mathrm{Dir}(3/2, 3/2)$ whereas the negative-exponent
   formula yields $\mathrm{Dir}(1/2, 1/2)$ (`exists_dirichlet_thm13_sign_false`).
2. **Escort offset $-\mathbf{1}$ in Theorem 13 (line 584) and its proof (line 612)**: Raising a
   Dirichlet density $\propto \prod_m y_m^{\gamma_m - 1}$ of $\mathrm{Dir}(\boldsymbol{\gamma})$
   to power $r = \bar{\sigma}_i / \bar{\sigma}_{i+1}$ produces $\prod_m y_m^{r(\gamma_m - 1)} =
   \prod_m y_m^{(r(\gamma_m - 1) + 1) - 1}$, which is $\mathrm{Dir}(r(\boldsymbol{\gamma} -
   \mathbf{1}) + \mathbf{1})$ rather than $\mathrm{Dir}(r\boldsymbol{\gamma})$. Consequently, the
   repaired parameter recursion (in $0$-based indexing) is
   $\boldsymbol{\alpha}_{(i+1)} = (\bar{\sigma}_i / \bar{\sigma}_{i+1})
   (T_i(\boldsymbol{\alpha}_{(i)} + \mathbf{1}_{(i)}) - \mathbf{1}_{(i+1)})$, with $-\mathbf{1}$
   inside the scaling factor. Line 584 places $-\mathbf{1}_{(i)}$ outside the ratio
   $\bar{\sigma}_{i-1} / \bar{\sigma}_i$, and line 612 omits $-\mathbf{1}_{(2)}$ altogether by
   writing $P^{(2)}_{X^{(2)}} \sim \mathrm{Dir}((\bar{\sigma}_1 / \bar{\sigma}_2)
   T_1(\boldsymbol{\alpha}_{(1)} + \mathbf{1}_{(1)}))$. For $d = 2$, $\boldsymbol{\alpha} = 0$,
   $\sigma = (1, 1)$, $\lambda = 1$, both formulas yield $\mathrm{Dir}(1, 1)$ at level $1$
   (coordinate variance $1/12$), whereas the true forward distribution is $\mathrm{Dir}(3/2, 3/2)$
   (coordinate variance $1/16$; `exists_dirichlet_thm13_statement_false`,
   `exists_dirichlet_thm13_proof_false`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_01424

/-! ### 1. Simplex Lebesgue reference measure -/

section SimplexLebesgue

/-- Lebesgue reference measure on the `(M - 1)`-dimensional standard simplex in
`EuclideanSpace ℝ (Fin M)`, obtained by pushing forward Lebesgue measure on the open chart
region along `TauCeti.Probability.dirichletChart` at coordinate `0`. -/
def simplexLebesgue (M : ℕ) [NeZero M] : Measure (EuclideanSpace ℝ (Fin M)) :=
  let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  ((MeasureTheory.volume : Measure ({j : Fin M // j ≠ i₀} → ℝ)).restrict
    (TauCeti.Probability.dirichletChartRegion i₀)).map
    (TauCeti.Probability.dirichletChart i₀)

/-- Definitional unfolding of `simplexLebesgue`. -/
theorem simplexLebesgue_def (M : ℕ) [NeZero M] :
    simplexLebesgue M =
      let i₀ : Fin M := ⟨0, NeZero.pos M⟩
      ((MeasureTheory.volume : Measure ({j : Fin M // j ≠ i₀} → ℝ)).restrict
        (TauCeti.Probability.dirichletChartRegion i₀)).map
        (TauCeti.Probability.dirichletChart i₀) := rfl

/-- The simplex chart `TauCeti.Probability.dirichletChart i₀` is a measurable embedding into
`EuclideanSpace ℝ ι`. -/
theorem measurableEmbedding_dirichletChart {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    MeasurableEmbedding (TauCeti.Probability.dirichletChart i₀) := by
  let projChart : EuclideanSpace ℝ ι → ({j : ι // j ≠ i₀} → ℝ) := fun p j ↦ p j.1
  have hproj : Continuous projChart :=
    continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.1).continuous
  have hleft : Function.LeftInverse projChart (TauCeti.Probability.dirichletChart i₀) :=
    fun x ↦ funext fun j ↦ TauCeti.Probability.dirichletChart_apply_coe i₀ x j
  have hrange : Set.range (TauCeti.Probability.dirichletChart i₀) =
      {p : EuclideanSpace ℝ ι | ∑ j, p j = 1} := by
    ext p
    refine ⟨?_, fun hp ↦
      ⟨projChart p, (TauCeti.Probability.dirichletChart_eq_self_iff i₀ p).mpr hp⟩⟩
    rintro ⟨x, rfl⟩
    exact TauCeti.Probability.sum_dirichletChart i₀ x
  have hclosed : IsClosed (Set.range (TauCeti.Probability.dirichletChart i₀)) := by
    rw [hrange]
    exact isClosed_eq (by fun_prop) continuous_const
  exact ({
    toIsEmbedding := hleft.isEmbedding hproj TauCeti.Probability.continuous_dirichletChart
    isClosed_range := hclosed
  } : Topology.IsClosedEmbedding (TauCeti.Probability.dirichletChart i₀)).measurableEmbedding

/-- Exact density representation of `TauCeti.Probability.dirichletMeasure` with respect to
`simplexLebesgue`. -/
theorem dirichletMeasure_eq_withDensity_simplexLebesgue {M : ℕ} [NeZero M] {a : Fin M → ℝ}
    (ha : ∀ j, 0 < a j) :
    TauCeti.Probability.dirichletMeasure a =
      (simplexLebesgue M).withDensity (fun x ↦ ENNReal.ofReal
        ((Real.Gamma (∑ j, a j) / ∏ j, Real.Gamma (a j)) *
          ∏ j, (x j) ^ (a j - 1))) := by
  let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  let f : EuclideanSpace ℝ (Fin M) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((Real.Gamma (∑ j, a j) / ∏ j, Real.Gamma (a j)) * ∏ j, (x j) ^ (a j - 1))
  have hpdf : TauCeti.Probability.dirichletChartPDF a i₀ =
      (TauCeti.Probability.dirichletChartRegion i₀).indicator
        (f ∘ TauCeti.Probability.dirichletChart i₀) := by
    ext y
    by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀
    · rw [TauCeti.Probability.dirichletChartPDF_of_mem a hy, Set.indicator_of_mem hy]
      dsimp only [f, Function.comp_apply]
      congr 1
      have hprod : ∏ j : Fin M, (TauCeti.Probability.dirichletChart i₀ y j) ^ (a j - 1) =
          (1 - ∑ j, y j) ^ (a i₀ - 1) * ∏ j : {j : Fin M // j ≠ i₀}, (y j) ^ (a j - 1) := by
        rw [Fintype.prod_eq_mul_prod_subtype_ne
          (fun j : Fin M ↦ (TauCeti.Probability.dirichletChart i₀ y j) ^ (a j - 1)) i₀]
        simp [TauCeti.Probability.dirichletChart_apply_self,
          TauCeti.Probability.dirichletChart_apply_coe]
      rw [hprod]
      ring
    · rw [TauCeti.Probability.dirichletChartPDF_of_notMem a hy, Set.indicator_of_notMem hy]
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀, hpdf,
    withDensity_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion i₀),
    (measurableEmbedding_dirichletChart i₀).map_withDensity_comp f]
  rfl

/-- `simplexLebesgue M` is a finite measure on `EuclideanSpace ℝ (Fin M)`. -/
instance instIsFiniteMeasureSimplexLebesgue (M : ℕ) [NeZero M] :
    IsFiniteMeasure (simplexLebesgue M) := by
  constructor
  have ha1 : ∀ _ : Fin M, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hprob : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin M ↦ 1)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha1
  have hdir := dirichletMeasure_eq_withDensity_simplexLebesgue ha1
  have huniv : TauCeti.Probability.dirichletMeasure (fun _ : Fin M ↦ 1) Set.univ = 1 :=
    measure_univ
  have hdens : (fun x : EuclideanSpace ℝ (Fin M) ↦ ENNReal.ofReal
      ((Real.Gamma (∑ _ : Fin M, (1 : ℝ)) / ∏ _ : Fin M, Real.Gamma 1) *
        ∏ j : Fin M, (x j) ^ ((1 : ℝ) - 1))) =
      fun _ ↦ ENNReal.ofReal (Real.Gamma (M : ℝ)) := by
    ext x
    simp [Real.Gamma_one]
  rw [hdir, hdens, withDensity_const, smul_apply, smul_eq_mul] at huniv
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hΓ_pos : 0 < Real.Gamma (M : ℝ) := Real.Gamma_pos_of_pos hM_pos
  have hΓ_ne_zero : ENNReal.ofReal (Real.Gamma (M : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hΓ_pos).ne'
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hΓ_ne_zero] at huniv
  exact ENNReal.top_ne_one huniv

/-- `simplexLebesgue M` is `σ`-finite. -/
instance instSigmaFiniteSimplexLebesgue (M : ℕ) [NeZero M] :
    SigmaFinite (simplexLebesgue M) := inferInstance

/-- `simplexLebesgue M` is a nonzero measure. -/
instance instNeZeroSimplexLebesgue (M : ℕ) [NeZero M] :
    NeZero (simplexLebesgue M) := by
  refine ⟨fun h0 ↦ ?_⟩
  have ha1 : ∀ _ : Fin M, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hprob : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin M ↦ 1)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha1
  have hdir := dirichletMeasure_eq_withDensity_simplexLebesgue ha1
  have hzero : (0 : Measure (EuclideanSpace ℝ (Fin M))).withDensity (fun x ↦ ENNReal.ofReal
      ((Real.Gamma (∑ _ : Fin M, (1 : ℝ)) / ∏ _ : Fin M, Real.Gamma 1) *
        ∏ j : Fin M, (x j) ^ ((1 : ℝ) - 1))) = 0 := by
    simp
  rw [h0, hzero] at hdir
  exact one_ne_zero ((measure_univ (μ := TauCeti.Probability.dirichletMeasure
    (fun _ : Fin M ↦ 1))).symm.trans (by rw [hdir]; simp))

/-- Almost every point under `simplexLebesgue M` has strictly positive coordinates. -/
theorem ae_pos_simplexLebesgue (M : ℕ) [NeZero M] :
    ∀ᵐ x ∂simplexLebesgue M, ∀ j, 0 < x j := by
  let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  rw [simplexLebesgue_def,
    ae_map_iff TauCeti.Probability.measurable_dirichletChart.aemeasurable
      EuclideanSpace.measurableSet_setOf_forall_pos]
  filter_upwards [ae_restrict_mem
    (TauCeti.Probability.measurableSet_dirichletChartRegion i₀)] with y hy
  exact TauCeti.Probability.dirichletChart_pos hy

/-- Almost every point under `simplexLebesgue M` has coordinates summing to `1`. -/
theorem ae_sum_eq_one_simplexLebesgue (M : ℕ) [NeZero M] :
    ∀ᵐ x ∂simplexLebesgue M, ∑ j, x j = 1 := by
  let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin M) | ∑ j, x j = 1} :=
    measurableSet_eq_fun
      (Finset.measurable_sum _ fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).measurable)
      measurable_const
  rw [simplexLebesgue_def,
    ae_map_iff TauCeti.Probability.measurable_dirichletChart.aemeasurable hset]
  exact ae_of_all _ fun y ↦ TauCeti.Probability.sum_dirichletChart i₀ y

private def simplexDensityConst {M : ℕ} (a : Fin M → ℝ) : ℝ :=
  Real.Gamma (∑ j, a j) / ∏ j, Real.Gamma (a j)

private lemma simplexDensityConst_pos {M : ℕ} [NeZero M] {a : Fin M → ℝ} (ha : ∀ j, 0 < a j) :
    0 < simplexDensityConst a := by
  unfold simplexDensityConst
  exact div_pos
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty))
    (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (ha j))

private def simplexDensityFn {M : ℕ} (a : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  simplexDensityConst a * Real.exp (∑ j, (a j - 1) * Real.log (x j))

private lemma measurable_simplexDensityFn {M : ℕ} (a : Fin M → ℝ) :
    Measurable (simplexDensityFn a) :=
  measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.log).exp

private lemma simplexDensityFn_nonneg {M : ℕ} [NeZero M] {a : Fin M → ℝ} (ha : ∀ j, 0 < a j)
    (x : EuclideanSpace ℝ (Fin M)) :
    0 ≤ simplexDensityFn a x :=
  mul_nonneg (simplexDensityConst_pos ha).le (Real.exp_pos _).le

private lemma simplexDensityFn_eq_of_pos {M : ℕ} (a : Fin M → ℝ)
    {x : EuclideanSpace ℝ (Fin M)} (hx : ∀ j, 0 < x j) :
    simplexDensityFn a x = simplexDensityConst a * ∏ j, (x j) ^ (a j - 1) := by
  unfold simplexDensityFn
  congr 1
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_def_of_pos (hx j) (a j - 1), mul_comm]

private lemma dirichletMeasure_eq_withDensity_simplexDensityFn {M : ℕ} [NeZero M]
    {a : Fin M → ℝ} (ha : ∀ j, 0 < a j) :
    TauCeti.Probability.dirichletMeasure a =
      (simplexLebesgue M).withDensity (fun x ↦ ENNReal.ofReal (simplexDensityFn a x)) := by
  rw [dirichletMeasure_eq_withDensity_simplexLebesgue ha]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_pos_simplexLebesgue M] with x hx
  rw [simplexDensityFn_eq_of_pos a hx]
  rfl

private lemma integrable_and_integral_simplexDensityFn {M : ℕ} [NeZero M] {a : Fin M → ℝ}
    (ha : ∀ j, 0 < a j) :
    Integrable (simplexDensityFn a) (simplexLebesgue M) ∧
      ∫ x, simplexDensityFn a x ∂(simplexLebesgue M) = 1 := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have hlint : ∫⁻ x, ENNReal.ofReal (simplexDensityFn a x) ∂(simplexLebesgue M) = 1 := by
    have huniv : TauCeti.Probability.dirichletMeasure a Set.univ = 1 := measure_univ
    rw [dirichletMeasure_eq_withDensity_simplexDensityFn ha,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    exact huniv
  have hint : Integrable (simplexDensityFn a) (simplexLebesgue M) := by
    refine ⟨(measurable_simplexDensityFn a).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (simplexDensityFn_nonneg ha))]
    simpa only [hlint] using (ENNReal.one_lt_top : (1 : ℝ≥0∞) < ∞)
  have hval : ∫ x, simplexDensityFn a x ∂(simplexLebesgue M) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (simplexDensityFn_nonneg ha))
      (measurable_simplexDensityFn a).aestronglyMeasurable, hlint, ENNReal.toReal_one]
  exact ⟨hint, hval⟩

private lemma toReal_rnDeriv_dirichletMeasure_ae {M : ℕ} [NeZero M] {a : Fin M → ℝ}
    (ha : ∀ j, 0 < a j) :
    (fun x ↦ ((TauCeti.Probability.dirichletMeasure a).rnDeriv (simplexLebesgue M) x).toReal)
      =ᵐ[simplexLebesgue M] simplexDensityFn a := by
  have hrn : (TauCeti.Probability.dirichletMeasure a).rnDeriv (simplexLebesgue M)
      =ᵐ[simplexLebesgue M] fun x ↦ ENNReal.ofReal (simplexDensityFn a x) := by
    rw [dirichletMeasure_eq_withDensity_simplexDensityFn ha]
    exact Measure.rnDeriv_withDensity (simplexLebesgue M)
      (measurable_simplexDensityFn a).ennreal_ofReal
  filter_upwards [hrn] with x hx
  rw [hx, ENNReal.toReal_ofReal (simplexDensityFn_nonneg ha x)]

end SimplexLebesgue

/-! ### 2. Dyadic aggregation and Dirichlet hierarchy -/

section DyadicHierarchy

/-- Index map sending `k : Fin (2 * M)` to its dyadic pair `⟨k / 2, _⟩ : Fin M`. -/
def dyadicPairIndex (M : ℕ) (k : Fin (2 * M)) : Fin M :=
  ⟨k.1 / 2, Nat.div_lt_of_lt_mul k.2⟩

/-- `dyadicPairIndex M` is surjective onto `Fin M`. -/
theorem dyadicPairIndex_surjective (M : ℕ) :
    Function.Surjective (dyadicPairIndex M) := by
  intro m
  refine ⟨⟨2 * m.1, by omega⟩, ?_⟩
  ext
  simp [dyadicPairIndex]

/-- Dyadic coarse-graining map summing adjacent pairs of coordinates in `EuclideanSpace`. -/
def dyadicAggMap (M : ℕ) :
    EuclideanSpace ℝ (Fin (2 * M)) → EuclideanSpace ℝ (Fin M) :=
  TauCeti.euclideanFiberSum (dyadicPairIndex M)

private lemma fiber_dyadicPairIndex (M : ℕ) (m : Fin M) :
    Finset.univ.filter (fun k : Fin (2 * M) ↦ dyadicPairIndex M k = m) =
      {⟨2 * m.1, by omega⟩, ⟨2 * m.1 + 1, by omega⟩} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, dyadicPairIndex]
  omega

/-- Coordinate formula `(dyadicAggMap M x) m = x (2m) + x (2m + 1)`. -/
@[simp, grind =]
theorem dyadicAggMap_apply (M : ℕ) (x : EuclideanSpace ℝ (Fin (2 * M))) (m : Fin M) :
    dyadicAggMap M x m = x ⟨2 * m.1, by omega⟩ + x ⟨2 * m.1 + 1, by omega⟩ := by
  rw [dyadicAggMap, TauCeti.euclideanFiberSum_apply, fiber_dyadicPairIndex,
    Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]

/-- `dyadicAggMap M` is measurable. -/
@[fun_prop]
theorem measurable_dyadicAggMap (M : ℕ) :
    Measurable (dyadicAggMap M) :=
  TauCeti.measurable_euclideanFiberSum (dyadicPairIndex M)

/-- `dyadicAggMap M` is surjective onto `EuclideanSpace ℝ (Fin M)`. -/
theorem dyadicAggMap_surjective (M : ℕ) :
    Function.Surjective (dyadicAggMap M) := by
  intro y
  refine ⟨(EuclideanSpace.equiv (Fin (2 * M)) ℝ).symm (fun k ↦ y (dyadicPairIndex M k) / 2), ?_⟩
  ext m
  rw [dyadicAggMap_apply]
  have h0 : dyadicPairIndex M ⟨2 * m.1, by omega⟩ = m := by
    ext; simp [dyadicPairIndex]
  have h1 : dyadicPairIndex M ⟨2 * m.1 + 1, by omega⟩ = m := by
    ext; simp [dyadicPairIndex]; omega
  change y (dyadicPairIndex M ⟨2 * m.1, by omega⟩) / 2 +
    y (dyadicPairIndex M ⟨2 * m.1 + 1, by omega⟩) / 2 = y m
  rw [h0, h1]
  exact add_halves (y m)

/-- Pushforward of a Dirichlet distribution under dyadic pair aggregation `dyadicAggMap`. -/
theorem map_dyadicAggMap_dirichletMeasure {M : ℕ} {a : Fin (2 * M) → ℝ}
    (ha : ∀ k, 0 < a k) :
    (TauCeti.Probability.dirichletMeasure a).map (dyadicAggMap M) =
      TauCeti.Probability.dirichletMeasure
        (fun m : Fin M ↦ a ⟨2 * m.1, by omega⟩ + a ⟨2 * m.1 + 1, by omega⟩) := by
  rw [dyadicAggMap,
    TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure (dyadicPairIndex_surjective M) ha]
  congr 1
  ext m
  rw [fiber_dyadicPairIndex,
    Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]

private lemma two_mul_pow_sub_succ {d i : ℕ} (hi : i + 1 < d) :
    2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
  rw [← pow_succ', (by omega : d - (i + 1) + 1 = d - i)]

/-- Left fine-level index `2 * m` in `Fin (2 ^ (d - i))` for `m : Fin (2 ^ (d - (i + 1)))`. -/
def dirichletLeftIndex {d i : ℕ} (hi : i + 1 < d) (m : Fin (2 ^ (d - (i + 1)))) :
    Fin (2 ^ (d - i)) :=
  ⟨2 * m.1, by have hpow := two_mul_pow_sub_succ hi; omega⟩

/-- Right fine-level index `2 * m + 1` in `Fin (2 ^ (d - i))` for `m : Fin (2 ^ (d - (i + 1)))`. -/
def dirichletRightIndex {d i : ℕ} (hi : i + 1 < d) (m : Fin (2 ^ (d - (i + 1)))) :
    Fin (2 ^ (d - i)) :=
  ⟨2 * m.1 + 1, by have hpow := two_mul_pow_sub_succ hi; omega⟩

/-- Dyadic index projection from level `i` (`Fin (2 ^ (d - i))`) to level `i + 1`
(`Fin (2 ^ (d - (i + 1)))`). -/
def dirichletStepIndex (d i : ℕ) (hi : i + 1 < d) (k : Fin (2 ^ (d - i))) :
    Fin (2 ^ (d - (i + 1))) :=
  ⟨k.1 / 2, by have hpow := two_mul_pow_sub_succ hi; omega⟩

/-- `dirichletStepIndex d i hi` is surjective onto `Fin (2 ^ (d - (i + 1)))`. -/
theorem dirichletStepIndex_surjective (d i : ℕ) (hi : i + 1 < d) :
    Function.Surjective (dirichletStepIndex d i hi) := by
  intro m
  refine ⟨dirichletLeftIndex hi m, ?_⟩
  ext
  simp [dirichletStepIndex, dirichletLeftIndex]

private lemma fiber_dirichletStepIndex (d i : ℕ) (hi : i + 1 < d)
    (m : Fin (2 ^ (d - (i + 1)))) :
    Finset.univ.filter (fun k : Fin (2 ^ (d - i)) ↦ dirichletStepIndex d i hi k = m) =
      {dirichletLeftIndex hi m, dirichletRightIndex hi m} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, dirichletStepIndex, dirichletLeftIndex,
    dirichletRightIndex]
  omega

/-- The `d`-level dyadic simplex hierarchy with state spaces `EuclideanSpace ℝ (Fin (2 ^ (d - i)))`,
simplex Lebesgue reference measures `simplexLebesgue (2 ^ (d - i))`, and dyadic pair-sum
coarse-graining maps. -/
@[reducible]
def dirichletHierarchy (d : ℕ) [NeZero d] : HierarchicalSystem d where
  space := fun i ↦ EuclideanSpace ℝ (Fin (2 ^ (d - i.1)))
  instMeasurableSpace := fun _ ↦ inferInstance
  refMeasure := fun i ↦ simplexLebesgue (2 ^ (d - i.1))
  instSigmaFinite := fun i ↦ instSigmaFiniteSimplexLebesgue (2 ^ (d - i.1))
  map := fun i hi ↦ TauCeti.euclideanFiberSum (dirichletStepIndex d i hi)
  measurable_map := fun i hi ↦ TauCeti.measurable_euclideanFiberSum (dirichletStepIndex d i hi)

/-- Pushforward of a Dirichlet distribution along one step of `dirichletHierarchy d`. -/
theorem map_dirichletHierarchy_map_dirichletMeasure {d : ℕ} [NeZero d] (i : ℕ)
    (hi : i + 1 < d) {a : Fin (2 ^ (d - i)) → ℝ} (ha : ∀ k, 0 < a k) :
    (TauCeti.Probability.dirichletMeasure a).map ((dirichletHierarchy d).map i hi) =
      TauCeti.Probability.dirichletMeasure
        (fun m ↦ a (dirichletLeftIndex hi m) + a (dirichletRightIndex hi m)) := by
  change (TauCeti.Probability.dirichletMeasure a).map
      (TauCeti.euclideanFiberSum (dirichletStepIndex d i hi)) = _
  rw [TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure
    (dirichletStepIndex_surjective d i hi) ha]
  congr 1
  ext m
  have hne : dirichletLeftIndex hi m ≠ dirichletRightIndex hi m := by
    intro h
    have := congrArg Fin.val h
    simp [dirichletLeftIndex, dirichletRightIndex] at this
  rw [fiber_dirichletStepIndex, Finset.sum_pair hne]

end DyadicHierarchy

/-! ### 3. Exponential tilting, escort renormalization, and parameter flow -/

section LogarithmicParameterFlow

private lemma integrable_and_tilted_sum_log_of_neg_one_lt {M : ℕ} [NeZero M]
    {β : Fin M → ℝ} (hβ : ∀ j, -1 < β j) :
    Integrable (fun x : EuclideanSpace ℝ (Fin M) ↦
        Real.exp (∑ j, β j * Real.log (x j))) (simplexLebesgue M) ∧
      (simplexLebesgue M).tilted
        (fun x : EuclideanSpace ℝ (Fin M) ↦ ∑ j, β j * Real.log (x j)) =
        TauCeti.Probability.dirichletMeasure (fun j ↦ β j + 1) := by
  let a : Fin M → ℝ := fun j ↦ β j + 1
  have ha : ∀ j, 0 < a j := fun j ↦ by linarith [hβ j]
  let c : ℝ := simplexDensityConst a
  have hc_pos : 0 < c := simplexDensityConst_pos ha
  obtain ⟨hint_dens, hint_val⟩ := integrable_and_integral_simplexDensityFn ha
  have hdens_eq : simplexDensityFn a =
      fun x : EuclideanSpace ℝ (Fin M) ↦ c * Real.exp (∑ j, β j * Real.log (x j)) := by
    ext x
    simp [simplexDensityFn, c, a]
  have hint_c : Integrable (fun x : EuclideanSpace ℝ (Fin M) ↦
      c * Real.exp (∑ j, β j * Real.log (x j))) (simplexLebesgue M) := by
    rwa [← hdens_eq]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin M) ↦
      Real.exp (∑ j, β j * Real.log (x j))) (simplexLebesgue M) := by
    have hmul := hint_c.const_mul c⁻¹
    refine hmul.congr (ae_of_all _ fun x ↦ ?_)
    simp [inv_mul_cancel_left₀ hc_pos.ne']
  have hZ : ∫ x, Real.exp (∑ j, β j * Real.log (x j)) ∂(simplexLebesgue M) = c⁻¹ := by
    have h1 : ∫ x, c * Real.exp (∑ j, β j * Real.log (x j)) ∂(simplexLebesgue M) = 1 := by
      rwa [← hdens_eq]
    rw [integral_const_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1
  refine ⟨hint, ?_⟩
  rw [Measure.tilted, dirichletMeasure_eq_withDensity_simplexDensityFn ha]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [hZ, div_inv_eq_mul, mul_comm, hdens_eq]

/-- Integrability of `exp(-L(x))` with respect to `simplexLebesgue M` for logarithmic loss
`L(x) = -∑ j, β j * log (x j)` with `β j ≥ 0`. -/
theorem integrable_exp_neg_log_loss_simplexLebesgue {M : ℕ} [NeZero M] {β : Fin M → ℝ}
    (hβ : ∀ j, 0 ≤ β j) :
    Integrable (fun x : EuclideanSpace ℝ (Fin M) ↦
      Real.exp (-(-∑ j, β j * Real.log (x j)))) (simplexLebesgue M) := by
  simpa only [neg_neg] using
    (integrable_and_tilted_sum_log_of_neg_one_lt fun j ↦ by linarith [hβ j]).1

/-- Exponential tilting of `simplexLebesgue M` by `-L(x) = ∑ j, β j * log (x j)` (`β j ≥ 0`)
equals `TauCeti.Probability.dirichletMeasure (fun j ↦ β j + 1)`. -/
theorem tilted_simplexLebesgue_eq_dirichlet {M : ℕ} [NeZero M] {β : Fin M → ℝ}
    (hβ : ∀ j, 0 ≤ β j) :
    (simplexLebesgue M).tilted
        (fun x : EuclideanSpace ℝ (Fin M) ↦ -(-∑ j, β j * Real.log (x j))) =
      TauCeti.Probability.dirichletMeasure (fun j ↦ β j + 1) := by
  simpa only [neg_neg] using
    (integrable_and_tilted_sum_log_of_neg_one_lt fun j ↦ by linarith [hβ j]).2

private lemma simplexDensityFn_rpow_eq {M : ℕ} [NeZero M] {γ : Fin M → ℝ}
    (hγ : ∀ j, 0 < γ j) {r : ℝ} (hγ' : ∀ j, 0 < r * (γ j - 1) + 1)
    (x : EuclideanSpace ℝ (Fin M)) :
    (simplexDensityFn γ x) ^ r =
      ((simplexDensityConst γ) ^ r / simplexDensityConst (fun j ↦ r * (γ j - 1) + 1)) *
        simplexDensityFn (fun j ↦ r * (γ j - 1) + 1) x := by
  let γ' : Fin M → ℝ := fun j ↦ r * (γ j - 1) + 1
  have hcγ : 0 < simplexDensityConst γ := simplexDensityConst_pos hγ
  have hcγ' : 0 < simplexDensityConst γ' := simplexDensityConst_pos hγ'
  have hexp_rpow : (Real.exp (∑ j, (γ j - 1) * Real.log (x j))) ^ r =
      Real.exp (∑ j, (γ' j - 1) * Real.log (x j)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [γ']
    ring
  calc (simplexDensityFn γ x) ^ r
      = (simplexDensityConst γ * Real.exp (∑ j, (γ j - 1) * Real.log (x j))) ^ r := rfl
    _ = (simplexDensityConst γ) ^ r * (Real.exp (∑ j, (γ j - 1) * Real.log (x j))) ^ r :=
        Real.mul_rpow hcγ.le (Real.exp_pos _).le
    _ = (simplexDensityConst γ) ^ r * Real.exp (∑ j, (γ' j - 1) * Real.log (x j)) := by
        rw [hexp_rpow]
    _ = ((simplexDensityConst γ) ^ r / simplexDensityConst γ') *
          (simplexDensityConst γ' * Real.exp (∑ j, (γ' j - 1) * Real.log (x j))) := by
        field_simp [hcγ'.ne']

/-- Integrability of `((d Dir(γ) / d simplexLebesgue).toReal) ^ r` with respect to
`simplexLebesgue M` when `γ > 0` and `r * (γ - 1) + 1 > 0`. -/
theorem integrable_rnDeriv_dirichletMeasure_rpow {M : ℕ} [NeZero M] {γ : Fin M → ℝ}
    (hγ : ∀ j, 0 < γ j) {r : ℝ} (hγ' : ∀ j, 0 < r * (γ j - 1) + 1) :
    Integrable (fun x ↦
      (((TauCeti.Probability.dirichletMeasure γ).rnDeriv (simplexLebesgue M) x).toReal) ^ r)
      (simplexLebesgue M) := by
  let γ' : Fin M → ℝ := fun j ↦ r * (γ j - 1) + 1
  obtain ⟨hint_γ', _⟩ := integrable_and_integral_simplexDensityFn hγ'
  have hint_scaled : Integrable (fun x ↦
      ((simplexDensityConst γ) ^ r / simplexDensityConst γ') * simplexDensityFn γ' x)
      (simplexLebesgue M) :=
    hint_γ'.const_mul _
  refine hint_scaled.congr ?_
  filter_upwards [toReal_rnDeriv_dirichletMeasure_ae hγ] with x hx
  rw [hx, simplexDensityFn_rpow_eq hγ hγ' x]

/-- Escort renormalization of `TauCeti.Probability.dirichletMeasure γ` relative to
`simplexLebesgue M` with exponent `r` yields `TauCeti.Probability.dirichletMeasure
(fun j ↦ r * (γ j - 1) + 1)` when `γ > 0` and `r * (γ - 1) + 1 > 0`. -/
theorem renormalizeMeasure_simplexLebesgue_dirichlet {M : ℕ} [NeZero M] {γ : Fin M → ℝ}
    (hγ : ∀ j, 0 < γ j) {r : ℝ} (hγ' : ∀ j, 0 < r * (γ j - 1) + 1) :
    renormalizeMeasure (simplexLebesgue M) (TauCeti.Probability.dirichletMeasure γ) r =
      TauCeti.Probability.dirichletMeasure (fun j ↦ r * (γ j - 1) + 1) := by
  let γ' : Fin M → ℝ := fun j ↦ r * (γ j - 1) + 1
  let k : ℝ := (simplexDensityConst γ) ^ r / simplexDensityConst γ'
  have hcγ : 0 < simplexDensityConst γ := simplexDensityConst_pos hγ
  have hcγ' : 0 < simplexDensityConst γ' := simplexDensityConst_pos hγ'
  have hk_pos : 0 < k := div_pos (Real.rpow_pos_of_pos hcγ r) hcγ'
  obtain ⟨_, hint_val⟩ := integrable_and_integral_simplexDensityFn hγ'
  have hZ : renormalizeZ (simplexLebesgue M) (TauCeti.Probability.dirichletMeasure γ) r = k := by
    rw [renormalizeZ_def]
    have hae : (fun x ↦ (((TauCeti.Probability.dirichletMeasure γ).rnDeriv
        (simplexLebesgue M) x).toReal) ^ r) =ᵐ[simplexLebesgue M]
        fun x ↦ k * simplexDensityFn γ' x := by
      filter_upwards [toReal_rnDeriv_dirichletMeasure_ae hγ] with x hx
      rw [hx, simplexDensityFn_rpow_eq hγ hγ' x]
    rw [integral_congr_ae hae, integral_const_mul, hint_val, mul_one]
  rw [renormalizeMeasure_def, hZ, dirichletMeasure_eq_withDensity_simplexDensityFn hγ']
  refine withDensity_congr_ae ?_
  filter_upwards [toReal_rnDeriv_dirichletMeasure_ae hγ] with x hx
  rw [hx, simplexDensityFn_rpow_eq hγ hγ' x]
  dsimp only [k, γ']
  rw [mul_div_cancel_left₀ _ hk_pos.ne']

/-- Repaired Dirichlet parameter flow sequence `α_{(i)}` (in `0`-based indexing) for logarithmic
loss `L(x) = -∑ j, α j * log (x j)`:
- `α_{(0)} = (λ / σ_0) α`,
- `α_{(i + 1)} = (\bar{σ}_i / \bar{σ}_{i + 1}) (T_i(α_{(i)} + 1) - 1)`. -/
def dirichletAlphaSeq (d : ℕ) [NeZero d] (α : Fin (2 ^ d) → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ∀ (i : ℕ), i < d → Fin (2 ^ (d - i)) → ℝ
  | 0, h0 => fun j ↦ (lam / σ ⟨0, h0⟩) * α j
  | i + 1, hi => fun m ↦
    (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) *
      (dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletLeftIndex hi m) +
        dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletRightIndex hi m) + 1)

/-- Unfolding of `dirichletAlphaSeq` at level `0`. -/
@[simp, grind =]
theorem dirichletAlphaSeq_zero (d : ℕ) [NeZero d] (α : Fin (2 ^ d) → ℝ) (σ : Fin d → ℝ)
    (lam : ℝ) (h0 : 0 < d) :
    dirichletAlphaSeq d α σ lam 0 h0 = fun j ↦ (lam / σ ⟨0, h0⟩) * α j := rfl

/-- Unfolding of `dirichletAlphaSeq` at level `i + 1`. -/
@[simp, grind =]
theorem dirichletAlphaSeq_succ (d : ℕ) [NeZero d] (α : Fin (2 ^ d) → ℝ) (σ : Fin d → ℝ)
    (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    dirichletAlphaSeq d α σ lam (i + 1) hi = fun m ↦
      (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) *
        (dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletLeftIndex hi m) +
          dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletRightIndex hi m) + 1) :=
  rfl

/-- Nonnegativity of `dirichletAlphaSeq` for `lam ≥ 0`, `σ > 0`, and `α ≥ 0`. -/
theorem dirichletAlphaSeq_nonneg {d : ℕ} [NeZero d] {α : Fin (2 ^ d) → ℝ}
    (hα : ∀ j, 0 ≤ α j) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (i : ℕ) (hi : i < d) (m : Fin (2 ^ (d - i))), 0 ≤ dirichletAlphaSeq d α σ lam i hi m
  | 0, h0, j => mul_nonneg (div_nonneg hlam (hσ ⟨0, h0⟩).le) (hα j)
  | i + 1, hi, m => by
    have ih1 := dirichletAlphaSeq_nonneg hα hσ hlam i (Nat.lt_of_succ_lt hi)
      (dirichletLeftIndex hi m)
    have ih2 := dirichletAlphaSeq_nonneg hα hσ hlam i (Nat.lt_of_succ_lt hi)
      (dirichletRightIndex hi m)
    have hr := div_pos (accumWeight_pos hσ i (Nat.lt_of_succ_lt hi)) (accumWeight_pos hσ (i + 1) hi)
    rw [dirichletAlphaSeq_succ]
    exact mul_nonneg hr.le (by linarith)

/-- **Repaired Dirichlet parameter flow**: for logarithmic loss
`L(x) = -∑ j : Fin (2 ^ d), α j * log (x j)` with `α ≥ 0`, positive weights `σ > 0`, and
`lam ≥ 0`, every forward renormalization distribution
`forwardDist (dirichletHierarchy d) L σ lam i hi` is
`TauCeti.Probability.dirichletMeasure (fun m ↦ dirichletAlphaSeq d α σ lam i hi m + 1)`. -/
theorem logarithmic_dirichlet_parameter_flow {d : ℕ} [NeZero d] {α : Fin (2 ^ d) → ℝ}
    (hα : ∀ j, 0 ≤ α j) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (i : ℕ) (hi : i < d),
      forwardDist (dirichletHierarchy d)
          (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam i hi =
        TauCeti.Probability.dirichletMeasure (fun m ↦ dirichletAlphaSeq d α σ lam i hi m + 1)
  | 0, h0 => by
    rw [forwardDist_zero]
    change (simplexLebesgue (2 ^ (d - 0))).tilted
      (fun x : EuclideanSpace ℝ (Fin (2 ^ (d - 0))) ↦
        -(lam / σ ⟨0, h0⟩) * (-∑ j : Fin (2 ^ d), α j * Real.log (x j))) = _
    have hexp_eq : (fun x : EuclideanSpace ℝ (Fin (2 ^ (d - 0))) ↦
        -(lam / σ ⟨0, h0⟩) * (-∑ j : Fin (2 ^ d), α j * Real.log (x j))) =
        fun x : EuclideanSpace ℝ (Fin (2 ^ (d - 0))) ↦
          ∑ j : Fin (2 ^ (d - 0)), ((lam / σ ⟨0, h0⟩) * α j) * Real.log (x j) := by
      ext x
      rw [neg_mul_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp_eq]
    have hβ : ∀ j : Fin (2 ^ (d - 0)), -1 < (lam / σ ⟨0, h0⟩) * α j := fun j ↦ by
      have hnn := mul_nonneg (div_nonneg hlam (hσ ⟨0, h0⟩).le) (hα j)
      linarith
    exact (integrable_and_tilted_sum_log_of_neg_one_lt hβ).2
  | i + 1, hi => by
    have ih := logarithmic_dirichlet_parameter_flow hα hσ hlam i (Nat.lt_of_succ_lt hi)
    rw [forwardDist_succ, forwardPushforward_def, ih]
    change renormalizeMeasure (simplexLebesgue (2 ^ (d - (i + 1))))
        ((TauCeti.Probability.dirichletMeasure
          (fun k ↦ dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) k + 1)).map
          ((dirichletHierarchy d).map i hi))
        (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) = _
    have hpos_i : ∀ k : Fin (2 ^ (d - i)),
        0 < dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) k + 1 := fun k ↦ by
      linarith [dirichletAlphaSeq_nonneg hα hσ hlam i (Nat.lt_of_succ_lt hi) k]
    rw [map_dirichletHierarchy_map_dirichletMeasure i hi hpos_i]
    let γ : Fin (2 ^ (d - (i + 1))) → ℝ := fun m ↦
      (dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletLeftIndex hi m) + 1) +
        (dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletRightIndex hi m) + 1)
    let r : ℝ := accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi
    have hγ_pos : ∀ m, 0 < γ m := fun m ↦ add_pos (hpos_i _) (hpos_i _)
    have hγ'_eq : (fun m ↦ r * (γ m - 1) + 1) =
        fun m ↦ dirichletAlphaSeq d α σ lam (i + 1) hi m + 1 := by
      ext m
      rw [dirichletAlphaSeq_succ]
      dsimp only [r, γ]
      ring
    have hγ'_pos : ∀ m, 0 < r * (γ m - 1) + 1 := fun m ↦ by
      rw [congrFun hγ'_eq m]
      linarith [dirichletAlphaSeq_nonneg hα hσ hlam (i + 1) hi m]
    rw [renormalizeMeasure_simplexLebesgue_dirichlet hγ_pos hγ'_pos, hγ'_eq]

/-- **Validity of the logarithmic-loss renormalization schedule**: for `α ≥ 0`, `σ > 0`, and
`lam ≥ 0`, the logarithmic loss `L(x) = -∑ j : Fin (2 ^ d), α j * log (x j)` satisfies
`ValidRenormSchedule (dirichletHierarchy d) L σ lam`. -/
theorem logarithmic_dirichlet_valid_schedule {d : ℕ} [NeZero d] {α : Fin (2 ^ d) → ℝ}
    (hα : ∀ j, 0 ≤ α j) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) {lam : ℝ} (hlam : 0 ≤ lam) :
    ValidRenormSchedule (dirichletHierarchy d)
      (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have h0 := NeZero.pos d
    change Integrable (fun x : EuclideanSpace ℝ (Fin (2 ^ (d - 0))) ↦
      Real.exp (-(lam / σ ⟨0, h0⟩) * (-∑ j : Fin (2 ^ d), α j * Real.log (x j))))
      (simplexLebesgue (2 ^ (d - 0)))
    have hexp_eq : (fun x : EuclideanSpace ℝ (Fin (2 ^ (d - 0))) ↦
        Real.exp (-(lam / σ ⟨0, h0⟩) * (-∑ j : Fin (2 ^ d), α j * Real.log (x j)))) =
        fun x : EuclideanSpace ℝ (Fin (2 ^ (d - 0))) ↦
          Real.exp (∑ j : Fin (2 ^ (d - 0)), ((lam / σ ⟨0, h0⟩) * α j) * Real.log (x j)) := by
      ext x
      congr 1
      rw [neg_mul_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp_eq]
    have hβ : ∀ j : Fin (2 ^ (d - 0)), -1 < (lam / σ ⟨0, h0⟩) * α j := fun j ↦ by
      have hnn := mul_nonneg (div_nonneg hlam (hσ ⟨0, h0⟩).le) (hα j)
      linarith
    exact (integrable_and_tilted_sum_log_of_neg_one_lt hβ).1
  · have hflow := logarithmic_dirichlet_parameter_flow hα hσ hlam i (Nat.lt_of_succ_lt hi)
    have hpos_i : ∀ k : Fin (2 ^ (d - i)),
        0 < dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) k + 1 := fun k ↦ by
      linarith [dirichletAlphaSeq_nonneg hα hσ hlam i (Nat.lt_of_succ_lt hi) k]
    let γ : Fin (2 ^ (d - (i + 1))) → ℝ := fun m ↦
      (dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletLeftIndex hi m) + 1) +
        (dirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi) (dirichletRightIndex hi m) + 1)
    have hpush : forwardPushforward (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam i hi =
        TauCeti.Probability.dirichletMeasure γ := by
      rw [forwardPushforward_def, hflow]
      exact map_dirichletHierarchy_map_dirichletMeasure i hi hpos_i
    let r : ℝ := accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi
    have hγ_pos : ∀ m, 0 < γ m := fun m ↦ add_pos (hpos_i _) (hpos_i _)
    have hγ'_pos : ∀ m, 0 < r * (γ m - 1) + 1 := fun m ↦ by
      have heq : r * (γ m - 1) + 1 = dirichletAlphaSeq d α σ lam (i + 1) hi m + 1 := by
        rw [dirichletAlphaSeq_succ]
        dsimp only [r, γ]
        ring
      rw [heq]
      linarith [dirichletAlphaSeq_nonneg hα hσ hlam (i + 1) hi m]
    change forwardPushforward (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam i hi ≪
        simplexLebesgue (2 ^ (d - (i + 1))) ∧
      Integrable (fun y ↦
        (((forwardPushforward (dirichletHierarchy d)
          (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam i hi).rnDeriv
          (simplexLebesgue (2 ^ (d - (i + 1)))) y).toReal) ^ r)
        (simplexLebesgue (2 ^ (d - (i + 1))))
    rw [hpush]
    refine ⟨?_, integrable_rnDeriv_dirichletMeasure_rpow hγ_pos hγ'_pos⟩
    rw [dirichletMeasure_eq_withDensity_simplexLebesgue hγ_pos]
    exact withDensity_absolutelyContinuous _ _

/-- Benchmark evaluation: for `d = 2`, `α = 0`, `σ = (1, 1)`, and `λ = 1`, the level-`1` forward
renormalization distribution is `Dir(3 / 2, 3 / 2)`. -/
theorem forwardDist_dirichletHierarchy_two_zero :
    forwardDist (dirichletHierarchy 2) (fun _ ↦ 0) (fun _ ↦ 1) 1 1 (by omega) =
      TauCeti.Probability.dirichletMeasure (![3 / 2, 3 / 2] : Fin 2 → ℝ) := by
  let α : Fin (2 ^ 2) → ℝ := 0
  have hflow := logarithmic_dirichlet_parameter_flow
    (d := 2) (α := α) (fun _ ↦ le_rfl) (σ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) zero_le_one
    1 (by omega)
  have hL : (fun x : (dirichletHierarchy 2).space ⟨0, NeZero.pos 2⟩ ↦
      -∑ j : Fin (2 ^ 2), α j * Real.log (x j)) = fun _ ↦ 0 := by
    ext x; simp [α]
  rw [hL] at hflow
  rw [hflow]
  congr 1
  ext m
  fin_cases m <;>
    simp [dirichletAlphaSeq, accumWeight_zero, accumWeight_succ, α] <;> norm_num

/-- Non-vacuity benchmark: the backward-disintegrated law on `dirichletHierarchy 2` for zero loss,
unit weights, and `λ = 1` is a probability measure whose level-`1` marginal equals
`Dir(3 / 2, 3 / 2)`. -/
theorem dirichletHierarchy_two_backward_levelLaw :
    let P_star := backwardDisintegratedLaw (dirichletHierarchy 2) (fun _ ↦ 0) (fun _ ↦ 1) 1
    IsProbabilityMeasure P_star ∧
      (dirichletHierarchy 2).levelLaw P_star 1 (by omega) =
        TauCeti.Probability.dirichletMeasure (![3 / 2, 3 / 2] : Fin 2 → ℝ) := by
  intro P_star
  let α : Fin (2 ^ 2) → ℝ := 0
  have hsched0 := logarithmic_dirichlet_valid_schedule
    (d := 2) (α := α) (fun _ ↦ le_rfl) (σ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) zero_le_one
  have hL : (fun x : (dirichletHierarchy 2).space ⟨0, NeZero.pos 2⟩ ↦
      -∑ j : Fin (2 ^ 2), α j * Real.log (x j)) = fun _ ↦ 0 := by
    ext x; simp [α]
  have hsched : ValidRenormSchedule (dirichletHierarchy 2) (fun _ ↦ 0) (fun _ ↦ 1) 1 := by
    rwa [hL] at hsched0
  have hσ : ∀ i : Fin 2, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  refine ⟨isProbabilityMeasure_backwardDisintegratedLaw (dirichletHierarchy 2)
    (fun _ ↦ 0) hσ 1 hsched, ?_⟩
  rw [levelLaw_backwardDisintegratedLaw (dirichletHierarchy 2) (fun _ ↦ 0) hσ 1 hsched 1
    (by omega)]
  change backwardFrom (dirichletHierarchy 2) (fun _ ↦ 0) (fun _ ↦ 1) 1 (2 - 1)
    (Nat.sub_lt (NeZero.pos 2) zero_lt_one) = _
  rw [backwardFrom_last]
  exact forwardDist_dirichletHierarchy_two_zero

/-! ### 4. Counterexamples to the unshifted and sign-inverted parameter formulas -/

private lemma dirichletMeasure_two_const_ne {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hne : c₁ ≠ c₂) :
    TauCeti.Probability.dirichletMeasure (![c₁, c₁] : Fin 2 → ℝ) ≠
      TauCeti.Probability.dirichletMeasure (![c₂, c₂] : Fin 2 → ℝ) := by
  intro heq
  have ha₁ : ∀ j : Fin 2, 0 < (![c₁, c₁] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> exact hc₁
  have ha₂ : ∀ j : Fin 2, 0 < (![c₂, c₂] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> exact hc₂
  have hv₁ := TauCeti.Probability.variance_eval_dirichletMeasure ha₁ 0
  have hv₂ := TauCeti.Probability.variance_eval_dirichletMeasure ha₂ 0
  rw [heq, hv₂] at hv₁
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hv₁
  have h1 : c₁ + c₁ - c₁ = c₁ := by ring
  have h2 : c₂ + c₂ - c₂ = c₂ := by ring
  rw [h1, h2] at hv₁
  have hd₁ : (c₁ + c₁) ^ 2 * (c₁ + c₁ + 1) ≠ 0 := by positivity
  have hd₂ : (c₂ + c₂) ^ 2 * (c₂ + c₂ + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hd₂ hd₁] at hv₁
  have hfactor : 8 * c₁ ^ 2 * c₂ ^ 2 * (c₁ - c₂) = 0 := by linarith
  rcases mul_eq_zero.mp hfactor with h0 | hdiff
  · have hpos : 0 < 8 * c₁ ^ 2 * c₂ ^ 2 := by positivity
    exact hpos.ne' h0
  · exact hne (sub_eq_zero.mp hdiff)

/-- Unshifted parameter sequence with `-1` placed outside the accumulated-weight ratio
`\bar{σ}_{i-1} / \bar{σ}_i`. -/
def paperDirichletAlphaSeq (d : ℕ) [NeZero d] (α : Fin (2 ^ d) → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ∀ (i : ℕ), i < d → Fin (2 ^ (d - i)) → ℝ
  | 0, h0 => fun j ↦ (lam / σ ⟨0, h0⟩) * α j
  | i + 1, hi => fun m ↦
    (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) *
      ((paperDirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi)
          (dirichletLeftIndex hi m) + 1) +
        (paperDirichletAlphaSeq d α σ lam i (Nat.lt_of_succ_lt hi)
          (dirichletRightIndex hi m) + 1)) - 1

/-- Counterexample refuting the negative exponent sign in `p^{(i)} ∝ exp(-α_{(i)}^⊤ log x^{(i)})`
at level `0`: for `d = 1`, `α = (1/2, 1/2)`, `σ = 1`, `λ = 1`, the true forward distribution is
`Dir(3/2, 3/2)` whereas tilting by `-α_{(0)}^⊤ log x` gives `Dir(1/2, 1/2)`. -/
theorem exists_dirichlet_thm13_sign_false :
    ∃ (d : ℕ) (_ : NeZero d) (α : Fin (2 ^ d) → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
      (h0 : 0 < d),
      0 < lam ∧ (∀ k, 0 < σ k) ∧ (∀ j, 0 ≤ α j) ∧
      ValidRenormSchedule (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam ∧
      forwardDist (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam 0 h0 ≠
        (simplexLebesgue (2 ^ (d - 0))).tilted
          (fun x : EuclideanSpace ℝ (Fin (2 ^ (d - 0))) ↦
            -∑ j : Fin (2 ^ (d - 0)), dirichletAlphaSeq d α σ lam 0 h0 j * Real.log (x j)) := by
  let α : Fin (2 ^ 1) → ℝ := fun _ ↦ 1 / 2
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  have hα : ∀ j, 0 ≤ α j := fun _ ↦ by norm_num [α]
  have hσ : ∀ k, 0 < σ k := fun _ ↦ zero_lt_one
  refine ⟨1, inferInstance, α, σ, 1, zero_lt_one, zero_lt_one, hσ, hα,
    logarithmic_dirichlet_valid_schedule hα hσ zero_le_one, ?_⟩
  rw [logarithmic_dirichlet_parameter_flow hα hσ zero_le_one 0 zero_lt_one]
  have hneg : (fun x : EuclideanSpace ℝ (Fin (2 ^ (1 - 0))) ↦
      -∑ j : Fin (2 ^ (1 - 0)), dirichletAlphaSeq 1 α σ 1 0 zero_lt_one j * Real.log (x j)) =
      fun x : EuclideanSpace ℝ (Fin (2 ^ (1 - 0))) ↦
        ∑ j : Fin (2 ^ (1 - 0)),
          (-dirichletAlphaSeq 1 α σ 1 0 zero_lt_one j) * Real.log (x j) := by
    ext x
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hneg]
  have hβ : ∀ j : Fin (2 ^ (1 - 0)), -1 < -dirichletAlphaSeq 1 α σ 1 0 zero_lt_one j := fun j ↦ by
    simp only [dirichletAlphaSeq_zero, α, σ]
    norm_num
  rw [(integrable_and_tilted_sum_log_of_neg_one_lt hβ).2]
  have hleft : (fun m : Fin (2 ^ (1 - 0)) ↦ dirichletAlphaSeq 1 α σ 1 0 zero_lt_one m + 1) =
      (![3 / 2, 3 / 2] : Fin 2 → ℝ) := by
    ext m
    fin_cases m <;> simp [dirichletAlphaSeq_zero, α, σ] <;> norm_num
  have hright : (fun j : Fin (2 ^ (1 - 0)) ↦ -dirichletAlphaSeq 1 α σ 1 0 zero_lt_one j + 1) =
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    ext m
    fin_cases m <;> simp [dirichletAlphaSeq_zero, α, σ] <;> norm_num
  change TauCeti.Probability.dirichletMeasure
      (fun m : Fin (2 ^ (1 - 0)) ↦ dirichletAlphaSeq 1 α σ 1 0 zero_lt_one m + 1) ≠
    TauCeti.Probability.dirichletMeasure
      (fun j : Fin (2 ^ (1 - 0)) ↦ -dirichletAlphaSeq 1 α σ 1 0 zero_lt_one j + 1)
  rw [hleft, hright]
  exact dirichletMeasure_two_const_ne (by norm_num) (by norm_num) (by norm_num)

/-- Counterexample refuting the unshifted parameter recursion
`α_{(i)} = (\bar{σ}_{i-1} / \bar{σ}_i) T_{i-1}(α_{(i-1)} + 1) - 1`:
for `d = 2`, `α = 0`, `σ = (1, 1)`, `λ = 1`, that formula yields `Dir(1, 1)` at level `1`
whereas the true forward distribution is `Dir(3 / 2, 3 / 2)`. -/
theorem exists_dirichlet_thm13_statement_false :
    ∃ (d : ℕ) (_ : NeZero d) (α : Fin (2 ^ d) → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
      (i : ℕ) (hi : i < d),
      0 < lam ∧ (∀ k, 0 < σ k) ∧ (∀ j, 0 ≤ α j) ∧
      ValidRenormSchedule (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam ∧
      forwardDist (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam i hi ≠
        TauCeti.Probability.dirichletMeasure
          (fun m ↦ paperDirichletAlphaSeq d α σ lam i hi m + 1) := by
  let α : Fin (2 ^ 2) → ℝ := 0
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  have hα : ∀ j, 0 ≤ α j := fun _ ↦ le_rfl
  have hσ : ∀ k, 0 < σ k := fun _ ↦ zero_lt_one
  refine ⟨2, inferInstance, α, σ, 1, 1, by omega, zero_lt_one, hσ, hα,
    logarithmic_dirichlet_valid_schedule hα hσ zero_le_one, ?_⟩
  have hL : (fun x : (dirichletHierarchy 2).space ⟨0, NeZero.pos 2⟩ ↦
      -∑ j : Fin (2 ^ 2), α j * Real.log (x j)) = fun _ ↦ 0 := by
    ext x; simp [α]
  rw [hL, forwardDist_dirichletHierarchy_two_zero]
  have hpaper : (fun m : Fin (2 ^ (2 - 1)) ↦ paperDirichletAlphaSeq 2 α σ 1 1 (by omega) m + 1) =
      (![1, 1] : Fin 2 → ℝ) := by
    ext m
    fin_cases m <;>
      simp [paperDirichletAlphaSeq, accumWeight_zero, accumWeight_succ, α, σ]
  change TauCeti.Probability.dirichletMeasure (![3 / 2, 3 / 2] : Fin 2 → ℝ) ≠
    TauCeti.Probability.dirichletMeasure
      (fun m : Fin (2 ^ (2 - 1)) ↦ paperDirichletAlphaSeq 2 α σ 1 1 (by omega) m + 1)
  rw [hpaper]
  exact dirichletMeasure_two_const_ne (by norm_num) zero_lt_one (by norm_num)

/-- Counterexample refuting the unshifted proof step
`P^{(2)}_{X^{(2)}} ~ Dir((\bar{σ}_1 / \bar{σ}_2) T_1(α_{(1)} + 1))`:
for `d = 2`, `α = 0`, `σ = (1, 1)`, `λ = 1`, that formula gives `Dir(1, 1)` whereas the true
level-`1` forward distribution is `Dir(3 / 2, 3 / 2)`. -/
theorem exists_dirichlet_thm13_proof_false :
    ∃ (d : ℕ) (_ : NeZero d) (h1 : 1 < d) (α : Fin (2 ^ d) → ℝ) (σ : Fin d → ℝ) (lam : ℝ),
      0 < lam ∧ (∀ k, 0 < σ k) ∧ (∀ j, 0 ≤ α j) ∧
      ValidRenormSchedule (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam ∧
      forwardDist (dirichletHierarchy d)
        (fun x ↦ -∑ j : Fin (2 ^ d), α j * Real.log (x j)) σ lam 1 h1 ≠
        TauCeti.Probability.dirichletMeasure (fun m : Fin (2 ^ (d - 1)) ↦
          (accumWeight σ 0 (Nat.lt_of_succ_lt h1) / accumWeight σ 1 h1) *
            (((lam / σ ⟨0, Nat.lt_of_succ_lt h1⟩) * α (dirichletLeftIndex h1 m) + 1) +
              ((lam / σ ⟨0, Nat.lt_of_succ_lt h1⟩) * α (dirichletRightIndex h1 m) + 1))) := by
  let α : Fin (2 ^ 2) → ℝ := 0
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  have hα : ∀ j, 0 ≤ α j := fun _ ↦ le_rfl
  have hσ : ∀ k, 0 < σ k := fun _ ↦ zero_lt_one
  refine ⟨2, inferInstance, by omega, α, σ, 1, zero_lt_one, hσ, hα,
    logarithmic_dirichlet_valid_schedule hα hσ zero_le_one, ?_⟩
  have hL : (fun x : (dirichletHierarchy 2).space ⟨0, NeZero.pos 2⟩ ↦
      -∑ j : Fin (2 ^ 2), α j * Real.log (x j)) = fun _ ↦ 0 := by
    ext x; simp [α]
  rw [hL, forwardDist_dirichletHierarchy_two_zero]
  have hpaper : (fun m : Fin (2 ^ (2 - 1)) ↦
      (accumWeight σ 0 (Nat.lt_of_succ_lt (by omega : 1 < 2)) / accumWeight σ 1 (by omega)) *
        (((1 / σ ⟨0, Nat.lt_of_succ_lt (by omega : 1 < 2)⟩) *
          α (dirichletLeftIndex (by omega) m) + 1) +
         ((1 / σ ⟨0, Nat.lt_of_succ_lt (by omega : 1 < 2)⟩) *
          α (dirichletRightIndex (by omega) m) + 1))) =
      (![1, 1] : Fin 2 → ℝ) := by
    ext m
    fin_cases m <;>
      simp [accumWeight_zero, accumWeight_succ, α, σ]
  rw [hpaper]
  exact dirichletMeasure_two_const_ne (by norm_num) zero_lt_one (by norm_num)

end LogarithmicParameterFlow

end Papers.arxiv_2509_01424

end
