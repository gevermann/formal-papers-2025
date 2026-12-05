module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2501_13879.ZanimDerivation
public import Papers.arxiv_2501_13879.ZanidmDerivation
public import Papers.arxiv_2501_13879.Marginals
import TauCeti.Probability.Distributions.DirichletMultinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Moments, Dispersion, and Covariance Structure of $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$

This module formalizes finite-mixture moment decompositions, closed-form means, variances, and
pairwise covariances of $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$, dispersion and zero-inflation
indices (including general ZANIM/ZANIDM instantiations and variance/dispersion comparisons),
$\bm{\zeta} = \mathbf{0}_d$ uninflated recovery, and positive/negative covariance witnesses from
`arXiv:2501.13879v2`, verified under standard Lean axioms. See `MomentsTables.lean` for the
concrete Table 1–2 evaluations.

## Main declarations

* Mixture moments: `integral_finset_sum_ofReal_smul`, `variance_finset_sum_ofReal_smul`,
  `covariance_finset_sum_ofReal_smul`, `integral_zanimMeasure_eq_mixture`,
  `integral_zanidmMeasure_eq_mixture`.
* $\mathrm{ZANIM}$ / $\mathrm{ZANIDM}$ moments: `integral_eval_zanimMeasure`,
  `variance_eval_zanimMeasure`, `covariance_eval_zanimMeasure_of_ne`,
  `integral_eval_zanidmMeasure`, `variance_eval_zanidmMeasure`,
  `covariance_eval_zanidmMeasure_of_ne`, `zanidmCovariance_source_formula_ne_witness`.
* Indices, comparisons, recovery, and witnesses: `dispersionIndex`, `zeroInflationIndex`,
  `variance_eval_zanimMeasure_simplexOfRates_lt_zanidmMeasure`,
  `dispersionIndex_zanimMeasure_eq`, `dispersionIndex_zanidmMeasure_eq`,
  `dispersionIndex_zanimMeasure_simplexOfRates_lt_zanidmMeasure`,
  `zeroInflationIndex_zanimMeasure_eq`, `zeroInflationIndex_zanidmMeasure_eq`,
  `zanimMeasure_zero_zeta`, `zanidmMeasure_zero_zeta`,
  `zanim_pos_and_neg_covariance_witness`, `zanidm_pos_and_neg_covariance_witness`.

## Source correspondence

* Section 3.2, Definition 6 ($\mathfrak{R}_{jh}$, L619–621), Proposition 6
  (`\label{prop:zanim_moments}`, L623–651), Proposition 7 (unlabelled ZANIDM moments, L653–693),
  $\mathrm{DI}$ / $\mathrm{ZI}$ prose (L694–704), `\label{tab:theoretical_moments}` (Table 1,
  L705–723), and `\label{tab:theoretical_covariance}` (Table 2, L726–742) in
  `00__main_arXiv.tex` (L606–745).

## Formalization notes

In Proposition 7 (`00__main_arXiv.tex` L676–677), the $\eta_d$ covariance statement prints
$\alpha_j \alpha_h / \alpha_s$ instead of $\alpha_j \alpha_h / \alpha_s^2$ (whereas L678
carries $(\alpha_j + \alpha_h + \alpha_s^{\mathcal{R}_{jh}})^2$ and Table 2 on L737–739 matches
$\alpha_s^2$). See `covariance_eval_zanidmMeasure_of_ne`,
`zanidmCovariance_source_formula_ne_witness`, and `Papers/arxiv_2501_13879/README.md`
(`## Formalization Notes`) for statement discrepancies.
-/

public section
noncomputable section
namespace Papers.arxiv_2501_13879

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

/-! ### Finite-mixture expectation, variance, and covariance decompositions -/

private lemma isProbabilityMeasure_finset_sum_ofReal_smul {X κ : Type*} [MeasurableSpace X]
    (s : Finset κ) {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    {μ : κ → Measure X} (hprob : ∀ k ∈ s, IsProbabilityMeasure (μ k)) :
    IsProbabilityMeasure (∑ k ∈ s, ENNReal.ofReal (w k) • μ k) := by
  rw [isProbabilityMeasure_iff]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ k ∈ s, ENNReal.ofReal (w k) * μ k Set.univ = ENNReal.ofReal (w k) := fun k hk ↦ by
    have _ := hprob k hk; rw [measure_univ, mul_one]
  rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]

private lemma integrable_finset_sum_ofReal_smul {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    (w : κ → ℝ) {μ : κ → Measure X} {g : X → ℝ} (hg : ∀ k ∈ s, Integrable g (μ k)) :
    Integrable g (∑ k ∈ s, ENNReal.ofReal (w k) • μ k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hg a (Finset.mem_insert_self a s)).smul_measure ENNReal.ofReal_ne_top).add_measure
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- Expectation under $\sum_{k \in s} w_k \mu_k$ ($w_k \ge 0$) equals the weighted sum of
component expectations. -/
theorem integral_finset_sum_ofReal_smul {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) {μ : κ → Measure X} {g : X → ℝ}
    (hg : ∀ k ∈ s, Integrable g (μ k)) :
    ∫ y, g y ∂(∑ k ∈ s, ENNReal.ofReal (w k) • μ k) = ∑ k ∈ s, w k * ∫ y, g y ∂(μ k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hgs : ∀ k ∈ s, Integrable g (μ k) := fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
      ((hg a (Finset.mem_insert_self a s)).smul_measure ENNReal.ofReal_ne_top)
      (integrable_finset_sum_ofReal_smul s w hgs), integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)),
      ih (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)) hgs]

private lemma memLp_two_finset_sum_ofReal_smul {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    (w : κ → ℝ) {μ : κ → Measure X} {f : X → ℝ} (hmeas : Measurable f)
    (hf : ∀ k ∈ s, MemLp f 2 (μ k)) : MemLp f 2 (∑ k ∈ s, ENNReal.ofReal (w k) • μ k) :=
  (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr <|
    integrable_finset_sum_ofReal_smul s w fun k hk ↦
      (memLp_two_iff_integrable_sq (hf k hk).aestronglyMeasurable).mp (hf k hk)

/-- Variance under a normalized finite mixture of probability measures decomposes into the
weighted second moment minus the squared mixture mean. -/
theorem variance_finset_sum_ofReal_smul {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) {μ : κ → Measure X}
    (hprob : ∀ k ∈ s, IsProbabilityMeasure (μ k)) {f : X → ℝ} (hmeas : Measurable f)
    (hf : ∀ k ∈ s, MemLp f 2 (μ k)) :
    Var[f; ∑ k ∈ s, ENNReal.ofReal (w k) • μ k] =
      (∑ k ∈ s, w k * ∫ y, f y ^ 2 ∂μ k) - (∑ k ∈ s, w k * ∫ y, f y ∂μ k) ^ 2 := by
  have _ := isProbabilityMeasure_finset_sum_ofReal_smul s hw hsum hprob
  simp only [variance_eq_sub (memLp_two_finset_sum_ofReal_smul s w hmeas hf), Pi.pow_apply]
  rw [integral_finset_sum_ofReal_smul s hw
      (fun k hk ↦ (memLp_two_iff_integrable_sq (hf k hk).aestronglyMeasurable).mp (hf k hk)),
    integral_finset_sum_ofReal_smul s hw
      (fun k hk ↦ by have _ := hprob k hk; exact (hf k hk).integrable one_le_two)]

/-- Covariance under a normalized finite mixture of probability measures decomposes into the
weighted cross moment minus the product of the mixture means. -/
theorem covariance_finset_sum_ofReal_smul {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) {μ : κ → Measure X}
    (hprob : ∀ k ∈ s, IsProbabilityMeasure (μ k)) {f₁ f₂ : X → ℝ} (hm₁ : Measurable f₁)
    (hm₂ : Measurable f₂) (hf₁ : ∀ k ∈ s, MemLp f₁ 2 (μ k)) (hf₂ : ∀ k ∈ s, MemLp f₂ 2 (μ k)) :
    cov[f₁, f₂; ∑ k ∈ s, ENNReal.ofReal (w k) • μ k] = (∑ k ∈ s, w k * ∫ y, f₁ y * f₂ y ∂μ k) -
      (∑ k ∈ s, w k * ∫ y, f₁ y ∂μ k) * (∑ k ∈ s, w k * ∫ y, f₂ y ∂μ k) := by
  have _ := isProbabilityMeasure_finset_sum_ofReal_smul s hw hsum hprob
  simp only [covariance_eq_sub (memLp_two_finset_sum_ofReal_smul s w hm₁ hf₁)
    (memLp_two_finset_sum_ofReal_smul s w hm₂ hf₂), Pi.mul_apply]
  rw [integral_finset_sum_ofReal_smul s hw
      (fun k hk ↦ show Integrable (fun y ↦ f₁ y * f₂ y) (μ k) from
        (hf₁ k hk).integrable_mul (hf₂ k hk)),
    integral_finset_sum_ofReal_smul s hw
      (fun k hk ↦ by have _ := hprob k hk; exact (hf₁ k hk).integrable one_le_two),
    integral_finset_sum_ofReal_smul s hw
      (fun k hk ↦ by have _ := hprob k hk; exact (hf₂ k hk).integrable one_le_two)]

/-! ### Bounded support integrability and four-group mixture expectations -/

private lemma integrable_of_compl_extendedMultinomialSupport_null {d N : ℕ}
    {μ : Measure (Fin d → ℕ)} [IsFiniteMeasure μ]
    (hnull : μ (extendedMultinomialSupport d N)ᶜ = 0) (g : (Fin d → ℕ) → ℝ) : Integrable g μ := by
  classical
  let F : Finset (Fin d → ℕ) := insert 0 (Finset.piAntidiag Finset.univ N)
  refine Integrable.mono' (integrable_const (∑ y ∈ F, |g y|))
    Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr hnull] with y hy
  have hyF : y ∈ F := (mem_extendedMultinomialSupport_iff.mp hy).elim
    (fun hs ↦ Finset.mem_insert_of_mem
      (Finset.mem_piAntidiag.mpr ⟨hs, fun _ _ ↦ Finset.mem_univ _⟩))
    (fun h0 ↦ h0 ▸ Finset.mem_insert_self _ _)
  simpa [Real.norm_eq_abs] using Finset.single_le_sum (fun z _ ↦ abs_nonneg (g z)) hyF

/-- Every real-valued observable on `Fin d → ℕ` is integrable under `zanimMeasure N θ ζ`. -/
theorem integrable_zanimMeasure {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) (ζ : Fin d → I)
    (g : (Fin d → ℕ) → ℝ) : Integrable g (zanimMeasure N θ ζ) :=
  integrable_of_compl_extendedMultinomialSupport_null (zanimMeasure_support_subset N θ ζ) g

private lemma memLp_two_zanimMeasure {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) (ζ : Fin d → I)
    (g : (Fin d → ℕ) → ℝ) : MemLp g 2 (zanimMeasure N θ ζ) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_zanimMeasure N θ ζ _)

/-- For $d \ge 2$ and $\alpha_i > 0$, every real-valued observable is integrable under
`zanidmMeasure N α ζ`. -/
theorem integrable_zanidmMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (g : (Fin d → ℕ) → ℝ) :
    Integrable g (zanidmMeasure N α ζ) := by
  have _ := isProbabilityMeasure_zanidmMeasure N hα ζ
  exact integrable_of_compl_extendedMultinomialSupport_null
    (zanidmMeasure_support_subset hd N hα ζ) g

private lemma memLp_two_zanidmMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (g : (Fin d → ℕ) → ℝ) :
    MemLp g 2 (zanidmMeasure N α ζ) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_zanidmMeasure hd N hα ζ _)

private lemma integral_four_group_mixture {d : ℕ} {μ μ₀ μFull : Measure (Fin d → ℕ)}
    {μSingle : Fin d → Measure (Fin d → ℕ)} {μSub : Finset (Fin d) → Measure (Fin d → ℕ)}
    (ζ : Fin d → I)
    (hmix : μ = ENNReal.ofReal (etaAllZero (zetaReal ζ)) • μ₀ +
      (∑ k : Fin d, ENNReal.ofReal (etaSingleActive (zetaReal ζ) k) • μSingle k) +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • μFull +
      ∑ K ∈ zeroInflationSubsets d, ENNReal.ofReal (etaSubset (zetaReal ζ) K) • μSub K)
    {g : (Fin d → ℕ) → ℝ} (h₀ : Integrable g μ₀) (hSingle : ∀ k, Integrable g (μSingle k))
    (hFull : Integrable g μFull) (hSub : ∀ K ∈ zeroInflationSubsets d, Integrable g (μSub K)) :
    ∫ y, g y ∂μ = etaAllZero (zetaReal ζ) * (∫ y, g y ∂μ₀) +
      (∑ k : Fin d, etaSingleActive (zetaReal ζ) k * ∫ y, g y ∂μSingle k) +
      etaAllActive (zetaReal ζ) * (∫ y, g y ∂μFull) +
      ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K * ∫ y, g y ∂μSub K := by
  have hz := zetaReal_mem_Icc ζ
  have hi₀ : Integrable g (ENNReal.ofReal (etaAllZero (zetaReal ζ)) • μ₀) :=
    h₀.smul_measure ENNReal.ofReal_ne_top
  have hiS := integrable_finset_sum_ofReal_smul Finset.univ (etaSingleActive (zetaReal ζ))
    (fun k _ ↦ hSingle k)
  have hiF : Integrable g (ENNReal.ofReal (etaAllActive (zetaReal ζ)) • μFull) :=
    hFull.smul_measure ENNReal.ofReal_ne_top
  rw [hmix, integral_add_measure ((hi₀.add_measure hiS).add_measure hiF)
      (integrable_finset_sum_ofReal_smul (zeroInflationSubsets d) (etaSubset (zetaReal ζ)) hSub),
    integral_add_measure (hi₀.add_measure hiS) hiF, integral_add_measure hi₀ hiS,
    integral_smul_measure, integral_smul_measure,
    integral_finset_sum_ofReal_smul Finset.univ (fun k _ ↦ etaSingleActive_nonneg hz k)
      (fun k _ ↦ hSingle k),
    integral_finset_sum_ofReal_smul (zeroInflationSubsets d)
      (fun K _ ↦ etaSubset_nonneg hz K) hSub]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (etaAllZero_nonneg hz),
    ENNReal.toReal_ofReal (etaAllActive_nonneg hz)]

/-- Four-group finite-mixture expectation formula for `zanimMeasure`. -/
theorem integral_zanimMeasure_eq_mixture {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I)
    (g : (Fin d → ℕ) → ℝ) :
    ∫ y, g y ∂zanimMeasure N θ ζ = etaAllZero (zetaReal ζ) * (∫ y, g y ∂diracZeroMeasure d) +
      (∑ k : Fin d, etaSingleActive (zetaReal ζ) k * ∫ y, g y ∂singleCategoryMeasure N k) +
      etaAllActive (zetaReal ζ) * (∫ y, g y ∂multinomialMeasure N θ) +
      ∑ K ∈ zeroInflationSubsets d,
        etaSubset (zetaReal ζ) K * ∫ y, g y ∂multinomialMeasure N (reducedSimplexOrSelf θ K) :=
  integral_four_group_mixture ζ (zanimMeasure_eq_finiteMixture hd N θ hθ ζ)
    (by rw [diracZeroMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (fun k ↦ by rw [singleCategoryMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (integrable_multinomialMeasure _ N θ) (fun _ _ ↦ integrable_multinomialMeasure _ N _)

private lemma integrable_reducedDirichletMultinomialMeasure {d : ℕ} (N : ℕ) (α : Fin d → ℝ)
    (K : Finset (Fin d)) (g : (Fin d → ℕ) → ℝ) :
    Integrable g (reducedDirichletMultinomialMeasure N α K) := by
  rw [reducedDirichletMultinomialMeasure_def]; split_ifs with hne
  · rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    exact @integrable_dirichletMultinomialMeasure {j : Fin d // j ∉ K} _ hne _ _ _ N _
  · rw [diracZeroMeasure_def]; exact integrable_dirac eNorm_lt_top

/-- Four-group finite-mixture expectation formula for `zanidmMeasure`. -/
theorem integral_zanidmMeasure_eq_mixture {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (g : (Fin d → ℕ) → ℝ) :
    ∫ y, g y ∂zanidmMeasure N α ζ = etaAllZero (zetaReal ζ) * (∫ y, g y ∂diracZeroMeasure d) +
      (∑ k : Fin d, etaSingleActive (zetaReal ζ) k * ∫ y, g y ∂singleCategoryMeasure N k) +
      etaAllActive (zetaReal ζ) * (∫ y, g y ∂dirichletMultinomialMeasure N α) +
      ∑ K ∈ zeroInflationSubsets d,
        etaSubset (zetaReal ζ) K * ∫ y, g y ∂reducedDirichletMultinomialMeasure N α K :=
  integral_four_group_mixture ζ (zanidmMeasure_eq_finiteMixture hd N hα ζ)
    (by rw [diracZeroMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (fun k ↦ by rw [singleCategoryMeasure_def]; exact integrable_dirac eNorm_lt_top)
    (integrable_dirichletMultinomialMeasure _ N α)
    (fun K _ ↦ integrable_reducedDirichletMultinomialMeasure N α K _)

private lemma sum_singleCategory_pow {d : ℕ} (N : ℕ) (ζ : Fin d → I) (j : Fin d) {p : ℕ}
    (hp : p ≠ 0) : (∑ k : Fin d, etaSingleActive (zetaReal ζ) k *
      ∫ y : Fin d → ℕ, (y j : ℝ) ^ p ∂singleCategoryMeasure N k) =
      etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ p := by
  have hterm (k : Fin d) : etaSingleActive (zetaReal ζ) k *
      (∫ y : Fin d → ℕ, (y j : ℝ) ^ p ∂singleCategoryMeasure N k) =
      if k = j then etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ p else 0 := by
    rw [singleCategoryMeasure_def, integral_dirac]
    by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [*, zero_pow hp]
  simp [hterm]

private lemma sum_singleCategory_mul_of_ne {d : ℕ} (N : ℕ) (ζ : Fin d → I) {j h : Fin d}
    (hjh : j ≠ h) : (∑ k : Fin d, etaSingleActive (zetaReal ζ) k *
      ∫ y : Fin d → ℕ, (y j : ℝ) * (y h : ℝ) ∂singleCategoryMeasure N k) = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [singleCategoryMeasure_def, integral_dirac]
  by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [Pi.single_eq_of_ne, hjh.symm, Ne.symm, *]

private lemma sum_marginalZeroSubsets_of_mem_zero {d : ℕ} (j : Fin d) {F G : Finset (Fin d) → ℝ}
    (hmem : ∀ K ∈ zeroInflationSubsets d, j ∈ K → F K = 0)
    (hnot : ∀ S ∈ zeroInflationSubsets d, j ∉ S → F S = G S) :
    ∑ K ∈ zeroInflationSubsets d, F K = ∑ S ∈ marginalZeroSubsets j, G S := by
  rw [marginalZeroSubsets_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun K hK ↦ ?_
  by_cases hj : j ∉ K
  · simp [hj, hnot K hK hj]
  · push Not at hj; simp [hj, hmem K hK hj]

private lemma sum_pairZeroSubsets_of_mem_zero {d : ℕ} (j h : Fin d) {F G : Finset (Fin d) → ℝ}
    (hmem : ∀ K ∈ zeroInflationSubsets d, ¬ (j ∉ K ∧ h ∉ K) → F K = 0)
    (hnot : ∀ R ∈ zeroInflationSubsets d, j ∉ R → h ∉ R → F R = G R) :
    ∑ K ∈ zeroInflationSubsets d, F K = ∑ R ∈ pairZeroSubsets j h, G R := by
  rw [pairZeroSubsets_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun K hK ↦ ?_
  by_cases hjh : j ∉ K ∧ h ∉ K
  · simp [hjh, hnot K hK hjh.1 hjh.2]
  · simp [hjh, hmem K hK hjh]

/-! ### Closed-form moments of $\mathrm{ZANIM}$ -/

private lemma integral_mul_cast_apply_multinomialMeasure {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex ℝ≥0 ι) (i j : ι) :
    ∫ y : ι → ℕ, (y i : ℝ) * (y j : ℝ) ∂multinomialMeasure n p =
      (n : ℝ) * ((@ite ℝ (i = j) (Classical.propDecidable _) (p.weights i : ℝ) 0) -
        (p.weights i : ℝ) * (p.weights j : ℝ)) +
        ((n : ℝ) * (p.weights i : ℝ)) * ((n : ℝ) * (p.weights j : ℝ)) := by
  have _ := isProbabilityMeasure_multinomialMeasure n p
  have hm (l : ι) : MemLp (fun y : ι → ℕ ↦ (y l : ℝ)) 2 (multinomialMeasure n p) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_multinomialMeasure _ n p)
  have hcov := covariance_eq_sub (hm i) (hm j)
  simp only [Pi.mul_apply, covariance_cast_apply_multinomialMeasure,
    integral_cast_apply_multinomialMeasure] at hcov
  exact eq_add_of_sub_eq hcov.symm

private lemma integral_sq_cast_apply_multinomialMeasure {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex ℝ≥0 ι) (j : ι) :
    ∫ y : ι → ℕ, (y j : ℝ) ^ 2 ∂multinomialMeasure n p =
      (n : ℝ) * (p.weights j : ℝ) * (1 + (p.weights j : ℝ) * ((n : ℝ) - 1)) := by
  rw [show (fun y : ι → ℕ ↦ (y j : ℝ) ^ 2) = fun y ↦ (y j : ℝ) * (y j : ℝ) from
      funext fun _ ↦ sq _, integral_mul_cast_apply_multinomialMeasure]; simp; ring

private lemma integral_mul_cast_apply_multinomialMeasure_of_ne {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex ℝ≥0 ι) {j h : ι} (hjh : j ≠ h) :
    ∫ y : ι → ℕ, (y j : ℝ) * (y h : ℝ) ∂multinomialMeasure n p =
      (n : ℝ) * ((n : ℝ) - 1) * (p.weights j : ℝ) * (p.weights h : ℝ) := by
  rw [integral_mul_cast_apply_multinomialMeasure]; simp [hjh]; ring

/-- Mean of category $j$ under $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$ and
strictly positive simplex weights $\theta_i > 0$. -/
theorem integral_eval_zanimMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    ∫ y : Fin d → ℕ, (y j : ℝ) ∂zanimMeasure N θ ζ =
      (N : ℝ) * (etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j) := by
  rw [integral_zanimMeasure_eq_mixture hd N θ hθ ζ, diracZeroMeasure_def, integral_dirac,
    integral_cast_apply_multinomialMeasure,
    sum_marginalZeroSubsets_of_mem_zero j
      (G := fun S ↦ etaSubset (zetaReal ζ) S * ((N : ℝ) * reducedTheta θ S j))
      (fun K hK hj ↦ by
        rw [integral_cast_apply_multinomialMeasure, reducedSimplexOrSelf_weights_apply hθ
          (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2]; simp [hj])
      (fun S hS hj ↦ by
        rw [integral_cast_apply_multinomialMeasure, reducedSimplexOrSelf_weights_apply hθ
          (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hS).2,
          reducedThetaZero_of_notMem θ hj])]
  have hS := sum_singleCategory_pow N ζ j one_ne_zero; simp only [pow_one] at hS
  rw [hS, show (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
      ((N : ℝ) * reducedTheta θ S j)) = (N : ℝ) * ∑ S ∈ marginalZeroSubsets j,
        etaSubset (zetaReal ζ) S * reducedTheta θ S j by rw [Finset.mul_sum]; congr with S; ring]
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero]; ring

/-- Variance of category $j$ under $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$
and $\theta_i > 0$, holding for all $N \in \mathbb{N}$ via real subtraction
$(N : \mathbb{R}) - 1$. -/
theorem variance_eval_zanimMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanimMeasure N θ ζ] =
      etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2 +
        etaAllActive (zetaReal ζ) * (N : ℝ) * (θ.weights j : ℝ) *
          (1 + (θ.weights j : ℝ) * ((N : ℝ) - 1)) +
        (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (N : ℝ) * reducedTheta θ S j *
          (1 + reducedTheta θ S j * ((N : ℝ) - 1))) -
        (N : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
          etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j) ^ 2 := by
  simp only [variance_eq_sub (memLp_two_zanimMeasure N θ ζ _), Pi.pow_apply]
  rw [integral_eval_zanimMeasure hd N θ hθ ζ j, integral_zanimMeasure_eq_mixture hd N θ hθ ζ,
    diracZeroMeasure_def, integral_dirac, sum_singleCategory_pow N ζ j two_ne_zero,
    integral_sq_cast_apply_multinomialMeasure,
    sum_marginalZeroSubsets_of_mem_zero j
      (G := fun S ↦ etaSubset (zetaReal ζ) S * (N : ℝ) * reducedTheta θ S j *
        (1 + reducedTheta θ S j * ((N : ℝ) - 1)))
      (fun K hK hj ↦ by
        rw [integral_sq_cast_apply_multinomialMeasure, reducedSimplexOrSelf_weights_apply hθ
          (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2]; simp [hj])
      (fun S hS hj ↦ by
        rw [integral_sq_cast_apply_multinomialMeasure, reducedSimplexOrSelf_weights_apply hθ
          (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hS).2,
          reducedThetaZero_of_notMem θ hj]
        ring)]
  simp only [Pi.zero_apply, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero]; ring

/-- Covariance between distinct categories $j \neq h$ under
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$ and $\theta_i > 0$. -/
theorem covariance_eval_zanimMeasure_of_ne {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) {j h : Fin d}
    (hjh : j ≠ h) :
    cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanimMeasure N θ ζ] =
      (N : ℝ) * ((N : ℝ) - 1) * (etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) *
        (θ.weights h : ℝ) + ∑ R ∈ pairZeroSubsets j h,
          etaSubset (zetaReal ζ) R * reducedTheta θ R j * reducedTheta θ R h) -
      (N : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
        etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j) *
      (etaSingleActive (zetaReal ζ) h + etaAllActive (zetaReal ζ) * (θ.weights h : ℝ) +
        ∑ S ∈ marginalZeroSubsets h, etaSubset (zetaReal ζ) S * reducedTheta θ S h) := by
  simp only [covariance_eq_sub (memLp_two_zanimMeasure N θ ζ _) (memLp_two_zanimMeasure N θ ζ _),
    Pi.mul_apply]
  rw [integral_eval_zanimMeasure hd N θ hθ ζ j, integral_eval_zanimMeasure hd N θ hθ ζ h,
    integral_zanimMeasure_eq_mixture hd N θ hθ ζ, diracZeroMeasure_def, integral_dirac,
    sum_singleCategory_mul_of_ne N ζ hjh, integral_mul_cast_apply_multinomialMeasure_of_ne N θ hjh,
    sum_pairZeroSubsets_of_mem_zero j h
      (G := fun R ↦ (N : ℝ) * ((N : ℝ) - 1) *
        (etaSubset (zetaReal ζ) R * reducedTheta θ R j * reducedTheta θ R h))
      (fun K hK hnot ↦ by
        have hKne := (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2
        rw [integral_mul_cast_apply_multinomialMeasure_of_ne N _ hjh,
          reducedSimplexOrSelf_weights_apply hθ hKne j,
          reducedSimplexOrSelf_weights_apply hθ hKne h]
        by_cases hj : j ∈ K
        · rw [reducedThetaZero_of_mem θ hj]; ring
        · have hh : h ∈ K := by tauto
          rw [reducedThetaZero_of_mem θ hh]; ring)
      (fun R hR hj hh ↦ by
        have hRne := (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hR).2
        rw [integral_mul_cast_apply_multinomialMeasure_of_ne N _ hjh,
          reducedSimplexOrSelf_weights_apply hθ hRne j,
          reducedSimplexOrSelf_weights_apply hθ hRne h, reducedThetaZero_of_notMem θ hj,
          reducedThetaZero_of_notMem θ hh]; ring), ← Finset.mul_sum]
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero]; ring

/-! ### Concentration-sum identities and closed-form moments of $\mathrm{ZANIDM}$ -/

/-- Decomposition $\alpha_j + \alpha_s^{(j)} = \alpha_s$ for any category $j$. -/
theorem add_alphaOtherSum_eq_alphaSum {d : ℕ} (α : Fin d → ℝ) (j : Fin d) :
    α j + alphaOtherSum α j = alphaSum α := by
  rw [alphaOtherSum_def, alphaSum_def, Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- For $j \neq h$ and $j, h \notin R$, $\alpha_j + \alpha_h + \alpha_s^{\mathcal{R}_{jh}} =
\alpha_s^R$. -/
theorem add_alphaPairSubsetSum_eq_alphaSubsetSum {d : ℕ} (α : Fin d → ℝ) {j h : Fin d}
    (hjh : j ≠ h) {R : Finset (Fin d)} (hj : j ∉ R) (hh : h ∉ R) :
    α j + α h + alphaPairSubsetSum α j h R = alphaSubsetSum α R := by
  rw [alphaPairSubsetSum_def, alphaSubsetSum_def]
  have her : (Rᶜ.erase j).erase h = ((Finset.univ.erase j).erase h) \ R := by
    ext k; simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ]; tauto
  rw [← her, add_assoc,
    Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjh.symm, Finset.mem_compl.mpr hh⟩),
    Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hj)]

private lemma integral_cast_apply_dirichletMultinomialMeasure {ι : Type*} [Fintype ι]
    [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) (i : ι) :
    ∫ y : ι → ℕ, (y i : ℝ) ∂dirichletMultinomialMeasure n a = (n : ℝ) * (a i / ∑ l, a l) := by
  have _ : IsProbabilityMeasure ((dirichletMultinomialMeasure n a).map multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff measurable_multinomialToEuclidean.aemeasurable).mpr
      (isProbabilityMeasure_dirichletMultinomialMeasure ha n)
  have hint := (memLp_id_map_multinomialToEuclidean_dirichletMultinomialMeasure n a).integrable
    one_le_two
  have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_id_comm hint
  change (∫ z : EuclideanSpace ℝ ι, z i ∂_) = (∫ x : EuclideanSpace ℝ ι, x ∂_) i at hproj
  rw [integral_id_map_multinomialToEuclidean_dirichletMultinomialMeasure ha n,
    integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)] at hproj
  simpa [multinomialToEuclidean_apply] using hproj

private lemma integral_sq_cast_apply_dirichletMultinomialMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) (i : ι) :
    ∫ y : ι → ℕ, (y i : ℝ) ^ 2 ∂dirichletMultinomialMeasure n a =
      (n : ℝ) * a i * ((n : ℝ) * (1 + a i) + ∑ l ∈ Finset.univ.erase i, a l) /
        ((a i + ∑ l ∈ Finset.univ.erase i, a l) * (1 + a i + ∑ l ∈ Finset.univ.erase i, a l)) := by
  have _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
  have hmi : MemLp (fun y : ι → ℕ ↦ (y i : ℝ)) 2 (dirichletMultinomialMeasure n a) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_dirichletMultinomialMeasure _ n a)
  have hvar := variance_eval_map_multinomialToEuclidean_dirichletMultinomialMeasure ha n i
  rw [variance_map (by fun_prop) measurable_multinomialToEuclidean.aemeasurable,
    show ((fun z : EuclideanSpace ℝ ι ↦ z i) ∘ multinomialToEuclidean) =
      fun y : ι → ℕ ↦ (y i : ℝ) from funext fun y ↦ multinomialToEuclidean_apply y i,
    variance_eq_sub hmi] at hvar
  simp only [Pi.pow_apply, integral_cast_apply_dirichletMultinomialMeasure ha n i] at hvar
  let B : ℝ := ∑ l ∈ Finset.univ.erase i, a l
  have hA : 0 < a i + B := add_pos_of_pos_of_nonneg (ha i) (Finset.sum_nonneg fun l _ ↦ (ha l).le)
  rw [(Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)).symm] at hvar
  rw [show ∫ y : ι → ℕ, (y i : ℝ) ^ 2 ∂dirichletMultinomialMeasure n a =
    (n : ℝ) * (a i / (a i + B)) * (1 - a i / (a i + B)) *
      (a i + B + (n : ℝ)) / (a i + B + 1) + ((n : ℝ) * (a i / (a i + B))) ^ 2 by linarith]
  change _ = (n : ℝ) * a i * ((n : ℝ) * (1 + a i) + B) / ((a i + B) * (1 + a i + B))
  field_simp [hA.ne', (by linarith : 1 + a i + B ≠ 0), (by linarith : a i + B + 1 ≠ 0)]; ring

private lemma integral_mul_cast_apply_dirichletMultinomialMeasure_of_ne {ι : Type*} [Fintype ι]
    [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) {i m : ι} (him : i ≠ m) :
    ∫ y : ι → ℕ, (y i : ℝ) * (y m : ℝ) ∂dirichletMultinomialMeasure n a =
      (n : ℝ) * (a i * a m / (∑ l, a l) ^ 2) *
        ((n : ℝ) - ((n : ℝ) + ∑ l, a l) / (1 + ∑ l, a l)) := by
  have _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
  have hm (l : ι) : MemLp (fun y : ι → ℕ ↦ (y l : ℝ)) 2 (dirichletMultinomialMeasure n a) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_dirichletMultinomialMeasure _ n a)
  have hcov := covariance_eval_map_multinomialToEuclidean_dirichletMultinomialMeasure_of_ne ha n him
  rw [covariance_map (by fun_prop) (by fun_prop) measurable_multinomialToEuclidean.aemeasurable,
    show ((fun z : EuclideanSpace ℝ ι ↦ z i) ∘ multinomialToEuclidean) =
      fun y : ι → ℕ ↦ (y i : ℝ) from funext fun y ↦ multinomialToEuclidean_apply y i,
    show ((fun z : EuclideanSpace ℝ ι ↦ z m) ∘ multinomialToEuclidean) =
      fun y : ι → ℕ ↦ (y m : ℝ) from funext fun y ↦ multinomialToEuclidean_apply y m,
    covariance_eq_sub (hm i) (hm m)] at hcov
  simp only [Pi.mul_apply, integral_cast_apply_dirichletMultinomialMeasure ha n] at hcov
  let A : ℝ := ∑ l : ι, a l
  have hA : 0 < A := Finset.sum_pos (fun l _ ↦ ha l) Finset.univ_nonempty
  rw [show ∫ y : ι → ℕ, (y i : ℝ) * (y m : ℝ) ∂dirichletMultinomialMeasure n a =
    -(n : ℝ) * (a i / A) * (a m / A) * (A + (n : ℝ)) / (A + 1) +
      ((n : ℝ) * (a i / A)) * ((n : ℝ) * (a m / A)) by linarith]
  change _ = (n : ℝ) * (a i * a m / A ^ 2) * ((n : ℝ) - ((n : ℝ) + A) / (1 + A))
  field_simp [hA.ne', (by linarith : A + 1 ≠ 0), (by linarith : 1 + A ≠ 0)]; ring

private lemma nonempty_subtype_notMem_of_mem {d : ℕ} {K : Finset (Fin d)}
    (hK : K ∈ zeroInflationSubsets d) : Nonempty {i : Fin d // i ∉ K} := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  exact (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2
    (Finset.eq_univ_iff_forall.mpr fun i ↦ by by_contra hi; exact hemp.false ⟨i, hi⟩)

private lemma integral_reducedDM_eq {d : ℕ} (N : ℕ) (α : Fin d → ℝ) {K : Finset (Fin d)}
    (hne : Nonempty {i : Fin d // i ∉ K}) (g : (Fin d → ℕ) → ℝ) :
    ∫ y, g y ∂reducedDirichletMultinomialMeasure N α K = ∫ ySub, g (zeroExtendCount K ySub)
      ∂@dirichletMultinomialMeasure {i : Fin d // i ∉ K} _ hne N (fun m ↦ α m.1) := by
  rw [reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne),
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

private lemma sum_subtype_notMem_eq {d : ℕ} (α : Fin d → ℝ) (K : Finset (Fin d)) :
    (∑ m : {i : Fin d // i ∉ K}, α m.1) = alphaSubsetSum α K := by
  rw [alphaSubsetSum_def]
  exact Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_compl.mpr m.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, Finset.mem_compl.mp hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_subtype_erase_eq {d : ℕ} (α : Fin d → ℝ) {K : Finset (Fin d)} {j : Fin d}
    (hj : j ∉ K) : (∑ m ∈ (Finset.univ : Finset {i : Fin d // i ∉ K}).erase ⟨j, hj⟩, α m.1) =
      alphaMarginalSubsetSum α j K := by
  rw [alphaMarginalSubsetSum_def]
  refine Finset.sum_bij (fun m _ ↦ m.1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext h), Finset.mem_univ _⟩, m.2⟩
  · rcases Finset.mem_sdiff.mp hk with ⟨her, hkK⟩
    exact ⟨⟨k, hkK⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp her).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩

/-- Mean of category $j$ under $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$ and
strictly positive concentrations $\alpha_i > 0$. -/
theorem integral_eval_zanidmMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    ∫ y : Fin d → ℕ, (y j : ℝ) ∂zanidmMeasure N α ζ =
      (N : ℝ) * (etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (α j / alphaSum α) +
        ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S))) := by
  have _ : NeZero d := ⟨by omega⟩
  rw [integral_zanidmMeasure_eq_mixture hd N hα ζ, diracZeroMeasure_def, integral_dirac,
    integral_cast_apply_dirichletMultinomialMeasure hα N j, ← alphaSum_def α,
    sum_marginalZeroSubsets_of_mem_zero j
      (G := fun S ↦ (N : ℝ) * (etaSubset (zetaReal ζ) S *
        (α j / (α j + alphaMarginalSubsetSum α j S))))
      (fun K hK hj ↦ by
        have hne := nonempty_subtype_notMem_of_mem hK
        rw [integral_reducedDM_eq N α hne]; simp_rw [zeroExtendCount_of_mem _ hj]; simp)
      (fun S hS hj ↦ by
        have hne := nonempty_subtype_notMem_of_mem hS
        rw [integral_reducedDM_eq N α hne]; simp_rw [zeroExtendCount_of_notMem _ hj]
        rw [@integral_cast_apply_dirichletMultinomialMeasure {i : Fin d // i ∉ S} _ hne
            (fun m ↦ α m.1) (fun m ↦ hα m.1) N ⟨j, hj⟩,
          sum_subtype_notMem_eq, ← add_alphaMarginalSubsetSum_eq_alphaSubsetSum α hj]; ring),
    ← Finset.mul_sum]
  have hS := sum_singleCategory_pow N ζ j one_ne_zero; simp only [pow_one] at hS; rw [hS]
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero]; ring

/-- Variance of category $j$ under $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$
and strictly positive concentrations $\alpha_i > 0$. -/
theorem variance_eval_zanidmMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanidmMeasure N α ζ] =
      etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2 + etaAllActive (zetaReal ζ) *
        ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaOtherSum α j) /
          ((α j + alphaOtherSum α j) * (1 + α j + alphaOtherSum α j))) +
      (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
        ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
          ((α j + alphaMarginalSubsetSum α j S) * (1 + α j + alphaMarginalSubsetSum α j S)))) -
      (N : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
        etaAllActive (zetaReal ζ) * (α j / alphaSum α) + ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S))) ^ 2 := by
  have _ : NeZero d := ⟨by omega⟩
  have _ := isProbabilityMeasure_zanidmMeasure N hα ζ
  simp only [variance_eq_sub (memLp_two_zanidmMeasure hd N hα ζ _), Pi.pow_apply]
  rw [integral_eval_zanidmMeasure hd N hα ζ j, integral_zanidmMeasure_eq_mixture hd N hα ζ,
    diracZeroMeasure_def, integral_dirac, sum_singleCategory_pow N ζ j two_ne_zero,
    integral_sq_cast_apply_dirichletMultinomialMeasure hα N j, ← alphaOtherSum_def,
    sum_marginalZeroSubsets_of_mem_zero j
      (G := fun S ↦ etaSubset (zetaReal ζ) S *
        ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
          ((α j + alphaMarginalSubsetSum α j S) * (1 + α j + alphaMarginalSubsetSum α j S))))
      (fun K hK hj ↦ by
        have hne := nonempty_subtype_notMem_of_mem hK
        rw [integral_reducedDM_eq N α hne]; simp_rw [zeroExtendCount_of_mem _ hj]; simp)
      (fun S hS hj ↦ by
        have hne := nonempty_subtype_notMem_of_mem hS
        rw [integral_reducedDM_eq N α hne]; simp_rw [zeroExtendCount_of_notMem _ hj]
        rw [@integral_sq_cast_apply_dirichletMultinomialMeasure {i : Fin d // i ∉ S} _ _ hne
            (fun m ↦ α m.1) (fun m ↦ hα m.1) N ⟨j, hj⟩, sum_subtype_erase_eq α hj])]
  simp only [Pi.zero_apply, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero]; ring

/-- Repaired covariance between distinct categories $j \neq h$ under
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$ and $\alpha_i > 0$, with the squared
full-component denominator $\alpha_s^2$. -/
theorem covariance_eval_zanidmMeasure_of_ne {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) {j h : Fin d} (hjh : j ≠ h) :
    cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanidmMeasure N α ζ] =
      (N : ℝ) * etaAllActive (zetaReal ζ) * (α j * α h / (alphaSum α) ^ 2) *
        ((N : ℝ) - ((N : ℝ) + alphaSum α) / (1 + alphaSum α)) +
      (N : ℝ) * (∑ R ∈ pairZeroSubsets j h, etaSubset (zetaReal ζ) R *
        (α j * α h / (α j + α h + alphaPairSubsetSum α j h R) ^ 2) *
        ((N : ℝ) - ((N : ℝ) + α j + α h + alphaPairSubsetSum α j h R) /
          (1 + α j + α h + alphaPairSubsetSum α j h R))) -
      (N : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
        etaAllActive (zetaReal ζ) * (α j / alphaSum α) + ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S))) *
      (etaSingleActive (zetaReal ζ) h + etaAllActive (zetaReal ζ) * (α h / alphaSum α) +
        ∑ S ∈ marginalZeroSubsets h,
          etaSubset (zetaReal ζ) S * (α h / (α h + alphaMarginalSubsetSum α h S))) := by
  have _ : NeZero d := ⟨by omega⟩
  have _ := isProbabilityMeasure_zanidmMeasure N hα ζ
  simp only [covariance_eq_sub (memLp_two_zanidmMeasure hd N hα ζ _)
    (memLp_two_zanidmMeasure hd N hα ζ _), Pi.mul_apply]
  rw [integral_eval_zanidmMeasure hd N hα ζ j, integral_eval_zanidmMeasure hd N hα ζ h,
    integral_zanidmMeasure_eq_mixture hd N hα ζ, diracZeroMeasure_def, integral_dirac,
    sum_singleCategory_mul_of_ne N ζ hjh,
    integral_mul_cast_apply_dirichletMultinomialMeasure_of_ne hα N hjh, ← alphaSum_def,
    sum_pairZeroSubsets_of_mem_zero j h
      (G := fun R ↦ (N : ℝ) * (etaSubset (zetaReal ζ) R *
        (α j * α h / (α j + α h + alphaPairSubsetSum α j h R) ^ 2) *
        ((N : ℝ) - ((N : ℝ) + α j + α h + alphaPairSubsetSum α j h R) /
          (1 + α j + α h + alphaPairSubsetSum α j h R))))
      (fun K hK hnot ↦ by
        have hne := nonempty_subtype_notMem_of_mem hK; rw [integral_reducedDM_eq N α hne]
        by_cases hj : j ∈ K
        · simp_rw [zeroExtendCount_of_mem _ hj]; simp
        · have hh : h ∈ K := by tauto
          simp_rw [zeroExtendCount_of_mem _ hh]; simp)
      (fun R hR hj hh ↦ by
        have hne := nonempty_subtype_notMem_of_mem hR; rw [integral_reducedDM_eq N α hne]
        simp_rw [zeroExtendCount_of_notMem _ hj, zeroExtendCount_of_notMem _ hh]
        rw [integral_mul_cast_apply_dirichletMultinomialMeasure_of_ne (fun m ↦ hα m.1) N
            (fun heq : (⟨j, hj⟩ : {i : Fin d // i ∉ R}) = ⟨h, hh⟩ ↦ hjh (congrArg Subtype.val heq)),
          sum_subtype_notMem_eq, ← add_alphaPairSubsetSum_eq_alphaSubsetSum α hjh hj hh]; ring),
    ← Finset.mul_sum]
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero]; ring

/-- Counterexample witness at $d = 2$, $N = 2$, $\bm{\alpha} = (1, 1)$, and interior
$\bm{\zeta} = (1/2, 1/2)$: all standing assumptions hold, the true covariance equals $-23/48$, and
the printed formula with un-squared $\alpha_s$ evaluates to $-19/48 \neq -23/48$. -/
theorem zanidmCovariance_source_formula_ne_witness :
    let α : Fin 2 → ℝ := ![1, 1]
    let ζ : Fin 2 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let j : Fin 2 := 0; let h : Fin 2 := 1; let N : ℕ := 2
    let sourceFormula : ℝ :=
      (N : ℝ) * etaAllActive (zetaReal ζ) * (α j * α h / alphaSum α) *
        ((N : ℝ) - ((N : ℝ) + alphaSum α) / (1 + alphaSum α)) +
      (N : ℝ) * (∑ R ∈ pairZeroSubsets j h, etaSubset (zetaReal ζ) R *
        (α j * α h / (α j + α h + alphaPairSubsetSum α j h R) ^ 2) *
        ((N : ℝ) - ((N : ℝ) + α j + α h + alphaPairSubsetSum α j h R) /
          (1 + α j + α h + alphaPairSubsetSum α j h R))) -
      (N : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
        etaAllActive (zetaReal ζ) * (α j / alphaSum α) + ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S))) *
      (etaSingleActive (zetaReal ζ) h + etaAllActive (zetaReal ζ) * (α h / alphaSum α) +
        ∑ S ∈ marginalZeroSubsets h,
          etaSubset (zetaReal ζ) S * (α h / (α h + alphaMarginalSubsetSum α h S)))
    (2 ≤ 2 ∧ 1 ≤ N ∧ j ≠ h ∧ (∀ i, 0 < α i) ∧ ∀ i, 0 < (ζ i : ℝ) ∧ (ζ i : ℝ) < 1) ∧
    cov[fun y : Fin 2 → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanidmMeasure N α ζ] = -23 / 48 ∧
    sourceFormula = -19 / 48 ∧
    sourceFormula ≠ cov[fun y : Fin 2 → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanidmMeasure N α ζ] := by
  intro α ζ j h N sourceFormula
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
  have hp01 : pairZeroSubsets j h = ∅ := by
    rw [pairZeroSubsets_def, zeroInflationSubsets_eq_empty_of_le_two (le_refl 2)]; simp
  have heval : cov[fun y : Fin 2 → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanidmMeasure N α ζ] =
      -23 / 48 ∧ sourceFormula = -19 / 48 := by
    dsimp only [sourceFormula]
    rw [covariance_eval_zanidmMeasure_of_ne (le_refl 2) N hα ζ (by decide),
      marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) j,
      marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) h, hp01, etaAllActive_def,
      etaSingleActive_def, etaSingleActive_def,
      show (Finset.univ : Finset (Fin 2)).erase j = {h} by decide,
      show (Finset.univ : Finset (Fin 2)).erase h = {j} by decide, alphaSum_def]
    dsimp [α, ζ, j, h, N]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Finset.prod_singleton, zetaReal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨⟨le_refl 2, by decide, by decide, hα, fun _ ↦ by dsimp [ζ]; norm_num⟩,
    heval.1, heval.2, by rw [heval.2, heval.1]; norm_num⟩

/-! ### Matching means, indices, $\bm{\zeta} = \mathbf{0}_d$ recovery, and covariance witnesses -/

/-- When $\theta_i = \alpha_i / \alpha_s$, $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$ have identical
category means for every $j$. -/
theorem integral_eval_zanimMeasure_simplexOfRates_eq_zanidmMeasure {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (N : ℕ) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    ∫ y : Fin d → ℕ, (y j : ℝ) ∂zanimMeasure N (simplexOfRates α hα) ζ =
      ∫ y : Fin d → ℕ, (y j : ℝ) ∂zanidmMeasure N α ζ := by
  rw [integral_eval_zanimMeasure hd N (simplexOfRates α hα) (simplexOfRates_weights_pos α hα) ζ j,
    integral_eval_zanidmMeasure hd N hα ζ j, simplexOfRates_weights_apply, ← alphaSum_def]
  have hsum_pos : 0 < ∑ k : Fin d, α k := Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty
  congr 1; congr 1; refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hjS : j ∉ S := (mem_marginalZeroSubsets_iff.mp hS).2.2
  have hSc_pos : 0 < α j + alphaMarginalSubsetSum α j S := by
    rw [add_alphaMarginalSubsetSum_eq_alphaSubsetSum α hjS, alphaSubsetSum_def]
    exact Finset.sum_pos (fun m _ ↦ hα m) ⟨j, Finset.mem_compl.mpr hjS⟩
  rw [reducedTheta_def, one_sub_sum_weights_eq_sum_compl]
  simp only [simplexOfRates_weights_apply, ← Finset.sum_div]
  rw [← alphaSubsetSum_def, ← add_alphaMarginalSubsetSum_eq_alphaSubsetSum α hjS]
  field_simp [hsum_pos.ne', hSc_pos.ne']

/-- The Puig-Valero dispersion index $\mathrm{DI}[Y_j] = \mathrm{Var}[Y_j] / \mathbb{E}[Y_j]$. -/
def dispersionIndex {d : ℕ} (μ : Measure (Fin d → ℕ)) (j : Fin d) : ℝ :=
  Var[fun y ↦ (y j : ℝ); μ] / ∫ y, (y j : ℝ) ∂μ

theorem dispersionIndex_def {d : ℕ} (μ : Measure (Fin d → ℕ)) (j : Fin d) :
    dispersionIndex μ j = Var[fun y ↦ (y j : ℝ); μ] / ∫ y, (y j : ℝ) ∂μ := (rfl)

/-- For $\mathbb{E}[Y_j] > 0$, `1 < dispersionIndex μ j` iff
$\mathbb{E}[Y_j] < \mathrm{Var}[Y_j]$. -/
theorem one_lt_dispersionIndex_iff {d : ℕ} {μ : Measure (Fin d → ℕ)} {j : Fin d}
    (hmean : 0 < ∫ y, (y j : ℝ) ∂μ) :
    1 < dispersionIndex μ j ↔ ∫ y, (y j : ℝ) ∂μ < Var[fun y ↦ (y j : ℝ); μ] := by
  rw [dispersionIndex_def, one_lt_div hmean]

/-- The Puig-Valero zero-inflation index
$\mathrm{ZI}[Y_j] = 1 + \log \Pr[Y_j = 0] / \mathbb{E}[Y_j]$. -/
def zeroInflationIndex {d : ℕ} (μ : Measure (Fin d → ℕ)) (j : Fin d) : ℝ :=
  1 + Real.log (μ.real {y | y j = 0}) / ∫ y, (y j : ℝ) ∂μ

theorem zeroInflationIndex_def {d : ℕ} (μ : Measure (Fin d → ℕ)) (j : Fin d) :
    zeroInflationIndex μ j = 1 + Real.log (μ.real {y | y j = 0}) / ∫ y, (y j : ℝ) ∂μ := (rfl)

/-- Under $\mathbb{E}[Y_j] > 0$ and $\Pr[Y_j = 0] > 0$, `0 < zeroInflationIndex μ j` iff
$\Pr[Y_j = 0] > \exp(-\mathbb{E}[Y_j])$. -/
theorem zeroInflationIndex_pos_iff {d : ℕ} {μ : Measure (Fin d → ℕ)} {j : Fin d}
    (hmean : 0 < ∫ y, (y j : ℝ) ∂μ) (hprob : 0 < μ.real {y | y j = 0}) :
    0 < zeroInflationIndex μ j ↔ Real.exp (-∫ y, (y j : ℝ) ∂μ) < μ.real {y | y j = 0} := by
  rw [zeroInflationIndex_def, ← neg_lt_iff_pos_add', lt_div_iff₀ hmean, neg_one_mul,
    ← Real.exp_lt_exp, Real.exp_log hprob]

private lemma subsetWeight_zero_zeta {d : ℕ} (S : Finset (Fin d)) :
    subsetWeight (zetaReal (0 : Fin d → I)) S = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; rw [subsetWeight_empty, etaAllActive_def]; simp
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS), subsetWeight_def,
      Finset.prod_eq_zero hk (by simp), zero_mul]

/-- At $\bm{\zeta} = \mathbf{0}_d$, `zanimMeasure N θ 0` reduces to `multinomialMeasure N θ`. -/
theorem zanimMeasure_zero_zeta {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) :
    zanimMeasure N θ 0 = multinomialMeasure N θ := by
  rw [zanimMeasure_def]
  have hterm (S : Finset (Fin d)) :
      ENNReal.ofReal (subsetWeight (zetaReal (0 : Fin d → I)) S) • zanimSubsetComponent N θ S =
        if S = ∅ then multinomialMeasure N θ else 0 := by
    rw [subsetWeight_zero_zeta]; split_ifs with hS <;> [subst hS; skip] <;> simp
  simp [hterm]

/-- At $\bm{\zeta} = \mathbf{0}_d$ and $\alpha_i > 0$, `zanidmMeasure N α 0` reduces to
`dirichletMultinomialMeasure N α`. -/
theorem zanidmMeasure_zero_zeta {d : ℕ} [NeZero d] (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) : zanidmMeasure N α 0 = dirichletMultinomialMeasure N α := by
  rw [zanidmMeasure_eq_sum_subsets N hα 0]
  have hterm (S : Finset (Fin d)) :
      ENNReal.ofReal (subsetWeight (zetaReal (0 : Fin d → I)) S) •
          reducedDirichletMultinomialMeasure N α S =
        if S = ∅ then dirichletMultinomialMeasure N α else 0 := by
    rw [subsetWeight_zero_zeta]; split_ifs with hS <;> [subst hS; skip] <;> simp
  simp [hterm]

/-- At $\bm{\zeta} = \mathbf{0}_d$, distinct categories $j \neq h$ under `zanimMeasure N θ 0`
recover the non-positive standard multinomial covariance $-N \theta_j \theta_h \le 0$. -/
theorem covariance_eval_zanimMeasure_zero_zeta_of_ne {d : ℕ} (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) {j h : Fin d} (hjh : j ≠ h) :
    cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanimMeasure N θ 0] =
      -(N : ℝ) * (θ.weights j : ℝ) * (θ.weights h : ℝ) ∧
    cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanimMeasure N θ 0] ≤ 0 := by
  have hcov : cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanimMeasure N θ 0] =
      -(N : ℝ) * (θ.weights j : ℝ) * (θ.weights h : ℝ) := by
    rw [zanimMeasure_zero_zeta, covariance_cast_apply_multinomialMeasure]
    simp only [hjh, ↓reduceIte, zero_sub]; ring
  refine ⟨hcov, ?_⟩; rw [hcov]
  have hprod : 0 ≤ (N : ℝ) * (θ.weights j : ℝ) * (θ.weights h : ℝ) := by positivity
  linarith

/-- At $\bm{\zeta} = \mathbf{0}_d$ and $\alpha_i > 0$, distinct categories $j \neq h$ under
`zanidmMeasure N α 0` recover the non-positive standard Dirichlet-multinomial covariance. -/
theorem covariance_eval_zanidmMeasure_zero_zeta_of_ne {d : ℕ} [NeZero d] (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) {j h : Fin d} (hjh : j ≠ h) :
    cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanidmMeasure N α 0] =
      -(N : ℝ) * (α j / alphaSum α) * (α h / alphaSum α) *
        (alphaSum α + (N : ℝ)) / (alphaSum α + 1) ∧
    cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanidmMeasure N α 0] ≤ 0 := by
  have hcov : cov[fun y : Fin d → ℕ ↦ (y j : ℝ), fun y ↦ (y h : ℝ); zanidmMeasure N α 0] =
      -(N : ℝ) * (α j / alphaSum α) * (α h / alphaSum α) *
        (alphaSum α + (N : ℝ)) / (alphaSum α + 1) := by
    rw [zanidmMeasure_zero_zeta N hα]
    have hm := covariance_eval_map_multinomialToEuclidean_dirichletMultinomialMeasure_of_ne hα N hjh
    rw [covariance_map (by fun_prop) (by fun_prop) measurable_multinomialToEuclidean.aemeasurable]
      at hm
    simpa [Function.comp_def, multinomialToEuclidean_apply, alphaSum_def] using hm
  refine ⟨hcov, ?_⟩
  have hsum_pos : 0 < alphaSum α := by
    rw [alphaSum_def]; exact Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hj_pos := hα j; have hh_pos := hα h
  have hprod : 0 ≤ (N : ℝ) * (α j / alphaSum α) * (α h / alphaSum α) *
      (alphaSum α + (N : ℝ)) / (alphaSum α + 1) := by positivity
  rw [hcov, show -(N : ℝ) * (α j / alphaSum α) * (α h / alphaSum α) *
      (alphaSum α + (N : ℝ)) / (alphaSum α + 1) = -((N : ℝ) * (α j / alphaSum α) *
        (α h / alphaSum α) * (alphaSum α + (N : ℝ)) / (alphaSum α + 1)) by ring]; linarith

private lemma marginalZeroSubsets_fin3_eq (j : Fin 3) :
    marginalZeroSubsets j = (Finset.univ.erase j).image fun k ↦ ({k} : Finset (Fin 3)) := by
  ext S; simp only [mem_marginalZeroSubsets_iff, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true]
  refine ⟨fun ⟨h1, h2, hj⟩ ↦ ?_, fun ⟨k, hkj, hS⟩ ↦ hS ▸ ⟨by simp, by simp,
    Finset.notMem_singleton.mpr hkj.symm⟩⟩
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  exact ⟨k, fun hkj ↦ hj (hkj ▸ Finset.mem_singleton_self _), rfl⟩

private lemma pairZeroSubsets_fin3_eq {j h m : Fin 3} (hjm : j ≠ m) (hhm : h ≠ m)
    (hcover : ∀ k : Fin 3, k = j ∨ k = h ∨ k = m) : pairZeroSubsets j h = {{m}} := by
  ext R; simp only [mem_pairZeroSubsets_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2, hj, hh⟩ ↦ ?_, fun hR ↦ hR ▸
    ⟨by simp, by simp, Finset.notMem_singleton.mpr hjm, Finset.notMem_singleton.mpr hhm⟩⟩
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
  rcases hcover k with rfl | rfl | rfl
  · exact absurd (Finset.mem_singleton_self _) hj
  · exact absurd (Finset.mem_singleton_self _) hh
  · rfl

private lemma etaSubset_singleton_fin3 (z : Fin 3 → ℝ) (k : Fin 3) :
    etaSubset z {k} = z k * ∏ m : Fin 3, if m ≠ k then 1 - z m else 1 := by
  rw [etaSubset_def, Finset.prod_singleton, ← Finset.prod_filter]
  congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext m; simp

private lemma erase_eq_filter_ne {d : ℕ} (j : Fin d) :
    (Finset.univ : Finset (Fin d)).erase j = Finset.univ.filter (· ≠ j) := by ext; simp
private lemma erase_sdiff_singleton_eq_filter {d : ℕ} (j k : Fin d) :
    ((Finset.univ : Finset (Fin d)).erase j) \ {k} = Finset.univ.filter (fun m ↦ m ≠ j ∧ m ≠ k) :=
  by ext; simp [and_comm]
private lemma erase₂_sdiff_singleton_eq_filter {d : ℕ} (j h k : Fin d) :
    (((Finset.univ : Finset (Fin d)).erase j).erase h) \ {k} =
      Finset.univ.filter (fun m ↦ m ≠ h ∧ m ≠ j ∧ m ≠ k) := by ext; simp [and_assoc]

/-- Concrete witness at $d = 3$, $N = 30$, $\bm{\theta} = (1/20, 7/10, 1/4)$, and
$\bm{\zeta} = (1/20, 3/20, 1/10)$ demonstrating negative ($\mathrm{Cov}[Y_0, Y_1] < 0$) and
positive ($0 < \mathrm{Cov}[Y_0, Y_2]$) pairwise covariances under $\mathrm{ZANIM}$. -/
theorem zanim_pos_and_neg_covariance_witness :
    let lam : Fin 3 → ℝ := ![1, 14, 5]
    have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
    let θ : StdSimplex ℝ≥0 (Fin 3) := simplexOfRates lam hlam
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanimMeasure 30 θ ζ] < 0 ∧
      0 < cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanimMeasure 30 θ ζ] := by
  intro lam hlam θ ζ; have hθ := simplexOfRates_weights_pos lam hlam
  rw [covariance_eval_zanimMeasure_of_ne (by decide) 30 θ hθ ζ (by decide),
    covariance_eval_zanimMeasure_of_ne (by decide) 30 θ hθ ζ (by decide),
    pairZeroSubsets_fin3_eq (m := 2) (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide),
    pairZeroSubsets_fin3_eq (m := 1) (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide)]
  simp_rw [marginalZeroSubsets_fin3_eq,
    Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h), Finset.sum_singleton,
    etaSubset_singleton_fin3, etaSingleActive_def, etaAllActive_def, reducedTheta_def,
    erase_eq_filter_ne, Finset.sum_filter, Finset.prod_filter]
  dsimp [θ, lam, ζ]
  simp only [simplexOfRates_weights_apply, Finset.sum_singleton, Fin.prod_univ_three,
    Fin.sum_univ_three, zetaReal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

/-- Concrete witness at $d = 3$, $N = 30$, $\bm{\alpha} = (2, 28, 10)$, and
$\bm{\zeta} = (1/20, 3/20, 1/10)$ demonstrating negative ($\mathrm{Cov}[Y_0, Y_1] < 0$) and
positive ($0 < \mathrm{Cov}[Y_0, Y_2]$) pairwise covariances under $\mathrm{ZANIDM}$. -/
theorem zanidm_pos_and_neg_covariance_witness :
    let α : Fin 3 → ℝ := ![2, 28, 10]
    let ζ : Fin 3 → I := ![⟨1 / 20, by norm_num⟩, ⟨3 / 20, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    (∀ i, 0 < α i) ∧
      cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 1 : ℝ); zanidmMeasure 30 α ζ] < 0 ∧
      0 < cov[fun y : Fin 3 → ℕ ↦ (y 0 : ℝ), fun y ↦ (y 2 : ℝ); zanidmMeasure 30 α ζ] := by
  intro α ζ; have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> dsimp [α] <;> norm_num
  refine ⟨hα, ?_⟩
  rw [covariance_eval_zanidmMeasure_of_ne (by decide) 30 hα ζ (by decide),
    covariance_eval_zanidmMeasure_of_ne (by decide) 30 hα ζ (by decide),
    pairZeroSubsets_fin3_eq (m := 2) (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide),
    pairZeroSubsets_fin3_eq (m := 1) (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide)]
  simp_rw [marginalZeroSubsets_fin3_eq,
    Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h), Finset.sum_singleton,
    etaSubset_singleton_fin3, etaSingleActive_def, etaAllActive_def, alphaSum_def,
    alphaMarginalSubsetSum_def, alphaPairSubsetSum_def, erase₂_sdiff_singleton_eq_filter,
    erase_sdiff_singleton_eq_filter, erase_eq_filter_ne, Finset.sum_filter, Finset.prod_filter]
  dsimp [α, ζ]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, zetaReal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-! ### General $\mathrm{ZANIM}$ vs. $\mathrm{ZANIDM}$ comparisons and index instantiations -/

private lemma dm_var_sub_mult_var {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    (N : ℝ) * a * ((N : ℝ) * (1 + a) + b) / ((a + b) * (1 + a + b)) -
      (N : ℝ) * (a / (a + b)) * (1 + (a / (a + b)) * ((N : ℝ) - 1)) =
      (N : ℝ) * ((N : ℝ) - 1) * (a * b / ((a + b) ^ 2 * (1 + a + b))) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have h1ab : 1 + a + b ≠ 0 := by linarith
  field_simp [hab, h1ab]; ring

private lemma etaAllActive_pos_of_lt_one {d : ℕ} {ζ : Fin d → I}
    (hζ : ∀ i, (ζ i : ℝ) < 1) : 0 < etaAllActive (zetaReal ζ) := by
  rw [etaAllActive_def]
  exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (by simpa [zetaReal_apply] using hζ i)

private lemma reducedTheta_simplexOfRates_eq {d : ℕ} [NeZero d] {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {j : Fin d} {S : Finset (Fin d)} (hjS : j ∉ S) :
    reducedTheta (simplexOfRates α hα) S j = α j / (α j + alphaMarginalSubsetSum α j S) := by
  have hsum_pos : 0 < ∑ k : Fin d, α k := Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty
  have hSc_pos : 0 < α j + alphaMarginalSubsetSum α j S := by
    rw [add_alphaMarginalSubsetSum_eq_alphaSubsetSum α hjS, alphaSubsetSum_def]
    exact Finset.sum_pos (fun m _ ↦ hα m) ⟨j, Finset.mem_compl.mpr hjS⟩
  rw [reducedTheta_def, one_sub_sum_weights_eq_sum_compl]
  simp only [simplexOfRates_weights_apply, ← Finset.sum_div]
  rw [← alphaSubsetSum_def, ← add_alphaMarginalSubsetSum_eq_alphaSubsetSum α hjS]
  field_simp [hsum_pos.ne', hSc_pos.ne']

/-- Exact variance excess of $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ over the matching-mean
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ with $\theta_i = \alpha_i / \alpha_s$. -/
theorem variance_eval_zanidmMeasure_sub_zanimMeasure_simplexOfRates {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanidmMeasure N α ζ] -
      Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanimMeasure N (simplexOfRates α hα) ζ] =
      (N : ℝ) * ((N : ℝ) - 1) * (etaAllActive (zetaReal ζ) * (α j * alphaOtherSum α j /
          ((alphaSum α) ^ 2 * (1 + alphaSum α))) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          (α j * alphaMarginalSubsetSum α j S /
            ((α j + alphaMarginalSubsetSum α j S) ^ 2 *
              (1 + α j + alphaMarginalSubsetSum α j S)))) := by
  have hθ := simplexOfRates_weights_pos α hα
  rw [variance_eval_zanidmMeasure hd N hα ζ j,
    variance_eval_zanimMeasure hd N (simplexOfRates α hα) hθ ζ j]
  have hmean_sub : etaSingleActive (zetaReal ζ) j +
      etaAllActive (zetaReal ζ) * (α j / alphaSum α) +
      ∑ S ∈ marginalZeroSubsets j,
        etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S)) =
      etaSingleActive (zetaReal ζ) j +
        etaAllActive (zetaReal ζ) * ((simplexOfRates α hα).weights j : ℝ) +
        ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * reducedTheta (simplexOfRates α hα) S j := by
    rw [simplexOfRates_weights_apply, ← alphaSum_def]
    congr 1; refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [reducedTheta_simplexOfRates_eq hα (mem_marginalZeroSubsets_iff.mp hS).2.2]
  rw [← hmean_sub, ← add_alphaOtherSum_eq_alphaSum α j]
  have htop := dm_var_sub_mult_var (hα j) (alphaOtherSum_pos hd hα j) N
  have hsub (S : Finset (Fin d)) (hS : S ∈ marginalZeroSubsets j) :
      (N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
          ((α j + alphaMarginalSubsetSum α j S) * (1 + α j + alphaMarginalSubsetSum α j S)) -
        (N : ℝ) * reducedTheta (simplexOfRates α hα) S j *
          (1 + reducedTheta (simplexOfRates α hα) S j * ((N : ℝ) - 1)) =
        (N : ℝ) * ((N : ℝ) - 1) * (α j * alphaMarginalSubsetSum α j S /
          ((α j + alphaMarginalSubsetSum α j S) ^ 2 *
            (1 + α j + alphaMarginalSubsetSum α j S))) := by
    rw [reducedTheta_simplexOfRates_eq hα (mem_marginalZeroSubsets_iff.mp hS).2.2]
    exact dm_var_sub_mult_var (hα j) (alphaMarginalSubsetSum_pos hα hS) N
  rw [show ((simplexOfRates α hα).weights j : ℝ) = α j / (α j + alphaOtherSum α j) by
    rw [simplexOfRates_weights_apply, ← alphaSum_def, add_alphaOtherSum_eq_alphaSum]]
  have hsplit : (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
        ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
          ((α j + alphaMarginalSubsetSum α j S) * (1 + α j + alphaMarginalSubsetSum α j S)))) -
      (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (N : ℝ) *
        reducedTheta (simplexOfRates α hα) S j *
        (1 + reducedTheta (simplexOfRates α hα) S j * ((N : ℝ) - 1))) =
      (N : ℝ) * ((N : ℝ) - 1) * ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
        (α j * alphaMarginalSubsetSum α j S / ((α j + alphaMarginalSubsetSum α j S) ^ 2 *
          (1 + α j + alphaMarginalSubsetSum α j S))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    calc
      _ = etaSubset (zetaReal ζ) S *
            ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
              ((α j + alphaMarginalSubsetSum α j S) *
                (1 + α j + alphaMarginalSubsetSum α j S)) -
              (N : ℝ) * reducedTheta (simplexOfRates α hα) S j *
                (1 + reducedTheta (simplexOfRates α hα) S j * ((N : ℝ) - 1))) := by ring
      _ = _ := by rw [hsub S hS]; ring
  calc
    _ = etaAllActive (zetaReal ζ) * ((N : ℝ) * α j *
          ((N : ℝ) * (1 + α j) + alphaOtherSum α j) /
          ((α j + alphaOtherSum α j) * (1 + α j + alphaOtherSum α j)) -
          (N : ℝ) * (α j / (α j + alphaOtherSum α j)) *
          (1 + α j / (α j + alphaOtherSum α j) * ((N : ℝ) - 1))) +
        ((∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
            ((α j + alphaMarginalSubsetSum α j S) *
              (1 + α j + alphaMarginalSubsetSum α j S)))) -
        (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (N : ℝ) *
          reducedTheta (simplexOfRates α hα) S j *
          (1 + reducedTheta (simplexOfRates α hα) S j * ((N : ℝ) - 1)))) := by ring
    _ = _ := by rw [htop, hsplit]; ring

/-- For all $d \ge 2$, $N \in \mathbb{N}$, $\alpha_i > 0$, and $\bm{\zeta} \in [0, 1]^d$,
$\mathrm{ZANIDM}$ has variance at least as large as the matching-mean $\mathrm{ZANIM}$ law. -/
theorem variance_eval_zanimMeasure_simplexOfRates_le_zanidmMeasure {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanimMeasure N (simplexOfRates α hα) ζ] ≤
      Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanidmMeasure N α ζ] := by
  rw [← sub_nonneg, variance_eval_zanidmMeasure_sub_zanimMeasure_simplexOfRates hd N hα ζ j]
  have hζ := zetaReal_mem_Icc ζ
  have hterm : 0 ≤ etaAllActive (zetaReal ζ) * (α j * alphaOtherSum α j /
      ((alphaSum α) ^ 2 * (1 + alphaSum α))) +
    ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
      (α j * alphaMarginalSubsetSum α j S /
        ((α j + alphaMarginalSubsetSum α j S) ^ 2 * (1 + α j + alphaMarginalSubsetSum α j S))) := by
    refine add_nonneg (mul_nonneg (etaAllActive_nonneg hζ) ?_) (Finset.sum_nonneg fun S hS ↦ ?_)
    · have ha1 := hα j; have ha2 := alphaOtherSum_pos hd hα j
      have hsum : 0 ≤ alphaSum α := by
        rw [alphaSum_def]; exact Finset.sum_nonneg fun i _ ↦ (hα i).le
      positivity
    · have ha1 := hα j; have ha2 := alphaMarginalSubsetSum_pos hα hS
      have hη := etaSubset_nonneg hζ S
      positivity
  rcases N with _ | n
  · simp
  · have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by simp
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hn) hterm

/-- For $N \ge 2$ and $\zeta_i < 1$, $\mathrm{ZANIDM}$ strictly exceeds the matching-mean
$\mathrm{ZANIM}$ variance in every category $j$. -/
theorem variance_eval_zanimMeasure_simplexOfRates_lt_zanidmMeasure {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {N : ℕ} (hN : 2 ≤ N) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) {ζ : Fin d → I}
    (hζ : ∀ i, (ζ i : ℝ) < 1) (j : Fin d) :
    Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanimMeasure N (simplexOfRates α hα) ζ] <
      Var[fun y : Fin d → ℕ ↦ (y j : ℝ); zanidmMeasure N α ζ] := by
  rw [← sub_pos, variance_eval_zanidmMeasure_sub_zanimMeasure_simplexOfRates hd N hα ζ j]
  have hζI := zetaReal_mem_Icc ζ
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη : 0 < etaAllActive (zetaReal ζ) := etaAllActive_pos_of_lt_one hζ
  have ha1 : 0 < α j := hα j
  have ha2 : 0 < alphaOtherSum α j := alphaOtherSum_pos hd hα j
  have hasum : 0 < alphaSum α := by
    rw [alphaSum_def]; exact Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hsum : 0 ≤ ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
      (α j * alphaMarginalSubsetSum α j S /
        ((α j + alphaMarginalSubsetSum α j S) ^ 2 *
          (1 + α j + alphaMarginalSubsetSum α j S))) := by
    refine Finset.sum_nonneg fun S hS ↦ ?_
    have hSpos := alphaMarginalSubsetSum_pos hα hS
    have hηS := etaSubset_nonneg hζI S
    positivity
  have hmain : 0 < etaAllActive (zetaReal ζ) * (α j * alphaOtherSum α j /
      ((alphaSum α) ^ 2 * (1 + alphaSum α))) := by positivity
  exact mul_pos (mul_pos (by linarith) (by linarith)) (add_pos_of_pos_of_nonneg hmain hsum)

/-- Closed-form instantiation of `dispersionIndex` on
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$ and $\theta_i > 0$. -/
theorem dispersionIndex_zanimMeasure_eq {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    dispersionIndex (zanimMeasure N θ ζ) j =
      (etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2 +
        etaAllActive (zetaReal ζ) * (N : ℝ) * (θ.weights j : ℝ) *
          (1 + (θ.weights j : ℝ) * ((N : ℝ) - 1)) +
        (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (N : ℝ) * reducedTheta θ S j *
          (1 + reducedTheta θ S j * ((N : ℝ) - 1))) -
        (N : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
          etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j) ^ 2) /
      ((N : ℝ) * (etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j)) := by
  rw [dispersionIndex_def, variance_eval_zanimMeasure hd N θ hθ ζ j,
    integral_eval_zanimMeasure hd N θ hθ ζ j]

/-- Closed-form instantiation of `dispersionIndex` on
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$ and $\alpha_i > 0$. -/
theorem dispersionIndex_zanidmMeasure_eq {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    dispersionIndex (zanidmMeasure N α ζ) j =
      (etaSingleActive (zetaReal ζ) j * (N : ℝ) ^ 2 + etaAllActive (zetaReal ζ) *
        ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaOtherSum α j) /
          ((α j + alphaOtherSum α j) * (1 + α j + alphaOtherSum α j))) +
      (∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
        ((N : ℝ) * α j * ((N : ℝ) * (1 + α j) + alphaMarginalSubsetSum α j S) /
          ((α j + alphaMarginalSubsetSum α j S) * (1 + α j + alphaMarginalSubsetSum α j S)))) -
      (N : ℝ) ^ 2 * (etaSingleActive (zetaReal ζ) j +
        etaAllActive (zetaReal ζ) * (α j / alphaSum α) + ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S))) ^ 2) /
      ((N : ℝ) * (etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (α j / alphaSum α) +
        ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S)))) := by
  rw [dispersionIndex_def, variance_eval_zanidmMeasure hd N hα ζ j,
    integral_eval_zanidmMeasure hd N hα ζ j]

/-- Matching-mean $\mathrm{ZANIDM}$ dispersion index always dominates $\mathrm{ZANIM}$ dispersion
index. -/
theorem dispersionIndex_zanimMeasure_simplexOfRates_le_zanidmMeasure {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    dispersionIndex (zanimMeasure N (simplexOfRates α hα) ζ) j ≤
      dispersionIndex (zanidmMeasure N α ζ) j := by
  rw [dispersionIndex_def, dispersionIndex_def,
    integral_eval_zanimMeasure_simplexOfRates_eq_zanidmMeasure hd N hα ζ j]
  exact div_le_div_of_nonneg_right
    (variance_eval_zanimMeasure_simplexOfRates_le_zanidmMeasure hd N hα ζ j)
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)

/-- For $N \ge 2$ and $\zeta_i < 1$, $\mathrm{ZANIDM}$ has strictly larger dispersion index than
the matching-mean $\mathrm{ZANIM}$ law in every category $j$. -/
theorem dispersionIndex_zanimMeasure_simplexOfRates_lt_zanidmMeasure {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {N : ℕ} (hN : 2 ≤ N) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) {ζ : Fin d → I}
    (hζ : ∀ i, (ζ i : ℝ) < 1) (j : Fin d) :
    dispersionIndex (zanimMeasure N (simplexOfRates α hα) ζ) j <
      dispersionIndex (zanidmMeasure N α ζ) j := by
  have hζI := zetaReal_mem_Icc ζ
  have hmean : 0 < ∫ y : Fin d → ℕ, (y j : ℝ) ∂zanidmMeasure N α ζ := by
    rw [integral_eval_zanidmMeasure hd N hα ζ j]
    have hN' : (0 : ℝ) < (N : ℝ) := by positivity
    have hη : 0 < etaAllActive (zetaReal ζ) := etaAllActive_pos_of_lt_one hζ
    have ha1 : 0 < α j := hα j
    have hasum : 0 < alphaSum α := by
      rw [alphaSum_def]; exact Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
    have hs1 : 0 ≤ etaSingleActive (zetaReal ζ) j := etaSingleActive_nonneg hζI j
    have hs2 : 0 ≤ ∑ S ∈ marginalZeroSubsets j,
        etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S)) := by
      refine Finset.sum_nonneg fun S hS ↦ mul_nonneg (etaSubset_nonneg hζI S) ?_
      have hSm := alphaMarginalSubsetSum_pos hα hS
      positivity
    have hsum_pos : 0 < etaSingleActive (zetaReal ζ) j +
        etaAllActive (zetaReal ζ) * (α j / alphaSum α) +
        ∑ S ∈ marginalZeroSubsets j,
          etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S)) := by
      linarith [show 0 < etaAllActive (zetaReal ζ) * (α j / alphaSum α) by positivity]
    exact mul_pos hN' hsum_pos
  rw [dispersionIndex_def, dispersionIndex_def,
    integral_eval_zanimMeasure_simplexOfRates_eq_zanidmMeasure hd N hα ζ j]
  exact div_lt_div_of_pos_right
    (variance_eval_zanimMeasure_simplexOfRates_lt_zanidmMeasure hd hN hα hζ j) hmean

private lemma measure_real_eval_eq_zero {d : ℕ} (μ : Measure (Fin d → ℕ)) (j : Fin d) :
    μ.real {y : Fin d → ℕ | y j = 0} = (μ.map (fun y ↦ y j)).real {0} := by
  rw [Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0)]
  rfl

/-- Closed-form instantiation of `zeroInflationIndex` on
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$, $N \ge 1$, and $\theta_i > 0$. -/
theorem zeroInflationIndex_zanimMeasure_eq {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    zeroInflationIndex (zanimMeasure N θ ζ) j =
      1 + Real.log (zetaReal ζ j + etaAllActive (zetaReal ζ) * (1 - (θ.weights j : ℝ)) ^ N +
          ∑ S ∈ marginalZeroSubsets j,
            etaSubset (zetaReal ζ) S * (1 - reducedTheta θ S j) ^ N) /
        ((N : ℝ) * (etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * reducedTheta θ S j)) := by
  rw [zeroInflationIndex_def, measure_real_eval_eq_zero,
    zanimMeasure_marginal_real_singleton_of_eq_zero hd hN θ hθ ζ j,
    integral_eval_zanimMeasure hd N θ hθ ζ j]

/-- Closed-form instantiation of `zeroInflationIndex` on
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$, $N \ge 1$, and $\alpha_i > 0$. -/
theorem zeroInflationIndex_zanidmMeasure_eq {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    zeroInflationIndex (zanidmMeasure N α ζ) j =
      1 + Real.log (zetaReal ζ j + etaAllActive (zetaReal ζ) *
            (beta (α j) ((N : ℝ) + alphaOtherSum α j) / beta (α j) (alphaOtherSum α j)) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            (beta (α j) ((N : ℝ) + alphaMarginalSubsetSum α j S) /
              beta (α j) (alphaMarginalSubsetSum α j S))) /
        ((N : ℝ) * (etaSingleActive (zetaReal ζ) j +
          etaAllActive (zetaReal ζ) * (α j / alphaSum α) +
          ∑ S ∈ marginalZeroSubsets j,
            etaSubset (zetaReal ζ) S * (α j / (α j + alphaMarginalSubsetSum α j S)))) := by
  rw [zeroInflationIndex_def, measure_real_eval_eq_zero,
    zanidmMeasure_marginal_real_singleton_of_eq_zero hd hN hα ζ j,
    integral_eval_zanidmMeasure hd N hα ζ j]

end Papers.arxiv_2501_13879
