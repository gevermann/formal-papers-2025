module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, Marc Kéry, Trevor
   Hefley, "The evolving categories multinomial distribution: introduction with applications to
   movement ecology and vote transfer", arXiv:2505.20151 (v1), https://arxiv.org/abs/2505.20151v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.Distributions.BivariateBinomial
public import PaperLib.Probability.Distributions.BivariatePoisson
public import Papers.arxiv_2505_20151.ECMPoisson
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Inference Methods for the ECM and ECM-Poisson Distributions

This module formalizes the exact two-time likelihood factorization, additive convolution structure,
multivariate Gaussian central limit theorems and moment-matched Gaussian pseudo-likelihoods (MGLE),
bivariate binomial and bivariate Poisson pair marginals, and pairwise composite likelihood and
log-likelihood decompositions (MCLE) for the evolving categories multinomial (ECM) and ECM-Poisson
distributions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20151.ecmMeasure_real_singleton_twoTime`,
  `Papers.arxiv_2505_20151.convolutionPower_ecmMeasure_one`,
  `Papers.arxiv_2505_20151.ecmPoissonMeasure_add`: two-time likelihood factorization and
  additive convolution laws of `ecmMeasure` and `ecmPoissonMeasure`.
* `Papers.arxiv_2505_20151.ecmMeanUnit`, `Papers.arxiv_2505_20151.ecmCovUnit`,
  `Papers.arxiv_2505_20151.ecmPoissonCovUnit`,
  `Papers.arxiv_2505_20151.tendstoInDistribution_ecm_multivariateGaussian`,
  `Papers.arxiv_2505_20151.tendstoInDistribution_ecmPoisson_multivariateGaussian`: unit-size
  moments and multivariate Gaussian CLTs for fixed-`N` ECM and real-rate `lam : ℝ≥0` ECM-Poisson.
* `Papers.arxiv_2505_20151.ReducedECMIndex`, `Papers.arxiv_2505_20151.PoissonECMIndex`,
  `Papers.arxiv_2505_20151.ecmGaussianPseudoLikelihood`,
  `Papers.arxiv_2505_20151.ecmPoissonGaussianPseudoLikelihood`,
  `Papers.arxiv_2505_20151.ecmPoissonReducedGaussianPseudoLikelihood`,
  `Papers.arxiv_2505_20151.ecmPseudoLikelihood_twoTime_nondegenerate_witness`: non-redundant
  informative MGLE coordinate spaces, Gaussian pseudo-likelihoods, and `n = 2` positivity witness.
* `Papers.arxiv_2505_20151.map_pair_ecmMeasure`,
  `Papers.arxiv_2505_20151.real_pair_eq_of_hasLaw_ecmMeasure`,
  `Papers.arxiv_2505_20151.map_pair_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.real_pair_eq_of_hasLaw_ecmPoissonMeasure`: cross-time bivariate
  binomial and bivariate Poisson marginal laws and Kawamura PMFs.
* `Papers.arxiv_2505_20151.orderedECMPairs`,
  `Papers.arxiv_2505_20151.pairwiseCompositeLikelihood`,
  `Papers.arxiv_2505_20151.pairwiseCompositeLogLikelihood`,
  `Papers.arxiv_2505_20151.pairwiseCompositeLogLikelihood_ecmMeasure`,
  `Papers.arxiv_2505_20151.pairwiseCompositeLogLikelihood_ecmPoissonMeasure`: pairwise composite
  likelihood and same-time/cross-time log-likelihood decompositions.

## Source correspondence

* `arXiv:2505.20151v1`, Section 4 and Appendix A.9–A.10 (`Sec:Inference`, `Sec:MGLE`,
  `Eq:QasymptGaussian`, `Sec:MCLE`, `Eq:ECMCompositeLoglikelihood`,
  `Prop:PairsECMBivariateBinomial`, `Proof:PairsECMBivariateBinomial`, `Eq:BivBinomialProb`,
  `Prop:ECMPoissonPairBivariatePoisson`, `Proof:ECMPoissonPairBivariatePoisson`,
  `Eq:BivPoissonProb`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20151

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Exact Two-Time Likelihood Factorization and Convolution Structure -/

/-- For a two-time arrangement (`n = 2`), the singleton probability of any count arrangement `q`
under `ecmMeasure N p` factors as the conditional sum-of-independent-multinomials transition
probability of `timeSlice q 1` given `timeSlice q 0` times the initial multinomial probability of
`timeSlice q 0`. -/
theorem ecmMeasure_real_singleton_twoTime {m : Fin 2 → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) :
    (ecmMeasure N p).real {q} =
      (sumIndepMultinomial p 0 1 (timeSlice q 0)).real {timeSlice q 1} *
        (multinomialMeasure N (oneTimeProb p 0)).real {timeSlice q 0} := by
  let μ := ecmMeasure N p
  let A : Set (ECMIndex m → ℕ) := {r | timeSlice r 0 = timeSlice q 0}
  let B : Set (ECMIndex m → ℕ) := {r | timeSlice r 1 = timeSlice q 1}
  have hA : MeasurableSet A := measurable_timeSlice 0 (MeasurableSet.singleton _)
  have hAB : {q} = A ∩ B := by
    ext r; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, A, B, Set.mem_ofPred_eq]
    refine ⟨fun hr ↦ ⟨by rw [hr], by rw [hr]⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
    ext ⟨k, l⟩
    by_cases hk : k = 0
    · subst hk; simpa only [timeSlice_apply] using congr_fun h0 l
    · obtain rfl : k = 1 := by omega
      simpa only [timeSlice_apply] using congr_fun h1 l
  have hm0 : μ.real A = (multinomialMeasure N (oneTimeProb p 0)).real {timeSlice q 0} :=
    congr_arg ENNReal.toReal (ecmMeasure_timeSlice_eq_multinomialMeasure_singleton N p 0 _)
  by_cases h0 : μ A = 0
  · have hq0 : μ {q} = 0 := hAB ▸ measure_mono_null Set.inter_subset_left h0
    have hm0' : (multinomialMeasure N (oneTimeProb p 0)).real {timeSlice q 0} = 0 := by
      rw [← hm0, measureReal_def, h0, ENNReal.toReal_zero]
    rw [measureReal_def, hq0, ENNReal.toReal_zero, hm0', mul_zero]
  · have hcond := cond_timeSlice_ecmMeasure (N := N) (p := p) (by decide : (0 : Fin 2) ≠ 1) h0
    have hB_cond : (sumIndepMultinomial p 0 1 (timeSlice q 0)).real {timeSlice q 1} =
        (μ[|A]).real B := by
      rw [← hcond, map_measureReal_apply (measurable_timeSlice 1) (MeasurableSet.singleton _)]; rfl
    rw [hB_cond, ← hm0, hAB, measureReal_def, ← cond_mul_eq_inter hA, ENNReal.toReal_mul]; rfl

/-- Random-variable form of the exact two-time likelihood factorization for `n = 2`. -/
theorem real_eq_singleton_twoTime_of_hasLaw_ecmMeasure {m : Fin 2 → ℕ} {N : ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P) (q : ECMIndex m → ℕ) :
    P.real {ω | Q ω = q} =
      (sumIndepMultinomial p 0 1 (timeSlice q 0)).real {timeSlice q 1} *
        (multinomialMeasure N (oneTimeProb p 0)).real {timeSlice q 0} := by
  have hpre : P {ω | Q ω = q} = ecmMeasure N p {q} := by
    simpa using hQ.measure_eq (MeasurableSet.singleton q)
  rw [measureReal_def, hpre, ← measureReal_def, ecmMeasure_real_singleton_twoTime]

private def pathCountMarginalAddHom {n : ℕ} {m : Fin n → ℕ} :
    (FullPath m → ℕ) →+ (ECMIndex m → ℕ) where
  toFun := pathCountMarginal
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]

/-- The `N`-individual ECM distribution is the `N`-fold additive convolution power of the
single-individual ECM distribution. -/
@[simp]
theorem convolutionPower_ecmMeasure_one {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    (ecmMeasure 1 p).convolutionPower N = ecmMeasure N p := by
  have : IsProbabilityMeasure (multinomialMeasure 1 p) :=
    isProbabilityMeasure_multinomialMeasure 1 p
  rw [ecmMeasure_eq_map_multinomialMeasure 1 p, ecmMeasure_eq_map_multinomialMeasure N p]
  change ((multinomialMeasure 1 p).map pathCountMarginalAddHom).convolutionPower N =
    (multinomialMeasure N p).map pathCountMarginalAddHom
  rw [← Measure.map_convolutionPower (multinomialMeasure 1 p) pathCountMarginalAddHom
    measurable_pathCountMarginal N, convolutionPower_multinomialMeasure_one]

/-- Convolving an `M`-individual and an `N`-individual ECM distribution with common path simplex
`p` yields the `(M + N)`-individual ECM distribution. -/
theorem ecmMeasure_add {n : ℕ} {m : Fin n → ℕ} (M N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmMeasure (M + N) p = ecmMeasure M p ∗ ecmMeasure N p := by
  rw [← convolutionPower_ecmMeasure_one (M + N) p, ← convolutionPower_ecmMeasure_one M p,
    ← convolutionPower_ecmMeasure_one N p, Measure.convolutionPower_add]

/-- Convolving two ECM-Poisson distributions with rates `lam₁` and `lam₂` and common path simplex
`p` yields the ECM-Poisson distribution with summed rate `lam₁ + lam₂`. -/
theorem ecmPoissonMeasure_add {n : ℕ} {m : Fin n → ℕ} (lam₁ lam₂ : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonMeasure (lam₁ + lam₂) p = ecmPoissonMeasure lam₁ p ∗ ecmPoissonMeasure lam₂ p := by
  rw [ecmPoissonMeasure_def, ecmPoissonMeasure_def, ecmPoissonMeasure_def,
    Measure.bind_conv_bind (fun M N ↦ ecmMeasure_add M N p), poissonMeasure_conv_poissonMeasure]

/-- At integer rate `M`, `ecmPoissonMeasure (M : ℝ≥0) p` equals the `M`-fold additive convolution
power of the unit-rate ECM-Poisson distribution `ecmPoissonMeasure 1 p`. -/
@[simp]
theorem convolutionPower_ecmPoissonMeasure_one {n : ℕ} {m : Fin n → ℕ} (M : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    (ecmPoissonMeasure 1 p).convolutionPower M = ecmPoissonMeasure (M : ℝ≥0) p := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Measure.convolutionPower_succ, ih, Nat.cast_add, Nat.cast_one, ecmPoissonMeasure_add]

/-! ### 2. Multivariate Gaussian CLT and Gaussian Pseudo-Likelihood (MGLE) -/

/-- Euclidean mean vector of a single-individual ECM arrangement (`N = 1`) with path simplex `p`. -/
def ecmMeanUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    EuclideanSpace ℝ (ECMIndex m) :=
  ∫ x, x ∂(ecmMeasure 1 p).map multinomialToEuclidean

/-- Defining equation for `ecmMeanUnit`. -/
theorem ecmMeanUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmMeanUnit p = ∫ x, x ∂(ecmMeasure 1 p).map multinomialToEuclidean := by rfl

/-- Entry `i = ⟨k, l⟩` of `ecmMeanUnit p` equals `((oneTimeProb p i.1).weights i.2 : ℝ)`. -/
@[simp]
theorem ecmMeanUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i : ECMIndex m) :
    ecmMeanUnit p i = ((oneTimeProb p i.1).weights i.2 : ℝ) := by
  rw [ecmMeanUnit_def, integral_id_map_multinomialToEuclidean_ecmMeasure 1 p]; simp

/-- The Euclidean mean of `ecmMeasure N p` equals `(N : ℝ) • ecmMeanUnit p`. -/
theorem integral_map_ecmMeasure_eq_smul_ecmMeanUnit {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ x, x ∂(ecmMeasure N p).map multinomialToEuclidean = (N : ℝ) • ecmMeanUnit p := by
  ext i; rw [integral_id_map_multinomialToEuclidean_ecmMeasure N p]; simp

/-- The Euclidean mean of `ecmPoissonMeasure lam p` equals `(lam : ℝ) • ecmMeanUnit p`. -/
theorem integral_map_ecmPoissonMeasure_eq_smul_ecmMeanUnit {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ x, x ∂(ecmPoissonMeasure lam p).map multinomialToEuclidean = (lam : ℝ) • ecmMeanUnit p := by
  ext i; rw [integral_id_map_multinomialToEuclidean_ecmPoissonMeasure lam p]; simp

/-- Euclidean covariance matrix of a single-individual ECM arrangement (`N = 1`). -/
def ecmCovUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    Matrix (ECMIndex m) (ECMIndex m) ℝ :=
  TauCeti.covMatrix ((ecmMeasure 1 p).map multinomialToEuclidean)

/-- Defining equation for `ecmCovUnit`. -/
theorem ecmCovUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmCovUnit p = TauCeti.covMatrix ((ecmMeasure 1 p).map multinomialToEuclidean) := by rfl

/-- Explicit `(i, j)` entry of `ecmCovUnit p` in terms of one-time and two-time marginal
probabilities. -/
theorem ecmCovUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i j : ECMIndex m) :
    ecmCovUnit p i j =
      if i.1 = j.1 then
        (if i.2.1 = j.2.1 then ((oneTimeProb p i.1).weights i.2 : ℝ) else 0) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ)
      else
        ((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) -
          ((oneTimeProb p i.1).weights i.2 : ℝ) * ((oneTimeProb p j.1).weights j.2 : ℝ) := by
  simpa only [ecmCovUnit_def, Nat.cast_one, one_mul] using covMatrix_map_ecmMeasure_apply 1 p i j

/-- `ecmCovUnit p` is symmetric positive semidefinite. -/
theorem posSemidef_ecmCovUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    (ecmCovUnit p).PosSemidef := by
  have : IsProbabilityMeasure ((ecmMeasure 1 p).map multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff measurable_multinomialToEuclidean.aemeasurable).mpr
      inferInstance
  exact TauCeti.posSemidef_covMatrix _ (memLp_id_map_multinomialToEuclidean_ecmMeasure 1 p)

/-- Euclidean covariance matrix of a unit-rate ECM-Poisson arrangement (`lam = 1`). -/
def ecmPoissonCovUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    Matrix (ECMIndex m) (ECMIndex m) ℝ :=
  TauCeti.covMatrix ((ecmPoissonMeasure 1 p).map multinomialToEuclidean)

/-- Defining equation for `ecmPoissonCovUnit`. -/
theorem ecmPoissonCovUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonCovUnit p =
      TauCeti.covMatrix ((ecmPoissonMeasure 1 p).map multinomialToEuclidean) := by
  rfl

/-- Explicit `(i, j)` entry of `ecmPoissonCovUnit p`. -/
theorem ecmPoissonCovUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i j : ECMIndex m) :
    ecmPoissonCovUnit p i j =
      if i.1 = j.1 then
        if i.2.1 = j.2.1 then ((oneTimeProb p i.1).weights i.2 : ℝ) else 0
      else
        ((twoTimeProb p i.1 j.1).weights (i.2, j.2) : ℝ) := by
  simpa only [ecmPoissonCovUnit_def, NNReal.coe_one, one_mul] using
    covMatrix_map_ecmPoissonMeasure_apply 1 p i j

/-- `ecmPoissonCovUnit p` is symmetric positive semidefinite. -/
theorem posSemidef_ecmPoissonCovUnit {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    (ecmPoissonCovUnit p).PosSemidef := by
  have : IsProbabilityMeasure ((ecmPoissonMeasure 1 p).map multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff measurable_multinomialToEuclidean.aemeasurable).mpr
      inferInstance
  exact TauCeti.posSemidef_covMatrix _ (memLp_id_map_multinomialToEuclidean_ecmPoissonMeasure 1 p)

private theorem tendstoInDistribution_sum_of_unit_law {n : ℕ} {m : Fin n → ℕ}
    {μ : Measure (ECMIndex m → ℕ)} (hLp_μ : MemLp id 2 (μ.map multinomialToEuclidean))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ECMIndex m → ℕ} {Z : Ω' → EuclideanSpace ℝ (ECMIndex m)}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) μ P)
    {mean : EuclideanSpace ℝ (ECMIndex m)} {S : Matrix (ECMIndex m) (ECMIndex m) ℝ}
    (hmean_μ : ∫ x, x ∂μ.map multinomialToEuclidean = mean)
    (hcov_μ : TauCeti.covMatrix (μ.map multinomialToEuclidean) = S)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ •
        (multinomialToEuclidean (∑ j ∈ Finset.range N, X j ω) - (N : ℝ) • mean))
      atTop Z (fun _ ↦ P) P' := by
  let XE : ℕ → Ω → EuclideanSpace ℝ (ECMIndex m) := fun j ω ↦ multinomialToEuclidean (X j ω)
  have hmap (j : ℕ) : P.map (XE j) = μ.map multinomialToEuclidean := by
    change P.map (multinomialToEuclidean ∘ X j) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_multinomialToEuclidean.aemeasurable
      (hX j).aemeasurable, (hX j).map_eq]
  have hXE_meas (j : ℕ) : AEMeasurable (XE j) P :=
    measurable_multinomialToEuclidean.comp_aemeasurable (hX j).aemeasurable
  have hindE : iIndepFun XE P :=
    hind.comp (fun _ ↦ multinomialToEuclidean) (fun _ ↦ measurable_multinomialToEuclidean)
  have hmean : ∫ ω', XE 0 ω' ∂P = mean := by
    rw [← hmean_μ, ← hmap 0, integral_map (hXE_meas 0) (by fun_prop)]
  have hcov : TauCeti.covMatrix (P.map (XE 0)) = S := by rw [hmap 0, hcov_μ]
  have hfin (s : Finset ℕ) (ω : Ω) :
      multinomialToEuclidean (∑ j ∈ s, X j ω) = ∑ j ∈ s, XE j ω := by
    ext i; simp [XE, multinomialToEuclidean_apply, Finset.sum_apply]
  simpa only [hmean, hfin] using tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hindE (fun j ↦ ⟨hXE_meas j, hXE_meas 0, (hmap j).trans (hmap 0).symm⟩)
    (by rw [← hmap 0] at hLp_μ
        exact (memLp_map_measure_iff aestronglyMeasurable_id (hXE_meas 0)).mp hLp_μ)
    (hcov.symm ▸ hZ)

private theorem tendstoInDistribution_convolutionPower_of_unit_law {n : ℕ} {m : Fin n → ℕ}
    {μ : Measure (ECMIndex m → ℕ)} [IsProbabilityMeasure μ]
    (hLp_μ : MemLp id 2 (μ.map multinomialToEuclidean))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : (N : ℕ) → Ω N → ECMIndex m → ℕ} {Z : Ω' → EuclideanSpace ℝ (ECMIndex m)}
    (hQ : ∀ N, HasLaw (Q N) (μ.convolutionPower N) (P N))
    {mean : EuclideanSpace ℝ (ECMIndex m)} {S : Matrix (ECMIndex m) (ECMIndex m) ℝ}
    (hmean_μ : ∫ x, x ∂μ.map multinomialToEuclidean = mean)
    (hcov_μ : TauCeti.covMatrix (μ.map multinomialToEuclidean) = S)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ •
        (multinomialToEuclidean (Q N ω) - (N : ℝ) • mean))
      atTop Z P P' := by
  let P₀ : Measure (ℕ → ECMIndex m → ℕ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X₀ : ℕ → (ℕ → ECMIndex m → ℕ) → ECMIndex m → ℕ := fun j ω ↦ ω j
  have hX₀ : ∀ j, HasLaw (X₀ j) μ P₀ :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).hasLaw
  have hind₀ : iIndepFun X₀ P₀ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hclt := tendstoInDistribution_sum_of_unit_law hLp_μ hind₀ hX₀ hmean_μ hcov_μ hZ
  let g : ℕ → (ECMIndex m → ℕ) → EuclideanSpace ℝ (ECMIndex m) :=
    fun N q ↦ (Real.sqrt (N : ℝ))⁻¹ • (multinomialToEuclidean q - (N : ℝ) • mean)
  have hg (N : ℕ) : Measurable (g N) := by fun_prop
  refine ⟨fun N ↦ (hg N).comp_aemeasurable (hQ N).aemeasurable, hZ.aemeasurable,
    hclt.tendsto.congr fun N ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  have hsum : HasLaw (fun ω ↦ ∑ j ∈ Finset.range N, X₀ j ω) (μ.convolutionPower N) P₀ := by
    have hs := hind₀.hasLaw_finset_sum_convolutionPower hX₀ (Finset.range N)
    rw [Finset.card_range] at hs; convert hs using 1; ext ω i; simp [Finset.sum_apply]
  change P₀.map (g N ∘ fun ω ↦ ∑ j ∈ Finset.range N, X₀ j ω) = (P N).map (g N ∘ Q N)
  rw [← AEMeasurable.map_map_of_aemeasurable (hg N).aemeasurable hsum.aemeasurable, hsum.map_eq,
    ← AEMeasurable.map_map_of_aemeasurable (hg N).aemeasurable (hQ N).aemeasurable, (hQ N).map_eq]

/-- Summing the first `N` terms of an i.i.d. sequence of single-individual ECM arrangements yields
a random arrangement with law `ecmMeasure N p`. -/
theorem hasLaw_sum_range_ecmMeasure {n : ℕ} {m : Fin n → ℕ} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ECMIndex m → ℕ}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (ecmMeasure 1 p) P) (N : ℕ) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range N, X j ω) (ecmMeasure N p) P := by
  have hsum := hind.hasLaw_finset_sum_convolutionPower hX (Finset.range N)
  rw [Finset.card_range, convolutionPower_ecmMeasure_one] at hsum
  convert hsum using 1; ext ω i; simp [Finset.sum_apply]

/-- Multivariate Gaussian central limit theorem for partial sums of i.i.d. single-individual ECM
count arrangements as sample size `N → ∞`. -/
theorem tendstoInDistribution_sum_ecmMeasure_multivariateGaussian {n : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ECMIndex m → ℕ} {Z : Ω' → EuclideanSpace ℝ (ECMIndex m)}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (ecmMeasure 1 p) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (ecmCovUnit p)) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ •
        (multinomialToEuclidean (∑ j ∈ Finset.range N, X j ω) - (N : ℝ) • ecmMeanUnit p))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_sum_of_unit_law
    (memLp_id_map_multinomialToEuclidean_ecmMeasure 1 p) hind hX
    (ecmMeanUnit_def p).symm (ecmCovUnit_def p).symm hZ

/-- Multivariate Gaussian central limit theorem for any sequence of ECM random arrangements `Q N`
having law `ecmMeasure N p` across probability spaces `(Ω N, P N)`. -/
theorem tendstoInDistribution_ecm_multivariateGaussian {n : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : (N : ℕ) → Ω N → ECMIndex m → ℕ} {Z : Ω' → EuclideanSpace ℝ (ECMIndex m)}
    (hQ : ∀ N, HasLaw (Q N) (ecmMeasure N p) (P N))
    (hZ : HasLaw Z (multivariateGaussian 0 (ecmCovUnit p)) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ •
        (multinomialToEuclidean (Q N ω) - (N : ℝ) • ecmMeanUnit p))
      atTop Z P P' :=
  tendstoInDistribution_convolutionPower_of_unit_law
    (memLp_id_map_multinomialToEuclidean_ecmMeasure 1 p)
    (fun N ↦ by simpa only [convolutionPower_ecmMeasure_one] using hQ N)
    (ecmMeanUnit_def p).symm (ecmCovUnit_def p).symm hZ

/-- Summing the first `M` terms of an i.i.d. sequence of unit-rate ECM-Poisson arrangements yields
a random arrangement with law `ecmPoissonMeasure (M : ℝ≥0) p`. -/
theorem hasLaw_sum_range_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ECMIndex m → ℕ} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (ecmPoissonMeasure 1 p) P) (M : ℕ) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range M, X j ω) (ecmPoissonMeasure (M : ℝ≥0) p) P := by
  have hsum := hind.hasLaw_finset_sum_convolutionPower hX (Finset.range M)
  rw [Finset.card_range, convolutionPower_ecmPoissonMeasure_one] at hsum
  convert hsum using 1; ext ω i; simp [Finset.sum_apply]

/-- Large-rate multivariate Gaussian central limit theorem for partial sums of i.i.d. unit-rate
ECM-Poisson arrangements as integer rate `M → ∞`. -/
theorem tendstoInDistribution_sum_ecmPoissonMeasure_multivariateGaussian {n : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ECMIndex m → ℕ} {Z : Ω' → EuclideanSpace ℝ (ECMIndex m)}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (ecmPoissonMeasure 1 p) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (ecmPoissonCovUnit p)) P') :
    TendstoInDistribution
      (fun (M : ℕ) ω ↦ (Real.sqrt (M : ℝ))⁻¹ •
        (multinomialToEuclidean (∑ j ∈ Finset.range M, X j ω) - (M : ℝ) • ecmMeanUnit p))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_sum_of_unit_law
    (memLp_id_map_multinomialToEuclidean_ecmPoissonMeasure 1 p) hind hX
    (by simpa using integral_map_ecmPoissonMeasure_eq_smul_ecmMeanUnit 1 p)
    (ecmPoissonCovUnit_def p).symm hZ

private theorem quadForm_ecmPoissonCovUnit {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (ξ : EuclideanSpace ℝ (ECMIndex m)) :
    ξ.ofLp ⬝ᵥ (ecmPoissonCovUnit p).mulVec ξ.ofLp =
      ∑ w : FullPath m, (p.weights w : ℝ) * (∑ k : Fin n, ξ ⟨k, w k⟩) ^ 2 := by
  have hentry (i j : ECMIndex m) : ecmPoissonCovUnit p i j = ∑ w : FullPath m,
      (p.weights w : ℝ) * (if w i.1 = i.2 then 1 else 0) * (if w j.1 = j.2 then 1 else 0) := by
    rcases i with ⟨k, l⟩; rcases j with ⟨k', l'⟩; rw [ecmPoissonCovUnit_apply]
    by_cases hk : k = k'
    · subst hk; simp only [↓reduceIte, Fin.val_inj]
      by_cases hl : l = l'
      · subst hl; simp only [↓reduceIte, oneTimeProb_weights, NNReal.coe_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun w _ ↦ by by_cases hw : w k = l <;> simp [hw]
      · simp only [hl, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hl
        all_goals simp
    · simp only [hk, ↓reduceIte, twoTimeProb_weights, NNReal.coe_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun w _ ↦ by
        by_cases h1 : w k = l <;> by_cases h2 : w k' = l' <;> simp [h1, h2]
  have hid (w : FullPath m) :
      (∑ i : ECMIndex m, if w i.1 = i.2 then ξ i else 0) = ∑ k : Fin n, ξ ⟨k, w k⟩ := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_eq_single (w k)
      (fun l _ hl ↦ by simp [Ne.symm hl]) (fun hk ↦ absurd (Finset.mem_univ _) hk)).trans
      (by simp)
  calc ξ.ofLp ⬝ᵥ (ecmPoissonCovUnit p).mulVec ξ.ofLp
      = ∑ i, ∑ j, ∑ w : FullPath m, (p.weights w : ℝ) *
          (if w i.1 = i.2 then ξ i else 0) * (if w j.1 = j.2 then ξ j else 0) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hentry i j, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases h1 : w i.1 = i.2 <;> by_cases h2 : w j.1 = j.2 <;> simp [h1, h2]; ring
    _ = ∑ w : FullPath m, (p.weights w : ℝ) *
          (∑ i : ECMIndex m, if w i.1 = i.2 then ξ i else 0) *
            (∑ j : ECMIndex m, if w j.1 = j.2 then ξ j else 0) := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ w : FullPath m, (p.weights w : ℝ) * (∑ k : Fin n, ξ ⟨k, w k⟩) ^ 2 := by
        refine Finset.sum_congr rfl fun w _ ↦ by rw [hid, sq, mul_assoc]

/-- Large-rate multivariate Gaussian central limit theorem for any family of ECM-Poisson random
arrangements `Q lam` with continuous real Poisson size rates `lam : ℝ≥0` as `lam → ∞`. -/
theorem tendstoInDistribution_ecmPoisson_multivariateGaussian {n : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {Ω : ℝ≥0 → Type*} [∀ lam, MeasurableSpace (Ω lam)]
    {P : (lam : ℝ≥0) → Measure (Ω lam)} [∀ lam, IsProbabilityMeasure (P lam)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : (lam : ℝ≥0) → Ω lam → ECMIndex m → ℕ} {Z : Ω' → EuclideanSpace ℝ (ECMIndex m)}
    (hQ : ∀ lam, HasLaw (Q lam) (ecmPoissonMeasure lam p) (P lam))
    (hZ : HasLaw Z (multivariateGaussian 0 (ecmPoissonCovUnit p)) P') :
    TendstoInDistribution
      (fun (lam : ℝ≥0) ω ↦ (Real.sqrt (lam : ℝ))⁻¹ •
        (multinomialToEuclidean (Q lam ω) - (lam : ℝ) • ecmMeanUnit p))
      atTop Z P P' := by
  let X : (lam : ℝ≥0) → Ω lam → EuclideanSpace ℝ (ECMIndex m) := fun lam ω ↦
    (Real.sqrt (lam : ℝ))⁻¹ • (multinomialToEuclidean (Q lam ω) - (lam : ℝ) • ecmMeanUnit p)
  have hX (lam : ℝ≥0) : AEMeasurable (X lam) (P lam) :=
    (show Measurable fun q ↦ (Real.sqrt (lam : ℝ))⁻¹ •
      (multinomialToEuclidean q - (lam : ℝ) • ecmMeanUnit p) by fun_prop).comp_aemeasurable
      (hQ lam).aemeasurable
  refine (tendstoInDistribution_iff_forall_seq_tendsto hX hZ.aemeasurable).2 fun lam hlam ↦
    TendstoInDistribution.of_tendsto_charFun (fun j ↦ hX (lam j)) hZ.aemeasurable fun ξ ↦ ?_
  have hZ_cf : charFun (P'.map Z) ξ =
      Complex.exp (-((ξ.ofLp ⬝ᵥ (ecmPoissonCovUnit p).mulVec ξ.ofLp : ℝ) : ℂ) / 2) := by
    rw [hZ.map_eq, charFun_multivariateGaussian (posSemidef_ecmPoissonCovUnit p) ξ]; simp [neg_div]
  have hmean : ⟪ecmMeanUnit p, ξ⟫ =
      ∑ w : FullPath m, (p.weights w : ℝ) * ∑ k : Fin n, ξ ⟨k, w k⟩ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ecmMeanUnit_apply,
      Fintype.sum_sigma, oneTimeProb_weights, NNReal.coe_sum, Finset.sum_filter,
      apply_ite NNReal.toReal, NNReal.coe_zero, Finset.mul_sum]
    have h1 (k : Fin n) : ∑ l : Fin (m k), ∑ w : FullPath m,
        ξ ⟨k, l⟩ * (if w k = l then (p.weights w : ℝ) else 0) =
        ∑ w : FullPath m, (p.weights w : ℝ) * ξ ⟨k, w k⟩ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_eq_single (w k) (fun l _ hl ↦ by simp [Ne.symm hl])
        (fun hk ↦ absurd (Finset.mem_univ _) hk)]
      simp [mul_comm]
    rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_comm]
  let A : ℕ → ℂ := fun j ↦ (lam j : ℂ) * ∑ w : FullPath m, (p.weights w : ℂ) *
    (Complex.exp (Complex.I * ((Real.sqrt (lam j : ℝ))⁻¹ : ℂ) * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ)) -
      1 - Complex.I * ((Real.sqrt (lam j : ℝ))⁻¹ : ℂ) * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))
  have hcf_eq (j : ℕ) : charFun ((P (lam j)).map (X (lam j))) ξ = Complex.exp (A j) := by
    let r : ℝ := (Real.sqrt (lam j : ℝ))⁻¹
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (ECMIndex m) ↦
        x + (-((lam j : ℝ) • ecmMeanUnit p))) := measurable_id.add measurable_const
    have hmap : (P (lam j)).map (X (lam j)) =
        (((ecmPoissonMeasure (lam j) p).map multinomialToEuclidean).map
          (fun x ↦ x + (-((lam j : ℝ) • ecmMeanUnit p)))).map (fun x ↦ r • x) := by
      rw [Measure.map_map (measurable_const_smul r) hm1,
        Measure.map_map ((measurable_const_smul r).comp hm1) measurable_multinomialToEuclidean,
        ← (hQ (lam j)).map_eq, AEMeasurable.map_map_of_aemeasurable
          (((measurable_const_smul r).comp hm1).comp measurable_multinomialToEuclidean).aemeasurable
          (hQ (lam j)).aemeasurable]; rfl
    rw [hmap, charFun_map_smul, charFun_map_add_const, charFun_ecmPoissonMeasure, ← Complex.exp_add]
    congr 1; dsimp only [A]
    have hsum1 : ∑ w : FullPath m, (p.weights w : ℂ) = 1 := by exact_mod_cast p.sum_coe_weights
    have hmeanC : (⟪-((lam j : ℝ) • ecmMeanUnit p), r • ξ⟫ : ℂ) * Complex.I =
        -((lam j : ℂ) * ∑ w : FullPath m, (p.weights w : ℂ) *
          (Complex.I * (r : ℂ) * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ))) := by
      rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right, hmean]
      push_cast; simp_rw [Finset.mul_sum]; rw [neg_mul, Finset.sum_mul]
      refine congr_arg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_)
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have harg (w : FullPath m) : Complex.I * ∑ k : Fin n, (((r • ξ) ⟨k, w k⟩ : ℝ) : ℂ) =
        Complex.I * (r : ℂ) * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ) := by
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; rw [← Finset.mul_sum]; ring
    rw [hmeanC, ← hsum1]; simp_rw [harg]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hsum1]; simp [r]; ring
  let qf : ℝ := ξ.ofLp ⬝ᵥ (ecmPoissonCovUnit p).mulVec ξ.ofLp
  have hA_tendsto : Tendsto A atTop (𝓝 (-(qf : ℂ) / 2)) := by
    let B : ℝ := ∑ w : FullPath m, (p.weights w : ℝ) * |∑ k : Fin n, ξ ⟨k, w k⟩| ^ 3 / 6
    have hlam_real : Tendsto (fun j ↦ (lam j : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦
        let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hlam b.toNNReal
        ⟨N, fun j hj ↦ Real.le_coe_toNNReal _ |>.trans (NNReal.coe_le_coe.2 (hN j hj))⟩
    have hinv_sqrt : Tendsto (fun j ↦ (Real.sqrt (lam j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlam_real)
    have hbound : ∀ᶠ j in atTop, ‖A j - (-(qf : ℂ) / 2)‖ ≤ (Real.sqrt (lam j : ℝ))⁻¹ * B := by
      filter_upwards [hlam_real.eventually_gt_atTop 0] with j hlam_pos
      let r : ℝ := (Real.sqrt (lam j : ℝ))⁻¹
      have hr_nonneg : 0 ≤ r := inv_nonneg.2 (Real.sqrt_nonneg _)
      have hr_sq : (lam j : ℝ) * r ^ 2 = 1 := by
        dsimp only [r]; rw [inv_pow, Real.sq_sqrt hlam_pos.le, mul_inv_cancel₀ hlam_pos.ne']
      have hqf_eq : (-(qf : ℂ) / 2) = (lam j : ℂ) * ∑ w : FullPath m, (p.weights w : ℂ) *
          (-((r : ℂ) * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ)) ^ 2 / 2) := by
        have hqfR : qf = (lam j : ℝ) * ∑ w : FullPath m, (p.weights w : ℝ) *
            (r * ∑ k : Fin n, ξ ⟨k, w k⟩) ^ 2 := by
          dsimp only [qf]; rw [quadForm_ecmPoissonCovUnit]
          simp_rw [show ∀ w : FullPath m, (p.weights w : ℝ) * (r * ∑ k : Fin n, ξ ⟨k, w k⟩) ^ 2 =
            r ^ 2 * ((p.weights w : ℝ) * (∑ k : Fin n, ξ ⟨k, w k⟩) ^ 2) from fun _ ↦ by ring,
            ← Finset.mul_sum]
          rw [← mul_assoc, hr_sq, one_mul]
        rw [hqfR]; push_cast
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hqf_eq]; dsimp only [A]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
        ← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hlam_pos.le).trans ?_
      have hterm (w : FullPath m) : ‖(p.weights w : ℂ) *
            (Complex.exp (Complex.I * ((Real.sqrt (lam j : ℝ))⁻¹ : ℂ) *
              ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ)) - 1 -
              Complex.I * ((Real.sqrt (lam j : ℝ))⁻¹ : ℂ) * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ)) -
            (p.weights w : ℂ) * (-((r : ℂ) * ∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ)) ^ 2 / 2)‖ ≤
          (p.weights w : ℝ) * (r ^ 3 * |∑ k : Fin n, ξ ⟨k, w k⟩| ^ 3 / 6) := by
        let s : ℝ := ∑ k : Fin n, ξ ⟨k, w k⟩
        have hs : (∑ k : Fin n, (ξ ⟨k, w k⟩ : ℂ)) = (s : ℂ) := by dsimp only [s]; push_cast; rfl
        have hexp : Complex.I * ((Real.sqrt (lam j : ℝ))⁻¹ : ℂ) * (s : ℂ) =
            ((r * s : ℝ) : ℂ) * Complex.I := by
          dsimp only [r]; push_cast; ring
        rw [hs, hexp, show (p.weights w : ℂ) * (Complex.exp (((r * s : ℝ) : ℂ) * Complex.I) - 1 -
                ((r * s : ℝ) : ℂ) * Complex.I) -
              (p.weights w : ℂ) * (-((r : ℂ) * (s : ℂ)) ^ 2 / 2) =
            (p.weights w : ℂ) * (Complex.exp (((r * s : ℝ) : ℂ) * Complex.I) -
              (1 + ((r * s : ℝ) : ℂ) * Complex.I - ((r * s : ℝ) : ℂ) ^ 2 / 2)) from by
          push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.weights w).coe_nonneg]
        refine mul_le_mul_of_nonneg_left ((norm_exp_mul_I_sub_quadratic_le_cube (r * s)).trans_eq
          (by rw [abs_mul, abs_of_nonneg hr_nonneg, mul_pow])) (p.weights w).coe_nonneg
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hterm w)
        hlam_pos.le).trans_eq ?_
      have hpow3 : (lam j : ℝ) * r ^ 3 = r := by rw [pow_succ, ← mul_assoc, hr_sq, one_mul]
      dsimp only [B]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by
        calc (lam j : ℝ) * ((p.weights w : ℝ) * (r ^ 3 * |∑ k : Fin n, ξ ⟨k, w k⟩| ^ 3 / 6))
            = ((lam j : ℝ) * r ^ 3) *
                ((p.weights w : ℝ) * |∑ k : Fin n, ξ ⟨k, w k⟩| ^ 3 / 6) := by ring
          _ = r * ((p.weights w : ℝ) * |∑ k : Fin n, ξ ⟨k, w k⟩| ^ 3 / 6) := by rw [hpow3]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa using hinv_sqrt.mul_const B)
  rw [hZ_cf]; simp_rw [hcf_eq]
  exact Complex.continuous_exp.continuousAt.tendsto.comp hA_tendsto

/-- Non-redundant informative index space for fixed-size ECM counts (`∑ k, (m k - 1)` coordinates),
retaining the first `m k - 1` categories at every time step `k`. -/
abbrev ReducedECMIndex {n : ℕ} (m : Fin n → ℕ) : Type := Σ k : Fin n, Fin (m k - 1)

/-- Projection of a full ECM count arrangement `q` onto the non-redundant informative coordinates
`ReducedECMIndex m`. -/
def reduceECMCounts {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) : ReducedECMIndex m → ℕ :=
  fun i ↦ q ⟨i.1, initCategory i.2⟩

/-- Evaluation of `reduceECMCounts`. -/
@[simp]
theorem reduceECMCounts_apply {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ)
    (i : ReducedECMIndex m) : reduceECMCounts q i = q ⟨i.1, initCategory i.2⟩ := by rfl

/-- Defining equation for `reduceECMCounts`. -/
theorem reduceECMCounts_def {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) :
    reduceECMCounts q = fun i ↦ q ⟨i.1, initCategory i.2⟩ := by rfl

/-- Projecting onto `ReducedECMIndex m` is measurable. -/
@[fun_prop]
theorem measurable_reduceECMCounts {n : ℕ} {m : Fin n → ℕ} :
    Measurable (reduceECMCounts (n := n) (m := m)) := measurable_of_countable _

/-- Maximal non-redundant informative index space for ECM-Poisson counts: keeps all `m 0`
categories at `k = 0` (whose sum identifies the unknown sample size `N`) and the first `m k - 1`
categories at every subsequent time step `k > 0`. -/
abbrev PoissonECMIndex {n : ℕ} (m : Fin n → ℕ) : Type :=
  {i : ECMIndex m // i.1.1 = 0 ∨ i.2.1 + 1 < m i.1}

/-- Projection of a full ECM count arrangement `q` onto the maximal non-redundant ECM-Poisson
coordinate chart `PoissonECMIndex m`. -/
def poissonECMCounts {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) : PoissonECMIndex m → ℕ :=
  fun i ↦ q i.1

/-- Evaluation of `poissonECMCounts`. -/
@[simp]
theorem poissonECMCounts_apply {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ)
    (i : PoissonECMIndex m) : poissonECMCounts q i = q i.1 := by rfl

/-- Defining equation for `poissonECMCounts`. -/
theorem poissonECMCounts_def {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) :
    poissonECMCounts q = fun i ↦ q i.1 := by rfl

/-- Projecting onto `PoissonECMIndex m` is measurable. -/
@[fun_prop]
theorem measurable_poissonECMCounts {n : ℕ} {m : Fin n → ℕ} :
    Measurable (poissonECMCounts (n := n) (m := m)) := measurable_of_countable _

/-- Unit-size Euclidean mean vector on the non-redundant coordinate space `ReducedECMIndex m`. -/
def ecmReducedMeanUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    EuclideanSpace ℝ (ReducedECMIndex m) :=
  WithLp.toLp 2 fun i ↦ ((oneTimeProb p i.1).weights (initCategory i.2) : ℝ)

/-- Defining equation for `ecmReducedMeanUnit`. -/
theorem ecmReducedMeanUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmReducedMeanUnit p =
      WithLp.toLp 2 fun i ↦ ((oneTimeProb p i.1).weights (initCategory i.2) : ℝ) := by rfl

/-- Entry `i = ⟨k, l⟩` of `ecmReducedMeanUnit p`. -/
@[simp]
theorem ecmReducedMeanUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i : ReducedECMIndex m) :
    ecmReducedMeanUnit p i = ((oneTimeProb p i.1).weights (initCategory i.2) : ℝ) := by rfl

/-- Unit-size covariance matrix on `ReducedECMIndex m` for the fixed-size ECM distribution. -/
def ecmReducedCovUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    Matrix (ReducedECMIndex m) (ReducedECMIndex m) ℝ :=
  (ecmCovUnit p).submatrix (fun i ↦ ⟨i.1, initCategory i.2⟩) (fun i ↦ ⟨i.1, initCategory i.2⟩)

/-- Defining equation for `ecmReducedCovUnit`. -/
theorem ecmReducedCovUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmReducedCovUnit p = (ecmCovUnit p).submatrix
      (fun i ↦ ⟨i.1, initCategory i.2⟩) (fun i ↦ ⟨i.1, initCategory i.2⟩) := by rfl

/-- Explicit `(i, j)` entry of `ecmReducedCovUnit p`. -/
theorem ecmReducedCovUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i j : ReducedECMIndex m) :
    ecmReducedCovUnit p i j =
      if i.1 = j.1 then
        (if i.2.1 = j.2.1 then ((oneTimeProb p i.1).weights (initCategory i.2) : ℝ) else 0) -
          ((oneTimeProb p i.1).weights (initCategory i.2) : ℝ) *
            ((oneTimeProb p j.1).weights (initCategory j.2) : ℝ)
      else
        ((twoTimeProb p i.1 j.1).weights (initCategory i.2, initCategory j.2) : ℝ) -
          ((oneTimeProb p i.1).weights (initCategory i.2) : ℝ) *
            ((oneTimeProb p j.1).weights (initCategory j.2) : ℝ) := by
  simpa only [ecmReducedCovUnit_def, Matrix.submatrix_apply, coe_initCategory] using
    ecmCovUnit_apply p ⟨i.1, initCategory i.2⟩ ⟨j.1, initCategory j.2⟩

/-- `ecmReducedCovUnit p` is symmetric positive semidefinite. -/
theorem posSemidef_ecmReducedCovUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    (ecmReducedCovUnit p).PosSemidef := (posSemidef_ecmCovUnit p).submatrix _

/-- Unit-rate Euclidean mean vector on the maximal non-redundant ECM-Poisson chart
`PoissonECMIndex m`. -/
def ecmPoissonInfoMeanUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    EuclideanSpace ℝ (PoissonECMIndex m) :=
  WithLp.toLp 2 fun i ↦ ((oneTimeProb p i.1.1).weights i.1.2 : ℝ)

/-- Defining equation for `ecmPoissonInfoMeanUnit`. -/
theorem ecmPoissonInfoMeanUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonInfoMeanUnit p =
      WithLp.toLp 2 fun i ↦ ((oneTimeProb p i.1.1).weights i.1.2 : ℝ) := by rfl

/-- Entry `i` of `ecmPoissonInfoMeanUnit p`. -/
@[simp]
theorem ecmPoissonInfoMeanUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i : PoissonECMIndex m) :
    ecmPoissonInfoMeanUnit p i = ((oneTimeProb p i.1.1).weights i.1.2 : ℝ) := by rfl

/-- Unit-rate covariance matrix on the maximal non-redundant ECM-Poisson chart `PoissonECMIndex m`.
-/
def ecmPoissonInfoCovUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    Matrix (PoissonECMIndex m) (PoissonECMIndex m) ℝ :=
  (ecmPoissonCovUnit p).submatrix Subtype.val Subtype.val

/-- Defining equation for `ecmPoissonInfoCovUnit`. -/
theorem ecmPoissonInfoCovUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonInfoCovUnit p = (ecmPoissonCovUnit p).submatrix Subtype.val Subtype.val := by rfl

/-- Explicit `(i, j)` entry of `ecmPoissonInfoCovUnit p`. -/
theorem ecmPoissonInfoCovUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i j : PoissonECMIndex m) :
    ecmPoissonInfoCovUnit p i j =
      if i.1.1 = j.1.1 then
        if i.1.2.1 = j.1.2.1 then ((oneTimeProb p i.1.1).weights i.1.2 : ℝ) else 0
      else ((twoTimeProb p i.1.1 j.1.1).weights (i.1.2, j.1.2) : ℝ) :=
  ecmPoissonCovUnit_apply p i.1 j.1

/-- `ecmPoissonInfoCovUnit p` is symmetric positive semidefinite. -/
theorem posSemidef_ecmPoissonInfoCovUnit {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) : (ecmPoissonInfoCovUnit p).PosSemidef :=
  (posSemidef_ecmPoissonCovUnit p).submatrix _

/-- Unit-rate ECM-Poisson covariance matrix on `ReducedECMIndex m` (for partially observed
settings omitting the final category at every time). -/
def ecmPoissonReducedCovUnit {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    Matrix (ReducedECMIndex m) (ReducedECMIndex m) ℝ :=
  (ecmPoissonCovUnit p).submatrix
    (fun i ↦ ⟨i.1, initCategory i.2⟩) (fun i ↦ ⟨i.1, initCategory i.2⟩)

/-- Defining equation for `ecmPoissonReducedCovUnit`. -/
theorem ecmPoissonReducedCovUnit_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonReducedCovUnit p = (ecmPoissonCovUnit p).submatrix
      (fun i ↦ ⟨i.1, initCategory i.2⟩) (fun i ↦ ⟨i.1, initCategory i.2⟩) := by rfl

/-- Explicit `(i, j)` entry of `ecmPoissonReducedCovUnit p`. -/
theorem ecmPoissonReducedCovUnit_apply {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (i j : ReducedECMIndex m) :
    ecmPoissonReducedCovUnit p i j =
      if i.1 = j.1 then
        if i.2.1 = j.2.1 then ((oneTimeProb p i.1).weights (initCategory i.2) : ℝ) else 0
      else ((twoTimeProb p i.1 j.1).weights (initCategory i.2, initCategory j.2) : ℝ) := by
  simpa only [ecmPoissonReducedCovUnit_def, Matrix.submatrix_apply, coe_initCategory] using
    ecmPoissonCovUnit_apply p ⟨i.1, initCategory i.2⟩ ⟨j.1, initCategory j.2⟩

/-- `ecmPoissonReducedCovUnit p` is symmetric positive semidefinite. -/
theorem posSemidef_ecmPoissonReducedCovUnit {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) : (ecmPoissonReducedCovUnit p).PosSemidef :=
  (posSemidef_ecmPoissonCovUnit p).submatrix _

private theorem integral_map_multinomialToEuclidean_sub {n : ℕ} {m : Fin n → ℕ} {α : Type*}
    [Fintype α] {μ : Measure (ECMIndex m → ℕ)} [IsFiniteMeasure μ]
    (hμ : ∀ i : ECMIndex m, MemLp (fun q : ECMIndex m → ℕ ↦ (q i : ℝ)) 2 μ)
    {e : α → ECMIndex m} {mean : EuclideanSpace ℝ α}
    (hmean : ∀ a : α, mean a = ∫ q, (q (e a) : ℝ) ∂μ) :
    mean = ∫ x, x ∂μ.map (multinomialToEuclidean ∘ fun q a ↦ q (e a)) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ α ↦ x)
      (μ.map (multinomialToEuclidean ∘ fun q a ↦ q (e a))) := by
    rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    refine MemLp.integrable one_le_two <|
      (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).2 ?_
    refine (integrable_finsetSum Finset.univ fun a _ ↦ (hμ (e a)).integrable_sq).congr
      (Filter.Eventually.of_forall fun q ↦ ?_)
    change _ = ‖multinomialToEuclidean (fun a : α ↦ q (e a))‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [multinomialToEuclidean_apply, Real.norm_eq_abs, sq_abs]
  ext a
  rw [eval_integral_piLp (fun b ↦ hint.eval_piLp b) a,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop), hmean a]
  simp [multinomialToEuclidean_apply]

private theorem covMatrix_gaussian_sub {n : ℕ} {m : Fin n → ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {μ : Measure (ECMIndex m → ℕ)} {e : α → ECMIndex m}
    {mean : EuclideanSpace ℝ α} {S : Matrix α α ℝ} (hS : S.PosSemidef)
    (hcov : S = (TauCeti.covMatrix (μ.map multinomialToEuclidean)).submatrix e e) :
    TauCeti.covMatrix (multivariateGaussian mean S) =
      TauCeti.covMatrix (μ.map (multinomialToEuclidean ∘ fun q a ↦ q (e a))) := by
  rw [covMatrix_multivariateGaussian _ hS, hcov]; ext a b
  have hm : Measurable (fun q : ECMIndex m → ℕ ↦ multinomialToEuclidean fun x ↦ q (e x)) :=
    measurable_of_countable _
  change _ = TauCeti.covMatrix (μ.map (fun q ↦ multinomialToEuclidean fun x ↦ q (e x))) a b
  rw [TauCeti.covMatrix_apply, Matrix.submatrix_apply, TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) measurable_multinomialToEuclidean.aemeasurable,
    covariance_map (by fun_prop) (by fun_prop) hm.aemeasurable]
  simp [Function.comp_def, multinomialToEuclidean_apply]

/-- Exact full-space mean matching between the MGLE Gaussian law and `ecmMeasure N p`. -/
theorem integral_ecmGaussianApprox_eq_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ x, x ∂multivariateGaussian ((N : ℝ) • ecmMeanUnit p) ((N : ℝ) • ecmCovUnit p) =
      ∫ x, x ∂(ecmMeasure N p).map multinomialToEuclidean := by
  rw [integral_id_multivariateGaussian, integral_map_ecmMeasure_eq_smul_ecmMeanUnit]

/-- Exact full-space covariance-matrix matching between the MGLE Gaussian law and
`ecmMeasure N p`. -/
theorem covMatrix_ecmGaussianApprox_eq_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    TauCeti.covMatrix (multivariateGaussian ((N : ℝ) • ecmMeanUnit p) ((N : ℝ) • ecmCovUnit p)) =
      TauCeti.covMatrix ((ecmMeasure N p).map multinomialToEuclidean) := by
  rw [covMatrix_multivariateGaussian _ ((posSemidef_ecmCovUnit p).smul (Nat.cast_nonneg N)),
    covMatrix_map_ecmMeasure N p, ecmCovUnit_def]

/-- Exact full-space mean matching between the MGLE Gaussian law and `ecmPoissonMeasure lam p`. -/
theorem integral_ecmPoissonGaussianApprox_eq_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ}
    (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ x, x ∂multivariateGaussian ((lam : ℝ) • ecmMeanUnit p)
        ((lam : ℝ) • ecmPoissonCovUnit p) =
      ∫ x, x ∂(ecmPoissonMeasure lam p).map multinomialToEuclidean := by
  rw [integral_id_multivariateGaussian, integral_map_ecmPoissonMeasure_eq_smul_ecmMeanUnit]

/-- Exact full-space covariance-matrix matching between the MGLE Gaussian law and
`ecmPoissonMeasure lam p`. -/
theorem covMatrix_ecmPoissonGaussianApprox_eq_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ}
    (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    TauCeti.covMatrix (multivariateGaussian ((lam : ℝ) • ecmMeanUnit p)
        ((lam : ℝ) • ecmPoissonCovUnit p)) =
      TauCeti.covMatrix ((ecmPoissonMeasure lam p).map multinomialToEuclidean) := by
  rw [covMatrix_multivariateGaussian _ ((posSemidef_ecmPoissonCovUnit p).smul lam.coe_nonneg),
    covMatrix_map_ecmPoissonMeasure lam p, ecmPoissonCovUnit_def]

/-- MGLE Gaussian pseudo-likelihood for fixed-size ECM, evaluated on the `∑ k, (m k - 1)`
non-redundant informative count coordinates `reduceECMCounts q : ReducedECMIndex m → ℕ`. -/
def ecmGaussianPseudoLikelihood {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) : ℝ :=
  multivariateGaussianPDFReal ((N : ℝ) • ecmReducedMeanUnit p) ((N : ℝ) • ecmReducedCovUnit p)
    (multinomialToEuclidean (reduceECMCounts q))

/-- Defining equation for `ecmGaussianPseudoLikelihood`. -/
theorem ecmGaussianPseudoLikelihood_def {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) : ecmGaussianPseudoLikelihood N p = fun q ↦
      multivariateGaussianPDFReal ((N : ℝ) • ecmReducedMeanUnit p) ((N : ℝ) • ecmReducedCovUnit p)
        (multinomialToEuclidean (reduceECMCounts q)) := by rfl

/-- Evaluation of `ecmGaussianPseudoLikelihood`. -/
@[simp]
theorem ecmGaussianPseudoLikelihood_apply {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) :
    ecmGaussianPseudoLikelihood N p q = multivariateGaussianPDFReal
      ((N : ℝ) • ecmReducedMeanUnit p) ((N : ℝ) • ecmReducedCovUnit p)
      (multinomialToEuclidean (reduceECMCounts q)) := by rfl

/-- Exact mean matching on `ReducedECMIndex m` between fixed-size MGLE and `reduceECMCounts ∘ Q`.
-/
theorem integral_ecmReducedGaussianApprox_eq_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ x, x ∂multivariateGaussian ((N : ℝ) • ecmReducedMeanUnit p)
        ((N : ℝ) • ecmReducedCovUnit p) =
      ∫ x, x ∂(ecmMeasure N p).map (multinomialToEuclidean ∘ reduceECMCounts) := by
  rw [integral_id_multivariateGaussian]
  exact integral_map_multinomialToEuclidean_sub (memLp_eval_ecmMeasure N p) fun i ↦ by
    simp [integral_ecmMeasure]

/-- Exact covariance matching on `ReducedECMIndex m` between fixed-size MGLE and
`reduceECMCounts ∘ Q`. -/
theorem covMatrix_ecmReducedGaussianApprox_eq_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    TauCeti.covMatrix (multivariateGaussian ((N : ℝ) • ecmReducedMeanUnit p)
        ((N : ℝ) • ecmReducedCovUnit p)) =
      TauCeti.covMatrix ((ecmMeasure N p).map (multinomialToEuclidean ∘ reduceECMCounts)) := by
  refine covMatrix_gaussian_sub ((posSemidef_ecmReducedCovUnit p).smul (Nat.cast_nonneg N)) ?_
  ext i j; simp [ecmReducedCovUnit, covMatrix_map_ecmMeasure N p, ecmCovUnit_def]

/-- MGLE Gaussian pseudo-likelihood for ECM-Poisson on the maximal non-redundant chart
`PoissonECMIndex m` (dimension `m 0 + ∑_{k > 0} (m k - 1)`). -/
def ecmPoissonGaussianPseudoLikelihood {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) : ℝ :=
  multivariateGaussianPDFReal ((lam : ℝ) • ecmPoissonInfoMeanUnit p)
    ((lam : ℝ) • ecmPoissonInfoCovUnit p) (multinomialToEuclidean (poissonECMCounts q))

/-- Defining equation for `ecmPoissonGaussianPseudoLikelihood`. -/
theorem ecmPoissonGaussianPseudoLikelihood_def {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) : ecmPoissonGaussianPseudoLikelihood lam p = fun q ↦
      multivariateGaussianPDFReal ((lam : ℝ) • ecmPoissonInfoMeanUnit p)
        ((lam : ℝ) • ecmPoissonInfoCovUnit p) (multinomialToEuclidean (poissonECMCounts q)) := by
  rfl

/-- Evaluation of `ecmPoissonGaussianPseudoLikelihood`. -/
@[simp]
theorem ecmPoissonGaussianPseudoLikelihood_apply {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) :
    ecmPoissonGaussianPseudoLikelihood lam p q = multivariateGaussianPDFReal
      ((lam : ℝ) • ecmPoissonInfoMeanUnit p) ((lam : ℝ) • ecmPoissonInfoCovUnit p)
      (multinomialToEuclidean (poissonECMCounts q)) := by rfl

/-- Exact mean matching on `PoissonECMIndex m` between ECM-Poisson MGLE and
`poissonECMCounts ∘ Q`. -/
theorem integral_ecmPoissonInfoGaussianApprox_eq_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ}
    (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ x, x ∂multivariateGaussian ((lam : ℝ) • ecmPoissonInfoMeanUnit p)
        ((lam : ℝ) • ecmPoissonInfoCovUnit p) =
      ∫ x, x ∂(ecmPoissonMeasure lam p).map (multinomialToEuclidean ∘ poissonECMCounts) := by
  rw [integral_id_multivariateGaussian]
  exact integral_map_multinomialToEuclidean_sub (memLp_eval_ecmPoissonMeasure lam p) fun i ↦ by
    simp [integral_ecmPoissonMeasure]

/-- Exact covariance matching on `PoissonECMIndex m` between ECM-Poisson MGLE and
`poissonECMCounts ∘ Q`. -/
theorem covMatrix_ecmPoissonInfoGaussianApprox_eq_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ}
    (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    TauCeti.covMatrix (multivariateGaussian ((lam : ℝ) • ecmPoissonInfoMeanUnit p)
        ((lam : ℝ) • ecmPoissonInfoCovUnit p)) =
      TauCeti.covMatrix
        ((ecmPoissonMeasure lam p).map (multinomialToEuclidean ∘ poissonECMCounts)) := by
  refine covMatrix_gaussian_sub ((posSemidef_ecmPoissonInfoCovUnit p).smul lam.coe_nonneg) ?_
  ext i j
  simp [ecmPoissonInfoCovUnit, covMatrix_map_ecmPoissonMeasure lam p, ecmPoissonCovUnit_def]

/-- Partially-observed MGLE Gaussian pseudo-likelihood for ECM-Poisson on `ReducedECMIndex m`. -/
def ecmPoissonReducedGaussianPseudoLikelihood {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) : ℝ :=
  multivariateGaussianPDFReal ((lam : ℝ) • ecmReducedMeanUnit p)
    ((lam : ℝ) • ecmPoissonReducedCovUnit p) (multinomialToEuclidean (reduceECMCounts q))

/-- Defining equation for `ecmPoissonReducedGaussianPseudoLikelihood`. -/
theorem ecmPoissonReducedGaussianPseudoLikelihood_def {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonReducedGaussianPseudoLikelihood lam p = fun q ↦
      multivariateGaussianPDFReal ((lam : ℝ) • ecmReducedMeanUnit p)
        ((lam : ℝ) • ecmPoissonReducedCovUnit p)
        (multinomialToEuclidean (reduceECMCounts q)) := by rfl

/-- Evaluation of `ecmPoissonReducedGaussianPseudoLikelihood`. -/
@[simp]
theorem ecmPoissonReducedGaussianPseudoLikelihood_apply {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) :
    ecmPoissonReducedGaussianPseudoLikelihood lam p q = multivariateGaussianPDFReal
      ((lam : ℝ) • ecmReducedMeanUnit p) ((lam : ℝ) • ecmPoissonReducedCovUnit p)
      (multinomialToEuclidean (reduceECMCounts q)) := by rfl

/-- Exact mean matching on `ReducedECMIndex m` between reduced ECM-Poisson MGLE and
`reduceECMCounts ∘ Q`. -/
theorem integral_ecmPoissonReducedGaussianApprox_eq_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ}
    (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    ∫ x, x ∂multivariateGaussian ((lam : ℝ) • ecmReducedMeanUnit p)
        ((lam : ℝ) • ecmPoissonReducedCovUnit p) =
      ∫ x, x ∂(ecmPoissonMeasure lam p).map (multinomialToEuclidean ∘ reduceECMCounts) := by
  rw [integral_id_multivariateGaussian]
  exact integral_map_multinomialToEuclidean_sub (memLp_eval_ecmPoissonMeasure lam p) fun i ↦ by
    simp [integral_ecmPoissonMeasure]

/-- Exact covariance matching on `ReducedECMIndex m` between reduced ECM-Poisson MGLE and
`reduceECMCounts ∘ Q`. -/
theorem covMatrix_ecmPoissonReducedGaussianApprox_eq_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ}
    (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    TauCeti.covMatrix (multivariateGaussian ((lam : ℝ) • ecmReducedMeanUnit p)
        ((lam : ℝ) • ecmPoissonReducedCovUnit p)) =
      TauCeti.covMatrix
        ((ecmPoissonMeasure lam p).map (multinomialToEuclidean ∘ reduceECMCounts)) := by
  refine covMatrix_gaussian_sub ((posSemidef_ecmPoissonReducedCovUnit p).smul lam.coe_nonneg) ?_
  ext i j
  simp [ecmPoissonReducedCovUnit, covMatrix_map_ecmPoissonMeasure lam p, ecmPoissonCovUnit_def]

private def twoByTwoPathEquiv : FullPath (![2, 2] : Fin 2 → ℕ) ≃ Fin 2 × Fin 2 where
  toFun w := (⟨(w 0).1, (w 0).2⟩, ⟨(w 1).1, (w 1).2⟩)
  invFun a k := ⟨if k = 0 then a.1.1 else a.2.1, by fin_cases k <;> [exact a.1.2; exact a.2.2]⟩
  left_inv w := funext fun k ↦ Fin.ext (by fin_cases k <;> rfl)
  right_inv a := by ext <;> rfl

/-- Concrete two-time non-degeneracy witness (`n = 2`, `m = ![2, 2]`, `N = 4`, `lam = 3`): on
a correlated symmetric transition simplex `(3/8, 1/8, 1/8, 3/8)` and consistent count table `q`,
the reduced fixed-size covariance determinant `(ecmReducedCovUnit p).det`, the MGLE fixed-size
pseudo-likelihood `ecmGaussianPseudoLikelihood 4 p q`, the maximal non-redundant ECM-Poisson
covariance determinant `(ecmPoissonInfoCovUnit p).det`, and
`ecmPoissonGaussianPseudoLikelihood 3 p q` are all strictly positive. -/
theorem ecmPseudoLikelihood_twoTime_nondegenerate_witness :
    let m : Fin 2 → ℕ := ![2, 2]
    let p : StdSimplex ℝ≥0 (FullPath m) :=
      { weights := Finsupp.equivFunOnFinite.symm fun w ↦
          if (w 0 : ℕ) = (w 1 : ℕ) then (3 : ℝ≥0) / 8 else (1 : ℝ≥0) / 8
        nonneg := fun _ ↦ by simp only [Finsupp.coe_equivFunOnFinite_symm]; split_ifs <;> norm_num
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_equiv twoByTwoPathEquiv _
            (fun a : Fin 2 × Fin 2 ↦ if a.1.1 = a.2.1 then (3 : ℝ≥0) / 8 else 1 / 8)
            fun w ↦ by simp [twoByTwoPathEquiv]]
          norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] }
    let q : ECMIndex m → ℕ := fun _ ↦ 2
    0 < (ecmReducedCovUnit p).det ∧ 0 < ecmGaussianPseudoLikelihood 4 p q ∧
      0 < (ecmPoissonInfoCovUnit p).det ∧ 0 < ecmPoissonGaussianPseudoLikelihood 3 p q := by
  intro m p q
  have h2_01 (l : Fin (m 0)) (l' : Fin (m 1)) :
      ((twoTimeProb p 0 1).weights (l, l') : ℝ) = if l.1 = l'.1 then 3 / 8 else 1 / 8 := by
    rw [twoTimeProb_weights, NNReal.coe_sum, Finset.sum_filter]
    let w₀ : FullPath m := twoByTwoPathEquiv.symm (⟨l.1, l.2⟩, ⟨l'.1, l'.2⟩)
    rw [Finset.sum_eq_single w₀]
    · simp only [show w₀ 0 = l ∧ w₀ 1 = l' from ⟨Fin.ext rfl, Fin.ext rfl⟩, and_self,
        ↓reduceIte, p, Finsupp.coe_equivFunOnFinite_symm]
      split_ifs <;> norm_num
    · intro w _ hw
      simp [show ¬(w 0 = l ∧ w 1 = l') from fun ⟨h0, h1⟩ ↦
        hw (funext fun k ↦ by fin_cases k <;> [exact h0; exact h1])]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1_0 (l : Fin (m 0)) : ((oneTimeProb p 0).weights l : ℝ) = 1 / 2 := by
    have hs := congr_arg NNReal.toReal (sum_snd_twoTimeProb_weights p 0 1 l)
    rw [NNReal.coe_sum] at hs
    rw [← hs, Fintype.sum_equiv (finCongr rfl : Fin (m 1) ≃ Fin 2) _
      (fun x : Fin 2 ↦ if l.1 = x.1 then (3 : ℝ) / 8 else 1 / 8) (fun x ↦ h2_01 l x),
      Fin.sum_univ_two]
    rcases (by have := l.2; simp [m] at this; omega : l.1 = 0 ∨ l.1 = 1) with ha | ha <;>
      simp [ha] <;> norm_num
  have h1_1 (l' : Fin (m 1)) : ((oneTimeProb p 1).weights l' : ℝ) = 1 / 2 := by
    have hs := congr_arg NNReal.toReal (sum_fst_twoTimeProb_weights p 0 1 l')
    rw [NNReal.coe_sum] at hs
    rw [← hs, Fintype.sum_equiv (finCongr rfl : Fin (m 0) ≃ Fin 2) _
      (fun x : Fin 2 ↦ if x.1 = l'.1 then (3 : ℝ) / 8 else 1 / 8) (fun x ↦ h2_01 x l'),
      Fin.sum_univ_two]
    rcases (by have := l'.2; simp [m] at this; omega : l'.1 = 0 ∨ l'.1 = 1) with hb | hb <;>
      simp [hb] <;> norm_num
  have h2_10 (l' : Fin (m 1)) (l : Fin (m 0)) :
      ((twoTimeProb p 1 0).weights (l', l) : ℝ) = if l'.1 = l.1 then 3 / 8 else 1 / 8 := by
    rw [twoTimeProb_weights_swap, h2_01]; by_cases h : l'.1 = l.1 <;> simp [h, eq_comm]
  let r0 : ReducedECMIndex m := ⟨0, ⟨0, by norm_num [m]⟩⟩
  let r1 : ReducedECMIndex m := ⟨1, ⟨0, by norm_num [m]⟩⟩
  let eRed : ReducedECMIndex m ≃ Fin 2 :=
    { toFun := fun i ↦ i.1, invFun := ![r0, r1]
      left_inv := fun ⟨k, l⟩ ↦ by
        fin_cases k <;> obtain rfl : l = ⟨0, by norm_num [m]⟩ :=
          Fin.ext (by have := l.2; simp [m] at this; omega) <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hdet_red : (ecmReducedCovUnit p).det = 3 / 64 := by
    rw [← Matrix.det_reindex_self eRed (ecmReducedCovUnit p), Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      show eRed.symm 0 = r0 from rfl, show eRed.symm 1 = r1 from rfl, ecmReducedCovUnit_apply]
    simp [r0, r1, h1_0, h1_1, h2_01, h2_10]; norm_num
  let i00 : PoissonECMIndex m := ⟨⟨0, ⟨0, by norm_num [m]⟩⟩, Or.inl rfl⟩
  let i01 : PoissonECMIndex m := ⟨⟨0, ⟨1, by norm_num [m]⟩⟩, Or.inl rfl⟩
  let i10 : PoissonECMIndex m := ⟨⟨1, ⟨0, by norm_num [m]⟩⟩, Or.inr (by norm_num [m])⟩
  let eInfo : PoissonECMIndex m ≃ Fin 3 :=
    { toFun := fun i ↦ if i.1.1 = 0 then if i.1.2.1 = 0 then 0 else 1 else 2
      invFun := ![i00, i01, i10]
      left_inv := by
        rintro ⟨⟨k, l⟩, hl⟩; fin_cases k
        · rcases (by have := l.2; simp [m] at this; omega : l.1 = 0 ∨ l.1 = 1) with h0 | h1
          · obtain rfl : l = ⟨0, by norm_num [m]⟩ := Fin.ext h0; rfl
          · obtain rfl : l = ⟨1, by norm_num [m]⟩ := Fin.ext h1; rfl
        · obtain rfl : l = ⟨0, by norm_num [m]⟩ := Fin.ext (by
            rcases hl with hk | hl'; · exfalso; simp at hk
            · simp [m] at hl'; omega)
          rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  have hdet_info : (ecmPoissonInfoCovUnit p).det = 3 / 64 := by
    rw [← Matrix.det_reindex_self eInfo (ecmPoissonInfoCovUnit p), Matrix.det_fin_three]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, show eInfo.symm 0 = i00 from rfl,
      show eInfo.symm 1 = i01 from rfl, show eInfo.symm 2 = i10 from rfl,
      ecmPoissonInfoCovUnit_apply]
    simp [i00, i01, i10, h1_0, h1_1, h2_01, h2_10]; norm_num
  refine ⟨by rw [hdet_red]; norm_num, ?_, by rw [hdet_info]; norm_num, ?_⟩
  · simpa [ecmGaussianPseudoLikelihood] using
      multivariateGaussianPDFReal_pos (by rw [Matrix.det_smul, hdet_red]; norm_num)
        ((4 : ℝ) • ecmReducedMeanUnit p) (multinomialToEuclidean (reduceECMCounts q))
  · simpa [ecmPoissonGaussianPseudoLikelihood] using
      multivariateGaussianPDFReal_pos (by rw [Matrix.det_smul, hdet_info]; norm_num)
        ((3 : ℝ) • ecmPoissonInfoMeanUnit p) (multinomialToEuclidean (poissonECMCounts q))

/-! ### 3. Cross-Time Bivariate Binomial Marginals of the ECM Distribution -/

/-- For any times `k, k'` and categories `l, l'`, the two-time joint probability and corresponding
one-time marginal probabilities form an admissible bivariate Bernoulli parameter triple. -/
theorem ecmIsBivariateBernoulliParam {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    IsBivariateBernoulliParam ((twoTimeProb p k k').weights (l, l'))
      ((oneTimeProb p k).weights l) ((oneTimeProb p k').weights l') :=
  isBivariateBernoulliParam_iff.mpr
    ⟨twoTimeProb_weights_le_left p k k' l l',
      twoTimeProb_weights_le_right p k k' l l',
      oneTimeProb_add_le_one_add_twoTimeProb p k k' l l'⟩

private def ecmPairFreq {n : ℕ} {m : Fin n → ℕ} (i j : ECMIndex m)
    (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (ECMIndex m) :=
  WithLp.toLp 2 fun x ↦ if x = i then ξ 0 else if x = j then ξ 1 else 0

private theorem charFun_pair_eq_charFun_ecmPairFreq {n : ℕ} {m : Fin n → ℕ}
    {μ : Measure (ECMIndex m → ℕ)} {i j : ECMIndex m} (hij : i ≠ j)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun ((μ.map fun r ↦ (r i, r j)).map (fun z ↦ multinomialToEuclidean ![z.1, z.2])) ξ =
      charFun (μ.map multinomialToEuclidean) (ecmPairFreq i j ξ) := by
  have hp : Measurable (fun r : ECMIndex m → ℕ ↦ (r i, r j)) := measurable_of_countable _
  have he : Measurable (fun z : ℕ × ℕ ↦ multinomialToEuclidean ![z.1, z.2]) :=
    measurable_of_countable _
  rw [Measure.map_map he hp, charFun_apply, charFun_apply,
    integral_map (he.comp hp).aemeasurable (by fun_prop),
    integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only [Function.comp_apply]; congr 2
  rw [real_inner_comm, inner_multinomialToEuclidean,
    real_inner_comm (ecmPairFreq i j ξ), inner_multinomialToEuclidean, Fin.sum_univ_two]
  classical
  rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
  · simp [Finset.sum_pair hij, ecmPairFreq, hij.symm]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    push Not at hx; simp [ecmPairFreq, hx.1, hx.2]

private theorem sum_fullPath_ecmPairFreq {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) {i j : ECMIndex m} (hij : i ≠ j)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∑ w : FullPath m,
        (p.weights w : ℂ) *
          Complex.exp (Complex.I * ∑ t : Fin n, (ecmPairFreq i j ξ ⟨t, w t⟩ : ℂ)) =
      (((∑ w with w i.1 = i.2 ∧ w j.1 = j.2, p.weights w : ℝ≥0) : ℂ) *
          Complex.exp (Complex.I * ((ξ 0 : ℂ) + (ξ 1 : ℂ))) +
        (((oneTimeProb p i.1).weights i.2 : ℂ) -
            ((∑ w with w i.1 = i.2 ∧ w j.1 = j.2, p.weights w : ℝ≥0) : ℂ)) *
          Complex.exp (Complex.I * (ξ 0 : ℂ)) +
        (((oneTimeProb p j.1).weights j.2 : ℂ) -
            ((∑ w with w i.1 = i.2 ∧ w j.1 = j.2, p.weights w : ℝ≥0) : ℂ)) *
          Complex.exp (Complex.I * (ξ 1 : ℂ)) +
        (1 - ((oneTimeProb p i.1).weights i.2 : ℂ) - ((oneTimeProb p j.1).weights j.2 : ℂ) +
          ((∑ w with w i.1 = i.2 ∧ w j.1 = j.2, p.weights w : ℝ≥0) : ℂ))) := by
  rcases i with ⟨k, l⟩; rcases j with ⟨k', l'⟩
  have hpath (w : FullPath m) :
      ∑ t : Fin n, (ecmPairFreq ⟨k, l⟩ ⟨k', l'⟩ ξ ⟨t, w t⟩ : ℂ) =
        (if w k = l then (ξ 0 : ℂ) else 0) + (if w k' = l' then (ξ 1 : ℂ) else 0) := by
    by_cases hk : k = k'
    · subst hk; have hll : l ≠ l' := fun h ↦ hij (congr_arg _ h)
      rw [Finset.sum_eq_single k]
      · by_cases h1 : w k = l
        · subst h1; simp [ecmPairFreq, hll]
        · by_cases h2 : w k = l'
          · subst h2; simp [ecmPairFreq, hll.symm]
          · simp [ecmPairFreq, h1, h2]
      · intro t _ ht; simp [ecmPairFreq, ht]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · classical
      rw [← Finset.sum_subset (s₁ := {k, k'}) (Finset.subset_univ _)]
      · by_cases hw : w k = l <;> by_cases hw' : w k' = l' <;>
          simp [Finset.sum_pair hk, ecmPairFreq, hk, Ne.symm hk, hw, hw']
      · intro t _ ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht; push Not at ht
        simp [ecmPairFreq, ht.1, ht.2]
  simp_rw [hpath]
  let u₀ : ℂ := Complex.exp (Complex.I * (ξ 0 : ℂ)) - 1
  let u₁ : ℂ := Complex.exp (Complex.I * (ξ 1 : ℂ)) - 1
  have hterm (w : FullPath m) :
      (p.weights w : ℂ) * Complex.exp (Complex.I *
          ((if w k = l then (ξ 0 : ℂ) else 0) + (if w k' = l' then (ξ 1 : ℂ) else 0))) =
        (if w k = l ∧ w k' = l' then (p.weights w : ℂ) * (u₀ * u₁) else 0) +
          (if w k = l then (p.weights w : ℂ) * u₀ else 0) +
          (if w k' = l' then (p.weights w : ℂ) * u₁ else 0) + (p.weights w : ℂ) := by
    by_cases hw : w k = l <;> by_cases hw' : w k' = l'
    · simp only [hw, hw', and_self, ↓reduceIte, mul_add, Complex.exp_add, u₀, u₁]; ring
    · simp only [hw, hw', and_false, ↓reduceIte, add_zero, u₀]; ring
    · simp only [hw, hw', false_and, ↓reduceIte, zero_add, u₁]; ring
    · simp [hw, hw']
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul,
    oneTimeProb_weights]
  have htot : (∑ w : FullPath m, (p.weights w : ℂ)) = 1 := by exact_mod_cast p.sum_coe_weights
  rw [htot]; push_cast; dsimp only [u₀, u₁]
  rw [mul_add Complex.I (ξ 0 : ℂ) (ξ 1 : ℂ), Complex.exp_add]; ring

/-- Under `ecmMeasure N p`, any pair of category counts `(q ⟨k, l⟩, q ⟨k', l'⟩)` at distinct times
`k ≠ k'` follows the bivariate binomial distribution of size `N` with joint probability
`p_{l, l'}^{(k, k')}` and marginal probabilities `p_l^{(k)}`, `p_{l'}^{(k')}`. -/
theorem map_pair_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) :
    (ecmMeasure N p).map (fun q ↦ (q ⟨k, l⟩, q ⟨k', l'⟩)) =
      bivariateBinomialMeasure N (ecmIsBivariateBernoulliParam p k k' l l') := by
  have : IsProbabilityMeasure ((ecmMeasure N p).map (fun q ↦ (q ⟨k, l⟩, q ⟨k', l'⟩))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have hij : (⟨k, l⟩ : ECMIndex m) ≠ ⟨k', l'⟩ := fun h ↦ hk (congr_arg Sigma.fst h)
  refine eq_bivariateBinomialMeasure_of_charFun N (ecmIsBivariateBernoulliParam p k k' l l')
    fun ξ ↦ ?_
  rw [charFun_pair_eq_charFun_ecmPairFreq hij ξ, charFun_ecmMeasure,
    sum_fullPath_ecmPairFreq p hij ξ, ← twoTimeProb_weights]

/-- Random-variable version of the cross-time bivariate binomial marginal law for an ECM random
arrangement `Q` at distinct times `k ≠ k'`. -/
theorem hasLaw_pair_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ} {N : ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P) :
    HasLaw (fun ω ↦ (Q ω ⟨k, l⟩, Q ω ⟨k', l'⟩))
      (bivariateBinomialMeasure N (ecmIsBivariateBernoulliParam p k k' l l')) P :=
  (HasLaw.mk (measurable_of_countable _).aemeasurable (map_pair_ecmMeasure N p hk l l')).fun_comp hQ

/-- Explicit Kawamura pair probability mass formula for `(Q ω ⟨k, l⟩, Q ω ⟨k', l'⟩)` under
`HasLaw Q (ecmMeasure N p) P` at distinct times `k ≠ k'`. -/
theorem real_pair_eq_of_hasLaw_ecmMeasure {n : ℕ} {m : Fin n → ℕ} {N : ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmMeasure N p) P) (q q' : ℕ) :
    P.real {ω | Q ω ⟨k, l⟩ = q ∧ Q ω ⟨k', l'⟩ = q'} =
      ∑ j ∈ Finset.Icc ((q + q') - N) (min q q'),
        ((N.factorial : ℝ) /
          (((N + j - (q + q')).factorial : ℝ) * ((q - j).factorial : ℝ) *
            ((q' - j).factorial : ℝ) * (j.factorial : ℝ))) *
        (((twoTimeProb p k k').weights (l, l') : ℝ) ^ j) *
        ((((oneTimeProb p k).weights l : ℝ) -
          ((twoTimeProb p k k').weights (l, l') : ℝ)) ^ (q - j)) *
        ((((oneTimeProb p k').weights l' : ℝ) -
          ((twoTimeProb p k k').weights (l, l') : ℝ)) ^ (q' - j)) *
        ((1 - ((oneTimeProb p k).weights l : ℝ) - ((oneTimeProb p k').weights l' : ℝ) +
          ((twoTimeProb p k k').weights (l, l') : ℝ)) ^ (N + j - (q + q'))) := by
  have hm : P {ω | Q ω ⟨k, l⟩ = q ∧ Q ω ⟨k', l'⟩ = q'} =
      bivariateBinomialMeasure N (ecmIsBivariateBernoulliParam p k k' l l') {(q, q')} := by
    simpa [Prod.mk.injEq] using
      (hasLaw_pair_of_hasLaw_ecmMeasure hk l l' hQ).measure_eq (MeasurableSet.singleton (q, q'))
  rw [measureReal_def, hm, ← measureReal_def, bivariateBinomialMeasure_real_singleton]

/-! ### 4. Cross-Time Bivariate Poisson Marginals of the ECM-Poisson Distribution -/

/-- For any Poisson rate `lam`, times `k, k'`, and categories `l, l'`, the scaled two-time rate
`lam * p_{l, l'}^{(k, k')}` and marginal rates `lam * p_l^{(k)}`, `lam * p_{l'}^{(k')}` form an
admissible bivariate Poisson parameter triple. -/
theorem ecmIsBivariatePoissonParam {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    IsBivariatePoissonParam (lam * (twoTimeProb p k k').weights (l, l'))
      (lam * (oneTimeProb p k).weights l) (lam * (oneTimeProb p k').weights l') :=
  ⟨mul_le_mul_of_nonneg_left (twoTimeProb_weights_le_left p k k' l l') zero_le,
    mul_le_mul_of_nonneg_left (twoTimeProb_weights_le_right p k k' l l') zero_le⟩

/-- Under `ecmPoissonMeasure lam p`, any pair of category counts `(q ⟨k, l⟩, q ⟨k', l'⟩)` at
distinct times `k ≠ k'` follows the bivariate Poisson distribution with joint rate
`lam * p_{l, l'}^{(k, k')}` and marginal rates `lam * p_l^{(k)}`, `lam * p_{l'}^{(k')}`. -/
theorem map_pair_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) :
    (ecmPoissonMeasure lam p).map (fun q ↦ (q ⟨k, l⟩, q ⟨k', l'⟩)) =
      bivariatePoissonMeasure (ecmIsBivariatePoissonParam lam p k k' l l') := by
  have : IsProbabilityMeasure ((ecmPoissonMeasure lam p).map (fun q ↦ (q ⟨k, l⟩, q ⟨k', l'⟩))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have hij : (⟨k, l⟩ : ECMIndex m) ≠ ⟨k', l'⟩ := fun h ↦ hk (congr_arg Sigma.fst h)
  refine eq_bivariatePoissonMeasure_of_charFun (ecmIsBivariatePoissonParam lam p k k' l l')
    fun ξ ↦ ?_
  rw [charFun_pair_eq_charFun_ecmPairFreq hij ξ, charFun_ecmPoissonMeasure,
    sum_fullPath_ecmPairFreq p hij ξ, ← twoTimeProb_weights]
  congr 1; push_cast; rw [mul_add Complex.I (ξ 0 : ℂ) (ξ 1 : ℂ), Complex.exp_add]; ring

/-- Random-variable version of the cross-time bivariate Poisson marginal law for an ECM-Poisson
random arrangement `Q` at distinct times `k ≠ k'`. -/
theorem hasLaw_pair_of_hasLaw_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ} {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) :
    HasLaw (fun ω ↦ (Q ω ⟨k, l⟩, Q ω ⟨k', l'⟩))
      (bivariatePoissonMeasure (ecmIsBivariatePoissonParam lam p k k' l l')) P :=
  (HasLaw.mk (measurable_of_countable _).aemeasurable
    (map_pair_ecmPoissonMeasure lam p hk l l')).fun_comp hQ

/-- Explicit Kawamura pair probability mass formula for `(Q ω ⟨k, l⟩, Q ω ⟨k', l'⟩)` under
`HasLaw Q (ecmPoissonMeasure lam p) P` at distinct times `k ≠ k'`. -/
theorem real_pair_eq_of_hasLaw_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ} {lam : ℝ≥0}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} (hk : k ≠ k')
    (l : Fin (m k)) (l' : Fin (m k')) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ECMIndex m → ℕ} (hQ : HasLaw Q (ecmPoissonMeasure lam p) P) (q q' : ℕ) :
    P.real {ω | Q ω ⟨k, l⟩ = q ∧ Q ω ⟨k', l'⟩ = q'} =
      ∑ j ∈ Finset.range (min q q' + 1),
        Real.exp (-((lam : ℝ) * (((oneTimeProb p k).weights l : ℝ) +
          ((oneTimeProb p k').weights l' : ℝ) -
          ((twoTimeProb p k k').weights (l, l') : ℝ)))) *
        ((((lam : ℝ) * (((oneTimeProb p k).weights l : ℝ) -
          ((twoTimeProb p k k').weights (l, l') : ℝ))) ^ (q - j)) / (q - j).factorial) *
        ((((lam : ℝ) * (((oneTimeProb p k').weights l' : ℝ) -
          ((twoTimeProb p k k').weights (l, l') : ℝ))) ^ (q' - j)) / (q' - j).factorial) *
        ((((lam : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ)) ^ j) / j.factorial) := by
  have hm : P {ω | Q ω ⟨k, l⟩ = q ∧ Q ω ⟨k', l'⟩ = q'} =
      bivariatePoissonMeasure (ecmIsBivariatePoissonParam lam p k k' l l') {(q, q')} := by
    simpa [Prod.mk.injEq] using
      (hasLaw_pair_of_hasLaw_ecmPoissonMeasure hk l l' hQ).measure_eq
        (MeasurableSet.singleton (q, q'))
  rw [measureReal_def, hm, ← measureReal_def, bivariatePoissonMeasure_real_singleton]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast
  rw [show -((lam : ℝ) * ((oneTimeProb p k).weights l : ℝ) +
      (lam : ℝ) * ((oneTimeProb p k').weights l' : ℝ) -
      (lam : ℝ) * ((twoTimeProb p k k').weights (l, l') : ℝ)) =
    -((lam : ℝ) * (((oneTimeProb p k).weights l : ℝ) + ((oneTimeProb p k').weights l' : ℝ) -
      ((twoTimeProb p k k').weights (l, l') : ℝ))) from by ring]
  congr 3 <;> (congr 2; ring)

/-! ### 5. Pairwise Composite Likelihood and Log-Likelihood (MCLE) -/

/-- Finset of lexicographically ordered index pairs `(i, j)` in `ECMIndex m × ECMIndex m`,
consisting of same-time ordered category pairs (`i.1 = j.1 ∧ i.2.1 < j.2.1`) and cross-time ordered
pairs (`i.1 < j.1`). -/
def orderedECMPairs {n : ℕ} (m : Fin n → ℕ) : Finset (ECMIndex m × ECMIndex m) :=
  Finset.univ.filter fun ij ↦ ij.1.1 < ij.2.1 ∨ (ij.1.1 = ij.2.1 ∧ ij.1.2.1 < ij.2.2.1)

/-- Membership characterization for `orderedECMPairs`. -/
@[simp]
theorem mem_orderedECMPairs {n : ℕ} {m : Fin n → ℕ} {ij : ECMIndex m × ECMIndex m} :
    ij ∈ orderedECMPairs m ↔ ij.1.1 < ij.2.1 ∨ (ij.1.1 = ij.2.1 ∧ ij.1.2.1 < ij.2.2.1) := by
  simp [orderedECMPairs]

/-- Pairwise composite likelihood of an arrangement `q : ECMIndex m → ℕ` under a discrete count law
`μ`, defined as the product over all lexicographically ordered pairs `(i, j) ∈ orderedECMPairs m` of
the bivariate marginal probabilities `(μ.map fun r ↦ (r i, r j)).real {(q i, q j)}`. -/
def pairwiseCompositeLikelihood {n : ℕ} {m : Fin n → ℕ}
    (μ : Measure (ECMIndex m → ℕ)) (q : ECMIndex m → ℕ) : ℝ :=
  ∏ ij ∈ orderedECMPairs m, (μ.map fun r ↦ (r ij.1, r ij.2)).real {(q ij.1, q ij.2)}

/-- Defining equation for `pairwiseCompositeLikelihood`. -/
theorem pairwiseCompositeLikelihood_def {n : ℕ} {m : Fin n → ℕ}
    (μ : Measure (ECMIndex m → ℕ)) (q : ECMIndex m → ℕ) :
    pairwiseCompositeLikelihood μ q =
      ∏ ij ∈ orderedECMPairs m, (μ.map fun r ↦ (r ij.1, r ij.2)).real {(q ij.1, q ij.2)} := by rfl

/-- Pairwise composite log-likelihood decomposed into same-time ordered category pairs (`l < l'`)
and cross-time ordered pairs (`k < k'`). -/
def pairwiseCompositeLogLikelihood {n : ℕ} {m : Fin n → ℕ}
    (μ : Measure (ECMIndex m → ℕ)) (q : ECMIndex m → ℕ) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin (m k), ∑ l' ∈ Finset.univ.filter (l < ·),
      Real.log ((μ.map fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)).real {(q ⟨k, l⟩, q ⟨k, l'⟩)})) +
    (∑ k : Fin n, ∑ k' ∈ Finset.univ.filter (k < ·), ∑ l : Fin (m k), ∑ l' : Fin (m k'),
      Real.log ((μ.map fun r ↦ (r ⟨k, l⟩, r ⟨k', l'⟩)).real {(q ⟨k, l⟩, q ⟨k', l'⟩)}))

/-- Defining equation for `pairwiseCompositeLogLikelihood`. -/
theorem pairwiseCompositeLogLikelihood_def {n : ℕ} {m : Fin n → ℕ}
    (μ : Measure (ECMIndex m → ℕ)) (q : ECMIndex m → ℕ) :
    pairwiseCompositeLogLikelihood μ q =
      (∑ k : Fin n, ∑ l : Fin (m k), ∑ l' ∈ Finset.univ.filter (l < ·),
          Real.log ((μ.map fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)).real {(q ⟨k, l⟩, q ⟨k, l'⟩)})) +
        (∑ k : Fin n, ∑ k' ∈ Finset.univ.filter (k < ·), ∑ l : Fin (m k), ∑ l' : Fin (m k'),
          Real.log ((μ.map fun r ↦ (r ⟨k, l⟩, r ⟨k', l'⟩)).real {(q ⟨k, l⟩, q ⟨k', l'⟩)})) := by
  rfl

private theorem sum_orderedECMPairs {n : ℕ} {m : Fin n → ℕ} (f : ECMIndex m × ECMIndex m → ℝ) :
    ∑ ij ∈ orderedECMPairs m, f ij =
      (∑ k : Fin n, ∑ l : Fin (m k), ∑ l' ∈ Finset.univ.filter (l < ·),
          f (⟨k, l⟩, ⟨k, l'⟩)) +
        (∑ k : Fin n, ∑ k' ∈ Finset.univ.filter (k < ·), ∑ l : Fin (m k), ∑ l' : Fin (m k'),
          f (⟨k, l⟩, ⟨k', l'⟩)) := by
  let S₁ : Finset (ECMIndex m × ECMIndex m) :=
    Finset.univ.filter fun ij ↦ ij.1.1 = ij.2.1 ∧ ij.1.2.1 < ij.2.2.1
  let S₂ : Finset (ECMIndex m × ECMIndex m) := Finset.univ.filter fun ij ↦ ij.1.1 < ij.2.1
  have hunion : orderedECMPairs m = S₁ ∪ S₂ := by ext ij; simp [orderedECMPairs, S₁, S₂, or_comm]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h2) h1.1
  rw [hunion, Finset.sum_union hdisj]; congr 1
  · simp only [S₁, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single k]; · simp
    · intro k' _ hk'; simp [hk'.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp only [S₂, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ ↦ by by_cases hk : k < k' <;> simp [hk]

/-- Whenever every ordered bivariate marginal probability at `q` is strictly positive, the logarithm
of `pairwiseCompositeLikelihood μ q` equals the double-sum decomposition into same-time (`l < l'`)
and cross-time (`k < k'`) pair log-likelihoods. -/
theorem log_pairwiseCompositeLikelihood {n : ℕ} {m : Fin n → ℕ}
    {μ : Measure (ECMIndex m → ℕ)} {q : ECMIndex m → ℕ}
    (hpos : ∀ ij ∈ orderedECMPairs m,
      0 < (μ.map fun r ↦ (r ij.1, r ij.2)).real {(q ij.1, q ij.2)}) :
    Real.log (pairwiseCompositeLikelihood μ q) =
      (∑ k : Fin n, ∑ l : Fin (m k), ∑ l' ∈ Finset.univ.filter (l < ·),
          Real.log ((μ.map fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)).real {(q ⟨k, l⟩, q ⟨k, l'⟩)})) +
        (∑ k : Fin n, ∑ k' ∈ Finset.univ.filter (k < ·), ∑ l : Fin (m k), ∑ l' : Fin (m k'),
          Real.log ((μ.map fun r ↦ (r ⟨k, l⟩, r ⟨k', l'⟩)).real {(q ⟨k, l⟩, q ⟨k', l'⟩)})) := by
  rw [pairwiseCompositeLikelihood_def, Real.log_prod fun ij hij ↦ (hpos ij hij).ne',
    sum_orderedECMPairs]

/-- Under positive pair probabilities, `Real.log (pairwiseCompositeLikelihood μ q)` coincides with
`pairwiseCompositeLogLikelihood μ q`. -/
theorem log_pairwiseCompositeLikelihood_eq {n : ℕ} {m : Fin n → ℕ}
    {μ : Measure (ECMIndex m → ℕ)} {q : ECMIndex m → ℕ}
    (hpos : ∀ ij ∈ orderedECMPairs m,
      0 < (μ.map fun r ↦ (r ij.1, r ij.2)).real {(q ij.1, q ij.2)}) :
    Real.log (pairwiseCompositeLikelihood μ q) = pairwiseCompositeLogLikelihood μ q :=
  log_pairwiseCompositeLikelihood hpos

/-- For distinct categories `l ≠ l'` at the same time `k`, `(0, p_l^{(k)}, p_{l'}^{(k)})` is an
admissible bivariate Bernoulli parameter triple. -/
theorem ecmSameTimeIsBivariateBernoulliParam {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) {l l' : Fin (m k)} (hl : l ≠ l') :
    IsBivariateBernoulliParam 0 ((oneTimeProb p k).weights l) ((oneTimeProb p k).weights l') := by
  classical
  refine isBivariateBernoulliParam_iff.mpr ⟨zero_le, zero_le, ?_⟩
  rw [add_zero, ← sum_oneTimeProb_weights p k, ← Finset.sum_pair hl]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le

/-- Same-time pair marginal of `ecmMeasure N p`: `(r ⟨k, l⟩, r ⟨k, l'⟩)` is the two-component
sub-vector projection of the one-time multinomial `multinomialMeasure N (oneTimeProb p k)`. -/
theorem map_sameTimePair_ecmMeasure_eq_map_multinomialMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) (l l' : Fin (m k)) :
    (ecmMeasure N p).map (fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)) =
      (multinomialMeasure N (oneTimeProb p k)).map (fun v ↦ (v l, v l')) := by
  rw [← map_timeSlice_ecmMeasure N p k,
    Measure.map_map (measurable_of_countable _) (measurable_timeSlice k)]
  congr 1; funext r; simp

/-- For distinct categories `l ≠ l'` at the same time `k`, `(r ⟨k, l⟩, r ⟨k, l'⟩)` under
`ecmMeasure N p` has trinomial singleton probability mass function. -/
theorem sameTimePair_ecmMeasure_real_singleton {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) {l l' : Fin (m k)} (hl : l ≠ l')
    (q q' : ℕ) :
    ((ecmMeasure N p).map fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)).real {(q, q')} =
      if q + q' ≤ N then
        ((N.factorial : ℝ) /
          ((q.factorial : ℝ) * (q'.factorial : ℝ) * ((N - (q + q')).factorial : ℝ))) *
          (((oneTimeProb p k).weights l : ℝ) ^ q) *
          (((oneTimeProb p k).weights l' : ℝ) ^ q') *
          ((1 - ((oneTimeProb p k).weights l : ℝ) -
            ((oneTimeProb p k).weights l' : ℝ)) ^ (N - (q + q')))
      else 0 := by
  have : IsProbabilityMeasure ((ecmMeasure N p).map fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have hij : (⟨k, l⟩ : ECMIndex m) ≠ ⟨k, l'⟩ := fun h ↦ hl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hzero : (∑ w : FullPath m with w k = l ∧ w k = l', p.weights w) = 0 :=
    Finset.sum_eq_zero fun w hw ↦
      absurd ((Finset.mem_filter.mp hw).2.1.symm.trans (Finset.mem_filter.mp hw).2.2) hl
  have hlaw : (ecmMeasure N p).map (fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)) =
      bivariateBinomialMeasure N (ecmSameTimeIsBivariateBernoulliParam p k hl) := by
    refine eq_bivariateBinomialMeasure_of_charFun N
      (ecmSameTimeIsBivariateBernoulliParam p k hl) fun ξ ↦ ?_
    rw [charFun_pair_eq_charFun_ecmPairFreq hij ξ, charFun_ecmMeasure,
      sum_fullPath_ecmPairFreq p hij ξ, hzero]
  rw [hlaw, bivariateBinomialMeasure_real_singleton]
  by_cases hle : q + q' ≤ N
  · simp only [hle, ↓reduceIte, Nat.sub_eq_zero_of_le hle]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, Nat.sub_zero, add_zero]
      push_cast; ring
    · intro j _ hj; simp [zero_pow hj]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) h0
  · simp only [hle, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj_pos : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [zero_pow hj_pos]

/-- Same-time pair marginal of `ecmPoissonMeasure lam p` for distinct categories `l ≠ l'`: the two
components are independent Poisson counts with rates `lam * p_l^{(k)}` and `lam * p_{l'}^{(k)}`. -/
theorem map_sameTimePair_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) {l l' : Fin (m k)} (hl : l ≠ l') :
    (ecmPoissonMeasure lam p).map (fun r ↦ (r ⟨k, l⟩, r ⟨k, l'⟩)) =
      (poissonMeasure (lam * (oneTimeProb p k).weights l)).prod
        (poissonMeasure (lam * (oneTimeProb p k).weights l')) := by
  have hid := HasLaw.id (μ := ecmPoissonMeasure lam p)
  have hind := (iIndepFun_timeSlice_of_hasLaw_ecmPoissonMeasure (k := k) hid).indepFun hl
  exact (hind.hasLaw_prod (hasLaw_component_of_hasLaw_ecmPoissonMeasure l hid)
    (hasLaw_component_of_hasLaw_ecmPoissonMeasure l' hid)).map_eq

/-- Pairwise composite log-likelihood of `ecmMeasure N p`, specializing same-time terms (`l < l'`)
to two-component multinomial sub-vectors and cross-time terms (`k < k'`) to
`bivariateBinomialMeasure`. -/
theorem pairwiseCompositeLogLikelihood_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) :
    pairwiseCompositeLogLikelihood (ecmMeasure N p) q =
      (∑ k : Fin n, ∑ l : Fin (m k), ∑ l' ∈ Finset.univ.filter (l < ·),
          Real.log (((multinomialMeasure N (oneTimeProb p k)).map
            fun v ↦ (v l, v l')).real {(q ⟨k, l⟩, q ⟨k, l'⟩)})) +
        (∑ k : Fin n, ∑ k' ∈ Finset.univ.filter (k < ·), ∑ l : Fin (m k), ∑ l' : Fin (m k'),
          Real.log ((bivariateBinomialMeasure N
            (ecmIsBivariateBernoulliParam p k k' l l')).real {(q ⟨k, l⟩, q ⟨k', l'⟩)})) := by
  rw [pairwiseCompositeLogLikelihood_def]; congr 1
  · simp_rw [map_sameTimePair_ecmMeasure_eq_map_multinomialMeasure]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk : k ≠ k' := ne_of_lt (Finset.mem_filter.mp hk').2
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦
      map_pair_ecmMeasure N p hk l l' ▸ rfl

/-- Pairwise composite log-likelihood of `ecmPoissonMeasure lam p`, specializing same-time terms
(`l < l'`) to products of independent univariate Poisson probabilities and cross-time terms
(`k < k'`) to `bivariatePoissonMeasure`. -/
theorem pairwiseCompositeLogLikelihood_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) (q : ECMIndex m → ℕ) :
    pairwiseCompositeLogLikelihood (ecmPoissonMeasure lam p) q =
      (∑ k : Fin n, ∑ l : Fin (m k), ∑ l' ∈ Finset.univ.filter (l < ·),
          Real.log (((poissonMeasure (lam * (oneTimeProb p k).weights l)).real {q ⟨k, l⟩}) *
            ((poissonMeasure (lam * (oneTimeProb p k).weights l')).real {q ⟨k, l'⟩}))) +
        (∑ k : Fin n, ∑ k' ∈ Finset.univ.filter (k < ·), ∑ l : Fin (m k), ∑ l' : Fin (m k'),
          Real.log ((bivariatePoissonMeasure
            (ecmIsBivariatePoissonParam lam p k k' l l')).real {(q ⟨k, l⟩, q ⟨k', l'⟩)})) := by
  rw [pairwiseCompositeLogLikelihood_def]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun l' hl' ↦ ?_
    have hl : l ≠ l' := ne_of_lt (Finset.mem_filter.mp hl').2
    rw [map_sameTimePair_ecmPoissonMeasure lam p k hl, ← Set.singleton_prod_singleton,
      measureReal_prod_prod]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk : k ≠ k' := ne_of_lt (Finset.mem_filter.mp hk').2
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦
      map_pair_ecmPoissonMeasure lam p hk l l' ▸ rfl

end Papers.arxiv_2505_20151

end

end
