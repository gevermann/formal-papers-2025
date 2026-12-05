module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriy Enttsel, Alex Marchioni, Andrea
   Zanellini, Mauro Mangia, Gianluca Setti, Riccardo Rovatti, "RDD: Pareto Analysis of the
   Rate-Distortion-Distinguishability Trade-off", arXiv:2509.24805 (v1),
   https://arxiv.org/abs/2509.24805. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24805.GaussianChannel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Pareto Analysis and Optimization of the Rate-Distortion-Distinguishability Trade-off

This module formalizes Sections II-C and IV-A (`arxiv.tex:286-301, 519-603`) of
`arXiv:2509.24805v1`, establishing:

1. **Optimality of Gaussian-additive encoders on `domainHZ` and `domainHJ`
   (`arxiv.tex:519-541`)**: whenever a distortion-distinguishability pair `(δ, ω)` lies in
   `domainHZ` or `domainHJ` via normalized parameters `ξ_j = 1 - θ_j / λ^{\mathrm{ok}}_j`, the
   Gaussian-additive channel with componentwise error variances `θ_j` achieves `(δ, ω)` and
   attains the minimum bit-valued mutual information rate among all square-integrable encoders with
   componentwise mean-squared error `θ_j`.
2. **Attainable distortion-distinguishability regions (`\eqref{eq:Hz}`, `\eqref{eq:Hk}`,
   `arxiv.tex:524-536`)**: inclusion `domainHZ, domainHJ ⊆ [0, n] × [0, ∞)` under unit average
   source power `\sum_j \lambda^{\mathrm{ok}}_j = n`, nonemptiness, and compactness.
3. **Normalized RDD optimization problems (`\eqref{eq:rate-distortion-distinguishability}`,
   `\eqref{eq:q}`–`\eqref{eq:c2-b}`, `arxiv.tex:286-301, 543-560`)**: feasible sets `rdFeasible`,
   `rddFeasibleZ`, `rddFeasibleJ`; infimal bit rates `rdRate`, `rddRateZ`, `rddRateJ`; equivalence
   between `\eqref{eq:c1}` and `distortionOfXi ≤ δ`; nonnegativity and lower-boundedness of
   `rateOfXi` on `[0, 1)^n`; Pareto monotonicity in `δ` and `ω`; and reduction to the classical
   rate-distortion function at `ω = 0`.
4. **Section IV-A disjunction decomposition (`arxiv.tex:593-600`)**: decomposition of
   `rddFeasibleZ` into the union of two convex linear-constraint branches `rddFeasibleZPos` and
   `rddFeasibleZNeg`, convexity of `rateOfXi`, and reduction of `rddRateZ` to
   `min rddRateZPos rddRateZNeg`.
5. **Multidimensional non-vacuity (`n = 2`)**: concrete witness in `(0, 1)^2` with positive-definite
   joint covariance, interior distortion `0 < D < 2`, strictly positive `Z`, `J`, and bit rate.

## Main declarations

* `Papers.«arxiv-2509.24805».gaussianAdditiveLaw_optimal_HZ`,
  `Papers.«arxiv-2509.24805».gaussianAdditiveLaw_optimal_HJ`: optimality of Gaussian-additive
  encoders on `domainHZ` and `domainHJ`.
* `Papers.«arxiv-2509.24805».domainHZ_subset_Icc_prod_Ici`,
  `Papers.«arxiv-2509.24805».domainHJ_subset_Icc_prod_Ici`,
  `Papers.«arxiv-2509.24805».isCompact_domainHZ`,
  `Papers.«arxiv-2509.24805».isCompact_domainHJ`: boundedness and compactness of `H_Z` and `H_J`.
* `Papers.«arxiv-2509.24805».rdFeasible`, `Papers.«arxiv-2509.24805».rddFeasibleZ`,
  `Papers.«arxiv-2509.24805».rddFeasibleJ`, `Papers.«arxiv-2509.24805».rdRate`,
  `Papers.«arxiv-2509.24805».rddRateZ`, `Papers.«arxiv-2509.24805».rddRateJ`: normalized RD and RDD
  feasible sets and infimal rate functions (`\eqref{eq:q}`–`\eqref{eq:c2-b}`).
* `Papers.«arxiv-2509.24805».rddRateZ_anti_delta`, `Papers.«arxiv-2509.24805».rddRateZ_mono_omega`,
  `Papers.«arxiv-2509.24805».rddRateJ_anti_delta`, `Papers.«arxiv-2509.24805».rddRateJ_mono_omega`,
  `Papers.«arxiv-2509.24805».rddRateZ_zero_eq_rdRate`,
  `Papers.«arxiv-2509.24805».rddRateJ_zero_eq_rdRate`: Pareto monotonicity and `ω = 0` reduction.
* `Papers.«arxiv-2509.24805».rddFeasibleZPos`, `Papers.«arxiv-2509.24805».rddFeasibleZNeg`,
  `Papers.«arxiv-2509.24805».rddRateZPos`, `Papers.«arxiv-2509.24805».rddRateZNeg`,
  `Papers.«arxiv-2509.24805».rddFeasibleZ_eq_union`,
  `Papers.«arxiv-2509.24805».convex_rddFeasibleZPos`,
  `Papers.«arxiv-2509.24805».convex_rddFeasibleZNeg`,
  `Papers.«arxiv-2509.24805».convexOn_rateOfXi`,
  `Papers.«arxiv-2509.24805».rddRateZ_eq_min`: Section IV-A disjunction decomposition.
* `Papers.«arxiv-2509.24805».exists_nondegenerate_rdd_pareto_witness`: concrete `n = 2` non-vacuity
  witness.

## Source correspondence

* Section II-C (`\eqref{eq:rate-distortion-distinguishability}`, `arxiv.tex:286-301`) and Section
  IV-A (`\eqref{eq:Hz}`, `\eqref{eq:Hk}`, `\eqref{eq:q}`–`\eqref{eq:c2-b}`, `arxiv.tex:519-603`)
  in `arxiv.tex` (`arXiv:2509.24805v1`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_24805

/-! ### 1. Optimality of Gaussian-additive encoders on `domainHZ` and `domainHJ` -/

section OptimalityOnDomains

private lemma distortionOfXi_one_sub_div {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, lamOk j ≠ 0) :
    distortionOfXi lamOk (fun j ↦ 1 - θ j / lamOk j) = ∑ j : Fin n, θ j := by
  rw [distortionOfXi_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hlam j]
  ring

private lemma one_sub_div_mem_Icc {lamOk θ : ℝ} (hlam : 0 < lamOk) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ lamOk) :
    1 - θ / lamOk ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one hlam]
    exact hθ1
  · linarith [div_nonneg hθ0 hlam.le]

private lemma mutualInfo_gaussianAdditiveLaw_eq_ofReal {n : ℕ} {lamOk θ : Fin n → ℝ}
    (h0 : ∀ j, 0 < θ j) (h1 : ∀ j, θ j ≤ lamOk j) :
    mutualInfo (gaussianAdditiveLaw lamOk θ) =
      ENNReal.ofReal (2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ Real.log (lamOk j / θ j) := fun j _ ↦
    Real.log_nonneg ((one_le_div (h0 j)).mpr (h1 j))
  have hS_nonneg : 0 ≤ 2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg hterm_nonneg)
  have htoReal : (mutualInfo (gaussianAdditiveLaw lamOk θ)).toReal =
      2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) := by
    have hr := gaussianAdditiveLaw_rateBits h0 h1
    rw [rateBits_def, div_eq_iff hlog2.ne'] at hr
    calc (mutualInfo (gaussianAdditiveLaw lamOk θ)).toReal
        = (2 * Real.log 2)⁻¹ * (∑ j : Fin n, Real.log (lamOk j / θ j)) * Real.log 2 := hr
      _ = 2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) := by
          rw [mul_inv]; field_simp [hlog2.ne']
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hsum0 : ∑ j : Fin n, Real.log (lamOk j / θ j) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg] at hsum0
    have hθ_eq : ∀ j : Fin n, θ j = lamOk j := fun j ↦ by
      have hlj := hsum0 j (Finset.mem_univ j)
      have hdiv_pos : 0 < lamOk j / θ j := div_pos ((h0 j).trans_le (h1 j)) (h0 j)
      rcases Real.log_eq_zero.mp hlj with hzero | hone | hneg
      · exact absurd hzero hdiv_pos.ne'
      · exact ((div_eq_one_iff_eq (h0 j).ne').mp hone).symm
      · linarith
    have hS_block : gaussianAdditiveJointCov lamOk θ =
        Matrix.fromBlocks (diagCov lamOk) 0 0 (0 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [gaussianAdditiveJointCov_def, diagCov_apply, hθ_eq]
    have hS_psd : (Matrix.fromBlocks (diagCov lamOk) 0 0
        (0 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      rw [← hS_block]
      exact gaussianAdditiveJointCov_posSemidef (fun j ↦ (h0 j).le) h1
    have hindep : IndepFun
        (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd z).2)
        (multivariateGaussian 0 (Matrix.fromBlocks (diagCov lamOk) 0 0 0)) :=
      (indepFun_sumEquivProd_multivariateGaussian_iff (ι := Fin n) (κ := Fin n) 0 hS_psd).mpr
        (by ext i j; simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply])
    have hlaw_prod : gaussianAdditiveLaw lamOk θ =
        ((multivariateGaussian 0 (Matrix.fromBlocks (diagCov lamOk) 0 0 0)).map
          (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd z).1)).prod
        ((multivariateGaussian 0 (Matrix.fromBlocks (diagCov lamOk) 0 0 0)).map
          (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd z).2)) := by
      rw [gaussianAdditiveLaw_def, hS_block]
      exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hindep
    rw [← hS0, ENNReal.ofReal_zero, hlaw_prod, mutualInfo_prod]
  · have hne_top : mutualInfo (gaussianAdditiveLaw lamOk θ) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.toReal_top] at htoReal
      linarith
    rw [← htoReal, ENNReal.ofReal_toReal hne_top]

/-- Expressing `rateBits (gaussianAdditiveLaw lamOk θ)` directly in normalized parameters
`ξ j = 1 - θ j / lamOk j` (`arxiv.tex:430, 546`). -/
theorem gaussianAdditiveLaw_rateBits_eq_rateOfXi {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ lamOk j) :
    rateBits (gaussianAdditiveLaw lamOk θ) = rateOfXi (fun j ↦ 1 - θ j / lamOk j) := by
  rw [gaussianAdditiveLaw_rateBits hθ0 hθ1, rateOfXi_def, neg_mul, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : 1 - (1 - θ j / lamOk j) = (lamOk j / θ j)⁻¹ := by
    field_simp [(hlam j).ne', (hθ0 j).ne']
    ring
  rw [hsub, Real.log_inv, neg_neg]

/-- Extended-nonnegative bit rate of `gaussianAdditiveLaw lamOk θ` is bounded above by the bit rate
of any square-integrable encoder with normal first marginal `diagCov lamOk` and componentwise
mean-squared error `θ j` (`arxiv.tex:430-432, 520-522`). -/
theorem gaussianAdditiveLaw_rateBitsENN_le_of_mse {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ lamOk j)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j) :
    rateBitsENN (gaussianAdditiveLaw lamOk θ) ≤ mutualInfo ρ / ENNReal.ofReal (Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrew : (2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j) =
      (2⁻¹ * ∑ j : Fin n, Real.log (lamOk j / θ j)) / Real.log 2 := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [rateBitsENN_def, mutualInfo_gaussianAdditiveLaw_eq_ofReal hθ0 hθ1,
    ← ENNReal.ofReal_div_of_pos hlog2, ← hrew]
  simpa only [rateBitsENN_def] using le_rateBitsENN_of_mse hlam hθ0 hρ hfst hmse

/-- Real-valued bit rate of `gaussianAdditiveLaw lamOk θ` is bounded above by `rateBits ρ` for any
finite-mutual-information square-integrable encoder with normal first marginal `diagCov lamOk`
and componentwise mean-squared error `θ j` (`arxiv.tex:430-432, 520-522`). -/
theorem gaussianAdditiveLaw_rateBits_le_of_mse {n : ℕ} {lamOk θ : Fin n → ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ lamOk j)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j)
    (hfin : mutualInfo ρ ≠ ⊤) :
    rateBits (gaussianAdditiveLaw lamOk θ) ≤ rateBits ρ := by
  rw [gaussianAdditiveLaw_rateBits hθ0 hθ1]
  exact rateBits_ge_of_mse hlam hθ0 hρ hfst hmse hfin

/-- **Optimality of Gaussian-additive encoders on `domainHZ` (`arxiv.tex:519-541`)**: if
`(δ, ω)` is realized on `H_Z` via `ξ_j = 1 - θ_j / λ^{\mathrm{ok}}_j`
(`0 < θ_j ≤ λ^{\mathrm{ok}}_j`), then `gaussianAdditiveLaw lamOk θ` attains `(δ, ω)` and achieves
bit rate at most that of any square-integrable encoder `ρ` with normal input marginal
`diagCov lamOk` and componentwise MSE `θ_j`. -/
theorem gaussianAdditiveLaw_optimal_HZ {n : ℕ} {lamOk θ r : Fin n → ℝ} {δ ω : ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ lamOk j)
    (hD : distortionOfXi lamOk (fun j ↦ 1 - θ j / lamOk j) = δ)
    (hZ : distinguishabilityZ r (fun j ↦ 1 - θ j / lamOk j) = ω)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j) :
    (δ, ω) ∈ domainHZ lamOk r ∧
      mseDistortion (gaussianAdditiveLaw lamOk θ) = δ ∧
      distinguishabilityZ r (fun j ↦ 1 - θ j / lamOk j) = ω ∧
      rateBitsENN (gaussianAdditiveLaw lamOk θ) ≤ mutualInfo ρ / ENNReal.ofReal (Real.log 2) := by
  refine ⟨?_, ?_, hZ, gaussianAdditiveLaw_rateBitsENN_le_of_mse hlam hθ0 hθ1 hρ hfst hmse⟩
  · exact (mem_domainHZ_iff lamOk r (δ, ω)).mpr
      ⟨fun j ↦ 1 - θ j / lamOk j,
       fun j ↦ one_sub_div_mem_Icc (hlam j) (hθ0 j).le (hθ1 j), hD, hZ⟩
  · rw [gaussianAdditiveLaw_mseDistortion (fun j ↦ (hθ0 j).le) hθ1,
      ← distortionOfXi_one_sub_div fun j ↦ (hlam j).ne', hD]

/-- Real-valued bit rate optimality of `gaussianAdditiveLaw lamOk θ` on `domainHZ` when
`mutualInfo ρ ≠ ⊤` (`arxiv.tex:519-541`). -/
theorem gaussianAdditiveLaw_optimal_HZ_rateBits {n : ℕ} {lamOk θ r : Fin n → ℝ} {δ ω : ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ lamOk j)
    (hD : distortionOfXi lamOk (fun j ↦ 1 - θ j / lamOk j) = δ)
    (hZ : distinguishabilityZ r (fun j ↦ 1 - θ j / lamOk j) = ω)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j)
    (hfin : mutualInfo ρ ≠ ⊤) :
    (δ, ω) ∈ domainHZ lamOk r ∧
      mseDistortion (gaussianAdditiveLaw lamOk θ) = δ ∧
      distinguishabilityZ r (fun j ↦ 1 - θ j / lamOk j) = ω ∧
      rateBits (gaussianAdditiveLaw lamOk θ) ≤ rateBits ρ := by
  have hopt := gaussianAdditiveLaw_optimal_HZ hlam hθ0 hθ1 hD hZ hρ hfst hmse
  exact ⟨hopt.1, hopt.2.1, hopt.2.2.1,
    gaussianAdditiveLaw_rateBits_le_of_mse hlam hθ0 hθ1 hρ hfst hmse hfin⟩

/-- **Optimality of Gaussian-additive encoders on `domainHJ` (`arxiv.tex:519-541`)**: if
`(δ, ω)` is realized on `H_J` via `ξ_j = 1 - θ_j / λ^{\mathrm{ok}}_j`
(`0 < θ_j ≤ λ^{\mathrm{ok}}_j`), then `gaussianAdditiveLaw lamOk θ` attains `(δ, ω)` and achieves
bit rate at most that of any square-integrable encoder `ρ` with normal input marginal
`diagCov lamOk` and componentwise MSE `θ_j`. -/
theorem gaussianAdditiveLaw_optimal_HJ {n : ℕ} {lamOk θ r : Fin n → ℝ} {δ ω : ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ lamOk j)
    (hD : distortionOfXi lamOk (fun j ↦ 1 - θ j / lamOk j) = δ)
    (hJ : distinguishabilityJ r (fun j ↦ 1 - θ j / lamOk j) = ω)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j) :
    (δ, ω) ∈ domainHJ lamOk r ∧
      mseDistortion (gaussianAdditiveLaw lamOk θ) = δ ∧
      distinguishabilityJ r (fun j ↦ 1 - θ j / lamOk j) = ω ∧
      rateBitsENN (gaussianAdditiveLaw lamOk θ) ≤ mutualInfo ρ / ENNReal.ofReal (Real.log 2) := by
  refine ⟨?_, ?_, hJ, gaussianAdditiveLaw_rateBitsENN_le_of_mse hlam hθ0 hθ1 hρ hfst hmse⟩
  · exact (mem_domainHJ_iff lamOk r (δ, ω)).mpr
      ⟨fun j ↦ 1 - θ j / lamOk j,
       fun j ↦ one_sub_div_mem_Icc (hlam j) (hθ0 j).le (hθ1 j), hD, hJ⟩
  · rw [gaussianAdditiveLaw_mseDistortion (fun j ↦ (hθ0 j).le) hθ1,
      ← distortionOfXi_one_sub_div fun j ↦ (hlam j).ne', hD]

/-- Real-valued bit rate optimality of `gaussianAdditiveLaw lamOk θ` on `domainHJ` when
`mutualInfo ρ ≠ ⊤` (`arxiv.tex:519-541`). -/
theorem gaussianAdditiveLaw_optimal_HJ_rateBits {n : ℕ} {lamOk θ r : Fin n → ℝ} {δ ω : ℝ}
    (hlam : ∀ j, 0 < lamOk j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ lamOk j)
    (hD : distortionOfXi lamOk (fun j ↦ 1 - θ j / lamOk j) = δ)
    (hJ : distinguishabilityJ r (fun j ↦ 1 - θ j / lamOk j) = ω)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (hfst : ρ.fst = multivariateGaussian 0 (diagCov lamOk))
    (hmse : ∀ j : Fin n, ∫ p, (p.2 j - p.1 j) ^ 2 ∂ρ = θ j)
    (hfin : mutualInfo ρ ≠ ⊤) :
    (δ, ω) ∈ domainHJ lamOk r ∧
      mseDistortion (gaussianAdditiveLaw lamOk θ) = δ ∧
      distinguishabilityJ r (fun j ↦ 1 - θ j / lamOk j) = ω ∧
      rateBits (gaussianAdditiveLaw lamOk θ) ≤ rateBits ρ := by
  have hopt := gaussianAdditiveLaw_optimal_HJ hlam hθ0 hθ1 hD hJ hρ hfst hmse
  exact ⟨hopt.1, hopt.2.1, hopt.2.2.1,
    gaussianAdditiveLaw_rateBits_le_of_mse hlam hθ0 hθ1 hρ hfst hmse hfin⟩

end OptimalityOnDomains

/-! ### 2. Attainable distortion-distinguishability regions `domainHZ` and `domainHJ` -/

section AttainableRegions

private lemma distortionOfXi_mem_Icc {n : ℕ} {lamOk ξ : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lamOk j) (hsum : ∑ j : Fin n, lamOk j = (n : ℝ))
    (hξ : ∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) :
    distortionOfXi lamOk ξ ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
  rw [distortionOfXi_def]
  refine ⟨Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
  · exact mul_nonneg (hlam j) (sub_nonneg.mpr (hξ j).2)
  · calc ∑ j : Fin n, lamOk j * (1 - ξ j)
        ≤ ∑ j : Fin n, lamOk j * 1 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (sub_le_self 1 (hξ j).1) (hlam j)
      _ = (n : ℝ) := by simpa using hsum

private lemma mul_lt_one_of_lt_one_of_Icc {r ξ : ℝ} (hr : r < 1) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    r * ξ < 1 := by
  rcases eq_or_lt_of_le hξ.1 with rfl | hpos
  · simp
  · exact (mul_lt_mul_of_pos_right hr hpos).trans_le (by simpa using hξ.2)

/-- The unencoded point `(∑ j, lamOk j, 0)` always belongs to `domainHZ lamOk r`. -/
theorem mem_domainHZ_zero {n : ℕ} (lamOk r : Fin n → ℝ) :
    (∑ j : Fin n, lamOk j, 0) ∈ domainHZ lamOk r := by
  refine (mem_domainHZ_iff lamOk r _).mpr ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simp [distortionOfXi_def]
  · simp [distinguishabilityZ_def]

/-- The unencoded point `(∑ j, lamOk j, 0)` always belongs to `domainHJ lamOk r`. -/
theorem mem_domainHJ_zero {n : ℕ} (lamOk r : Fin n → ℝ) :
    (∑ j : Fin n, lamOk j, 0) ∈ domainHJ lamOk r := by
  refine (mem_domainHJ_iff lamOk r _).mpr ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simp [distortionOfXi_def]
  · simp [distinguishabilityJ_def]

/-- When `0 ≤ lamOk j` and `∑ j, lamOk j = n`, `domainHZ lamOk r` is contained in `[0, n] × [0, ∞)`
(`\eqref{eq:Hz}`, `arxiv.tex:524-530`). -/
theorem domainHZ_subset_Icc_prod_Ici {n : ℕ} {lamOk : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lamOk j) (hsum : ∑ j : Fin n, lamOk j = (n : ℝ)) (r : Fin n → ℝ) :
    domainHZ lamOk r ⊆ Set.Icc (0 : ℝ) (n : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
  rintro p hp
  obtain ⟨ξ, hξ, hD, hZ⟩ := (mem_domainHZ_iff lamOk r p).mp hp
  refine ⟨?_, ?_⟩
  · rw [← hD]
    exact distortionOfXi_mem_Icc hlam hsum hξ
  · change 0 ≤ p.2
    rw [← hZ, distinguishabilityZ_def]
    positivity

/-- When `0 ≤ lamOk j`, `∑ j, lamOk j = n`, and `r j < 1`, `domainHJ lamOk r` is contained in
`[0, n] × [0, ∞)` (`\eqref{eq:Hk}`, `arxiv.tex:524-536`). -/
theorem domainHJ_subset_Icc_prod_Ici {n : ℕ} {lamOk r : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lamOk j) (hsum : ∑ j : Fin n, lamOk j = (n : ℝ)) (hr : ∀ j, r j < 1) :
    domainHJ lamOk r ⊆ Set.Icc (0 : ℝ) (n : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
  rintro p hp
  obtain ⟨ξ, hξ, hD, hJ⟩ := (mem_domainHJ_iff lamOk r p).mp hp
  refine ⟨?_, ?_⟩
  · rw [← hD]
    exact distortionOfXi_mem_Icc hlam hsum hξ
  · change 0 ≤ p.2
    rw [← hJ, distinguishabilityJ_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hden : 0 < 1 - r j * ξ j := sub_pos.mpr (mul_lt_one_of_lt_one_of_Icc (hr j) (hξ j))
    positivity

/-- The attainable anomaly-agnostic distortion-distinguishability region `domainHZ lamOk r` is
compact as the continuous image of `[0, 1]^n` (`\eqref{eq:Hz}`, `arxiv.tex:526-530`). -/
theorem isCompact_domainHZ {n : ℕ} (lamOk r : Fin n → ℝ) :
    IsCompact (domainHZ lamOk r) := by
  have himg : domainHZ lamOk r =
      (fun ξ : Fin n → ℝ ↦ (distortionOfXi lamOk ξ, distinguishabilityZ r ξ)) ''
        Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext p
    simp only [mem_domainHZ_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨ξ, hξ, hD, hZ⟩; exact ⟨ξ, hξ, Prod.ext hD hZ⟩
    · rintro ⟨ξ, hξ, hp⟩; exact ⟨ξ, hξ, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  rw [himg]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).image ?_
  refine Continuous.prodMk ?_ ?_
  · have hD_eq : distortionOfXi lamOk = fun ξ ↦ ∑ j : Fin n, lamOk j * (1 - ξ j) :=
      funext fun ξ ↦ distortionOfXi_def lamOk ξ
    rw [hD_eq]
    fun_prop
  · have hZ_eq : distinguishabilityZ r = fun ξ ↦
        (2 * Real.log 2)⁻¹ * |∑ j : Fin n, r j * ξ j| :=
      funext fun ξ ↦ distinguishabilityZ_def r ξ
    rw [hZ_eq]
    fun_prop

/-- When `r j < 1` for all `j`, the attainable anomaly-aware distortion-distinguishability region
`domainHJ lamOk r` is compact as the continuous image of `[0, 1]^n` (`\eqref{eq:Hk}`,
`arxiv.tex:531-536`). -/
theorem isCompact_domainHJ {n : ℕ} (lamOk : Fin n → ℝ) {r : Fin n → ℝ} (hr : ∀ j, r j < 1) :
    IsCompact (domainHJ lamOk r) := by
  let B : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  have himg : domainHJ lamOk r =
      (fun ξ : Fin n → ℝ ↦ (distortionOfXi lamOk ξ, distinguishabilityJ r ξ)) '' B := by
    ext p
    simp only [B, mem_domainHJ_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨ξ, hξ, hD, hJ⟩; exact ⟨ξ, hξ, Prod.ext hD hJ⟩
    · rintro ⟨ξ, hξ, hp⟩; exact ⟨ξ, hξ, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  rw [himg]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).image_of_continuousOn ?_
  refine ContinuousOn.prodMk ?_ ?_
  · have hD_eq : distortionOfXi lamOk = fun ξ ↦ ∑ j : Fin n, lamOk j * (1 - ξ j) :=
      funext fun ξ ↦ distortionOfXi_def lamOk ξ
    rw [hD_eq]
    fun_prop
  · have hJ_eq : distinguishabilityJ r = fun ξ ↦
        (2 * Real.log 2)⁻¹ * ∑ j : Fin n, (r j * ξ j) ^ 2 / (1 - r j * ξ j) :=
      funext fun ξ ↦ distinguishabilityJ_def r ξ
    rw [hJ_eq]
    refine ContinuousOn.mul continuousOn_const ?_
    have hsum_cont : ∀ s : Finset (Fin n),
        ContinuousOn (fun ξ : Fin n → ℝ ↦ ∑ j ∈ s, (r j * ξ j) ^ 2 / (1 - r j * ξ j)) B := by
      intro s
      refine Finset.induction_on s continuousOn_const fun j s hj ih ↦ ?_
      simp only [Finset.sum_insert hj]
      refine ContinuousOn.add ?_ ih
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (continuousOn_const.mul (continuous_apply j).continuousOn).pow 2
      · exact continuousOn_const.sub (continuousOn_const.mul (continuous_apply j).continuousOn)
      · intro ξ hξ
        have hξj : ξ j ∈ Set.Icc (0 : ℝ) 1 := hξ j (Set.mem_univ j)
        exact (sub_pos.mpr (mul_lt_one_of_lt_one_of_Icc (hr j) hξj)).ne'
    exact hsum_cont Finset.univ

end AttainableRegions

/-! ### 3. Normalized rate-distortion-distinguishability optimization problems -/

section NormalizedOptimization

/-- Classical rate-distortion feasible set in normalized degrees of freedom `ξ ∈ [0, 1)^n`
satisfying `distortionOfXi lamOk ξ ≤ δ` (`\eqref{eq:rate-distortion}`,
`\eqref{eq:c0}`–`\eqref{eq:c1}`). -/
def rdFeasible {n : ℕ} (lamOk : Fin n → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ}

/-- Definitional unfolding of `rdFeasible`. -/
theorem rdFeasible_def {n : ℕ} (lamOk : Fin n → ℝ) (δ : ℝ) :
    rdFeasible lamOk δ = {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ} := by
  rfl

/-- Anomaly-agnostic RDD feasible set (`\eqref{eq:c0}`, `\eqref{eq:c1}`, `\eqref{eq:c2-a}`,
`arxiv.tex:547-554`). -/
def rddFeasibleZ {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) : Set (Fin n → ℝ) :=
  {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
    ω ≤ distinguishabilityZ (fun j ↦ 1 - α / lamOk j) ξ}

/-- Definitional unfolding of `rddFeasibleZ`. -/
theorem rddFeasibleZ_def {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    rddFeasibleZ lamOk α δ ω =
      {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
        ω ≤ distinguishabilityZ (fun j ↦ 1 - α / lamOk j) ξ} := by
  rfl

/-- Anomaly-aware RDD feasible set (`\eqref{eq:c0}`, `\eqref{eq:c1}`, `\eqref{eq:c2-b}`,
`arxiv.tex:547-550, 558`). -/
def rddFeasibleJ {n : ℕ} (lamOk r : Fin n → ℝ) (δ ω : ℝ) : Set (Fin n → ℝ) :=
  {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
    ω ≤ distinguishabilityJ r ξ}

/-- Definitional unfolding of `rddFeasibleJ`. -/
theorem rddFeasibleJ_def {n : ℕ} (lamOk r : Fin n → ℝ) (δ ω : ℝ) :
    rddFeasibleJ lamOk r δ ω =
      {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
        ω ≤ distinguishabilityJ r ξ} := by
  rfl

/-- Infimal classical rate-distortion bit rate `R(δ)` in normalized coordinates. -/
noncomputable def rdRate {n : ℕ} (lamOk : Fin n → ℝ) (δ : ℝ) : ℝ :=
  sInf (rateOfXi '' rdFeasible lamOk δ)

/-- Definitional unfolding of `rdRate`. -/
theorem rdRate_def {n : ℕ} (lamOk : Fin n → ℝ) (δ : ℝ) :
    rdRate lamOk δ = sInf (rateOfXi '' rdFeasible lamOk δ) := by
  rfl

/-- Infimal anomaly-agnostic RDD bit rate `ρ_Z(δ, ω)` (`\eqref{eq:q}`, `\eqref{eq:c2-a}`,
`arxiv.tex:546-554`). -/
noncomputable def rddRateZ {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) : ℝ :=
  sInf (rateOfXi '' rddFeasibleZ lamOk α δ ω)

/-- Definitional unfolding of `rddRateZ`. -/
theorem rddRateZ_def {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    rddRateZ lamOk α δ ω = sInf (rateOfXi '' rddFeasibleZ lamOk α δ ω) := by
  rfl

/-- Infimal anomaly-aware RDD bit rate `ρ_J(δ, ω)` (`\eqref{eq:q}`, `\eqref{eq:c2-b}`,
`arxiv.tex:546-550, 558`). -/
noncomputable def rddRateJ {n : ℕ} (lamOk r : Fin n → ℝ) (δ ω : ℝ) : ℝ :=
  sInf (rateOfXi '' rddFeasibleJ lamOk r δ ω)

/-- Definitional unfolding of `rddRateJ`. -/
theorem rddRateJ_def {n : ℕ} (lamOk r : Fin n → ℝ) (δ ω : ℝ) :
    rddRateJ lamOk r δ ω = sInf (rateOfXi '' rddFeasibleJ lamOk r δ ω) := by
  rfl

/-- Equivalent linear form of `rdFeasible` when `∑ j, lamOk j = n` (`\eqref{eq:c1}`). -/
theorem mem_rdFeasible_iff {n : ℕ} {lamOk : Fin n → ℝ}
    (hsum : ∑ j : Fin n, lamOk j = (n : ℝ)) (δ : ℝ) (ξ : Fin n → ℝ) :
    ξ ∈ rdFeasible lamOk δ ↔
      (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ (n : ℝ) - δ ≤ ∑ j : Fin n, lamOk j * ξ j := by
  simp only [rdFeasible_def, Set.mem_ofPred_eq, distortionOfXi_eq_sub hsum]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Equivalence between `rddFeasibleZ` and the explicit inequalities `\eqref{eq:c0}`,
`\eqref{eq:c1}`, and `\eqref{eq:c2-a}` (`arxiv.tex:547-554`). -/
theorem mem_rddFeasibleZ_iff {n : ℕ} {lamOk : Fin n → ℝ}
    (hsum : ∑ j : Fin n, lamOk j = (n : ℝ)) (α δ ω : ℝ) (ξ : Fin n → ℝ) :
    ξ ∈ rddFeasibleZ lamOk α δ ω ↔
      (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧
      (n : ℝ) - δ ≤ ∑ j : Fin n, lamOk j * ξ j ∧
      2 * ω * Real.log 2 ≤ |∑ j : Fin n, (1 - α / lamOk j) * ξ j| := by
  have hc : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  simp only [rddFeasibleZ_def, Set.mem_ofPred_eq, distortionOfXi_eq_sub hsum,
    distinguishabilityZ_def]
  have hdist : ∀ S : ℝ, ω ≤ (2 * Real.log 2)⁻¹ * S ↔ 2 * ω * Real.log 2 ≤ S := fun S ↦ by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  rw [hdist]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩

/-- Equivalence between `rddFeasibleJ` and the explicit inequalities `\eqref{eq:c0}`,
`\eqref{eq:c1}`, and `\eqref{eq:c2-b}` (`arxiv.tex:547-550, 558`). -/
theorem mem_rddFeasibleJ_iff {n : ℕ} {lamOk : Fin n → ℝ}
    (hsum : ∑ j : Fin n, lamOk j = (n : ℝ)) (r : Fin n → ℝ) (δ ω : ℝ) (ξ : Fin n → ℝ) :
    ξ ∈ rddFeasibleJ lamOk r δ ω ↔
      (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧
      (n : ℝ) - δ ≤ ∑ j : Fin n, lamOk j * ξ j ∧
      2 * ω * Real.log 2 ≤ ∑ j : Fin n, (r j * ξ j) ^ 2 / (1 - r j * ξ j) := by
  have hc : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  simp only [rddFeasibleJ_def, Set.mem_ofPred_eq, distortionOfXi_eq_sub hsum,
    distinguishabilityJ_def]
  have hdist : ∀ S : ℝ, ω ≤ (2 * Real.log 2)⁻¹ * S ↔ 2 * ω * Real.log 2 ≤ S := fun S ↦ by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  rw [hdist]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩

/-- `rateOfXi ξ` is nonnegative whenever `ξ j ∈ [0, 1)` for every coordinate `j`. -/
theorem rateOfXi_nonneg {n : ℕ} {ξ : Fin n → ℝ} (hξ : ∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ rateOfXi ξ := by
  rw [rateOfXi_def]
  have hsum_nonpos : ∑ j : Fin n, Real.log (1 - ξ j) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    exact Real.log_nonpos (sub_pos.mpr (hξ j).2).le (sub_le_self 1 (hξ j).1)
  have hneg_const : -(2 * Real.log 2)⁻¹ ≤ 0 := by
    have hpos : 0 < (2 * Real.log 2)⁻¹ :=
      inv_pos.mpr (mul_pos two_pos (Real.log_pos one_lt_two))
    linarith
  exact mul_nonneg_of_nonpos_of_nonpos hneg_const hsum_nonpos

/-- The image `rateOfXi '' S` is bounded below by `0` on any subset `S ⊆ [0, 1)^n`. -/
theorem bddBelow_rateOfXi_image {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : ∀ ξ ∈ S, ∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) :
    BddBelow (rateOfXi '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  exact rateOfXi_nonneg (hS ξ hξ)

/-- `rateOfXi '' rdFeasible lamOk δ` is bounded below by `0`. -/
theorem bddBelow_rateOfXi_rdFeasible {n : ℕ} (lamOk : Fin n → ℝ) (δ : ℝ) :
    BddBelow (rateOfXi '' rdFeasible lamOk δ) :=
  bddBelow_rateOfXi_image fun _ hξ ↦ hξ.1

/-- `rateOfXi '' rddFeasibleZ lamOk α δ ω` is bounded below by `0`. -/
theorem bddBelow_rateOfXi_rddFeasibleZ {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    BddBelow (rateOfXi '' rddFeasibleZ lamOk α δ ω) :=
  bddBelow_rateOfXi_image fun _ hξ ↦ hξ.1

/-- `rateOfXi '' rddFeasibleJ lamOk r δ ω` is bounded below by `0`. -/
theorem bddBelow_rateOfXi_rddFeasibleJ {n : ℕ} (lamOk r : Fin n → ℝ) (δ ω : ℝ) :
    BddBelow (rateOfXi '' rddFeasibleJ lamOk r δ ω) :=
  bddBelow_rateOfXi_image fun _ hξ ↦ hξ.1

/-- `rdRate lamOk δ` is always nonnegative (`0` if infeasible, `≥ 0` if feasible). -/
theorem rdRate_nonneg {n : ℕ} (lamOk : Fin n → ℝ) (δ : ℝ) : 0 ≤ rdRate lamOk δ :=
  Real.sInf_nonneg fun _ ⟨_, hξ, hy⟩ ↦ hy ▸ rateOfXi_nonneg hξ.1

/-- `rddRateZ lamOk α δ ω` is always nonnegative. -/
theorem rddRateZ_nonneg {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) : 0 ≤ rddRateZ lamOk α δ ω :=
  Real.sInf_nonneg fun _ ⟨_, hξ, hy⟩ ↦ hy ▸ rateOfXi_nonneg hξ.1

/-- `rddRateJ lamOk r δ ω` is always nonnegative. -/
theorem rddRateJ_nonneg {n : ℕ} (lamOk r : Fin n → ℝ) (δ ω : ℝ) : 0 ≤ rddRateJ lamOk r δ ω :=
  Real.sInf_nonneg fun _ ⟨_, hξ, hy⟩ ↦ hy ▸ rateOfXi_nonneg hξ.1

/-- Relaxing the distortion bound `δ₁ ≤ δ₂` enlarges `rddFeasibleZ`. -/
theorem rddFeasibleZ_mono_delta {n : ℕ} (lamOk : Fin n → ℝ) (α : ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (ω : ℝ) :
    rddFeasibleZ lamOk α δ₁ ω ⊆ rddFeasibleZ lamOk α δ₂ ω := by
  rintro ξ ⟨h1, h2, h3⟩
  exact ⟨h1, h2.trans hδ, h3⟩

/-- **Pareto antitone property in distortion `δ` (`rddRateZ`)**: when `δ₁ ≤ δ₂` and the tighter
problem is feasible, `rddRateZ lamOk α δ₂ ω ≤ rddRateZ lamOk α δ₁ ω`. -/
theorem rddRateZ_anti_delta {n : ℕ} (lamOk : Fin n → ℝ) (α : ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (ω : ℝ) (hne : (rddFeasibleZ lamOk α δ₁ ω).Nonempty) :
    rddRateZ lamOk α δ₂ ω ≤ rddRateZ lamOk α δ₁ ω :=
  csInf_le_csInf (bddBelow_rateOfXi_rddFeasibleZ lamOk α δ₂ ω) (hne.image rateOfXi)
    (Set.image_mono (rddFeasibleZ_mono_delta lamOk α hδ ω))

/-- Tightening the distinguishability bound `ω₁ ≤ ω₂` shrinks `rddFeasibleZ`. -/
theorem rddFeasibleZ_anti_omega {n : ℕ} (lamOk : Fin n → ℝ) (α δ : ℝ) {ω₁ ω₂ : ℝ}
    (hω : ω₁ ≤ ω₂) :
    rddFeasibleZ lamOk α δ ω₂ ⊆ rddFeasibleZ lamOk α δ ω₁ := by
  rintro ξ ⟨h1, h2, h3⟩
  exact ⟨h1, h2, hω.trans h3⟩

/-- **Pareto monotone property in distinguishability `ω` (`rddRateZ`)**: when `ω₁ ≤ ω₂` and the
tighter problem is feasible, `rddRateZ lamOk α δ ω₁ ≤ rddRateZ lamOk α δ ω₂`. -/
theorem rddRateZ_mono_omega {n : ℕ} (lamOk : Fin n → ℝ) (α δ : ℝ) {ω₁ ω₂ : ℝ}
    (hω : ω₁ ≤ ω₂) (hne : (rddFeasibleZ lamOk α δ ω₂).Nonempty) :
    rddRateZ lamOk α δ ω₁ ≤ rddRateZ lamOk α δ ω₂ :=
  csInf_le_csInf (bddBelow_rateOfXi_rddFeasibleZ lamOk α δ ω₁) (hne.image rateOfXi)
    (Set.image_mono (rddFeasibleZ_anti_omega lamOk α δ hω))

/-- Relaxing the distortion bound `δ₁ ≤ δ₂` enlarges `rddFeasibleJ`. -/
theorem rddFeasibleJ_mono_delta {n : ℕ} (lamOk r : Fin n → ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (ω : ℝ) :
    rddFeasibleJ lamOk r δ₁ ω ⊆ rddFeasibleJ lamOk r δ₂ ω := by
  rintro ξ ⟨h1, h2, h3⟩
  exact ⟨h1, h2.trans hδ, h3⟩

/-- **Pareto antitone property in distortion `δ` (`rddRateJ`)**: when `δ₁ ≤ δ₂` and the tighter
problem is feasible, `rddRateJ lamOk r δ₂ ω ≤ rddRateJ lamOk r δ₁ ω`. -/
theorem rddRateJ_anti_delta {n : ℕ} (lamOk r : Fin n → ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (ω : ℝ) (hne : (rddFeasibleJ lamOk r δ₁ ω).Nonempty) :
    rddRateJ lamOk r δ₂ ω ≤ rddRateJ lamOk r δ₁ ω :=
  csInf_le_csInf (bddBelow_rateOfXi_rddFeasibleJ lamOk r δ₂ ω) (hne.image rateOfXi)
    (Set.image_mono (rddFeasibleJ_mono_delta lamOk r hδ ω))

/-- Tightening the distinguishability bound `ω₁ ≤ ω₂` shrinks `rddFeasibleJ`. -/
theorem rddFeasibleJ_anti_omega {n : ℕ} (lamOk r : Fin n → ℝ) (δ : ℝ) {ω₁ ω₂ : ℝ}
    (hω : ω₁ ≤ ω₂) :
    rddFeasibleJ lamOk r δ ω₂ ⊆ rddFeasibleJ lamOk r δ ω₁ := by
  rintro ξ ⟨h1, h2, h3⟩
  exact ⟨h1, h2, hω.trans h3⟩

/-- **Pareto monotone property in distinguishability `ω` (`rddRateJ`)**: when `ω₁ ≤ ω₂` and the
tighter problem is feasible, `rddRateJ lamOk r δ ω₁ ≤ rddRateJ lamOk r δ ω₂`. -/
theorem rddRateJ_mono_omega {n : ℕ} (lamOk r : Fin n → ℝ) (δ : ℝ) {ω₁ ω₂ : ℝ}
    (hω : ω₁ ≤ ω₂) (hne : (rddFeasibleJ lamOk r δ ω₂).Nonempty) :
    rddRateJ lamOk r δ ω₁ ≤ rddRateJ lamOk r δ ω₂ :=
  csInf_le_csInf (bddBelow_rateOfXi_rddFeasibleJ lamOk r δ ω₁) (hne.image rateOfXi)
    (Set.image_mono (rddFeasibleJ_anti_omega lamOk r δ hω))

/-- At `ω = 0`, the anomaly-agnostic constraint `0 ≤ Z(ξ)` holds identically, so `rddFeasibleZ`
coincides with `rdFeasible`. -/
theorem rddFeasibleZ_zero_eq_rdFeasible {n : ℕ} (lamOk : Fin n → ℝ) (α δ : ℝ) :
    rddFeasibleZ lamOk α δ 0 = rdFeasible lamOk δ := by
  ext ξ
  simp only [rddFeasibleZ_def, rdFeasible_def, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hnonneg : 0 ≤ distinguishabilityZ (fun j ↦ 1 - α / lamOk j) ξ := by
    rw [distinguishabilityZ_def]
    positivity
  exact and_iff_left hnonneg

/-- At `ω = 0`, `rddRateZ lamOk α δ 0` reduces to the classical rate-distortion function
`rdRate lamOk δ`. -/
theorem rddRateZ_zero_eq_rdRate {n : ℕ} (lamOk : Fin n → ℝ) (α δ : ℝ) :
    rddRateZ lamOk α δ 0 = rdRate lamOk δ := by
  rw [rddRateZ_def, rddFeasibleZ_zero_eq_rdFeasible, rdRate_def]

/-- At `ω = 0` and `r j ≤ 1`, the anomaly-aware constraint `0 ≤ J(ξ)` holds on `[0, 1)^n`, so
`rddFeasibleJ` coincides with `rdFeasible`. -/
theorem rddFeasibleJ_zero_eq_rdFeasible {n : ℕ} (lamOk : Fin n → ℝ) {r : Fin n → ℝ}
    (hr : ∀ j, r j ≤ 1) (δ : ℝ) :
    rddFeasibleJ lamOk r δ 0 = rdFeasible lamOk δ := by
  ext ξ
  simp only [rddFeasibleJ_def, rdFeasible_def, Set.mem_ofPred_eq]
  refine and_congr_right fun hξ ↦ ?_
  have hnonneg : 0 ≤ distinguishabilityJ r ξ := by
    rw [distinguishabilityJ_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hlt1 : r j * ξ j < 1 := by
      rcases eq_or_lt_of_le (hξ j).1 with h0 | hpos
      · simp [← h0]
      · exact (mul_le_of_le_one_left hpos.le (hr j)).trans_lt (hξ j).2
    have hden : 0 < 1 - r j * ξ j := sub_pos.mpr hlt1
    positivity
  exact and_iff_left hnonneg

/-- At `ω = 0` and `r j ≤ 1`, `rddRateJ lamOk r δ 0` reduces to the classical rate-distortion
function `rdRate lamOk δ`. -/
theorem rddRateJ_zero_eq_rdRate {n : ℕ} (lamOk : Fin n → ℝ) {r : Fin n → ℝ}
    (hr : ∀ j, r j ≤ 1) (δ : ℝ) :
    rddRateJ lamOk r δ 0 = rdRate lamOk δ := by
  rw [rddRateJ_def, rddFeasibleJ_zero_eq_rdFeasible lamOk hr δ, rdRate_def]

end NormalizedOptimization

/-! ### 4. Section IV-A disjunction decomposition of anomaly-agnostic RDD -/

section DisjunctionDecomposition

/-- Positive linear branch of the anomaly-agnostic RDD feasible set (`arxiv.tex:595`). -/
def rddFeasibleZPos {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) : Set (Fin n → ℝ) :=
  {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
    2 * ω * Real.log 2 ≤ ∑ j : Fin n, (1 - α / lamOk j) * ξ j}

/-- Definitional unfolding of `rddFeasibleZPos`. -/
theorem rddFeasibleZPos_def {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    rddFeasibleZPos lamOk α δ ω =
      {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
        2 * ω * Real.log 2 ≤ ∑ j : Fin n, (1 - α / lamOk j) * ξ j} := by
  rfl

/-- Negative linear branch of the anomaly-agnostic RDD feasible set (`arxiv.tex:597`). -/
def rddFeasibleZNeg {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) : Set (Fin n → ℝ) :=
  {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
    ∑ j : Fin n, (1 - α / lamOk j) * ξ j ≤ -(2 * ω * Real.log 2)}

/-- Definitional unfolding of `rddFeasibleZNeg`. -/
theorem rddFeasibleZNeg_def {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    rddFeasibleZNeg lamOk α δ ω =
      {ξ | (∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1) ∧ distortionOfXi lamOk ξ ≤ δ ∧
        ∑ j : Fin n, (1 - α / lamOk j) * ξ j ≤ -(2 * ω * Real.log 2)} := by
  rfl

/-- Infimal bit rate over the positive branch `rddFeasibleZPos`. -/
noncomputable def rddRateZPos {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) : ℝ :=
  sInf (rateOfXi '' rddFeasibleZPos lamOk α δ ω)

/-- Definitional unfolding of `rddRateZPos`. -/
theorem rddRateZPos_def {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    rddRateZPos lamOk α δ ω = sInf (rateOfXi '' rddFeasibleZPos lamOk α δ ω) := by
  rfl

/-- Infimal bit rate over the negative branch `rddFeasibleZNeg`. -/
noncomputable def rddRateZNeg {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) : ℝ :=
  sInf (rateOfXi '' rddFeasibleZNeg lamOk α δ ω)

/-- Definitional unfolding of `rddRateZNeg`. -/
theorem rddRateZNeg_def {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    rddRateZNeg lamOk α δ ω = sInf (rateOfXi '' rddFeasibleZNeg lamOk α δ ω) := by
  rfl

/-- **Section IV-A disjunction decomposition (`arxiv.tex:593-598`)**: the anomaly-agnostic RDD
feasible set `rddFeasibleZ` decomposes into the union of the two linear-constraint branches
`rddFeasibleZPos` and `rddFeasibleZNeg`. -/
theorem rddFeasibleZ_eq_union {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    rddFeasibleZ lamOk α δ ω = rddFeasibleZPos lamOk α δ ω ∪ rddFeasibleZNeg lamOk α δ ω := by
  have hc : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  ext ξ
  simp only [rddFeasibleZ_def, rddFeasibleZPos_def, rddFeasibleZNeg_def, Set.mem_union,
    Set.mem_ofPred_eq, distinguishabilityZ_def]
  have habs_iff : ω ≤ (2 * Real.log 2)⁻¹ * |∑ j : Fin n, (1 - α / lamOk j) * ξ j| ↔
      2 * ω * Real.log 2 ≤ ∑ j : Fin n, (1 - α / lamOk j) * ξ j ∨
        ∑ j : Fin n, (1 - α / lamOk j) * ξ j ≤ -(2 * ω * Real.log 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, le_abs, le_neg]
    constructor
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  rw [habs_iff]
  tauto

private lemma Ico_zero_one_convex_combo {x y a b : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * x + b * y ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2
  · have hax : a * x < a * 1 := mul_lt_mul_of_pos_left hx.2 hapos
    have hby : b * y ≤ b * 1 := mul_le_mul_of_nonneg_left hy.2.le hb
    linarith

private lemma distortionOfXi_convex_combo {n : ℕ} (lamOk x y : Fin n → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    distortionOfXi lamOk (a • x + b • y) =
      a * distortionOfXi lamOk x + b * distortionOfXi lamOk y := by
  simp only [distortionOfXi_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
  subst ha_eq
  ring

private lemma linear_sum_convex_combo {n : ℕ} (c x y : Fin n → ℝ) (a b : ℝ) :
    ∑ j : Fin n, c j * ((a • x + b • y) j) =
      a * (∑ j : Fin n, c j * x j) + b * (∑ j : Fin n, c j * y j) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The positive branch `rddFeasibleZPos lamOk α δ ω` is a convex subset of `Fin n → ℝ`
(`arxiv.tex:600`). -/
theorem convex_rddFeasibleZPos {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    Convex ℝ (rddFeasibleZPos lamOk α δ ω) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ Ico_zero_one_convex_combo (hx.1 j) (hy.1 j) ha hb hab, ?_, ?_⟩
  · rw [distortionOfXi_convex_combo lamOk x y hab]
    have hax : a * distortionOfXi lamOk x ≤ a * δ := mul_le_mul_of_nonneg_left hx.2.1 ha
    have hby : b * distortionOfXi lamOk y ≤ b * δ := mul_le_mul_of_nonneg_left hy.2.1 hb
    have hδ : a * δ + b * δ = δ := by linear_combination δ * hab
    linarith
  · rw [linear_sum_convex_combo]
    have hax : a * (2 * ω * Real.log 2) ≤ a * ∑ j : Fin n, (1 - α / lamOk j) * x j :=
      mul_le_mul_of_nonneg_left hx.2.2 ha
    have hby : b * (2 * ω * Real.log 2) ≤ b * ∑ j : Fin n, (1 - α / lamOk j) * y j :=
      mul_le_mul_of_nonneg_left hy.2.2 hb
    have hω : a * (2 * ω * Real.log 2) + b * (2 * ω * Real.log 2) = 2 * ω * Real.log 2 := by
      linear_combination (2 * ω * Real.log 2) * hab
    linarith

/-- The negative branch `rddFeasibleZNeg lamOk α δ ω` is a convex subset of `Fin n → ℝ`
(`arxiv.tex:600`). -/
theorem convex_rddFeasibleZNeg {n : ℕ} (lamOk : Fin n → ℝ) (α δ ω : ℝ) :
    Convex ℝ (rddFeasibleZNeg lamOk α δ ω) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ Ico_zero_one_convex_combo (hx.1 j) (hy.1 j) ha hb hab, ?_, ?_⟩
  · rw [distortionOfXi_convex_combo lamOk x y hab]
    have hax : a * distortionOfXi lamOk x ≤ a * δ := mul_le_mul_of_nonneg_left hx.2.1 ha
    have hby : b * distortionOfXi lamOk y ≤ b * δ := mul_le_mul_of_nonneg_left hy.2.1 hb
    have hδ : a * δ + b * δ = δ := by linear_combination δ * hab
    linarith
  · rw [linear_sum_convex_combo]
    have hax : a * ∑ j : Fin n, (1 - α / lamOk j) * x j ≤ a * -(2 * ω * Real.log 2) :=
      mul_le_mul_of_nonneg_left hx.2.2 ha
    have hby : b * ∑ j : Fin n, (1 - α / lamOk j) * y j ≤ b * -(2 * ω * Real.log 2) :=
      mul_le_mul_of_nonneg_left hy.2.2 hb
    have hω : a * -(2 * ω * Real.log 2) + b * -(2 * ω * Real.log 2) = -(2 * ω * Real.log 2) := by
      linear_combination -(2 * ω * Real.log 2) * hab
    linarith

private lemma log_concave_combo {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
  have hz : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos hx) (mul_nonneg hb hy.le)
  have h1 : Real.log (x / (a * x + b * y)) ≤ x / (a * x + b * y) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hz)
  have h2 : Real.log (y / (a * x + b * y)) ≤ y / (a * x + b * y) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy hz)
  rw [Real.log_div hx.ne' hz.ne'] at h1
  rw [Real.log_div hy.ne' hz.ne'] at h2
  have hmul : a * (Real.log x - Real.log (a * x + b * y)) +
      b * (Real.log y - Real.log (a * x + b * y)) ≤
      a * (x / (a * x + b * y) - 1) + b * (y / (a * x + b * y) - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * (x / (a * x + b * y) - 1) + b * (y / (a * x + b * y) - 1) = 0 := by
    field_simp [hz.ne']
    linear_combination -(a * x + b * y) * hab
  have hlhs : a * (Real.log x - Real.log (a * x + b * y)) +
      b * (Real.log y - Real.log (a * x + b * y)) =
      a * Real.log x + b * Real.log y - Real.log (a * x + b * y) := by
    linear_combination -Real.log (a * x + b * y) * hab
  linarith

/-- The normalized rate objective `rateOfXi ξ = -(2 ln 2)⁻¹ ∑ j, ln(1 - ξ_j)` is convex on
`{ξ | ∀ j, ξ j < 1}` (`arxiv.tex:546, 600`). -/
theorem convexOn_rateOfXi {n : ℕ} :
    ConvexOn ℝ {ξ : Fin n → ℝ | ∀ j, ξ j < 1} rateOfXi := by
  have hdom : Convex ℝ {ξ : Fin n → ℝ | ∀ j, ξ j < 1} := by
    intro x hx y hy a b ha hb hab j
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy j
    · have hax : a * x j < a * 1 := mul_lt_mul_of_pos_left (hx j) hapos
      have hby : b * y j ≤ b * 1 := mul_le_mul_of_nonneg_left (hy j).le hb
      linarith
  refine ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hneg_const : -(2 * Real.log 2)⁻¹ ≤ 0 := by
    have hpos : 0 < (2 * Real.log 2)⁻¹ :=
      inv_pos.mpr (mul_pos two_pos (Real.log_pos one_lt_two))
    linarith
  have hsum_ge : a * ∑ j : Fin n, Real.log (1 - x j) + b * ∑ j : Fin n, Real.log (1 - y j) ≤
      ∑ j : Fin n, Real.log (1 - (a • x + b • y) j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcomb : a * (1 - x j) + b * (1 - y j) = 1 - (a • x + b • y) j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
      subst ha_eq
      ring
    rw [← hcomb]
    exact log_concave_combo (sub_pos.mpr (hx j)) (sub_pos.mpr (hy j)) ha hb hab
  simp only [rateOfXi_def, smul_eq_mul]
  calc -(2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (1 - (a • x + b • y) j)
      ≤ -(2 * Real.log 2)⁻¹ *
          (a * ∑ j : Fin n, Real.log (1 - x j) + b * ∑ j : Fin n, Real.log (1 - y j)) :=
        mul_le_mul_of_nonpos_left hsum_ge hneg_const
    _ = a * (-(2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (1 - x j)) +
          b * (-(2 * Real.log 2)⁻¹ * ∑ j : Fin n, Real.log (1 - y j)) := by ring

/-- Restriction of `convexOn_rateOfXi` to the feasible cube `[0, 1)^n`. -/
theorem convexOn_rateOfXi_Ico {n : ℕ} :
    ConvexOn ℝ {ξ : Fin n → ℝ | ∀ j, ξ j ∈ Set.Ico (0 : ℝ) 1} rateOfXi := by
  refine convexOn_rateOfXi.subset (fun _ hξ j ↦ (hξ j).2) ?_
  intro x hx y hy a b ha hb hab j
  exact Ico_zero_one_convex_combo (hx j) (hy j) ha hb hab

/-- **Two-branch reduction (`arxiv.tex:593-600`)**: when both `rddFeasibleZPos` and
`rddFeasibleZNeg` are nonempty, the minimum anomaly-agnostic RDD rate `rddRateZ` equals the
smaller of the two convex branch infima `rddRateZPos` and `rddRateZNeg`. -/
theorem rddRateZ_eq_min {n : ℕ} {lamOk : Fin n → ℝ} {α δ ω : ℝ}
    (hpos : (rddFeasibleZPos lamOk α δ ω).Nonempty)
    (hneg : (rddFeasibleZNeg lamOk α δ ω).Nonempty) :
    rddRateZ lamOk α δ ω = min (rddRateZPos lamOk α δ ω) (rddRateZNeg lamOk α δ ω) := by
  rw [rddRateZ_def, rddFeasibleZ_eq_union, Set.image_union, rddRateZPos_def, rddRateZNeg_def]
  exact csInf_union
    (bddBelow_rateOfXi_image fun _ hξ ↦ hξ.1) (hpos.image rateOfXi)
    (bddBelow_rateOfXi_image fun _ hξ ↦ hξ.1) (hneg.image rateOfXi)

end DisjunctionDecomposition

/-! ### 5. Multidimensional non-vacuity check on the intended domain -/

section NonVacuity

/-- **Intended-domain joint non-vacuity check (`n = 2`)**: exhibits a non-degenerate
2-dimensional source variance vector `lamOk = ![3 / 2, 1 / 2]` with trace `2`, unit energy scale
`α = 1`, interior normalized parameter vector `ξ = ![1 / 3, 2 / 3] ∈ (0, 1)^2`, and corresponding
error variances `θ j = lamOk j * (1 - ξ j)` such that the `4 × 4` Gaussian-additive joint
covariance is strictly positive definite, the distortion lies strictly in `(0, 2)`, both
distinguishability measures `Z` and `J` and the bit rate are strictly positive, and the resulting
pairs lie in `domainHZ` and `domainHJ`. -/
theorem exists_nondegenerate_rdd_pareto_witness :
    ∃ (lamOk ξ θ : Fin 2 → ℝ) (α : ℝ),
      (∀ j, 0 < lamOk j) ∧
      ∑ j : Fin 2, lamOk j = (2 : ℝ) ∧
      α = 1 ∧
      (∀ j, ξ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ j, θ j = lamOk j * (1 - ξ j)) ∧
      (gaussianAdditiveJointCov lamOk θ).PosDef ∧
      0 < distortionOfXi lamOk ξ ∧
      distortionOfXi lamOk ξ < 2 ∧
      0 < distinguishabilityZ (fun j ↦ 1 - α / lamOk j) ξ ∧
      0 < distinguishabilityJ (fun j ↦ 1 - α / lamOk j) ξ ∧
      0 < rateBits (gaussianAdditiveLaw lamOk θ) ∧
      (distortionOfXi lamOk ξ, distinguishabilityZ (fun j ↦ 1 - α / lamOk j) ξ) ∈
        domainHZ lamOk (fun j ↦ 1 - α / lamOk j) ∧
      (distortionOfXi lamOk ξ, distinguishabilityJ (fun j ↦ 1 - α / lamOk j) ξ) ∈
        domainHJ lamOk (fun j ↦ 1 - α / lamOk j) := by
  let lamOk : Fin 2 → ℝ := ![3 / 2, 1 / 2]
  let ξ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let θ : Fin 2 → ℝ := fun j ↦ lamOk j * (1 - ξ j)
  refine ⟨lamOk, ξ, θ, 1, ?_, ?_, rfl, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [lamOk]
  · simp [lamOk, Fin.sum_univ_two]; norm_num
  · intro j; fin_cases j <;> simp [ξ] <;> norm_num
  · refine gaussianAdditiveJointCov_posDef ?_ ?_
    · intro j; fin_cases j <;> simp [θ, lamOk, ξ] <;> norm_num
    · intro j; fin_cases j <;> simp [θ, lamOk, ξ]
  · simp [distortionOfXi_def, lamOk, ξ, Fin.sum_univ_two]; norm_num
  · simp [distortionOfXi_def, lamOk, ξ, Fin.sum_univ_two]; norm_num
  · rw [distinguishabilityZ_def]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_ne : ∑ j : Fin 2, (1 - 1 / lamOk j) * ξ j ≠ 0 := by
      simp [lamOk, ξ, Fin.sum_univ_two]; norm_num
    exact mul_pos (inv_pos.mpr (mul_pos two_pos hlog2)) (abs_pos.mpr hsum_ne)
  · rw [distinguishabilityJ_def]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_pos : 0 < ∑ j : Fin 2, ((1 - 1 / lamOk j) * ξ j) ^ 2 /
        (1 - (1 - 1 / lamOk j) * ξ j) := by
      simp [lamOk, ξ, Fin.sum_univ_two]; norm_num
    exact mul_pos (inv_pos.mpr (mul_pos two_pos hlog2)) hsum_pos
  · have hθ0 : ∀ j : Fin 2, 0 < θ j := fun j ↦ by
      fin_cases j <;> simp [θ, lamOk, ξ] <;> norm_num
    have hθ1 : ∀ j : Fin 2, θ j ≤ lamOk j := fun j ↦ by
      fin_cases j <;> simp [θ, lamOk, ξ]; norm_num
    rw [gaussianAdditiveLaw_rateBits hθ0 hθ1]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_pos : 0 < ∑ j : Fin 2, Real.log (lamOk j / θ j) := by
      simp only [Fin.sum_univ_two, θ, lamOk, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hl0 : 0 < Real.log ((3 / 2) / ((3 / 2) * (1 - 1 / 3))) :=
        Real.log_pos (by norm_num)
      have hl1 : 0 < Real.log ((1 / 2) / ((1 / 2) * (1 - 2 / 3))) :=
        Real.log_pos (by norm_num)
      linarith
    exact mul_pos (inv_pos.mpr (mul_pos two_pos hlog2)) hsum_pos
  · exact (mem_domainHZ_iff _ _ _).mpr
      ⟨ξ, fun j ↦ by fin_cases j <;> simp [ξ] <;> norm_num, rfl, rfl⟩
  · exact (mem_domainHJ_iff _ _ _).mpr
      ⟨ξ, fun j ↦ by fin_cases j <;> simp [ξ] <;> norm_num, rfl, rfl⟩

end NonVacuity

end Papers.arxiv_2509_24805
