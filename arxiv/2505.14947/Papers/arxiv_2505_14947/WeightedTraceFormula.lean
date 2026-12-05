module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2505_14947.Defs
public import Papers.arxiv_2505_14947.UnweightedTraceFormula

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2505_14947.EigenvalueSpeed

/-!
# Weighted and Positive-Generator Finite-Dimensional Trace Formulas

This module formalizes the weighted trace formula and the positive-generator trace formula from
Tianhong Zhao, *A finite dimensional trace formula* (`arXiv:2505.14947v1`), under standard Lean
axioms:

* the unit `1`-eigenvector existence lemma (`exists_unit_fixedVector_of_simple`) and Dirac-ket
  representation of the weighted point-mass coefficients (`weightedPointMassCoeff_eq_inner`);
* the compact-support weighted trace formula without extra right-hand side growth assumptions
  (`theorem_2_4_weighted_trace_formula_hasCompactSupport`);
* the `𝓢'(ℝ, ℂ)` weighted trace formula under summable spectral point masses
  (`theorem_2_4_weighted_trace_formula_of_summable_rhs`) and under the repaired local `Icc`
  polynomial growth bound (`theorem_2_4_weighted_trace_formula`,
  `theorem_1_1_weighted_trace_formula`), together with the Abel–Poisson regularized spectral
  representation and `t → 1⁻` convergence (`theorem_2_4_abelPoisson_eigenvalue_limit`);
* smoothness and uniform boundedness of `deriv U` from a uniformly bounded unitary generator
  (`continuous_deriv_of_contDiff`, `isUniformlyBoundedMatrix_deriv_of_unitary`);
* the positive-generator trace formula (`corollary_2_5_positive_generator_trace_formula`,
  `theorem_1_2_positive_generator_trace_formula`), requiring no extra right-hand side growth
  condition.

## Main declarations

* `Papers.«arxiv-2505.14947».exists_unit_fixedVector_of_simple`
* `Papers.«arxiv-2505.14947».weightedPointMassCoeff_eq_inner`
* `Papers.«arxiv-2505.14947».theorem_2_4_weighted_trace_formula_hasCompactSupport`
* `Papers.«arxiv-2505.14947».theorem_2_4_weighted_trace_formula_of_summable_rhs`
* `Papers.«arxiv-2505.14947».theorem_2_4_weighted_trace_formula`
* `Papers.«arxiv-2505.14947».theorem_2_4_abelPoisson_eigenvalue_limit`
* `Papers.«arxiv-2505.14947».theorem_1_1_weighted_trace_formula`
* `Papers.«arxiv-2505.14947».continuous_deriv_of_contDiff`
* `Papers.«arxiv-2505.14947».isUniformlyBoundedMatrix_deriv_of_unitary`
* `Papers.«arxiv-2505.14947».weightedPointMassCoeff_deriv_eq_I_of_posDef`
* `Papers.«arxiv-2505.14947».corollary_2_5_positive_generator_trace_formula`
* `Papers.«arxiv-2505.14947».theorem_1_2_positive_generator_trace_formula`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  - Section 1, Theorem 1.1 (lines 99–103): `theorem_1_1_weighted_trace_formula`.
  - Section 1, Theorem 1.2 (lines 104–107): `theorem_1_2_positive_generator_trace_formula`.
  - Section 2, Theorem 2.4 (lines 185–200): `theorem_2_4_weighted_trace_formula_hasCompactSupport`,
    `theorem_2_4_weighted_trace_formula_of_summable_rhs`, `theorem_2_4_weighted_trace_formula`,
    `theorem_2_4_abelPoisson_eigenvalue_limit`.
  - Section 2, Corollary 2.5 (lines 201–208): `corollary_2_5_positive_generator_trace_formula`.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap Set Topology
open scoped ComplexOrder ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2505_14947

/-! ### Weighted Trace Formula (Theorems 2.4 and 1.1) -/

section WeightedTraceFormula

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At a simple zero `k₀` of `spectralDet U`, there exists a unit `1`-eigenvector of `U k₀`. -/
theorem exists_unit_fixedVector_of_simple
    {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hU : U k₀ ∈ Matrix.unitaryGroup n ℂ)
    (hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀)
    (hdet0 : spectralDet U k₀ = 0)
    (hderiv0 : deriv (spectralDet U) k₀ ≠ 0) :
    ∃ v : EuclideanSpace ℂ n, (U k₀).toEuclideanLin v = v ∧ ‖v‖ = 1 := by
  have hdim : Module.finrank ℂ (fixedSubspace (U k₀)) = 1 :=
    finrank_fixedSubspace_eq_one_of_simple (isStarNormal_of_mem_unitary hU) hUdiff hdet0 hderiv0
  have hne_bot : fixedSubspace (U k₀) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hw_eig : (U k₀).toEuclideanLin w = w := (mem_fixedSubspace_iff (U k₀) w).mp hw_mem
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  refine ⟨(‖w‖⁻¹ : ℂ) • w, ?_, ?_⟩
  · rw [map_smul, hw_eig]
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hnw]

/-- Dirac-ket representation of the weighted trace point-mass coefficient at a simple zero `k₀`
of `spectralDet U` for any unit `1`-eigenvector `v` of `U k₀`. -/
theorem weightedPointMassCoeff_eq_inner
    {U A : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hU : U k₀ ∈ Matrix.unitaryGroup n ℂ)
    (hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀)
    (hdet0 : spectralDet U k₀ = 0)
    (hderiv0 : deriv (spectralDet U) k₀ ≠ 0)
    {v : EuclideanSpace ℂ n} (hv : (U k₀).toEuclideanLin v = v) (hvn : ‖v‖ = 1) :
    fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ) =
      ⟪v, (A k₀).toEuclideanLin v⟫_ℂ / (‖⟪v, (deriv U k₀).toEuclideanLin v⟫_ℂ‖ : ℂ) := by
  have hdim : Module.finrank ℂ (fixedSubspace (U k₀)) = 1 :=
    finrank_fixedSubspace_eq_one_of_simple (isStarNormal_of_mem_unitary hU) hUdiff hdet0 hderiv0
  rw [fixedRayleigh_eq_inner_of_finrank_eq_one hdim hv hvn,
    eigenvalueSpeed_eq_inner_of_finrank_eq_one hdim hv hvn]

/-- Compact-support form of Theorem 2.4: for every compactly supported `g : 𝓢(ℝ, ℂ)` with
summable Fourier traces, the weighted trace formula holds with no extra right-hand side growth
condition. -/
theorem theorem_2_4_weighted_trace_formula_hasCompactSupport
    {U A : ℝ → Matrix n n ℂ} {g : 𝓢(ℝ, ℂ)}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAsmooth : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ A)
    (hAb : IsUniformlyBoundedMatrix A)
    (hg_supp : HasCompactSupport (g : ℝ → ℂ))
    {a b : ℝ} (hab : a < b) (htsupp : tsupport (g : ℝ → ℂ) ⊆ Set.Ioo a b)
    (hsum_g : Summable (fun m : ℤ ↦ weightedTraceDist U A m g)) :
    (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g =
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple a b).toFinset,
        (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀ := by
  have hAc : Continuous A := by
    open scoped Matrix.Norms.Elementwise in exact hAsmooth.continuous
  exact weightedTraceFormula_hasCompactSupport hUc hU hsimple hAc hAb hg_supp hab htsupp hsum_g

/-- Theorem 2.4 under explicit Schwartz summability of both the Fourier-trace side and the
spectral point-mass side: equality holds as `HasSum` expansions in `𝓢'(ℝ, ℂ)` and pointwise on
every `g : 𝓢(ℝ, ℂ)`. -/
theorem theorem_2_4_weighted_trace_formula_of_summable_rhs
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ A)
    (hAb : IsUniformlyBoundedMatrix A)
    (hsumL : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U A m g))
    (hsumR : ∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1)) :
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) •
          TemperedDistribution.delta k₀.1) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
            (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1 := by
  have hAc_cont : Continuous A := by
    open scoped Matrix.Norms.Elementwise in exact hAc.continuous
  have hsumR' : ∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      ((1 : ℂ) * (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ))) * g k₀.1) :=
    fun g ↦ by simpa only [one_mul] using hsumR g
  obtain ⟨S, hSL, hSR, hpt⟩ :=
    traceFormula_of_summable_rhs hUc hU hsimple hAc_cont hAb (1 : ℂ) hsumL hsumR'
  refine ⟨S, hSL, ?_, fun g ↦ ?_⟩
  · simpa only [one_mul] using hSR
  · simpa only [one_mul] using hpt g

/-- Theorem 2.4 of Zhao (`arXiv:2505.14947v1`), under the repaired local `Icc` polynomial growth
condition on spectral weights: establishes absolute summability of the spectral point-mass series on
`𝓢(ℝ, ℂ)`, `HasSum` equality in `𝓢'(ℝ, ℂ)`, and pointwise equality on every `g : 𝓢(ℝ, ℂ)`. -/
theorem theorem_2_4_weighted_trace_formula
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAsmooth : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ A)
    (hAb : IsUniformlyBoundedMatrix A)
    (hsumL : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U A m g))
    (hpoly : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ m : ℤ,
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)‖ ≤
          C * (1 + |(m : ℝ)|) ^ K) :
    (∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      ‖(fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1‖)) ∧
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) •
          TemperedDistribution.delta k₀.1) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
            (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1 := by
  obtain ⟨C, K, hC, hpoly_le⟩ := hpoly
  have hsum_norm : ∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      ‖(fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1‖) :=
    summable_of_poly_growth_Icc hUc hU hsimple hC hpoly_le
  have hsumR : ∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
      (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1) :=
    fun g ↦ (hsum_norm g).of_norm
  exact ⟨hsum_norm,
    theorem_2_4_weighted_trace_formula_of_summable_rhs hUc hU hsimple hAsmooth hAb hsumL hsumR⟩

/-- Regularized Abel–Poisson spectral identity and `t → 1⁻` limit for Theorem 2.4: for `|t| < 1`,
`∑' m, t^{|m|} weightedTraceDist U A m g` equals the integral of the pointwise spectral Poisson
sum, which at every `k` diagonalizes over unitary eigenbases of `U k` and converges as `t → 1⁻`
to the weighted spectral point-mass sum. -/
theorem theorem_2_4_abelPoisson_eigenvalue_limit
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAsmooth : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ A)
    (hAb : IsUniformlyBoundedMatrix A)
    (hsumL : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U A m g))
    (hpoly : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ m : ℤ,
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)‖ ≤
          C * (1 + |(m : ℝ)|) ^ K)
    (g : 𝓢(ℝ, ℂ)) :
    (∀ {t : ℝ}, |t| < 1 →
      (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, (t ^ m.natAbs : ℂ) * weightedTraceDist U A m g =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ k : ℝ, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k) ∧
    (∀ k : ℝ, ∃ V ∈ Matrix.unitaryGroup n ℂ, ∃ d : n → ℂ,
      U k = V * Matrix.diagonal d * star V) ∧
    (∀ {t : ℝ}, |t| < 1 → ∀ (k : ℝ) {V : Matrix n n ℂ} {d : n → ℂ},
      V ∈ Matrix.unitaryGroup n ℂ → U k = V * Matrix.diagonal d * star V →
      (1 / (2 * Real.pi : ℂ)) * (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) =
        (1 / (2 * Real.pi : ℂ)) * ∑ i : n,
          (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - d i‖ ^ 2 : ℝ) : ℂ) *
            ⟪V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)),
              (A k).toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ) ∧
    Tendsto
      (fun t : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, (t ^ m.natAbs : ℂ) * weightedTraceDist U A m g)
      (𝓝[<] 1)
      (𝓝 (∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
        (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1)) ∧
    Tendsto
      (fun t : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ k : ℝ, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
      (𝓝[<] 1)
      (𝓝 (∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
        (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1)) := by
  have hUc_cont : Continuous U := by
    open scoped Matrix.Norms.Elementwise in exact hUc.continuous
  have hAc_cont : Continuous A := by
    open scoped Matrix.Norms.Elementwise in exact hAsmooth.continuous
  obtain ⟨M, hM⟩ := (isUniformlyBoundedMatrix_iff A).mp hAb
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hAb_nn : ∀ k : ℝ, ∀ i j : n, ‖A k i j‖ ≤ max M 0 := fun k i j ↦
    (hM k i j).trans (le_max_left M 0)
  have hid : ∀ {t : ℝ}, |t| < 1 →
      (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, (t ^ m.natAbs : ℂ) * weightedTraceDist U A m g =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ k : ℝ, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k := by
    intro t ht
    congr 1
    have htr : (∑' m : ℤ, (t ^ m.natAbs : ℂ) * weightedTraceDist U A m g) =
        ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * A k).trace * g k :=
      tsum_congr fun m ↦ by rw [weightedTraceDist_apply hUc_cont hU hAc_cont hAb m g]
    rw [htr]
    exact tsum_abelPoisson_integral_eq_integral_tsum hUc_cont hU hAc_cont
      g.continuous g.integrable.norm hM_nn hAb_nn ht
  have hdiag : ∀ k : ℝ, ∃ V ∈ Matrix.unitaryGroup n ℂ, ∃ d : n → ℂ,
      U k = V * Matrix.diagonal d * star V := fun k ↦ by
    obtain ⟨V, hV, d, hUVd⟩ :=
      (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star (U k)).mp
        (isStarNormal_of_mem_unitary (hU k))
    exact ⟨V, hV, d, hUVd⟩
  have hspec : ∀ {t : ℝ}, |t| < 1 → ∀ (k : ℝ) {V : Matrix n n ℂ} {d : n → ℂ},
      V ∈ Matrix.unitaryGroup n ℂ → U k = V * Matrix.diagonal d * star V →
      (1 / (2 * Real.pi : ℂ)) * (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) =
        (1 / (2 * Real.pi : ℂ)) * ∑ i : n,
          (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - d i‖ ^ 2 : ℝ) : ℂ) *
            ⟪V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)),
              (A k).toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ :=
    fun {t} ht k {V} {d} hV hUVd ↦
      trace_abelPoisson_zpow_mul_eq_spectral (hU k) hV hUVd (A k) ht
  obtain ⟨_, _, _, _, hpt⟩ :=
    theorem_2_4_weighted_trace_formula hUc hU hsimple hAsmooth hAb hsumL hpoly
  have hlim_abel :
      Tendsto
        (fun t : ℝ ↦
          (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, (t ^ m.natAbs : ℂ) * weightedTraceDist U A m g)
        (𝓝[<] 1)
        (𝓝 (∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
          (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1)) := by
    have hlim := (tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ)))).mul
      (tendsto_abelPoisson_tsum_of_summable (hsumL g))
    rwa [hpt g] at hlim
  have hlim_int :
      Tendsto
        (fun t : ℝ ↦
          (1 / (2 * Real.pi : ℂ)) *
            ∫ k : ℝ, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
        (𝓝[<] 1)
        (𝓝 (∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
          (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1)) := by
    refine hlim_abel.congr' ?_
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    exact hid (abs_lt.mpr ⟨ht.1, ht.2⟩)
  exact ⟨fun ht ↦ hid ht, hdiag, hspec, hlim_abel, hlim_int⟩

/-- Theorem 1.1 of Zhao (`arXiv:2505.14947v1`) under the repaired local `Icc` polynomial growth
condition: at every zero `k₀` of `spectralDet U` there exists a unit `1`-eigenvector, and for any
selector `v` of unit `1`-eigenvectors the Dirac-ket weighted trace formula converges absolutely on
`𝓢(ℝ, ℂ)` and as `HasSum` in `𝓢'(ℝ, ℂ)`. -/
theorem theorem_1_1_weighted_trace_formula
    {U A : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hAsmooth : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ A)
    (hAb : IsUniformlyBoundedMatrix A)
    (hsumL : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U A m g))
    (hpoly : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ m : ℤ,
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros hUc hU hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)‖ ≤
          C * (1 + |(m : ℝ)|) ^ K) :
    (∀ k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
      ∃ v : EuclideanSpace ℂ n, (U k₀.1).toEuclideanLin v = v ∧ ‖v‖ = 1) ∧
    (∀ (g : 𝓢(ℝ, ℂ)) (v : {k₀ : ℝ // spectralDet U k₀ = 0} → EuclideanSpace ℂ n),
      (∀ k₀, (U k₀.1).toEuclideanLin (v k₀) = v k₀ ∧ ‖v k₀‖ = 1) →
      Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        ‖(⟪v k₀, (A k₀.1).toEuclideanLin (v k₀)⟫_ℂ /
          (‖⟪v k₀, (deriv U k₀.1).toEuclideanLin (v k₀)⟫_ℂ‖ : ℂ)) * g k₀.1‖)) ∧
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) • weightedTraceDist U A m) S ∧
      ∀ (v : {k₀ : ℝ // spectralDet U k₀ = 0} → EuclideanSpace ℂ n),
        (∀ k₀, (U k₀.1).toEuclideanLin (v k₀) = v k₀ ∧ ‖v k₀‖ = 1) →
        HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
          (⟪v k₀, (A k₀.1).toEuclideanLin (v k₀)⟫_ℂ /
            (‖⟪v k₀, (deriv U k₀.1).toEuclideanLin (v k₀)⟫_ℂ‖ : ℂ)) •
            TemperedDistribution.delta k₀.1) S ∧
        ∀ g : 𝓢(ℝ, ℂ),
          (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, weightedTraceDist U A m g =
            ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
              (⟪v k₀, (A k₀.1).toEuclideanLin (v k₀)⟫_ℂ /
                (‖⟪v k₀, (deriv U k₀.1).toEuclideanLin (v k₀)⟫_ℂ‖ : ℂ)) * g k₀.1 := by
  have hcoeff : ∀ (v : {k₀ : ℝ // spectralDet U k₀ = 0} → EuclideanSpace ℂ n),
      (∀ k₀, (U k₀.1).toEuclideanLin (v k₀) = v k₀ ∧ ‖v k₀‖ = 1) →
      ∀ k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
        fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ) =
          ⟪v k₀, (A k₀.1).toEuclideanLin (v k₀)⟫_ℂ /
            (‖⟪v k₀, (deriv U k₀.1).toEuclideanLin (v k₀)⟫_ℂ‖ : ℂ) := by
    intro v hv k₀
    have hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀.1 := by
      open scoped Matrix.Norms.Elementwise in exact hUc.differentiable (by simp) k₀.1
    have hderiv0 : deriv (spectralDet U) k₀.1 ≠ 0 := (hasSimpleUnitZeros_iff U).mp hsimple k₀.1 k₀.2
    exact weightedPointMassCoeff_eq_inner (hU k₀.1) hUdiff k₀.2 hderiv0 (hv k₀).1 (hv k₀).2
  have hex : ∀ k₀ : {k₀ : ℝ // spectralDet U k₀ = 0},
      ∃ v : EuclideanSpace ℂ n, (U k₀.1).toEuclideanLin v = v ∧ ‖v‖ = 1 := fun k₀ ↦ by
    have hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀.1 := by
      open scoped Matrix.Norms.Elementwise in exact hUc.differentiable (by simp) k₀.1
    have hderiv0 : deriv (spectralDet U) k₀.1 ≠ 0 := (hasSimpleUnitZeros_iff U).mp hsimple k₀.1 k₀.2
    exact exists_unit_fixedVector_of_simple (hU k₀.1) hUdiff k₀.2 hderiv0
  obtain ⟨habs, S, hSL, hSR, hpt⟩ :=
    theorem_2_4_weighted_trace_formula hUc hU hsimple hAsmooth hAb hsumL hpoly
  refine ⟨hex, fun g v hv ↦ ?_, S, hSL, fun v hv ↦ ⟨?_, fun g ↦ ?_⟩⟩
  · have heq : (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        ‖(fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1‖) =
        fun k₀ ↦ ‖(⟪v k₀, (A k₀.1).toEuclideanLin (v k₀)⟫_ℂ /
          (‖⟪v k₀, (deriv U k₀.1).toEuclideanLin (v k₀)⟫_ℂ‖ : ℂ)) * g k₀.1‖ :=
      funext fun k₀ ↦ by rw [hcoeff v hv k₀]
    rw [← heq]
    exact habs g
  · have heq : (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦
        (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) •
          TemperedDistribution.delta k₀.1) =
        fun k₀ ↦ (⟪v k₀, (A k₀.1).toEuclideanLin (v k₀)⟫_ℂ /
          (‖⟪v k₀, (deriv U k₀.1).toEuclideanLin (v k₀)⟫_ℂ‖ : ℂ)) •
          TemperedDistribution.delta k₀.1 :=
      funext fun k₀ ↦ by rw [hcoeff v hv k₀]
    rwa [← heq]
  · rw [hpt g]
    exact tsum_congr fun k₀ ↦ by rw [hcoeff v hv k₀]

end WeightedTraceFormula

/-! ### Derivative Regularity and Positive-Generator Trace Formula (Corollary 2.5, Theorem 1.2) -/

section DerivRegularity

variable {n : Type*} [Fintype n]

/-- The derivative `deriv U` of a `C^∞` matrix family `U : ℝ → Matrix n n ℂ` is continuous. -/
theorem continuous_deriv_of_contDiff {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U) :
    Continuous (deriv U) := by
  open scoped Matrix.Norms.Elementwise in
  exact hUc.continuous_deriv (by simp)

end DerivRegularity

section PositiveGeneratorTraceFormula

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `U` is pointwise unitary and its generator `unitaryGenerator U` is uniformly bounded, then
`deriv U` is uniformly bounded. -/
theorem isUniformlyBoundedMatrix_deriv_of_unitary
    {U : ℝ → Matrix n n ℂ}
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hDb : IsUniformlyBoundedMatrix (unitaryGenerator U)) :
    IsUniformlyBoundedMatrix (deriv U) := by
  rw [isUniformlyBoundedMatrix_iff] at hDb ⊢
  obtain ⟨M, hM⟩ := hDb
  refine ⟨(Fintype.card n : ℝ) * max M 0, fun k i j ↦ ?_⟩
  rw [deriv_eq_I_smul_unitaryGenerator_mul (hU k), Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, norm_mul, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r : n, ‖unitaryGenerator U k i r * U k r j‖
      ≤ ∑ _r : n, max M 0 * 1 := Finset.sum_le_sum fun r _ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hM k i r).trans (le_max_left M 0))
          (entry_norm_bound_of_unitary (hU k) r j) (norm_nonneg _) (le_max_right M 0)
    _ = (Fintype.card n : ℝ) * max M 0 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- At any simple zero `k₀` of `spectralDet U` where the unitary generator `unitaryGenerator U k₀`
is positive definite, the weighted point-mass coefficient for `A = deriv U` equals `Complex.I`. -/
theorem weightedPointMassCoeff_deriv_eq_I_of_posDef
    {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hU : U k₀ ∈ Matrix.unitaryGroup n ℂ)
    (hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀)
    (hdet0 : spectralDet U k₀ = 0)
    (hderiv0 : deriv (spectralDet U) k₀ ≠ 0)
    (hDpos : (unitaryGenerator U k₀).PosDef) :
    fixedRayleigh (U k₀) (deriv U k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ) = Complex.I := by
  obtain ⟨v, hv, hvn⟩ := exists_unit_fixedVector_of_simple hU hUdiff hdet0 hderiv0
  have hvne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hvn; norm_num at hvn
  rw [weightedPointMassCoeff_eq_inner hU hUdiff hdet0 hderiv0 hv hvn]
  exact inner_deriv_div_norm_eq_I_of_posDef hU hDpos hv hvne

/-- Corollary 2.5 of Zhao (`arXiv:2505.14947v1`): when `U` is smooth and unitary with simple unit
zeros and a uniformly bounded positive-definite generator `unitaryGenerator U`, Fourier-trace
summability of `weightedTraceDist U (deriv U)` automatically implies absolute summability of the
Dirac comb and the exact `𝓢'(ℝ, ℂ)` trace formula with no extra right-hand side growth
condition. -/
theorem corollary_2_5_positive_generator_trace_formula
    {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hDb : IsUniformlyBoundedMatrix (unitaryGenerator U))
    (hDpos : ∀ k : ℝ, (unitaryGenerator U k).PosDef)
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U (deriv U) m g)) :
    (∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦ ‖g k₀.1‖)) ∧
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi * Complex.I)) • weightedTraceDist U (deriv U) m) S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦ TemperedDistribution.delta k₀.1) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi * Complex.I)) * ∑' m : ℤ, weightedTraceDist U (deriv U) m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, g k₀.1 := by
  have hAc : Continuous (deriv U) := continuous_deriv_of_contDiff hUc
  have hAb : IsUniformlyBoundedMatrix (deriv U) := isUniformlyBoundedMatrix_deriv_of_unitary hU hDb
  have hw : ∀ k₀ : ℝ, spectralDet U k₀ = 0 →
      0 ≤ (1 : ℝ) ∧
        Complex.I⁻¹ * (fixedRayleigh (U k₀) (deriv U k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) =
          ((1 : ℝ) : ℂ) := by
    intro k₀ hk₀
    have hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀ := by
      open scoped Matrix.Norms.Elementwise in exact hUc.differentiable (by simp) k₀
    have hderiv0 : deriv (spectralDet U) k₀ ≠ 0 := (hasSimpleUnitZeros_iff U).mp hsimple k₀ hk₀
    refine ⟨zero_le_one, ?_⟩
    rw [weightedPointMassCoeff_deriv_eq_I_of_posDef (hU k₀) hUdiff hk₀ hderiv0 (hDpos k₀),
      inv_mul_cancel₀ Complex.I_ne_zero, Complex.ofReal_one]
  obtain ⟨habs, S, hSL, hSR, hpt⟩ :=
    traceFormula_of_nonneg_weight hUc hU hsimple hAc hAb Complex.I⁻¹ (fun _ ↦ (1 : ℝ)) hw hsum
  have hc_eq : Complex.I⁻¹ / (2 * Real.pi : ℂ) = 1 / (2 * Real.pi * Complex.I) := by
    rw [inv_eq_one_div, div_div, mul_comm Complex.I]
  refine ⟨fun g ↦ ?_, S, ?_, ?_, fun g ↦ ?_⟩
  · simpa only [Complex.ofReal_one, one_mul] using habs g
  · simpa only [hc_eq] using hSL
  · simpa only [Complex.ofReal_one, one_smul] using hSR
  · simpa only [hc_eq, Complex.ofReal_one, one_mul] using hpt g

/-- Theorem 1.2 of Zhao (`arXiv:2505.14947v1`): positive-generator trace formula in Section 1. -/
theorem theorem_1_2_positive_generator_trace_formula
    {U : ℝ → Matrix n n ℂ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros U)
    (hDb : IsUniformlyBoundedMatrix (unitaryGenerator U))
    (hDpos : ∀ k : ℝ, (unitaryGenerator U k).PosDef)
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ weightedTraceDist U (deriv U) m g)) :
    (∀ g : 𝓢(ℝ, ℂ), Summable (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦ ‖g k₀.1‖)) ∧
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi * Complex.I)) • weightedTraceDist U (deriv U) m) S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet U k₀ = 0} ↦ TemperedDistribution.delta k₀.1) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi * Complex.I)) * ∑' m : ℤ, weightedTraceDist U (deriv U) m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}, g k₀.1 :=
  corollary_2_5_positive_generator_trace_formula hUc hU hsimple hDb hDpos hsum

end PositiveGeneratorTraceFormula

end Papers.arxiv_2505_14947

end

end
