module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.BoxSineBasis
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2506_07743.DirichletPoissonBase

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# 2D Dirichlet Poisson Fourier Sine Calculus, Completeness, and Spectral Reconstruction

This module builds on `Papers.«arxiv-2506.07743».DirichletPoissonBase` and
`PaperLib.Analysis.PDE.BoxSineBasis` to formalize under standard Lean axioms the Fourier sine
coefficient calculus, Green integration-by-parts identities on $C^2(\Omega)$ domains, Parseval's
identity and $L^2(\Omega)$ completeness, strong solution uniqueness, truncated and infinite
spectral reconstruction (Eq. (3) and Eq. (18)), and concrete counterexamples for the continuous
spectral formulas in `arXiv:2506.07743v1`.

## Main declarations

* `Papers.«arxiv-2506.07743».fourierSineCoeff1`, `Papers.«arxiv-2506.07743».fourierSineCoeff`,
  `Papers.«arxiv-2506.07743».partialSineSum`:
  $1$-indexed and $0$-indexed 2D Fourier sine coefficients and rectangular partial sine sums, with
  finite-sum Pythagoras (`rectL2NormSq_finset_sum_sineMode`), Bessel inequality
  (`bessel_fourierSineCoeff_le_rectL2NormSq`), and truncation-error monotonicity
  (`rectL2NormSq_sub_partialSineSum_antitone`).
* `Papers.«arxiv-2506.07743».fourierSineCoeff_laplacian_of_eq_zero_on_frontier`,
  `Papers.«arxiv-2506.07743».fourierSineCoeff_of_isDirichletPoissonSolution`,
  `Papers.«arxiv-2506.07743».fourierSineCoeff_of_isNegDirichletPoissonSolution`:
  Green integration-by-parts spectral identities $\widehat{\Delta u}(i, j) = -\lambda_{i, j}
  \widehat{u}(i, j)$ and $\widehat{u}(i, j) = \mp \widehat{f}(i, j) / \lambda_{i, j}$ for any
  strong $C^2(\Omega)$ Dirichlet solution.
* `Papers.«arxiv-2506.07743».hasSum_fourierSineCoeff_sq`,
  `Papers.«arxiv-2506.07743».tendsto_rectL2NormSq_sub_partialSineSum`,
  `Papers.«arxiv-2506.07743».eqOn_of_isDirichletPoissonSolution`,
  `Papers.«arxiv-2506.07743».eqOn_of_isNegDirichletPoissonSolution`:
  Parseval's identity, $L^2(\Omega)$ convergence of rectangular partial sine sums, and uniqueness
  of strong $C^2(\Omega)$ Dirichlet Poisson solutions on $\Omega = [0, L_x] \times [0, L_y]$.
* `Papers.«arxiv-2506.07743».spectralSolutionCoeff`,
  `Papers.«arxiv-2506.07743».spectralReconstruction`,
  `Papers.«arxiv-2506.07743».infiniteSpectralReconstruction`,
  `Papers.«arxiv-2506.07743».tendstoUniformly_spectralReconstruction`,
  `Papers.«arxiv-2506.07743».hasSum_spectralSolution_of_summable`:
  truncated and infinite spectral series reconstructions solving $-\Delta u = f$ (and $\Delta(-u)
  = f$ after negation), uniform convergence under $\ell^1$-weighted coefficient summability, and
  pointwise convergence to the exact solution $u$.
* `Papers.«arxiv-2506.07743».erratum_eq18_laplacian_sign_counterexample`,
  `Papers.«arxiv-2506.07743».erratum_eq3_eq4_index_and_eigenvalue_counterexample`:
  counterexamples on $\Omega = [0, 1]^2$ with $f(x, y) = \sin(\pi x)\sin(\pi y)$ for the Laplacian
  sign discrepancy and the index/eigenvalue mismatch in `arXiv:2506.07743v1`.

## Source correspondence

* Section 2, Eq. (1) (lines 78–85): `eqOn_of_isDirichletPoissonSolution`,
  `eqOn_of_isNegDirichletPoissonSolution`.
* Section 2, Eqs. (3)–(4) (lines 95–105): `fourierSineCoeff1`, `fourierSineCoeff`, `partialSineSum`,
  `hasSum_fourierSineCoeff_sq`, `tendsto_rectL2NormSq_sub_partialSineSum`,
  `infiniteSpectralReconstruction`, `tendstoUniformly_spectralReconstruction`,
  `hasSum_spectralSolution_of_summable`, `erratum_eq3_eq4_index_and_eigenvalue_counterexample`.
* Section 2.2, Eqs. (15)–(18) (lines 216–244): `spectralSolutionCoeff`, `spectralReconstruction`,
  `spectralReconstruction_fourierSineCoeff_eq_partialSineSum`,
  `tendsto_rectL2NormSq_sub_spectralReconstruction`, `erratum_eq18_laplacian_sign_counterexample`.
* Section 4.2, truncated reconstruction (lines 440–451): `spectralReconstruction`,
  `rectL2NormSq_sub_partialSineSum`, `rectL2NormSq_sub_partialSineSum_antitone`.
-/

public section

namespace Papers.arxiv_2506_07743

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped Real Topology Interval ENNReal

/-! ### 1. Fourier Sine Coefficients and Finite-Sum $L^2(\Omega)$ Calculus -/

/-- Unshifted ($1$-indexed) continuous 2D Fourier sine coefficient
$a_{k_x, k_y} = \frac{4}{L_x L_y} \int_\Omega f(p) \phi_{k_x, k_y}(p)\,dp$. -/
noncomputable def fourierSineCoeff1 (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (kx ky : ℕ) : ℝ :=
  4 * (∫ p in rectDomain Lx Ly, f p * sineMode1 Lx Ly kx ky p) / (Lx * Ly)

/-- Definitional unfolding of `fourierSineCoeff1`. -/
theorem fourierSineCoeff1_def (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (kx ky : ℕ) :
    fourierSineCoeff1 Lx Ly f kx ky =
      4 * (∫ p in rectDomain Lx Ly, f p * sineMode1 Lx Ly kx ky p) / (Lx * Ly) := by rfl

/-- Zero-indexed continuous 2D Fourier sine coefficient aligned with `sineMode Lx Ly i j`:
$\widehat{f}(i, j) = \frac{4}{L_x L_y} \int_\Omega f(p) \phi_{i, j}(p)\,dp$. -/
noncomputable def fourierSineCoeff (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i j : ℕ) : ℝ :=
  fourierSineCoeff1 Lx Ly f (i + 1) (j + 1)

/-- Definitional unfolding of `fourierSineCoeff`. -/
theorem fourierSineCoeff_def (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) :
    fourierSineCoeff Lx Ly f i j = fourierSineCoeff1 Lx Ly f (i + 1) (j + 1) := by rfl

/-- Direct integral formula for `fourierSineCoeff` in terms of `sineMode`. -/
theorem fourierSineCoeff_eq_integral (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) :
    fourierSineCoeff Lx Ly f i j =
      4 * (∫ p in rectDomain Lx Ly, f p * sineMode Lx Ly i j p) / (Lx * Ly) := by
  simp only [fourierSineCoeff_def, fourierSineCoeff1_def, sineMode_eq_sineMode1]

/-- Vanishing of `fourierSineCoeff1` when $k_x = 0$. -/
@[simp]
theorem fourierSineCoeff1_zero_left (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ky : ℕ) :
    fourierSineCoeff1 Lx Ly f 0 ky = 0 := by
  simp [fourierSineCoeff1_def, sineMode1_def]

/-- Vanishing of `fourierSineCoeff1` when $k_y = 0$. -/
@[simp]
theorem fourierSineCoeff1_zero_right (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (kx : ℕ) :
    fourierSineCoeff1 Lx Ly f kx 0 = 0 := by
  simp [fourierSineCoeff1_def, sineMode1_def]

/-- Exact Kronecker-delta Fourier sine coefficients of a basis mode `sineMode`. -/
theorem fourierSineCoeff_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (i j i' j' : ℕ) :
    fourierSineCoeff Lx Ly (sineMode Lx Ly i j) i' j' = if i = i' ∧ j = j' then 1 else 0 := by
  rw [fourierSineCoeff_eq_integral, setIntegral_sineMode_mul_sineMode hLx hLy]
  split_ifs
  · field_simp [hLx.ne', hLy.ne']
  · simp

/-- Additivity of `fourierSineCoeff` on integrable functions. -/
theorem fourierSineCoeff_add {Lx Ly : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f (rectDomain Lx Ly) volume)
    (hg : IntegrableOn g (rectDomain Lx Ly) volume) (i j : ℕ) :
    fourierSineCoeff Lx Ly (f + g) i j =
      fourierSineCoeff Lx Ly f i j + fourierSineCoeff Lx Ly g i j := by
  have hmode_bdd : ∀ p, ‖sineMode Lx Ly i j p‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_eq_abs, sineMode_def, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
      |>.trans (Real.abs_sin_le_one _)
  have hfm : IntegrableOn (fun p ↦ f p * sineMode Lx Ly i j p) (rectDomain Lx Ly) volume := by
    have h := hf.bdd_mul (continuous_sineMode Lx Ly i j).aestronglyMeasurable
      (Filter.Eventually.of_forall hmode_bdd)
    simpa only [IntegrableOn, mul_comm (sineMode Lx Ly i j _)] using h
  have hgm : IntegrableOn (fun p ↦ g p * sineMode Lx Ly i j p) (rectDomain Lx Ly) volume := by
    have h := hg.bdd_mul (continuous_sineMode Lx Ly i j).aestronglyMeasurable
      (Filter.Eventually.of_forall hmode_bdd)
    simpa only [IntegrableOn, mul_comm (sineMode Lx Ly i j _)] using h
  simp only [fourierSineCoeff_eq_integral, Pi.add_apply, add_mul]
  rw [integral_add hfm hgm]
  ring

/-- Scalar linearity of `fourierSineCoeff`. -/
theorem fourierSineCoeff_smul (Lx Ly c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) :
    fourierSineCoeff Lx Ly (fun p ↦ c * f p) i j = c * fourierSineCoeff Lx Ly f i j := by
  simp only [fourierSineCoeff_eq_integral, mul_assoc, MeasureTheory.integral_const_mul]
  ring

/-- Negation linearity of `fourierSineCoeff`. -/
@[simp]
theorem fourierSineCoeff_neg (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) :
    fourierSineCoeff Lx Ly (-f) i j = -fourierSineCoeff Lx Ly f i j := by
  have h := fourierSineCoeff_smul Lx Ly (-1) f i j
  have hfn : (fun p ↦ (-1 : ℝ) * f p) = -f := funext fun _ ↦ by simp
  rw [hfn, neg_one_mul] at h
  exact h

/-- Coefficient extraction from any finite 2D sine-mode linear combination. -/
theorem fourierSineCoeff_finset_sum_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (τx τy : ℕ) (c : ℕ → ℕ → ℝ) (i' j' : ℕ) :
    fourierSineCoeff Lx Ly
        (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, c i j * sineMode Lx Ly i j p)
        i' j' =
      if i' < τx ∧ j' < τy then c i' j' else 0 := by
  rw [fourierSineCoeff_eq_integral]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (Finset.range τx)
    (f := fun i p ↦ ∑ j ∈ Finset.range τy, c i j * (sineMode Lx Ly i j p * sineMode Lx Ly i' j' p))
    fun i _ ↦ integrable_finsetSum (Finset.range τy)
      (f := fun j p ↦ c i j * (sineMode Lx Ly i j p * sineMode Lx Ly i' j' p))
      fun j _ ↦ (((continuous_sineMode Lx Ly i j).mul
        (continuous_sineMode Lx Ly i' j')).const_mul (c i j)).continuousOn
          |>.integrableOn_compact (isCompact_rectDomain Lx Ly)]
  have hrow : ∀ i : ℕ,
      (∫ p in rectDomain Lx Ly,
        ∑ j ∈ Finset.range τy, c i j * (sineMode Lx Ly i j p * sineMode Lx Ly i' j' p)) =
      ∑ j ∈ Finset.range τy,
        c i j * ∫ p in rectDomain Lx Ly, sineMode Lx Ly i j p * sineMode Lx Ly i' j' p := by
    intro i
    rw [integral_finsetSum (Finset.range τy)
      (f := fun j p ↦ c i j * (sineMode Lx Ly i j p * sineMode Lx Ly i' j' p))
      fun j _ ↦ (((continuous_sineMode Lx Ly i j).mul
        (continuous_sineMode Lx Ly i' j')).const_mul (c i j)).continuousOn
          |>.integrableOn_compact (isCompact_rectDomain Lx Ly)]
    exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul (c i j) _
  simp_rw [hrow, setIntegral_sineMode_mul_sineMode hLx hLy]
  by_cases hi : i' < τx
  · by_cases hj : j' < τy
    · rw [ite_eq_left ⟨hi, hj⟩, Finset.sum_eq_single i', Finset.sum_eq_single j']
      · rw [ite_eq_left ⟨rfl, rfl⟩]
        field_simp [hLx.ne', hLy.ne']
      · intro j _ hne; simp [hne]
      · intro hj_not; exact absurd (Finset.mem_range.mpr hj) hj_not
      · intro i _ hne; exact Finset.sum_eq_zero fun j _ ↦ by simp [hne]
      · intro hi_not; exact absurd (Finset.mem_range.mpr hi) hi_not
    · rw [ite_eq_right fun h ↦ hj h.2]
      have hzero : ∀ i ∈ Finset.range τx,
          ∑ j ∈ Finset.range τy,
            c i j * (if i = i' ∧ j = j' then Lx * Ly / 4 else 0) = 0 := fun i _ ↦
        Finset.sum_eq_zero fun j hj_mem ↦ by
          have hne : j ≠ j' := fun h ↦ hj (h ▸ Finset.mem_range.mp hj_mem)
          simp [hne]
      rw [Finset.sum_eq_zero hzero]; simp
  · rw [ite_eq_right fun h ↦ hi h.1]
    have hzero : ∀ i ∈ Finset.range τx,
        ∑ j ∈ Finset.range τy,
          c i j * (if i = i' ∧ j = j' then Lx * Ly / 4 else 0) = 0 := fun i hi_mem ↦
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : i ≠ i' := fun h ↦ hi (h ▸ Finset.mem_range.mp hi_mem)
        simp [hne]
    rw [Finset.sum_eq_zero hzero]; simp

/-- Partial rectangular Fourier sine sum
$S_{\tau_x, \tau_y} f(p) = \sum_{i < \tau_x} \sum_{j < \tau_y} \widehat{f}(i,j) \phi_{i,j}(p)$. -/
noncomputable def partialSineSum (Lx Ly : ℝ) (τx τy : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
    fourierSineCoeff Lx Ly f i j * sineMode Lx Ly i j p

/-- Definitional unfolding of `partialSineSum`. -/
theorem partialSineSum_def (Lx Ly : ℝ) (τx τy : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialSineSum Lx Ly τx τy f p =
      ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        fourierSineCoeff Lx Ly f i j * sineMode Lx Ly i j p := by rfl

/-- Exact $L^2(\Omega)$ squared norm of any finite sine-mode combination (Parseval for finite
sums). -/
theorem rectL2NormSq_finset_sum_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (τx τy : ℕ) (c : ℕ → ℕ → ℝ) :
    rectL2NormSq Lx Ly
        (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, c i j * sineMode Lx Ly i j p) =
      (Lx * Ly / 4) * ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, (c i j) ^ 2 := by
  let S : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, c i j * sineMode Lx Ly i j p
  have hS_cont : Continuous S :=
    (ContDiff.sum (n := (0 : WithTop ℕ∞)) fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.mul (contDiff_sineMode Lx Ly i j)).continuous
  have hsq : ∀ p, (S p) ^ 2 =
      ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, c i j * (S p * sineMode Lx Ly i j p) := by
    intro p
    rw [sq, mul_comm (S p)]
    conv_lhs => arg 1; dsimp [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [rectL2NormSq_def]
  change ∫ p in rectDomain Lx Ly, (S p) ^ 2 = _
  simp_rw [hsq]
  rw [integral_finsetSum (Finset.range τx)
    (f := fun i p ↦ ∑ j ∈ Finset.range τy, c i j * (S p * sineMode Lx Ly i j p))
    fun i _ ↦ integrable_finsetSum (Finset.range τy)
      (f := fun j p ↦ c i j * (S p * sineMode Lx Ly i j p))
      fun j _ ↦ ((hS_cont.mul (continuous_sineMode Lx Ly i j)).const_mul (c i j)).continuousOn
        |>.integrableOn_compact (isCompact_rectDomain Lx Ly)]
  have hrow : ∀ i ∈ Finset.range τx,
      (∫ p in rectDomain Lx Ly,
        ∑ j ∈ Finset.range τy, c i j * (S p * sineMode Lx Ly i j p)) =
      ∑ j ∈ Finset.range τy, (Lx * Ly / 4) * (c i j) ^ 2 := by
    intro i hi
    rw [integral_finsetSum (Finset.range τy)
      (f := fun j p ↦ c i j * (S p * sineMode Lx Ly i j p))
      fun j _ ↦ ((hS_cont.mul (continuous_sineMode Lx Ly i j)).const_mul (c i j)).continuousOn
        |>.integrableOn_compact (isCompact_rectDomain Lx Ly)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    have hcoeff := fourierSineCoeff_finset_sum_sineMode hLx hLy τx τy c i j
    rw [ite_eq_left ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩,
      fourierSineCoeff_eq_integral] at hcoeff
    have hint_eq : ∫ p in rectDomain Lx Ly, S p * sineMode Lx Ly i j p =
        (Lx * Ly / 4) * c i j := by
      rw [div_eq_iff (mul_pos hLx hLy).ne'] at hcoeff
      linarith
    rw [hint_eq]; ring
  rw [Finset.sum_congr rfl hrow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Exact $L^2(\Omega)$ truncation-error Pythagoras identity for `partialSineSum`:
$\|f - S_{\tau_x, \tau_y} f\|_{L^2(\Omega)}^2 = \|f\|_{L^2(\Omega)}^2 -
\frac{L_x L_y}{4} \sum_{i < \tau_x} \sum_{j < \tau_y} \widehat{f}(i,j)^2$. -/
theorem rectL2NormSq_sub_partialSineSum {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (rectDomain Lx Ly)) (τx τy : ℕ) :
    rectL2NormSq Lx Ly (fun p ↦ f p - partialSineSum Lx Ly τx τy f p) =
      rectL2NormSq Lx Ly f -
        (Lx * Ly / 4) *
          ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, (fourierSineCoeff Lx Ly f i j) ^ 2 := by
  let S := partialSineSum Lx Ly τx τy f
  have hS_cont : Continuous S :=
    (ContDiff.sum (n := (0 : WithTop ℕ∞)) fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.mul (contDiff_sineMode Lx Ly i j)).continuous
  have hf2 : IntegrableOn (fun p ↦ (f p) ^ 2) (rectDomain Lx Ly) volume :=
    (hf.pow 2).integrableOn_compact (isCompact_rectDomain Lx Ly)
  have hS2 : IntegrableOn (fun p ↦ (S p) ^ 2) (rectDomain Lx Ly) volume :=
    (hS_cont.pow 2).continuousOn.integrableOn_compact (isCompact_rectDomain Lx Ly)
  have hfS : IntegrableOn (fun p ↦ 2 * (f p * S p)) (rectDomain Lx Ly) volume :=
    ((hf.mul hS_cont.continuousOn).const_mul 2).integrableOn_compact (isCompact_rectDomain Lx Ly)
  have hexpand : (fun p ↦ (f p - S p) ^ 2) =
      fun p ↦ ((f p) ^ 2 - 2 * (f p * S p)) + (S p) ^ 2 := funext fun _ ↦ by ring
  have hsplit_int : ∫ p in rectDomain Lx Ly, (((f p) ^ 2 - 2 * (f p * S p)) + (S p) ^ 2) =
      (∫ p in rectDomain Lx Ly, (f p) ^ 2) - 2 * (∫ p in rectDomain Lx Ly, f p * S p) +
        ∫ p in rectDomain Lx Ly, (S p) ^ 2 := by
    have h1 := integral_add (μ := volume.restrict (rectDomain Lx Ly)) (hf2.sub hfS) hS2
    have h2 := integral_sub (μ := volume.restrict (rectDomain Lx Ly)) hf2 hfS
    dsimp [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2, MeasureTheory.integral_const_mul]
  rw [rectL2NormSq_def]
  change ∫ p in rectDomain Lx Ly, (f p - S p) ^ 2 = _
  rw [hexpand, hsplit_int]
  have hcross : ∫ p in rectDomain Lx Ly, f p * S p =
      (Lx * Ly / 4) *
        ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, (fourierSineCoeff Lx Ly f i j) ^ 2 := by
    dsimp [S, partialSineSum]
    simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (f _) (fourierSineCoeff Lx Ly f _ _), mul_assoc]
    rw [integral_finsetSum (Finset.range τx)
      (f := fun i p ↦ ∑ j ∈ Finset.range τy,
        fourierSineCoeff Lx Ly f i j * (f p * sineMode Lx Ly i j p))
      fun i _ ↦ integrable_finsetSum (Finset.range τy)
        (f := fun j p ↦ fourierSineCoeff Lx Ly f i j * (f p * sineMode Lx Ly i j p))
        fun j _ ↦ ((hf.mul (continuous_sineMode Lx Ly i j).continuousOn).const_mul _
          |>.integrableOn_compact (isCompact_rectDomain Lx Ly))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum (Finset.range τy)
      (f := fun j p ↦ fourierSineCoeff Lx Ly f i j * (f p * sineMode Lx Ly i j p))
      fun j _ ↦ ((hf.mul (continuous_sineMode Lx Ly i j).continuousOn).const_mul _
        |>.integrableOn_compact (isCompact_rectDomain Lx Ly))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    have hcoeff := fourierSineCoeff_eq_integral Lx Ly f i j
    rw [eq_div_iff (mul_pos hLx hLy).ne'] at hcoeff
    have hint_eq : ∫ p in rectDomain Lx Ly, f p * sineMode Lx Ly i j p =
        (Lx * Ly / 4) * fourierSineCoeff Lx Ly f i j := by linarith
    rw [hint_eq]; ring
  have hSn : ∫ p in rectDomain Lx Ly, (S p) ^ 2 =
      (Lx * Ly / 4) *
        ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, (fourierSineCoeff Lx Ly f i j) ^ 2 := by
    simpa only [S, partialSineSum_def, rectL2NormSq_def] using
      rectL2NormSq_finset_sum_sineMode hLx hLy τx τy (fourierSineCoeff Lx Ly f)
  rw [hcross, hSn, ← rectL2NormSq_def]
  ring

/-- Finite Bessel inequality on $\Omega = [0, L_x] \times [0, L_y]$: for any continuous $f$,
$\frac{L_x L_y}{4} \sum_{i < \tau_x} \sum_{j < \tau_y} \widehat{f}(i,j)^2
\le \|f\|_{L^2(\Omega)}^2$. -/
theorem bessel_fourierSineCoeff_le_rectL2NormSq {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (rectDomain Lx Ly)) (τx τy : ℕ) :
    (Lx * Ly / 4) *
        ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, (fourierSineCoeff Lx Ly f i j) ^ 2 ≤
      rectL2NormSq Lx Ly f := by
  have hnonneg := rectL2NormSq_nonneg Lx Ly (fun p ↦ f p - partialSineSum Lx Ly τx τy f p)
  rw [rectL2NormSq_sub_partialSineSum hLx hLy hf τx τy] at hnonneg
  linarith

/-- Monotonicity of the $L^2(\Omega)$ truncation error: enlarging the frequency cutoffs
$\tau_x \le \tau_x'$ and $\tau_y \le \tau_y'$ decreases the squared $L^2(\Omega)$ residual. -/
theorem rectL2NormSq_sub_partialSineSum_antitone {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (rectDomain Lx Ly))
    {τx τx' τy τy' : ℕ} (hτx : τx ≤ τx') (hτy : τy ≤ τy') :
    rectL2NormSq Lx Ly (fun p ↦ f p - partialSineSum Lx Ly τx' τy' f p) ≤
      rectL2NormSq Lx Ly (fun p ↦ f p - partialSineSum Lx Ly τx τy f p) := by
  rw [rectL2NormSq_sub_partialSineSum hLx hLy hf τx' τy',
    rectL2NormSq_sub_partialSineSum hLx hLy hf τx τy]
  have hsum_le :
      (∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, (fourierSineCoeff Lx Ly f i j) ^ 2) ≤
        ∑ i ∈ Finset.range τx', ∑ j ∈ Finset.range τy', (fourierSineCoeff Lx Ly f i j) ^ 2 :=
    (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hτy) fun _ _ _ ↦ sq_nonneg _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hτx) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ Lx * Ly / 4)]

/-! ### 2. Green Integration-by-Parts Spectral Identities -/

private lemma hasDerivAt_sin_linear (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul ω).sin

private lemma hasDerivAt_cos_linear (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * s)) (-ω ^ 2 * Real.sin (ω * t)) t := by
  convert (((hasDerivAt_id' t).const_mul ω).cos).const_mul ω using 1
  ring

private lemma intervalIntegral_iteratedDerivWithin_two_mul_sin {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Icc 0 L)) (hg0 : g 0 = 0) (hgL : g L = 0) (k : ℕ) :
    ∫ t in (0 : ℝ)..L,
        iteratedDerivWithin 2 g (Set.Icc 0 L) t * Real.sin (Real.pi * ((k : ℝ) + 1) * t / L) =
      -eigenvalueX L k *
        ∫ t in (0 : ℝ)..L, g t * Real.sin (Real.pi * ((k : ℝ) + 1) * t / L) := by
  let s : Set ℝ := Set.Icc 0 L
  let ω : ℝ := Real.pi * ((k : ℝ) + 1) / L
  have hsin_eq : ∀ t, Real.pi * ((k : ℝ) + 1) * t / L = ω * t := fun t ↦ by dsimp [ω]; ring
  simp_rw [hsin_eq]
  have hsin0 : Real.sin (ω * 0) = 0 := by simp
  have hsinL : Real.sin (ω * L) = 0 := by
    dsimp [ω]
    rw [div_mul_cancel₀ _ hL.ne', mul_comm, ← Nat.cast_one, ← Nat.cast_add]
    exact Real.sin_nat_mul_pi (k + 1)
  have hs_ud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hL
  have hg1 : ContDiffOn ℝ 1 (derivWithin g s) s := hg.derivWithin hs_ud (by norm_num)
  have hg2 : ContDiffOn ℝ 0 (derivWithin (derivWithin g s) s) s :=
    hg1.derivWithin hs_ud (by norm_num)
  have hg2_eq : iteratedDerivWithin 2 g s = derivWithin (derivWithin g s) s := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hg2_cont : ContinuousOn (iteratedDerivWithin 2 g s) s := by
    rw [hg2_eq]
    exact hg2.continuousOn
  have hd_g : ∀ t ∈ Set.Ioo 0 L, HasDerivAt g (derivWithin g s t) t := fun t ht ↦
    ((hg.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hd_g1 : ∀ t ∈ Set.Ioo 0 L,
      HasDerivAt (derivWithin g s) (iteratedDerivWithin 2 g s t) t := fun t ht ↦ by
    rw [hg2_eq]
    exact (hg1.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  let F₁ : ℝ → ℝ := fun t ↦ Real.sin (ω * t) * derivWithin g s t
  let F₁' : ℝ → ℝ := fun t ↦
    (ω * Real.cos (ω * t)) * derivWithin g s t + Real.sin (ω * t) * iteratedDerivWithin 2 g s t
  have hF₁_cont : ContinuousOn F₁ (Set.Icc 0 L) :=
    ((by fun_prop : Continuous fun t ↦ Real.sin (ω * t)).continuousOn).mul hg1.continuousOn
  have hF₁'_cont : ContinuousOn F₁' (Set.Icc 0 L) :=
    ((by fun_prop : Continuous fun t ↦ ω * Real.cos (ω * t)).continuousOn.mul hg1.continuousOn).add
      ((by fun_prop : Continuous fun t ↦ Real.sin (ω * t)).continuousOn.mul hg2_cont)
  have hibp1 : ∫ t in (0 : ℝ)..L, F₁' t = F₁ L - F₁ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hF₁_cont
      (fun t ht ↦ (hasDerivAt_sin_linear ω t).mul (hd_g1 t ht))
      (hF₁'_cont.intervalIntegrable_of_Icc hL.le)
  have hF₁_int_add : (∫ t in (0 : ℝ)..L, F₁' t) =
      (∫ t in (0 : ℝ)..L, (ω * Real.cos (ω * t)) * derivWithin g s t) +
        ∫ t in (0 : ℝ)..L, Real.sin (ω * t) * iteratedDerivWithin 2 g s t :=
    intervalIntegral.integral_add
      ((((by fun_prop : Continuous fun t ↦ ω * Real.cos (ω * t)).continuousOn).mul
        hg1.continuousOn).intervalIntegrable_of_Icc hL.le)
      ((((by fun_prop : Continuous fun t ↦ Real.sin (ω * t)).continuousOn).mul
        hg2_cont).intervalIntegrable_of_Icc hL.le)
  let F₂ : ℝ → ℝ := fun t ↦ (ω * Real.cos (ω * t)) * g t
  let F₂' : ℝ → ℝ := fun t ↦
    (-ω ^ 2 * Real.sin (ω * t)) * g t + (ω * Real.cos (ω * t)) * derivWithin g s t
  have hF₂_cont : ContinuousOn F₂ (Set.Icc 0 L) :=
    ((by fun_prop : Continuous fun t ↦ ω * Real.cos (ω * t)).continuousOn).mul hg.continuousOn
  have hF₂'_cont : ContinuousOn F₂' (Set.Icc 0 L) :=
    (((by fun_prop : Continuous fun t ↦ -ω ^ 2 * Real.sin (ω * t)).continuousOn).mul
      hg.continuousOn).add
      (((by fun_prop : Continuous fun t ↦ ω * Real.cos (ω * t)).continuousOn).mul hg1.continuousOn)
  have hibp2 : ∫ t in (0 : ℝ)..L, F₂' t = F₂ L - F₂ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hF₂_cont
      (fun t ht ↦ (hasDerivAt_cos_linear ω t).mul (hd_g t ht))
      (hF₂'_cont.intervalIntegrable_of_Icc hL.le)
  have hF₂_int_add : (∫ t in (0 : ℝ)..L, F₂' t) =
      (∫ t in (0 : ℝ)..L, (-ω ^ 2 * Real.sin (ω * t)) * g t) +
        ∫ t in (0 : ℝ)..L, (ω * Real.cos (ω * t)) * derivWithin g s t :=
    intervalIntegral.integral_add
      ((((by fun_prop : Continuous fun t ↦ -ω ^ 2 * Real.sin (ω * t)).continuousOn).mul
        hg.continuousOn).intervalIntegrable_of_Icc hL.le)
      ((((by fun_prop : Continuous fun t ↦ ω * Real.cos (ω * t)).continuousOn).mul
        hg1.continuousOn).intervalIntegrable_of_Icc hL.le)
  have h1 : (∫ t in (0 : ℝ)..L, Real.sin (ω * t) * iteratedDerivWithin 2 g s t) =
      -∫ t in (0 : ℝ)..L, (ω * Real.cos (ω * t)) * derivWithin g s t := by
    have hF₁_val : F₁ L - F₁ 0 = 0 := by simp [F₁, hsinL]
    linarith [hibp1, hF₁_int_add, hF₁_val]
  have h2 : (∫ t in (0 : ℝ)..L, (ω * Real.cos (ω * t)) * derivWithin g s t) =
      -∫ t in (0 : ℝ)..L, (-ω ^ 2 * Real.sin (ω * t)) * g t := by
    have hF₂_val : F₂ L - F₂ 0 = 0 := by simp [F₂, hg0, hgL]
    linarith [hibp2, hF₂_int_add, hF₂_val]
  have hcomm : (∫ t in (0 : ℝ)..L, iteratedDerivWithin 2 g s t * Real.sin (ω * t)) =
      ∫ t in (0 : ℝ)..L, Real.sin (ω * t) * iteratedDerivWithin 2 g s t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hconst : (∫ t in (0 : ℝ)..L, (-ω ^ 2 * Real.sin (ω * t)) * g t) =
      -ω ^ 2 * ∫ t in (0 : ℝ)..L, g t * Real.sin (ω * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcomm, h1, h2, neg_neg, hconst, eigenvalueX_def]

private lemma iteratedDerivWithin_two_line_eq_iteratedFDerivWithin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {Ω : Set E}
    (hu : ContDiffOn ℝ 2 u Ω) {p v : E} (hp : p ∈ interior Ω) (t₀ : ℝ) {I : Set ℝ}
    (hI : I ∈ 𝓝 t₀) :
    iteratedDerivWithin 2 (fun t : ℝ ↦ u (p + (t - t₀) • v)) I t₀ =
      iteratedFDerivWithin ℝ 2 u Ω p ![v, v] := by
  have hΩ_nhds : Ω ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
  have hu_at : ContDiffAt ℝ 2 u p :=
    (hu.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hp)
  have h_lhs : iteratedDerivWithin 2 (fun t : ℝ ↦ u (p + (t - t₀) • v)) I t₀ =
      iteratedDeriv 2 (fun t : ℝ ↦ u (p + (t - t₀) • v)) t₀ := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr hI) 2,
      iteratedFDerivWithin_univ]
  have h_rhs : iteratedFDerivWithin ℝ 2 u Ω p = iteratedFDeriv ℝ 2 u p := by
    rw [iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr hΩ_nhds) 2,
      iteratedFDerivWithin_univ]
  rw [h_lhs, h_rhs]
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu_at.contDiffOn le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨ε, hε, hball⟩
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : ℝ → E := fun t ↦ (p - t₀ • v) + L t
  have hg_eq : (fun t : ℝ ↦ u (p + (t - t₀) • v)) = u ∘ g := by
    ext t
    simp only [g, L, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
    congr 1
    rw [sub_smul]
    abel
  let V : Set E := (fun z ↦ (p - t₀ • v) + z) ⁻¹' Metric.ball p ε
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
  have hpt : (p - t₀ • v) + L t₀ = p := by simp [L]
  have hLt₀_V : L t₀ ∈ V := by
    change (p - t₀ • v) + L t₀ ∈ Metric.ball p ε
    rw [hpt]
    exact Metric.mem_ball_self hε
  have hLV_open : IsOpen (L ⁻¹' V) := hV_open.preimage L.continuous
  let w : E → ℝ := fun z ↦ u ((p - t₀ • v) + z)
  have hw_cd : ContDiffOn ℝ 2 w V :=
    (hU_cd.mono hball).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz ↦ hz
  have hit_eq : iteratedFDeriv ℝ 2 (w ∘ L) t₀ =
      iteratedFDerivWithin ℝ 2 (w ∘ L) (L ⁻¹' V) t₀ :=
    (iteratedFDerivWithin_of_isOpen 2 hLV_open hLt₀_V).symm
  have hit_w : iteratedFDerivWithin ℝ 2 w V (L t₀) = iteratedFDeriv ℝ 2 w (L t₀) :=
    iteratedFDerivWithin_of_isOpen 2 hV_open hLt₀_V
  change iteratedDeriv 2 (fun t : ℝ ↦ u (p + (t - t₀) • v)) t₀ = _
  rw [hg_eq, show u ∘ g = w ∘ L from rfl, iteratedDeriv_eq_iteratedFDeriv, hit_eq,
    L.iteratedFDerivWithin_comp_right hw_cd hV_open.uniqueDiffOn hLV_open.uniqueDiffOn hLt₀_V
      le_rfl,
    hit_w, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hw_shift : iteratedFDeriv ℝ 2 w (L t₀) = iteratedFDeriv ℝ 2 u p := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := u) 2 (p - t₀ • v) (L t₀)
    simpa [w, L] using h
  rw [hw_shift]
  congr 1
  ext j
  fin_cases j <;> simp [L]

private lemma volume_restrict_interior_rectDomain_eq (Lx Ly : ℝ) :
    volume.restrict (interior (rectDomain Lx Ly)) = volume.restrict (rectDomain Lx Ly) := by
  refine Measure.restrict_congr_set ?_
  have hdiff : rectDomain Lx Ly \ interior (rectDomain Lx Ly) = frontier (rectDomain Lx Ly) := by
    rw [frontier, (isClosed_rectDomain Lx Ly).closure_eq]
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
  · rw [hdiff]
    exact frontier_rectDomain_ae_zero Lx Ly

private lemma fourierSineCoeff_interior_laplacian_of_contDiffOn {Lx Ly : ℝ} (hLx : 0 < Lx)
    (hLy : 0 < Ly) {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ 2 u (rectDomain Lx Ly))
    (hbd : ∀ p ∈ frontier (rectDomain Lx Ly), u p = 0) (i j : ℕ) :
    4 * (∫ p in interior (rectDomain Lx Ly), (Δ u) p * sineMode Lx Ly i j p) / (Lx * Ly) =
      -eigenvalue2D Lx Ly i j * fourierSineCoeff Lx Ly u i j := by
  let Ω := rectDomain Lx Ly
  have hΩ_int_ne : (interior Ω).Nonempty := by
    refine ⟨point2D (Lx / 2) (Ly / 2), ?_⟩
    rw [interior_rectDomain Lx Ly]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hΩ_ud : UniqueDiffOn ℝ Ω := uniqueDiffOn_convex (convex_rectDomain Lx Ly) hΩ_int_ne
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    iteratedFDerivWithin ℝ 2 u Ω p ![b 0, b 0] * sineMode Lx Ly i j p
  let gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    iteratedFDerivWithin ℝ 2 u Ω p ![b 1, b 1] * sineMode Lx Ly i j p
  have hgx_cont : ContinuousOn gx Ω :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ
      ![b 0, b 0]).continuous.comp_continuousOn
        (hu.continuousOn_iteratedFDerivWithin le_rfl hΩ_ud)).mul
          (continuous_sineMode Lx Ly i j).continuousOn
  have hgy_cont : ContinuousOn gy Ω :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ
      ![b 1, b 1]).continuous.comp_continuousOn
        (hu.continuousOn_iteratedFDerivWithin le_rfl hΩ_ud)).mul
          (continuous_sineMode Lx Ly i j).continuousOn
  have hgx_int : IntegrableOn gx Ω volume :=
    hgx_cont.integrableOn_compact (isCompact_rectDomain Lx Ly)
  have hgy_int : IntegrableOn gy Ω volume :=
    hgy_cont.integrableOn_compact (isCompact_rectDomain Lx Ly)
  have hint_u : IntegrableOn (fun p ↦ u p * sineMode Lx Ly i j p) Ω volume :=
    (hu.continuousOn.mul (continuous_sineMode Lx Ly i j).continuousOn).integrableOn_compact
      (isCompact_rectDomain Lx Ly)
  have hsplit_int :
      (∫ p in interior Ω, (Δ u) p * sineMode Lx Ly i j p) =
        (∫ p in interior Ω, gx p) + ∫ p in interior Ω, gy p := by
    have hcongr : EqOn (fun p ↦ (Δ u) p * sineMode Lx Ly i j p) (fun p ↦ gx p + gy p)
        (interior Ω) := by
      intro p hp
      have hit_eq : iteratedFDerivWithin ℝ 2 u Ω p = iteratedFDeriv ℝ 2 u p := by
        rw [iteratedFDerivWithin_congr_set
          (Filter.eventuallyEqSet_univ.mpr (mem_interior_iff_mem_nhds.mp hp)) 2,
          iteratedFDerivWithin_univ]
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
      simp only [Fin.sum_univ_two, gx, gy, hit_eq]
      ring
    rw [setIntegral_congr_fun isOpen_interior.measurableSet hcongr,
      integral_add (hgx_int.mono_set interior_subset) (hgy_int.mono_set interior_subset)]
  have hae_int_eq : volume.restrict (interior Ω) = volume.restrict Ω :=
    volume_restrict_interior_rectDomain_eq Lx Ly
  have hIy : ∫ p in Ω, gy p =
      -eigenvalueY Ly j * ∫ p in Ω, u p * sineMode Lx Ly i j p := by
    rw [setIntegral_rectDomain_eq_intervalIntegral hLx.le hLy.le hgy_int,
      setIntegral_rectDomain_eq_intervalIntegral hLx.le hLy.le hint_u,
      ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hLx.le, intervalIntegral.integral_of_le hLx.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hinner : (∫ y in (0 : ℝ)..Ly, gy (point2D x y)) =
        Real.sin (Real.pi * ((i : ℝ) + 1) * x / Lx) *
          ∫ y in (0 : ℝ)..Ly,
            iteratedDerivWithin 2 (fun s ↦ u (point2D x s)) (Set.Icc 0 Ly) y *
              Real.sin (Real.pi * ((j : ℝ) + 1) * y / Ly) := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le hLy.le, intervalIntegral.integral_of_le hLy.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hp_int : point2D x y ∈ interior Ω := by
        rw [interior_rectDomain Lx Ly]
        simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]
        exact ⟨hx, hy⟩
      have hfn : (fun s : ℝ ↦ u (point2D x s)) = fun s ↦ u (point2D x y + (s - y) • b 1) := by
        ext s; congr 1; ext m; fin_cases m <;> simp [point2D_def, b, EuclideanSpace.basisFun_apply]
      have hderiv_eq :
          iteratedDerivWithin 2 (fun s ↦ u (point2D x s)) (Set.Icc 0 Ly) y =
            iteratedFDerivWithin ℝ 2 u Ω (point2D x y) ![b 1, b 1] := by
        rw [hfn]
        exact iteratedDerivWithin_two_line_eq_iteratedFDerivWithin hu hp_int y
          (Icc_mem_nhds hy.1 hy.2)
      simp only [gy, ← hderiv_eq, sineMode_def, point2D_zero, point2D_one]
      ring
    have hx_icc : x ∈ Set.Icc 0 Lx := Ioo_subset_Icc_self hx
    have hy0 : u (point2D x 0) = 0 := hbd (point2D x 0) <| by
      rw [frontier_rectDomain Lx Ly, Set.mem_ofPred_eq, mem_rectDomain_iff, point2D_zero,
        point2D_one]
      exact ⟨⟨hx_icc, ⟨le_rfl, hLy.le⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    have hyL : u (point2D x Ly) = 0 := hbd (point2D x Ly) <| by
      rw [frontier_rectDomain Lx Ly, Set.mem_ofPred_eq, mem_rectDomain_iff, point2D_zero,
        point2D_one]
      exact ⟨⟨hx_icc, ⟨hLy.le, le_rfl⟩⟩, Or.inr (Or.inr (Or.inr rfl))⟩
    have hslice_cd : ContDiffOn ℝ 2 (fun s ↦ u (point2D x s)) (Set.Icc 0 Ly) :=
      hu.comp (contDiff_point2D_right x).contDiffOn fun s hs ↦ by
        rw [mem_rectDomain_iff, point2D_zero, point2D_one]
        exact ⟨hx_icc, hs⟩
    have hibp := intervalIntegral_iteratedDerivWithin_two_mul_sin
      (g := fun s ↦ u (point2D x s)) hLy hslice_cd hy0 hyL j
    have hinner2 : (∫ y in (0 : ℝ)..Ly, u (point2D x y) * sineMode Lx Ly i j (point2D x y)) =
        Real.sin (Real.pi * ((i : ℝ) + 1) * x / Lx) *
          ∫ y in (0 : ℝ)..Ly, u (point2D x y) * Real.sin (Real.pi * ((j : ℝ) + 1) * y / Ly) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [sineMode_def, point2D_zero, point2D_one]; ring
    rw [hinner, hibp, hinner2, eigenvalueX_def, eigenvalueY_def]; ring
  have hIx : ∫ p in Ω, gx p =
      -eigenvalueX Lx i * ∫ p in Ω, u p * sineMode Lx Ly i j p := by
    rw [setIntegral_rectDomain_eq_intervalIntegral hLx.le hLy.le hgx_int,
      setIntegral_rectDomain_eq_intervalIntegral hLx.le hLy.le hint_u]
    have hprod_gx : Integrable (fun q : ℝ × ℝ ↦ gx (point2D q.1 q.2))
        ((volume.restrict (Set.Icc 0 Lx)).prod (volume.restrict (Set.Icc 0 Ly))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hgx_cont.comp (contDiff_point2D (n := 0)).continuous.continuousOn
        fun q hq ↦ by rw [mem_rectDomain_iff, point2D_zero, point2D_one]; exact hq)
          |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod_u : Integrable (fun q : ℝ × ℝ ↦ u (point2D q.1 q.2) *
        sineMode Lx Ly i j (point2D q.1 q.2))
        ((volume.restrict (Set.Icc 0 Lx)).prod (volume.restrict (Set.Icc 0 Ly))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hu.continuousOn.mul (continuous_sineMode Lx Ly i j).continuousOn).comp
        (contDiff_point2D (n := 0)).continuous.continuousOn
        fun q hq ↦ by rw [mem_rectDomain_iff, point2D_zero, point2D_one]; exact hq)
          |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hswap1 : (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, gx (point2D x y)) =
        ∫ y in (0 : ℝ)..Ly, ∫ x in (0 : ℝ)..Lx, gx (point2D x y) := by
      simp_rw [intervalIntegral.integral_of_le hLx.le, intervalIntegral.integral_of_le hLy.le,
        setIntegral_congr_set Ioc_ae_eq_Icc]
      rw [← integral_prod _ hprod_gx, integral_prod_symm _ hprod_gx]
    have hswap2 : (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
          u (point2D x y) * sineMode Lx Ly i j (point2D x y)) =
        ∫ y in (0 : ℝ)..Ly, ∫ x in (0 : ℝ)..Lx,
          u (point2D x y) * sineMode Lx Ly i j (point2D x y) := by
      simp_rw [intervalIntegral.integral_of_le hLx.le, intervalIntegral.integral_of_le hLy.le,
        setIntegral_congr_set Ioc_ae_eq_Icc]
      rw [← integral_prod _ hprod_u, integral_prod_symm _ hprod_u]
    rw [hswap1, hswap2, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hLy.le, intervalIntegral.integral_of_le hLy.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hinner : (∫ x in (0 : ℝ)..Lx, gx (point2D x y)) =
        Real.sin (Real.pi * ((j : ℝ) + 1) * y / Ly) *
          ∫ x in (0 : ℝ)..Lx,
            iteratedDerivWithin 2 (fun s ↦ u (point2D s y)) (Set.Icc 0 Lx) x *
              Real.sin (Real.pi * ((i : ℝ) + 1) * x / Lx) := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le hLx.le, intervalIntegral.integral_of_le hLx.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hp_int : point2D x y ∈ interior Ω := by
        rw [interior_rectDomain Lx Ly]
        simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]
        exact ⟨hx, hy⟩
      have hfn : (fun s : ℝ ↦ u (point2D s y)) = fun s ↦ u (point2D x y + (s - x) • b 0) := by
        ext s; congr 1; ext m; fin_cases m <;> simp [point2D_def, b, EuclideanSpace.basisFun_apply]
      have hderiv_eq :
          iteratedDerivWithin 2 (fun s ↦ u (point2D s y)) (Set.Icc 0 Lx) x =
            iteratedFDerivWithin ℝ 2 u Ω (point2D x y) ![b 0, b 0] := by
        rw [hfn]
        exact iteratedDerivWithin_two_line_eq_iteratedFDerivWithin hu hp_int x
          (Icc_mem_nhds hx.1 hx.2)
      simp only [gx, ← hderiv_eq, sineMode_def, point2D_zero, point2D_one]
      ring
    have hy_icc : y ∈ Set.Icc 0 Ly := Ioo_subset_Icc_self hy
    have hx0 : u (point2D 0 y) = 0 := hbd (point2D 0 y) <| by
      rw [frontier_rectDomain Lx Ly, Set.mem_ofPred_eq, mem_rectDomain_iff, point2D_zero,
        point2D_one]
      exact ⟨⟨⟨le_rfl, hLx.le⟩, hy_icc⟩, Or.inl rfl⟩
    have hxL : u (point2D Lx y) = 0 := hbd (point2D Lx y) <| by
      rw [frontier_rectDomain Lx Ly, Set.mem_ofPred_eq, mem_rectDomain_iff, point2D_zero,
        point2D_one]
      exact ⟨⟨⟨hLx.le, le_rfl⟩, hy_icc⟩, Or.inr (Or.inl rfl)⟩
    have hslice_cd : ContDiffOn ℝ 2 (fun s ↦ u (point2D s y)) (Set.Icc 0 Lx) :=
      hu.comp (contDiff_point2D_left y).contDiffOn fun s hs ↦ by
        rw [mem_rectDomain_iff, point2D_zero, point2D_one]
        exact ⟨hs, hy_icc⟩
    have hibp := intervalIntegral_iteratedDerivWithin_two_mul_sin
      (g := fun s ↦ u (point2D s y)) hLx hslice_cd hx0 hxL i
    have hinner2 : (∫ x in (0 : ℝ)..Lx, u (point2D x y) * sineMode Lx Ly i j (point2D x y)) =
        Real.sin (Real.pi * ((j : ℝ) + 1) * y / Ly) *
          ∫ x in (0 : ℝ)..Lx, u (point2D x y) * Real.sin (Real.pi * ((i : ℝ) + 1) * x / Lx) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [sineMode_def, point2D_zero, point2D_one]; ring
    rw [hinner, hibp, hinner2]; ring
  rw [hsplit_int, hae_int_eq, hIx, hIy, fourierSineCoeff_eq_integral, eigenvalue2D_def]
  ring

/-- Forward Green / integration-by-parts spectral formula: for any globally $C^2$ function $u$
vanishing on `frontier (rectDomain Lx Ly)` ($L_x, L_y > 0$),
$\widehat{\Delta u}(i, j) = -\lambda_{i, j} \widehat{u}(i, j)$. -/
theorem fourierSineCoeff_laplacian_of_eq_zero_on_frontier {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hbd : ∀ p ∈ frontier (rectDomain Lx Ly), u p = 0) (i j : ℕ) :
    fourierSineCoeff Lx Ly (Δ u) i j = -eigenvalue2D Lx Ly i j * fourierSineCoeff Lx Ly u i j := by
  have h := fourierSineCoeff_interior_laplacian_of_contDiffOn hLx hLy hu.contDiffOn hbd i j
  rw [fourierSineCoeff_eq_integral, ← volume_restrict_interior_rectDomain_eq Lx Ly]
  exact h

/-- Unique Fourier sine coefficient formula for any strong $C^2(\Omega)$ solution of
`IsDirichletPoissonSolution Lx Ly f u`:
$\widehat{u}(i, j) = -\widehat{f}(i, j) / \lambda_{i, j}$. -/
theorem fourierSineCoeff_of_isDirichletPoissonSolution {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsDirichletPoissonSolution Lx Ly f u) (i j : ℕ) :
    fourierSineCoeff Lx Ly u i j =
      -fourierSineCoeff Lx Ly f i j / eigenvalue2D Lx Ly i j := by
  rw [isDirichletPoissonSolution_def] at hsol
  have hlap := fourierSineCoeff_interior_laplacian_of_contDiffOn hLx hLy hsol.1 hsol.2.2 i j
  have hint_congr :
      (∫ p in interior (rectDomain Lx Ly), (Δ u) p * sineMode Lx Ly i j p) =
        ∫ p in interior (rectDomain Lx Ly), f p * sineMode Lx Ly i j p :=
    setIntegral_congr_fun isOpen_interior.measurableSet fun p hp ↦
      congrArg (· * _) (hsol.2.1 p hp)
  rw [hint_congr, volume_restrict_interior_rectDomain_eq Lx Ly,
    ← fourierSineCoeff_eq_integral] at hlap
  rw [eq_div_iff (eigenvalue2D_ne_zero hLx.ne' hLy.ne' i j)]
  linarith

/-- Unique Fourier sine coefficient formula for any strong $C^2(\Omega)$ solution of
`IsNegDirichletPoissonSolution Lx Ly f u`:
$\widehat{u}(i, j) = \widehat{f}(i, j) / \lambda_{i, j}$. -/
theorem fourierSineCoeff_of_isNegDirichletPoissonSolution {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNegDirichletPoissonSolution Lx Ly f u) (i j : ℕ) :
    fourierSineCoeff Lx Ly u i j =
      fourierSineCoeff Lx Ly f i j / eigenvalue2D Lx Ly i j := by
  have h := fourierSineCoeff_of_isDirichletPoissonSolution (u := -u) hLx hLy
    (isDirichletPoissonSolution_neg_iff.mpr hsol) i j
  rw [fourierSineCoeff_neg, neg_div, neg_inj] at h
  exact h

/-! ### 3. Parseval Identity, $L^2(\Omega)$ Completeness, and Solution Uniqueness -/

/-- Parseval's identity on $\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$): for any
continuous $f$ on $\Omega$, the squared Fourier sine series converges unconditionally to
$\|f\|_{L^2(\Omega)}^2$. -/
theorem hasSum_fourierSineCoeff_sq {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (rectDomain Lx Ly)) :
    HasSum (fun q : ℕ × ℕ ↦ (Lx * Ly / 4) * (fourierSineCoeff Lx Ly f q.1 q.2) ^ 2)
      (rectL2NormSq Lx Ly f) := by
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := ![Lx, Ly]
  have hab : ∀ m : Fin 2, a m < b m := fun m ↦ by fin_cases m <;> simp [a, b, hLx, hLy]
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2)))
  have hQ_eq : Q = interior (rectDomain Lx Ly) := (interior_rectDomain_eq_coe_openBox Lx Ly).symm
  have hrestrict : volume.restrict Q = volume.restrict (rectDomain Lx Ly) := by
    rw [hQ_eq]
    exact volume_restrict_interior_rectDomain_eq Lx Ly
  obtain ⟨M, hM⟩ := (isCompact_rectDomain Lx Ly).exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (rectDomain Lx Ly)) :=
    isFiniteMeasure_restrict.2 (by
      rw [volume_rectDomain hLx.le Ly]; exact ENNReal.ofReal_ne_top)
  have hf_memLp_rect : MemLp f 2 (volume.restrict (rectDomain Lx Ly)) := by
    refine MemLp.of_bound
      (hf.aestronglyMeasurable (measurableSet_rectDomain Lx Ly)) M ?_
    filter_upwards [ae_restrict_mem (measurableSet_rectDomain Lx Ly)] with p hp
    exact hM p hp
  have hf_memLp : MemLp f 2 (volume.restrict Q) := by
    rwa [hrestrict]
  let fLp : Lp ℝ 2 (volume.restrict Q) := hf_memLp.toLp f
  let B := TauCeti.PDE.openBoxSineHilbertBasis hab
  have hparseval := B.hasSum_inner_mul_inner fLp fLp
  have hnorm_sq : inner ℝ fLp fLp = rectL2NormSq Lx Ly f := by
    rw [L2.inner_def, rectL2NormSq_def, ← hrestrict]
    refine integral_congr_ae ?_
    filter_upwards [hf_memLp.coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, sq]
  have hcoeff : ∀ k : Fin 2 → ℕ,
      inner ℝ fLp (B k) * inner ℝ (B k) fLp =
        (Lx * Ly / 4) * (fourierSineCoeff Lx Ly f (k 0) (k 1)) ^ 2 := by
    intro k
    rw [real_inner_comm (B k) fLp, ← sq]
    have hrepr : inner ℝ (B k) fLp =
        ∫ p in Q, TauCeti.PDE.normalizedBoxSineMode a b (fun m ↦ k m + 1) p * fLp p := by
      rw [← B.repr_apply_apply fLp k]
      exact TauCeti.PDE.openBoxSineHilbertBasis_repr_eq_setIntegral hab fLp k
    have hprod_const :
        (∏ m : Fin 2, Real.sqrt (2 / (b m - a m))) = 2 / Real.sqrt (Lx * Ly) := by
      rw [Fin.prod_univ_two]
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      rw [← Real.sqrt_mul (by positivity),
        show (2 / Lx) * (2 / Ly) = (2 / Real.sqrt (Lx * Ly)) ^ 2 by
          rw [div_pow, Real.sq_sqrt (mul_pos hLx hLy).le]; ring,
        Real.sqrt_sq (by positivity)]
    have hk_eq : (fun m : Fin 2 ↦ k m + 1) = ![k 0 + 1, k 1 + 1] :=
      funext fun m ↦ by fin_cases m <;> rfl
    have hint_k :
        (∫ p in Q, TauCeti.PDE.normalizedBoxSineMode a b (fun m ↦ k m + 1) p * fLp p) =
          (2 / Real.sqrt (Lx * Ly)) * ∫ p in rectDomain Lx Ly,
            f p * sineMode Lx Ly (k 0) (k 1) p := by
      rw [← hrestrict, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hf_memLp.coeFn_toLp] with p hp
      rw [hp, TauCeti.PDE.normalizedBoxSineMode_apply, hprod_const, hk_eq,
        ← sineMode_eq_boxSineMode hLx.ne' hLy.ne' (k 0) (k 1)]
      ring
    rw [hrepr, hint_k, fourierSineCoeff_eq_integral]
    have hmul_div :
        (2 / Real.sqrt (Lx * Ly)) * ∫ p in rectDomain Lx Ly, f p * sineMode Lx Ly (k 0) (k 1) p =
          (Real.sqrt (Lx * Ly) / 2) *
            (4 * (∫ p in rectDomain Lx Ly, f p * sineMode Lx Ly (k 0) (k 1) p) / (Lx * Ly)) := by
      field_simp [hLx.ne', hLy.ne', (Real.sqrt_pos.2 (mul_pos hLx hLy)).ne']
      rw [Real.sq_sqrt (mul_pos hLx hLy).le]; ring
    rw [hmul_div, mul_pow, div_pow, Real.sq_sqrt (mul_pos hLx hLy).le]
    ring
  simp_rw [hcoeff, hnorm_sq] at hparseval
  let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
    { toFun := fun q ↦ ![q.1, q.2]
      invFun := fun k ↦ (k 0, k 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun k ↦ funext fun m ↦ by fin_cases m <;> rfl }
  exact (Equiv.hasSum_iff e).mpr hparseval

/-- $L^2(\Omega)$ convergence of the rectangular partial Fourier sine sums: for any continuous
function $f$ on $\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$),
$\|f - S_{\tau_x, \tau_y} f\|_{L^2(\Omega)}^2 \to 0$ as $(\tau_x, \tau_y) \to (\infty, \infty)$. -/
theorem tendsto_rectL2NormSq_sub_partialSineSum {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (rectDomain Lx Ly)) :
    Filter.Tendsto
      (fun nm : ℕ × ℕ ↦ rectL2NormSq Lx Ly (fun p ↦ f p - partialSineSum Lx Ly nm.1 nm.2 f p))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
  let g : ℕ × ℕ → ℝ := fun q ↦ (Lx * Ly / 4) * (fourierSineCoeff Lx Ly f q.1 q.2) ^ 2
  have hg_nonneg : ∀ q, 0 ≤ g q := fun _ ↦ by positivity
  have hhas : HasSum g (rectL2NormSq Lx Ly f) := hasSum_fourierSineCoeff_sq hLx hLy hf
  have hsumm : Summable g := hhas.summable
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hhas ε hε)
  let N₁ : ℕ := F₀.sup Prod.fst + 1
  let N₂ : ℕ := F₀.sup Prod.snd + 1
  rw [Filter.eventually_prod_iff]
  refine ⟨fun n ↦ N₁ ≤ n, Filter.eventually_atTop.mpr ⟨N₁, fun _ h ↦ h⟩,
    fun m ↦ N₂ ≤ m, Filter.eventually_atTop.mpr ⟨N₂, fun _ h ↦ h⟩, ?_⟩
  intro n hn m hm
  let s : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range m
  have hF₀_sub : F₀ ⊆ s := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hq1 : q.1 ≤ F₀.sup Prod.fst := Finset.le_sup (f := Prod.fst) hq
    have hq2 : q.2 ≤ F₀.sup Prod.snd := Finset.le_sup (f := Prod.snd) hq
    exact ⟨by omega, by omega⟩
  have hsum_eq :
      ∑ q ∈ s, g q =
        (Lx * Ly / 4) *
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, (fourierSineCoeff Lx Ly f i j) ^ 2 := by
    dsimp [s, g]
    simp_rw [Finset.sum_product, ← Finset.mul_sum]
  have hle_tsum : ∑ q ∈ s, g q ≤ ∑' q, g q := hsumm.sum_le_tsum s fun q _ ↦ hg_nonneg q
  have hdist : dist (∑ q ∈ s, g q) (rectL2NormSq Lx Ly f) < ε := hF₀ s hF₀_sub
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hhas.tsum_eq]), neg_sub] at hdist
  rw [rectL2NormSq_sub_partialSineSum hLx hLy hf n m, ← hsum_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg (by linarith [hhas.tsum_eq])]
  exact hdist

/-- Uniqueness of strong $C^2(\Omega)$ solutions to $\Delta u = f$ with homogeneous Dirichlet
boundary conditions on $\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$). -/
theorem eqOn_of_isDirichletPoissonSolution {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol₁ : IsDirichletPoissonSolution Lx Ly f u₁)
    (hsol₂ : IsDirichletPoissonSolution Lx Ly f u₂) :
    EqOn u₁ u₂ (rectDomain Lx Ly) := by
  rw [isDirichletPoissonSolution_def] at hsol₁ hsol₂
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := u₁ - u₂
  have hw_sol : IsDirichletPoissonSolution Lx Ly 0 w := by
    rw [isDirichletPoissonSolution_def]
    refine ⟨hsol₁.1.sub hsol₂.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have h1 : ContDiffAt ℝ 2 u₁ p :=
        (hsol₁.1.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hp)
      have h2 : ContDiffAt ℝ 2 u₂ p :=
        (hsol₂.1.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hp)
      change (Δ (u₁ - u₂)) p = 0
      rw [h1.laplacian_sub h2, hsol₁.2.1 p hp, hsol₂.2.1 p hp, sub_self]
    · simp [w, hsol₁.2.2 p hp, hsol₂.2.2 p hp]
  have hw_cd : ContDiffOn ℝ 2 w (rectDomain Lx Ly) :=
    (isDirichletPoissonSolution_def Lx Ly 0 w).mp hw_sol |>.1
  have hw_coeff : ∀ i j : ℕ, fourierSineCoeff Lx Ly w i j = 0 := by
    intro i j
    rw [fourierSineCoeff_of_isDirichletPoissonSolution hLx hLy hw_sol i j]
    have h0 : fourierSineCoeff Lx Ly 0 i j = 0 := by simp [fourierSineCoeff_eq_integral]
    simp [h0]
  have hparseval := hasSum_fourierSineCoeff_sq hLx hLy hw_cd.continuousOn
  have hzero_sum : HasSum (fun _ : ℕ × ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
  have heq_sum :
      (fun q : ℕ × ℕ ↦ (Lx * Ly / 4) * (fourierSineCoeff Lx Ly w q.1 q.2) ^ 2) =
        fun _ : ℕ × ℕ ↦ (0 : ℝ) := by
    ext q
    simp [hw_coeff]
  rw [heq_sum] at hparseval
  have hnorm_sq_zero : rectL2NormSq Lx Ly w = 0 := hparseval.unique hzero_sum
  have hnorm_zero : rectL2Norm Lx Ly w = 0 := by
    rw [rectL2Norm_def, hnorm_sq_zero, Real.sqrt_zero]
  have hw_zero := (rectL2Norm_eq_zero_iff_of_continuousOn hLx hLy hw_cd.continuousOn).mp hnorm_zero
  intro p hp
  exact sub_eq_zero.mp (hw_zero p hp)

/-- Uniqueness of strong $C^2(\Omega)$ solutions to $-\Delta u = f$ with homogeneous Dirichlet
boundary conditions on $\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$). -/
theorem eqOn_of_isNegDirichletPoissonSolution {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol₁ : IsNegDirichletPoissonSolution Lx Ly f u₁)
    (hsol₂ : IsNegDirichletPoissonSolution Lx Ly f u₂) :
    EqOn u₁ u₂ (rectDomain Lx Ly) := by
  have heq := eqOn_of_isDirichletPoissonSolution hLx hLy
    (isDirichletPoissonSolution_neg_iff.mpr hsol₁)
    (isDirichletPoissonSolution_neg_iff.mpr hsol₂)
  intro p hp
  exact neg_inj.mp (heq hp)

/-! ### 4. Truncated and Infinite Spectral Reconstruction (Eq. (3) and Eq. (18)) -/

/-- Eigenvalue-divided complex spectral solution coefficient
$b_{i, j} = a_{i, j} / \lambda_{i, j}$. -/
noncomputable def spectralSolutionCoeff (Lx Ly : ℝ) (a : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  a i j / (eigenvalue2D Lx Ly i j : ℂ)

/-- Definitional unfolding of `spectralSolutionCoeff`. -/
theorem spectralSolutionCoeff_def (Lx Ly : ℝ) (a : ℕ → ℕ → ℂ) (i j : ℕ) :
    spectralSolutionCoeff Lx Ly a i j = a i j / (eigenvalue2D Lx Ly i j : ℂ) := by rfl

/-- Real part of `spectralSolutionCoeff`: $\mathrm{Re}(b_{i,j}) = \mathrm{Re}(a_{i,j}) /
\lambda_{i,j}$. -/
@[simp]
theorem re_spectralSolutionCoeff (Lx Ly : ℝ) (a : ℕ → ℕ → ℂ) (i j : ℕ) :
    (spectralSolutionCoeff Lx Ly a i j).re = (a i j).re / eigenvalue2D Lx Ly i j := by
  rw [spectralSolutionCoeff_def, Complex.div_ofReal_re]

/-- Truncated spectral reconstruction of the Poisson solution on $\Omega = [0, L_x] \times [0, L_y]$
with cutoffs $(\tau_x, \tau_y)$:
$u(p) = \sum_{i < \tau_x} \sum_{j < \tau_y}
\frac{\mathrm{Re}(a_{i,j})}{\lambda_{i,j}} \phi_{i,j}(p)$. -/
noncomputable def spectralReconstruction (Lx Ly : ℝ) (τx τy : ℕ) (a : ℕ → ℕ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
    ((a i j).re / eigenvalue2D Lx Ly i j) * sineMode Lx Ly i j p

/-- Definitional unfolding of `spectralReconstruction`. -/
theorem spectralReconstruction_def (Lx Ly : ℝ) (τx τy : ℕ) (a : ℕ → ℕ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spectralReconstruction Lx Ly τx τy a p =
      ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        ((a i j).re / eigenvalue2D Lx Ly i j) * sineMode Lx Ly i j p := by rfl

/-- Equivalence between `spectralReconstruction` and the real-part expansion using
`spectralSolutionCoeff`. -/
theorem spectralReconstruction_eq_re_spectralSolutionCoeff (Lx Ly : ℝ) (τx τy : ℕ)
    (a : ℕ → ℕ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    spectralReconstruction Lx Ly τx τy a p =
      ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        (spectralSolutionCoeff Lx Ly a i j).re * sineMode Lx Ly i j p := by
  simp [spectralReconstruction_def]

/-- Global $C^\infty$ smoothness of `spectralReconstruction`. -/
theorem contDiff_spectralReconstruction {n : WithTop ℕ∞} (Lx Ly : ℝ) (τx τy : ℕ)
    (a : ℕ → ℕ → ℂ) :
    ContDiff ℝ n (spectralReconstruction Lx Ly τx τy a) := by
  have hfn : spectralReconstruction Lx Ly τx τy a =
      fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        ((a i j).re / eigenvalue2D Lx Ly i j) * sineMode Lx Ly i j p :=
    funext fun p ↦ spectralReconstruction_def Lx Ly τx τy a p
  rw [hfn]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_sineMode Lx Ly i j)

/-- Homogeneous Dirichlet boundary condition for `spectralReconstruction` on
`frontier (rectDomain Lx Ly)`. -/
theorem spectralReconstruction_eq_zero_of_mem_frontier {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (τx τy : ℕ) (a : ℕ → ℕ → ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (rectDomain Lx Ly)) :
    spectralReconstruction Lx Ly τx τy a p = 0 := by
  rw [spectralReconstruction_def]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [sineMode_eq_zero_of_mem_frontier hLx hLy i j hp, mul_zero]

private lemma laplacian_finset_sum_apply {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) p) :
    (Δ (fun q ↦ ∑ i ∈ s, g i q)) p = ∑ i ∈ s, (Δ (g i)) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    simp only [Finset.sum_insert hi₀]
    have h1 : ContDiffAt ℝ 2 (g i₀) p := hg i₀ (Finset.mem_insert_self i₀ s)
    have h2 : ContDiffAt ℝ 2 (fun q ↦ ∑ i ∈ s, g i q) p :=
      ContDiffAt.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    change (Δ (g i₀ + fun q ↦ ∑ i ∈ s, g i q)) p = _
    rw [h1.laplacian_add h2, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Pointwise Laplacian of `spectralReconstruction`:
$(\Delta u)(p) = -\sum_{i < \tau_x} \sum_{j < \tau_y} \mathrm{Re}(a_{i,j}) \phi_{i,j}(p)$. -/
theorem laplacian_spectralReconstruction {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0)
    (τx τy : ℕ) (a : ℕ → ℕ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    (Δ (spectralReconstruction Lx Ly τx τy a)) p =
      -∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy, (a i j).re * sineMode Lx Ly i j p := by
  have hfn : spectralReconstruction Lx Ly τx τy a =
      fun q ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        ((a i j).re / eigenvalue2D Lx Ly i j) * sineMode Lx Ly i j q :=
    funext fun q ↦ spectralReconstruction_def Lx Ly τx τy a q
  rw [hfn, laplacian_finset_sum_apply (Finset.range τx) fun i _ ↦
    ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (contDiff_sineMode Lx Ly i j).contDiffAt]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [laplacian_finset_sum_apply (Finset.range τy) fun j _ ↦
    contDiffAt_const.mul (contDiff_sineMode Lx Ly i j).contDiffAt]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (Δ (((a i j).re / eigenvalue2D Lx Ly i j) • sineMode Lx Ly i j)) p = _
  rw [laplacian_smul _ (contDiff_sineMode Lx Ly i j).contDiffAt, smul_eq_mul,
    laplacian_sineMode Lx Ly i j p]
  have hne : eigenvalue2D Lx Ly i j ≠ 0 := eigenvalue2D_ne_zero hLx hLy i j
  field_simp [hne]

/-- `spectralReconstruction` is an exact strong $C^2(\Omega)$ solution of $-\Delta u = f$ with
homogeneous Dirichlet boundary conditions for the truncated spectral source
$f(p) = \sum_{i < \tau_x} \sum_{j < \tau_y} \mathrm{Re}(a_{i,j}) \phi_{i,j}(p)$. -/
theorem isNegDirichletPoissonSolution_spectralReconstruction {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (τx τy : ℕ) (a : ℕ → ℕ → ℂ) :
    IsNegDirichletPoissonSolution Lx Ly
      (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        (a i j).re * sineMode Lx Ly i j p)
      (spectralReconstruction Lx Ly τx τy a) := by
  rw [isNegDirichletPoissonSolution_def]
  exact ⟨(contDiff_spectralReconstruction Lx Ly τx τy a).contDiffOn,
    fun _ _ ↦ by rw [laplacian_spectralReconstruction hLx.ne' hLy.ne', neg_neg],
    fun _ hp ↦ spectralReconstruction_eq_zero_of_mem_frontier hLx hLy τx τy a hp⟩

/-- Negated `spectralReconstruction` is an exact strong $C^2(\Omega)$ solution of $\Delta(-u) = f$
with homogeneous Dirichlet boundary conditions for the truncated spectral source
$f(p) = \sum_{i < \tau_x} \sum_{j < \tau_y} \mathrm{Re}(a_{i,j}) \phi_{i,j}(p)$. -/
theorem isDirichletPoissonSolution_neg_spectralReconstruction {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (τx τy : ℕ) (a : ℕ → ℕ → ℂ) :
    IsDirichletPoissonSolution Lx Ly
      (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        (a i j).re * sineMode Lx Ly i j p)
      (-spectralReconstruction Lx Ly τx τy a) :=
  isDirichletPoissonSolution_neg_iff.mpr
    (isNegDirichletPoissonSolution_spectralReconstruction hLx hLy τx τy a)

/-- When `a i j = fourierSineCoeff Lx Ly f i j` for a strong $C^2(\Omega)$ solution $u$ of
$-\Delta u = f$, the truncated `spectralReconstruction` coincides identically with the rectangular
partial Fourier sine sum `partialSineSum Lx Ly τx τy u`. -/
theorem spectralReconstruction_fourierSineCoeff_eq_partialSineSum {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNegDirichletPoissonSolution Lx Ly f u) (τx τy : ℕ) :
    spectralReconstruction Lx Ly τx τy (fun i j ↦ (fourierSineCoeff Lx Ly f i j : ℂ)) =
      partialSineSum Lx Ly τx τy u := by
  ext p
  simp only [spectralReconstruction_def, partialSineSum_def, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← fourierSineCoeff_of_isNegDirichletPoissonSolution hLx hLy hsol i j]

/-- $L^2(\Omega)$ convergence of the truncated spectral reconstruction to any strong $C^2(\Omega)$
solution $u$ of $-\Delta u = f$ on $\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$). -/
theorem tendsto_rectL2NormSq_sub_spectralReconstruction {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNegDirichletPoissonSolution Lx Ly f u) :
    Filter.Tendsto
      (fun nm : ℕ × ℕ ↦
        rectL2NormSq Lx Ly
          (fun p ↦ u p -
            spectralReconstruction Lx Ly nm.1 nm.2
              (fun i j ↦ (fourierSineCoeff Lx Ly f i j : ℂ)) p))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
  have hcd : ContDiffOn ℝ 2 u (rectDomain Lx Ly) :=
    (isNegDirichletPoissonSolution_def Lx Ly f u).mp hsol |>.1
  simp_rw [spectralReconstruction_fourierSineCoeff_eq_partialSineSum hLx hLy hsol]
  exact tendsto_rectL2NormSq_sub_partialSineSum hLx hLy hcd.continuousOn

/-- Infinite 2D Dirichlet spectral series reconstruction (eigenvalue-aligned Eq. (3)):
$u(p) = \sum_{(i, j) \in \mathbb{N}^2}
\frac{\mathrm{Re}(a_{i, j})}{\lambda_{i, j}} \phi_{i, j}(p)$. -/
noncomputable def infiniteSpectralReconstruction (Lx Ly : ℝ) (a : ℕ → ℕ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' q : ℕ × ℕ, ((a q.1 q.2).re / eigenvalue2D Lx Ly q.1 q.2) * sineMode Lx Ly q.1 q.2 p

/-- Definitional unfolding of `infiniteSpectralReconstruction`. -/
theorem infiniteSpectralReconstruction_def (Lx Ly : ℝ) (a : ℕ → ℕ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    infiniteSpectralReconstruction Lx Ly a p =
      ∑' q : ℕ × ℕ,
        ((a q.1 q.2).re / eigenvalue2D Lx Ly q.1 q.2) * sineMode Lx Ly q.1 q.2 p := by rfl

private lemma norm_spectralTerm_le {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0)
    (a : ℕ → ℕ → ℂ) (q : ℕ × ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖((a q.1 q.2).re / eigenvalue2D Lx Ly q.1 q.2) * sineMode Lx Ly q.1 q.2 p‖ ≤
      |(a q.1 q.2).re| / eigenvalue2D Lx Ly q.1 q.2 := by
  have heig_pos : 0 < eigenvalue2D Lx Ly q.1 q.2 := by
    rw [eigenvalue2D_def]
    exact add_pos (eigenvalueX_pos hLx q.1) (eigenvalueY_pos hLy q.2)
  have hmode_le : |sineMode Lx Ly q.1 q.2 p| ≤ 1 := by
    rw [sineMode_def, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_sin_le_one _)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos heig_pos]
  exact mul_le_of_le_one_right (by positivity) hmode_le

/-- Continuity of `infiniteSpectralReconstruction` on $\mathbb{R}^2$ whenever the weighted
spectral amplitudes $|\mathrm{Re}(a_{i, j})| / \lambda_{i, j}$ are summable. -/
theorem continuous_infiniteSpectralReconstruction {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0)
    {a : ℕ → ℕ → ℂ}
    (hsumm : Summable (fun q : ℕ × ℕ ↦ |(a q.1 q.2).re| / eigenvalue2D Lx Ly q.1 q.2)) :
    Continuous (infiniteSpectralReconstruction Lx Ly a) :=
  continuous_tsum
    (fun q ↦ continuous_const.mul (continuous_sineMode Lx Ly q.1 q.2))
    hsumm
    (fun q p ↦ norm_spectralTerm_le hLx hLy a q p)

/-- Homogeneous Dirichlet boundary condition for `infiniteSpectralReconstruction` on
`frontier (rectDomain Lx Ly)` ($L_x, L_y > 0$). -/
theorem infiniteSpectralReconstruction_eq_zero_of_mem_frontier {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (a : ℕ → ℕ → ℂ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (rectDomain Lx Ly)) :
    infiniteSpectralReconstruction Lx Ly a p = 0 := by
  rw [infiniteSpectralReconstruction_def]
  have hzero :
      (fun q : ℕ × ℕ ↦
        ((a q.1 q.2).re / eigenvalue2D Lx Ly q.1 q.2) * sineMode Lx Ly q.1 q.2 p) =
        fun _ : ℕ × ℕ ↦ (0 : ℝ) := by
    ext q
    rw [sineMode_eq_zero_of_mem_frontier hLx hLy q.1 q.2 hp, mul_zero]
  rw [hzero, tsum_zero]

/-- Uniform convergence on $\mathbb{R}^2$ of the rectangular partial reconstructions
`spectralReconstruction Lx Ly nm.1 nm.2 a` to `infiniteSpectralReconstruction Lx Ly a` as
$(\tau_x, \tau_y) \to (\infty, \infty)$ under summability of
$|\mathrm{Re}(a_{i, j})| / \lambda_{i, j}$. -/
theorem tendstoUniformly_spectralReconstruction {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0)
    {a : ℕ → ℕ → ℂ}
    (hsumm : Summable (fun q : ℕ × ℕ ↦ |(a q.1 q.2).re| / eigenvalue2D Lx Ly q.1 q.2)) :
    TendstoUniformly (fun nm : ℕ × ℕ ↦ spectralReconstruction Lx Ly nm.1 nm.2 a)
      (infiniteSpectralReconstruction Lx Ly a) (Filter.atTop ×ˢ Filter.atTop) := by
  let M : ℕ × ℕ → ℝ := fun q ↦ |(a q.1 q.2).re| / eigenvalue2D Lx Ly q.1 q.2
  have hM_nonneg : ∀ q, 0 ≤ M q := fun q ↦ by
    have heig_pos : 0 < eigenvalue2D Lx Ly q.1 q.2 := by
      rw [eigenvalue2D_def]
      exact add_pos (eigenvalueX_pos hLx q.1) (eigenvalueY_pos hLy q.2)
    exact div_nonneg (abs_nonneg _) heig_pos.le
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsumm.hasSum ε hε)
  let N₁ : ℕ := F₀.sup Prod.fst + 1
  let N₂ : ℕ := F₀.sup Prod.snd + 1
  rw [Filter.eventually_prod_iff]
  refine ⟨fun n ↦ N₁ ≤ n, Filter.eventually_atTop.mpr ⟨N₁, fun _ h ↦ h⟩,
    fun m ↦ N₂ ≤ m, Filter.eventually_atTop.mpr ⟨N₂, fun _ h ↦ h⟩, ?_⟩
  intro n hn m hm p
  let s : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range m
  have hF₀_sub : F₀ ⊆ s := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hq1 : q.1 ≤ F₀.sup Prod.fst := Finset.le_sup (f := Prod.fst) hq
    have hq2 : q.2 ≤ F₀.sup Prod.snd := Finset.le_sup (f := Prod.snd) hq
    exact ⟨by omega, by omega⟩
  let t : ℕ × ℕ → ℝ := fun q ↦
    ((a q.1 q.2).re / eigenvalue2D Lx Ly q.1 q.2) * sineMode Lx Ly q.1 q.2 p
  have ht_summ : Summable t :=
    hsumm.of_norm_bounded (fun q ↦ norm_spectralTerm_le hLx hLy a q p)
  have hS_eq : spectralReconstruction Lx Ly n m a p = ∑ q ∈ s, t q := by
    dsimp [spectralReconstruction, s, t]
    rw [Finset.sum_product]
  rw [infiniteSpectralReconstruction_def, hS_eq]
  have hcompl : (∑' q, t q) - ∑ q ∈ s, t q = ∑' q : ↑(s : Set (ℕ × ℕ))ᶜ, t q := by
    rw [← ht_summ.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  have hM_compl : (∑' q, M q) - ∑ q ∈ s, M q = ∑' q : ↑(s : Set (ℕ × ℕ))ᶜ, M q := by
    rw [← hsumm.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  have hnorm_compl : ‖∑' q : ↑(s : Set (ℕ × ℕ))ᶜ, t q‖ ≤ ∑' q : ↑(s : Set (ℕ × ℕ))ᶜ, M q :=
    (norm_tsum_le_tsum_norm (ht_summ.subtype _).norm).trans
      ((ht_summ.subtype _).norm.tsum_le_tsum
        (fun q ↦ norm_spectralTerm_le hLx hLy a q.1 p) (hsumm.subtype _))
  have hM_tail : ∑' q : ↑(s : Set (ℕ × ℕ))ᶜ, M q < ε := by
    have hd := hF₀ s hF₀_sub
    have hle : ∑ q ∈ s, M q ≤ ∑' q, M q := hsumm.sum_le_tsum s fun q _ ↦ hM_nonneg q
    rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub] at hd
    linarith
  rw [Real.dist_eq, ← Real.norm_eq_abs, hcompl]
  exact hnorm_compl.trans_lt hM_tail

/-- Pointwise convergence of the infinite spectral series (Eq. (3)) to any strong $C^2(\Omega)$
solution $u$ of $-\Delta u = f$ on $\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$) whenever
$|\widehat{f}(i, j)| / \lambda_{i, j}$ is summable over $\mathbb{N} \times \mathbb{N}$. -/
theorem hasSum_spectralSolution_of_summable {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNegDirichletPoissonSolution Lx Ly f u)
    (hsumm : Summable
      (fun q : ℕ × ℕ ↦ |fourierSineCoeff Lx Ly f q.1 q.2| / eigenvalue2D Lx Ly q.1 q.2))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rectDomain Lx Ly) :
    HasSum
      (fun q : ℕ × ℕ ↦
        (fourierSineCoeff Lx Ly f q.1 q.2 / eigenvalue2D Lx Ly q.1 q.2) *
          sineMode Lx Ly q.1 q.2 p)
      (u p) := by
  have hcd : ContDiffOn ℝ 2 u (rectDomain Lx Ly) :=
    (isNegDirichletPoissonSolution_def Lx Ly f u).mp hsol |>.1
  let a : ℕ → ℕ → ℂ := fun i j ↦ (fourierSineCoeff Lx Ly f i j : ℂ)
  let v := infiniteSpectralReconstruction Lx Ly a
  have hv_cont : Continuous v := continuous_infiniteSpectralReconstruction hLx.ne' hLy.ne' hsumm
  have hunif : TendstoUniformly (fun nm : ℕ × ℕ ↦ spectralReconstruction Lx Ly nm.1 nm.2 a) v
      (Filter.atTop ×ˢ Filter.atTop) :=
    tendstoUniformly_spectralReconstruction hLx.ne' hLy.ne' hsumm
  have hl2_zero : Filter.Tendsto
      (fun nm : ℕ × ℕ ↦ rectL2NormSq Lx Ly (fun x ↦ u x -
        spectralReconstruction Lx Ly nm.1 nm.2 a x))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
    tendsto_rectL2NormSq_sub_spectralReconstruction hLx hLy hsol
  obtain ⟨Mu, hMu⟩ := (isCompact_rectDomain Lx Ly).exists_bound_of_continuousOn hcd.continuousOn
  obtain ⟨Mv, hMv⟩ := (isCompact_rectDomain Lx Ly).exists_bound_of_continuousOn hv_cont.continuousOn
  have hl2_v : Filter.Tendsto
      (fun nm : ℕ × ℕ ↦ rectL2NormSq Lx Ly (fun x ↦ u x -
        spectralReconstruction Lx Ly nm.1 nm.2 a x))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (rectL2NormSq Lx Ly (fun x ↦ u x - v x))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := 2 * max Mu 0 + 2 * max Mv 0 + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ max Mu 0 := le_max_right _ _
      have : 0 ≤ max Mv 0 := le_max_right _ _
      linarith
    let δ : ℝ := min 1 (ε / (C * (Lx * Ly) + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif δ hδ_pos] with nm hnm
    have hpoint : ∀ x ∈ rectDomain Lx Ly,
        ‖(u x - spectralReconstruction Lx Ly nm.1 nm.2 a x) ^ 2 - (u x - v x) ^ 2‖ ≤ C * δ := by
      intro x hx
      have hxu : |u x| ≤ max Mu 0 :=
        (Real.norm_eq_abs (u x) ▸ hMu x hx).trans (le_max_left Mu 0)
      have hxv : |v x| ≤ max Mv 0 :=
        (Real.norm_eq_abs (v x) ▸ hMv x hx).trans (le_max_left Mv 0)
      have hdiff_le : |v x - spectralReconstruction Lx Ly nm.1 nm.2 a x| ≤ δ :=
        (hnm x).le
      have hdiff_le1 : |v x - spectralReconstruction Lx Ly nm.1 nm.2 a x| ≤ 1 :=
        hdiff_le.trans (min_le_left _ _)
      have hxs : |spectralReconstruction Lx Ly nm.1 nm.2 a x| ≤ max Mv 0 + 1 := by
        have htri : |spectralReconstruction Lx Ly nm.1 nm.2 a x| ≤
            |v x| + |v x - spectralReconstruction Lx Ly nm.1 nm.2 a x| := by
          calc
            |spectralReconstruction Lx Ly nm.1 nm.2 a x|
                = |v x - (v x - spectralReconstruction Lx Ly nm.1 nm.2 a x)| := by ring_nf
            _ ≤ |v x| + |v x - spectralReconstruction Lx Ly nm.1 nm.2 a x| := abs_sub _ _
        linarith
      have hfac1 : |2 * u x - spectralReconstruction Lx Ly nm.1 nm.2 a x - v x| ≤ C := by
        calc
          |2 * u x - spectralReconstruction Lx Ly nm.1 nm.2 a x - v x|
              ≤ |2 * u x| + |spectralReconstruction Lx Ly nm.1 nm.2 a x| + |v x| := by
                  have h1 := abs_sub (2 * u x - spectralReconstruction Lx Ly nm.1 nm.2 a x) (v x)
                  have h2 := abs_sub (2 * u x) (spectralReconstruction Lx Ly nm.1 nm.2 a x)
                  linarith
          _ = 2 * |u x| + |spectralReconstruction Lx Ly nm.1 nm.2 a x| + |v x| := by
                  rw [abs_mul, abs_of_pos zero_lt_two]
          _ ≤ C := by dsimp [C]; linarith
      have halg : (u x - spectralReconstruction Lx Ly nm.1 nm.2 a x) ^ 2 - (u x - v x) ^ 2 =
          (2 * u x - spectralReconstruction Lx Ly nm.1 nm.2 a x - v x) *
            (v x - spectralReconstruction Lx Ly nm.1 nm.2 a x) := by ring
      rw [Real.norm_eq_abs, halg, abs_mul]
      exact mul_le_mul hfac1 hdiff_le (abs_nonneg _) hC_pos.le
    have hS_cont : Continuous (spectralReconstruction Lx Ly nm.1 nm.2 a) :=
      (contDiff_spectralReconstruction (n := 0) Lx Ly nm.1 nm.2 a).continuous
    have hint1 : IntegrableOn (fun x ↦ (u x - spectralReconstruction Lx Ly nm.1 nm.2 a x) ^ 2)
        (rectDomain Lx Ly) volume :=
      ((hcd.continuousOn.sub hS_cont.continuousOn).pow 2).integrableOn_compact
        (isCompact_rectDomain Lx Ly)
    have hint2 : IntegrableOn (fun x ↦ (u x - v x) ^ 2) (rectDomain Lx Ly) volume :=
      ((hcd.continuousOn.sub hv_cont.continuousOn).pow 2).integrableOn_compact
        (isCompact_rectDomain Lx Ly)
    rw [Real.dist_eq, ← Real.norm_eq_abs, rectL2NormSq_def, rectL2NormSq_def,
      ← integral_sub hint1 hint2]
    have hfin : IsFiniteMeasure (volume.restrict (rectDomain Lx Ly)) :=
      isFiniteMeasure_restrict.2 (by
        rw [volume_rectDomain hLx.le Ly]; exact ENNReal.ofReal_ne_top)
    have hint_bound := norm_setIntegral_le_of_norm_le_const
      (μ := volume) (s := rectDomain Lx Ly)
      (C := C * δ) (by rw [volume_rectDomain hLx.le Ly]; exact ENNReal.ofReal_lt_top) hpoint
    rw [volume_real_rectDomain hLx.le hLy.le] at hint_bound
    have hδ_bound : C * δ * (Lx * Ly) < ε := by
      have hδ_le : δ ≤ ε / (C * (Lx * Ly) + 1) := min_le_right _ _
      calc
        C * δ * (Lx * Ly) = C * (Lx * Ly) * δ := by ring
        _ ≤ C * (Lx * Ly) * (ε / (C * (Lx * Ly) + 1)) :=
              mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ < (C * (Lx * Ly) + 1) * (ε / (C * (Lx * Ly) + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact hint_bound.trans_lt hδ_bound
  have hnorm_sq_uv : rectL2NormSq Lx Ly (fun x ↦ u x - v x) = 0 :=
    tendsto_nhds_unique hl2_v hl2_zero
  have hnorm_uv : rectL2Norm Lx Ly (fun x ↦ u x - v x) = 0 := by
    rw [rectL2Norm_def, hnorm_sq_uv, Real.sqrt_zero]
  have huv_eq : u p = v p :=
    sub_eq_zero.mp
      ((rectL2Norm_eq_zero_iff_of_continuousOn hLx hLy
        (hcd.continuousOn.sub hv_cont.continuousOn)).mp hnorm_uv p hp)
  have hterm_summ : Summable
      (fun q : ℕ × ℕ ↦
        (fourierSineCoeff Lx Ly f q.1 q.2 / eigenvalue2D Lx Ly q.1 q.2) *
          sineMode Lx Ly q.1 q.2 p) := by
    refine hsumm.of_norm_bounded fun q ↦ ?_
    simpa [a] using norm_spectralTerm_le hLx.ne' hLy.ne' a q p
  rw [huv_eq]
  exact hterm_summ.hasSum

/-! ### 5. Sign and Index Alignment Counterexamples on $\Omega = [0, 1]^2$ -/

/-- Counterexample on $\Omega = [0, 1]^2$ with $f = \phi_{0,0}(x,y) = \sin(\pi x)\sin(\pi y)$
witnessing the Laplacian sign discrepancy between $\Delta u = f$ and the positive-weight
spectral reconstruction: for $a_{0,0} = 1$, $a_{i,j} = 0$ otherwise, and any $\tau_x, \tau_y \ge 1$,
$u = \mathrm{spectralReconstruction}\,1\,1\,\tau_x\,\tau_y\,a$ vanishes on $\partial \Omega$ and
solves $-\Delta u = f$ (while $-u$ solves $\Delta(-u) = f$), whereas at $(1/2, 1/2) \in
\mathrm{int}([0, 1]^2)$ one has $(\Delta u)(1/2, 1/2) = -1 \ne 1 = f(1/2, 1/2)$, so $u$ does not
satisfy `IsDirichletPoissonSolution 1 1 f u`. -/
theorem erratum_eq18_laplacian_sign_counterexample {τx τy : ℕ} (hτx : 1 ≤ τx) (hτy : 1 ≤ τy) :
    let a : ℕ → ℕ → ℂ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let u := spectralReconstruction 1 1 τx τy a
    let f := sineMode 1 1 0 0
    (∀ p ∈ frontier (rectDomain 1 1), u p = 0) ∧
      IsNegDirichletPoissonSolution 1 1 f u ∧
      IsDirichletPoissonSolution 1 1 f (-u) ∧
      point2D (1 / 2) (1 / 2) ∈ interior (rectDomain 1 1) ∧
      (Δ u) (point2D (1 / 2) (1 / 2)) = -1 ∧
      f (point2D (1 / 2) (1 / 2)) = 1 ∧
      ¬IsDirichletPoissonSolution 1 1 f u := by
  intro a u f
  have hf_sum : (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
      (a i j).re * sineMode 1 1 i j p) = f := by
    ext p
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp [a, f]
    · intro j _ hj; simp [a, hj]
    · intro h0; exact absurd (Finset.mem_range.mpr hτy) h0
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [a, hi]
    · intro h0; exact absurd (Finset.mem_range.mpr hτx) h0
  have hneg_sol : IsNegDirichletPoissonSolution 1 1 f u := by
    rw [← hf_sum]
    exact isNegDirichletPoissonSolution_spectralReconstruction zero_lt_one zero_lt_one τx τy a
  have hpos_neg : IsDirichletPoissonSolution 1 1 f (-u) :=
    isDirichletPoissonSolution_neg_iff.mpr hneg_sol
  have hneg_sol' := (isNegDirichletPoissonSolution_def 1 1 f u).mp hneg_sol
  have hmid_int : point2D (1 / 2) (1 / 2) ∈ interior (rectDomain 1 1) := by
    rw [interior_rectDomain 1 1]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]; norm_num
  have hf_mid : f (point2D (1 / 2) (1 / 2)) = 1 := by
    simp only [f, sineMode_def, point2D_zero, point2D_one, Nat.cast_zero]
    rw [show Real.pi * (0 + 1) * (1 / 2) / 1 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hΔ_mid : (Δ u) (point2D (1 / 2) (1 / 2)) = -1 := by
    linarith [hneg_sol'.2.1 (point2D (1 / 2) (1 / 2)) hmid_int, hf_mid]
  refine ⟨hneg_sol'.2.2, hneg_sol, hpos_neg, hmid_int, hΔ_mid, hf_mid, fun hbad ↦ ?_⟩
  have hbad' := (isDirichletPoissonSolution_def 1 1 f u).mp hbad
  linarith [hbad'.2.1 (point2D (1 / 2) (1 / 2)) hmid_int, hΔ_mid, hf_mid]

/-- Counterexample on $\Omega = [0, 1]^2$ with $f = \phi_{0,0}(x,y) = \sin(\pi x)\sin(\pi y)$
witnessing both the index shift between unshifted `fourierSineCoeff1` and $0$-indexed `sineMode`
and the missing $-\lambda_{i,j}$ eigenvalue division:
1. `fourierSineCoeff1 1 1 f 0 0 = 0` while `fourierSineCoeff1 1 1 f 1 1 = 1` (and $0$ for all
   other $(k_x, k_y)$).
2. Pairing `fourierSineCoeff1 1 1 f kx ky` with `sineMode 1 1 kx ky` yields `sineMode 1 1 1 1`
   ($\sin(2\pi x)\sin(2\pi y)$), which vanishes at $(1/2, 1/2)$ where $f(1/2, 1/2) = 1$, and at
   $(1/4, 1/4) \in \mathrm{int}([0, 1]^2)$ has Laplacian $-8\pi^2 \ne 1/2 = f(1/4, 1/4)$.
3. Even with aligned index `fourierSineCoeff`, omitting eigenvalue division leaves $f$ itself,
   whose Laplacian at $(1/2, 1/2)$ is $-2\pi^2 \ne 1 = f(1/2, 1/2)$. -/
theorem erratum_eq3_eq4_index_and_eigenvalue_counterexample :
    let f := sineMode 1 1 0 0
    let u_shifted := sineMode 1 1 1 1
    fourierSineCoeff1 1 1 f 0 0 = 0 ∧
      fourierSineCoeff1 1 1 f 1 1 = 1 ∧
      (∀ kx ky : ℕ, (kx, ky) ≠ (1, 1) → fourierSineCoeff1 1 1 f kx ky = 0) ∧
      u_shifted (point2D (1 / 2) (1 / 2)) = 0 ∧
      f (point2D (1 / 2) (1 / 2)) = 1 ∧
      point2D (1 / 4) (1 / 4) ∈ interior (rectDomain 1 1) ∧
      (Δ u_shifted) (point2D (1 / 4) (1 / 4)) = -8 * Real.pi ^ 2 ∧
      f (point2D (1 / 4) (1 / 4)) = 1 / 2 ∧
      (Δ u_shifted) (point2D (1 / 4) (1 / 4)) ≠ f (point2D (1 / 4) (1 / 4)) ∧
      (Δ f) (point2D (1 / 2) (1 / 2)) = -2 * Real.pi ^ 2 ∧
      (Δ f) (point2D (1 / 2) (1 / 2)) ≠ f (point2D (1 / 2) (1 / 2)) := by
  intro f u_shifted
  have hc00 : fourierSineCoeff1 1 1 f 0 0 = 0 := fourierSineCoeff1_zero_left 1 1 f 0
  have hc11 : fourierSineCoeff1 1 1 f 1 1 = 1 := by
    have h := fourierSineCoeff_sineMode zero_lt_one zero_lt_one 0 0 0 0
    rw [fourierSineCoeff_def, ite_eq_left ⟨rfl, rfl⟩] at h
    exact h
  have hc_other : ∀ kx ky : ℕ, (kx, ky) ≠ (1, 1) → fourierSineCoeff1 1 1 f kx ky = 0 := by
    intro kx ky hne
    rcases Nat.eq_zero_or_pos kx with rfl | hkx
    · exact fourierSineCoeff1_zero_left 1 1 f ky
    rcases Nat.eq_zero_or_pos ky with rfl | hky
    · exact fourierSineCoeff1_zero_right 1 1 f kx
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkx.ne'
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hky.ne'
    have hij : ¬(0 = i' ∧ 0 = j') := fun ⟨h1, h2⟩ ↦ hne (by subst h1 h2; rfl)
    have h := fourierSineCoeff_sineMode zero_lt_one zero_lt_one 0 0 i' j'
    rw [fourierSineCoeff_def, ite_eq_right hij] at h
    exact h
  have hu_mid : u_shifted (point2D (1 / 2) (1 / 2)) = 0 := by
    simp only [u_shifted, sineMode_def, point2D_zero, point2D_one, Nat.cast_one]
    rw [show Real.pi * (1 + 1) * (1 / 2) / 1 = Real.pi by ring, Real.sin_pi, mul_zero]
  have hf_mid : f (point2D (1 / 2) (1 / 2)) = 1 := by
    simp only [f, sineMode_def, point2D_zero, point2D_one, Nat.cast_zero]
    rw [show Real.pi * (0 + 1) * (1 / 2) / 1 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hq_int : point2D (1 / 4) (1 / 4) ∈ interior (rectDomain 1 1) := by
    rw [interior_rectDomain 1 1]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]; norm_num
  have hu_q : u_shifted (point2D (1 / 4) (1 / 4)) = 1 := by
    simp only [u_shifted, sineMode_def, point2D_zero, point2D_one, Nat.cast_one]
    rw [show Real.pi * (1 + 1) * (1 / 4) / 1 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hΔu_q : (Δ u_shifted) (point2D (1 / 4) (1 / 4)) = -8 * Real.pi ^ 2 := by
    dsimp [u_shifted]
    rw [laplacian_sineMode 1 1 1 1,
      show sineMode 1 1 1 1 (point2D (1 / 4) (1 / 4)) = 1 from hu_q]
    simp only [eigenvalue2D_def, eigenvalueX_def, eigenvalueY_def, Nat.cast_one]; ring
  have hf_q : f (point2D (1 / 4) (1 / 4)) = 1 / 2 := by
    simp only [f, sineMode_def, point2D_zero, point2D_one, Nat.cast_zero]
    rw [show Real.pi * (0 + 1) * (1 / 4) / 1 = Real.pi / 4 by ring, Real.sin_pi_div_four, ← sq,
      div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hneq_q : (Δ u_shifted) (point2D (1 / 4) (1 / 4)) ≠ f (point2D (1 / 4) (1 / 4)) := by
    rw [hΔu_q, hf_q]; linarith [sq_pos_of_pos Real.pi_pos]
  have hΔf_mid : (Δ f) (point2D (1 / 2) (1 / 2)) = -2 * Real.pi ^ 2 := by
    dsimp [f]
    rw [laplacian_sineMode 1 1 0 0,
      show sineMode 1 1 0 0 (point2D (1 / 2) (1 / 2)) = 1 from hf_mid]
    simp only [eigenvalue2D_def, eigenvalueX_def, eigenvalueY_def, Nat.cast_zero]; ring
  have hneq_mid : (Δ f) (point2D (1 / 2) (1 / 2)) ≠ f (point2D (1 / 2) (1 / 2)) := by
    rw [hΔf_mid, hf_mid]; linarith [sq_pos_of_pos Real.pi_pos]
  exact ⟨hc00, hc11, hc_other, hu_mid, hf_mid, hq_int, hΔu_q, hf_q, hneq_q, hΔf_mid, hneq_mid⟩

end Papers.arxiv_2506_07743
