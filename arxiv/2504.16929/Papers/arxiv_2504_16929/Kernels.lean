module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaden Alshammari, John Hershey, Axel
   Feldmann, William T. Freeman, Mark Hamilton, "I-Con: A Unifying Framework for Representation
   Learning", arXiv:2504.16929 (v1), https://arxiv.org/abs/2504.16929v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16929.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Canonical Parameterized Neighborhood Kernels for I-Con

Conditional probability kernels unifying dimensionality reduction, contrastive learning, supervised
classification, clustering, and debiasing in the I-Con framework, together with nonnegativity,
positivity, support, shift-invariance, and row-stochasticity lemmas.

## Main declarations

- `Papers.arxiv_2504_16929.expScoreKernel`, `isRowStochasticCond_expScoreKernel`,
  `expScoreKernel_add_left`: general softmax over finite candidate sets `S : ι → Finset κ`.
- `Papers.arxiv_2504_16929.gaussianKernel`, `gaussianKernelOffDiag`,
  `cosineGaussianKernel`: Euclidean and cosine Gaussian kernels.
- `Papers.arxiv_2504_16929.cauchyKernelOffDiag`, `studentTKernel`: Cauchy and Student-$t$
  kernels.
- `Papers.arxiv_2504_16929.uniformSetKernel`, `pointMassKernel`, `uniformDebias`:
  supervisory set-uniform, point-mass, and uniformly debiased kernels.
- `Papers.arxiv_2504_16929.clusterCondProb`, `clusterCondProb_symm`,
  `isRowStochasticCond_clusterCondProb`, `degWeightedClusterCondProb`,
  `isRowStochasticCond_degWeightedClusterCondProb`: soft-cluster and degree-weighted neighborhood
  distributions.

## Source correspondence

- `sections/3-methods.tex` (§§3.2–3.3.2), `sections/table.tex`, and appendix kernel definitions
  in `supplment/{dimensionality-reduction,feature-learning,cluster-learning}.tex` of
  `arXiv:2504.16929v1`.

## Formalization Notes

None in these kernel definitions.
-/

public section

open Real
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2504_16929

section ExpScoreKernel

variable {ι κ : Type*}

/-- Exponential-score softmax conditional distribution restricted to finite candidate sets
`S : ι → Finset κ`: `exp (score i j) / ∑ k ∈ S i, exp (score i k)` when `j ∈ S i`, else `0`. -/
noncomputable def expScoreKernel (S : ι → Finset κ) (score : ι → κ → ℝ) (i : ι) (j : κ) : ℝ := by
  classical
  exact if j ∈ S i then Real.exp (score i j) / ∑ k ∈ S i, Real.exp (score i k) else 0

@[simp, grind =]
lemma expScoreKernel_of_mem {S : ι → Finset κ} (score : ι → κ → ℝ) {i : ι} {j : κ}
    (hj : j ∈ S i) :
    expScoreKernel S score i j = Real.exp (score i j) / ∑ k ∈ S i, Real.exp (score i k) := by
  classical
  simp [expScoreKernel, hj]

@[simp, grind =]
lemma expScoreKernel_of_notMem {S : ι → Finset κ} (score : ι → κ → ℝ) {i : ι} {j : κ}
    (hj : j ∉ S i) :
    expScoreKernel S score i j = 0 := by
  classical
  simp [expScoreKernel, hj]

lemma expScoreKernel_nonneg (S : ι → Finset κ) (score : ι → κ → ℝ) (i : ι) (j : κ) :
    0 ≤ expScoreKernel S score i j := by
  classical
  by_cases hj : j ∈ S i
  · rw [expScoreKernel_of_mem score hj]
    positivity
  · rw [expScoreKernel_of_notMem score hj]

lemma expScoreKernel_pos_of_mem {S : ι → Finset κ} (score : ι → κ → ℝ) {i : ι} {j : κ}
    (hj : j ∈ S i) : 0 < expScoreKernel S score i j := by
  rw [expScoreKernel_of_mem score hj]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, hj⟩)

lemma sum_expScoreKernel_eq_one [Fintype κ] {S : ι → Finset κ} (hS : ∀ i, (S i).Nonempty)
    (score : ι → κ → ℝ) (i : ι) : ∑ j : κ, expScoreKernel S score i j = 1 := by
  have hsum : ∑ j : κ, expScoreKernel S score i j =
      ∑ j ∈ S i, Real.exp (score i j) / ∑ k ∈ S i, Real.exp (score i k) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S i))
      (fun j _ hj ↦ expScoreKernel_of_notMem score hj)]
    exact Finset.sum_congr rfl fun j hj ↦ expScoreKernel_of_mem score hj
  rw [hsum, ← Finset.sum_div, div_self]
  exact ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (hS i))

theorem isRowStochasticCond_expScoreKernel [Fintype κ] {S : ι → Finset κ}
    (hS : ∀ i, (S i).Nonempty) (score : ι → κ → ℝ) :
    IsRowStochasticCond (expScoreKernel S score) :=
  (isRowStochasticCond_iff _).mpr
    ⟨expScoreKernel_nonneg S score, sum_expScoreKernel_eq_one hS score⟩

/-- Row-wise constant shift invariance of softmax: adding `c i` to `score i j` leaves
`expScoreKernel` unchanged. -/
theorem expScoreKernel_add_left (S : ι → Finset κ) (score : ι → κ → ℝ) (c : ι → ℝ) :
    expScoreKernel S (fun i j ↦ score i j + c i) = expScoreKernel S score := by
  ext i j
  by_cases hj : j ∈ S i
  · rw [expScoreKernel_of_mem _ hj, expScoreKernel_of_mem _ hj]
    have hexp : ∀ k : κ, Real.exp (score i k + c i) = Real.exp (score i k) * Real.exp (c i) :=
      fun k ↦ Real.exp_add (score i k) (c i)
    simp_rw [hexp, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (Real.exp_pos (c i)).ne']
  · simp [hj]

end ExpScoreKernel

section GaussianAndStudentT

variable {ι κ E : Type*}

/-- Full-support Gaussian neighborhood kernel over `x : ι → E` with scale `σ > 0`:
`q(j|i) = exp(-‖x_i - x_j‖² / (2σ_i²)) / ∑_k exp(-‖x_i - x_k‖² / (2σ_i²))`. -/
noncomputable def gaussianKernel [Fintype ι] [NormedAddCommGroup E] (x : ι → E) (σ : ι → ℝ) :
    ι → ι → ℝ :=
  expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖x i - x j‖ ^ 2) / (2 * (σ i) ^ 2))

@[simp, grind =]
lemma gaussianKernel_apply [Fintype ι] [NormedAddCommGroup E] (x : ι → E) (σ : ι → ℝ) (i j : ι) :
    gaussianKernel x σ i j =
      Real.exp (-(‖x i - x j‖ ^ 2) / (2 * (σ i) ^ 2)) /
        ∑ k : ι, Real.exp (-(‖x i - x k‖ ^ 2) / (2 * (σ i) ^ 2)) := by
  rw [gaussianKernel]
  exact expScoreKernel_of_mem _ (Finset.mem_univ j)

lemma gaussianKernel_pos [Fintype ι] [NormedAddCommGroup E] (x : ι → E) (σ : ι → ℝ) (i j : ι) :
    0 < gaussianKernel x σ i j := by
  rw [gaussianKernel]
  exact expScoreKernel_pos_of_mem _ (Finset.mem_univ j)

theorem isRowStochasticCond_gaussianKernel [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    (x : ι → E) (σ : ι → ℝ) : IsRowStochasticCond (gaussianKernel x σ) :=
  isRowStochasticCond_expScoreKernel (fun _ ↦ Finset.univ_nonempty) _

/-- Off-diagonal Gaussian neighborhood kernel (SNE / t-SNE target distribution):
`p(j|i) = 0` for `j = i`, and `exp(-‖x_i - x_j‖² / (2σ_i²)) / ∑_{k ≠ i} exp(-‖x_i - x_k‖² /
(2σ_i²))` for `j ≠ i`. -/
noncomputable def gaussianKernelOffDiag [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (x : ι → E) (σ : ι → ℝ) : ι → ι → ℝ :=
  expScoreKernel (fun i ↦ Finset.univ.erase i) (fun i j ↦ -(‖x i - x j‖ ^ 2) / (2 * (σ i) ^ 2))

@[simp, grind =]
lemma gaussianKernelOffDiag_self [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (x : ι → E) (σ : ι → ℝ) (i : ι) : gaussianKernelOffDiag x σ i i = 0 := by
  rw [gaussianKernelOffDiag, expScoreKernel_of_notMem _ (Finset.notMem_erase i Finset.univ)]

@[simp, grind =]
lemma gaussianKernelOffDiag_of_ne [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (x : ι → E) (σ : ι → ℝ) {i j : ι} (hij : j ≠ i) :
    gaussianKernelOffDiag x σ i j =
      Real.exp (-(‖x i - x j‖ ^ 2) / (2 * (σ i) ^ 2)) /
        ∑ k ∈ Finset.univ.erase i, Real.exp (-(‖x i - x k‖ ^ 2) / (2 * (σ i) ^ 2)) := by
  rw [gaussianKernelOffDiag]
  exact expScoreKernel_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

lemma gaussianKernelOffDiag_pos [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (x : ι → E) (σ : ι → ℝ) {i j : ι} (hij : j ≠ i) :
    0 < gaussianKernelOffDiag x σ i j := by
  rw [gaussianKernelOffDiag]
  exact expScoreKernel_pos_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

theorem isRowStochasticCond_gaussianKernelOffDiag [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] (x : ι → E) (σ : ι → ℝ) :
    IsRowStochasticCond (gaussianKernelOffDiag x σ) :=
  isRowStochasticCond_expScoreKernel
    (fun i ↦ let ⟨j, hj⟩ := exists_ne i; ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩) _

/-- Cosine-similarity Gaussian softmax kernel over candidate sets `S : ι → Finset κ` with
temperature `τ`: `exp(⟪f i, g j⟫ / τ) / ∑_{k ∈ S i} exp(⟪f i, g k⟫ / τ)`. -/
noncomputable def cosineGaussianKernel [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ι → Finset κ) (f : ι → E) (g : κ → E) (τ : ℝ) : ι → κ → ℝ :=
  expScoreKernel S (fun i j ↦ ⟪f i, g j⟫ / τ)

@[simp, grind =]
lemma cosineGaussianKernel_of_mem [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : ι → Finset κ} (f : ι → E) (g : κ → E) (τ : ℝ) {i : ι} {j : κ} (hj : j ∈ S i) :
    cosineGaussianKernel S f g τ i j =
      Real.exp (⟪f i, g j⟫ / τ) / ∑ k ∈ S i, Real.exp (⟪f i, g k⟫ / τ) := by
  rw [cosineGaussianKernel, expScoreKernel_of_mem _ hj]

@[simp, grind =]
lemma cosineGaussianKernel_of_notMem [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : ι → Finset κ} (f : ι → E) (g : κ → E) (τ : ℝ) {i : ι} {j : κ} (hj : j ∉ S i) :
    cosineGaussianKernel S f g τ i j = 0 := by
  rw [cosineGaussianKernel, expScoreKernel_of_notMem _ hj]

lemma cosineGaussianKernel_pos_of_mem [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : ι → Finset κ} (f : ι → E) (g : κ → E) (τ : ℝ) {i : ι} {j : κ} (hj : j ∈ S i) :
    0 < cosineGaussianKernel S f g τ i j := by
  rw [cosineGaussianKernel]
  exact expScoreKernel_pos_of_mem _ hj

theorem isRowStochasticCond_cosineGaussianKernel [Fintype κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : ι → Finset κ} (hS : ∀ i, (S i).Nonempty)
    (f : ι → E) (g : κ → E) (τ : ℝ) :
    IsRowStochasticCond (cosineGaussianKernel S f g τ) :=
  isRowStochasticCond_expScoreKernel hS _

/-- Off-diagonal Cauchy (Student-$t$ with 1 degree of freedom) kernel used by t-SNE:
`q(j|i) = (1 + ‖φ_i - φ_j‖²)⁻¹ / ∑_{k ≠ i} (1 + ‖φ_i - φ_k‖²)⁻¹` for `j ≠ i`, and `0` at
`j = i`. -/
noncomputable def cauchyKernelOffDiag [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (φ : ι → E) (i j : ι) : ℝ :=
  if j = i then 0 else (1 + ‖φ i - φ j‖ ^ 2)⁻¹ / ∑ k ∈ Finset.univ.erase i,
    (1 + ‖φ i - φ k‖ ^ 2)⁻¹

@[simp, grind =]
lemma cauchyKernelOffDiag_self [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (φ : ι → E) (i : ι) : cauchyKernelOffDiag φ i i = 0 := by
  simp [cauchyKernelOffDiag]

@[simp, grind =]
lemma cauchyKernelOffDiag_of_ne [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (φ : ι → E) {i j : ι} (hij : j ≠ i) :
    cauchyKernelOffDiag φ i j =
      (1 + ‖φ i - φ j‖ ^ 2)⁻¹ / ∑ k ∈ Finset.univ.erase i, (1 + ‖φ i - φ k‖ ^ 2)⁻¹ := by
  simp [cauchyKernelOffDiag, hij]

lemma cauchyKernelOffDiag_pos [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (φ : ι → E) {i j : ι} (hij : j ≠ i) : 0 < cauchyKernelOffDiag φ i j := by
  rw [cauchyKernelOffDiag_of_ne φ hij]
  refine div_pos (inv_pos.mpr (by positivity)) ?_
  exact Finset.sum_pos (fun k _ ↦ inv_pos.mpr (by positivity))
    ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩⟩

theorem isRowStochasticCond_cauchyKernelOffDiag [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] (φ : ι → E) : IsRowStochasticCond (cauchyKernelOffDiag φ) := by
  rw [isRowStochasticCond_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : j = i
    · simp [hij]
    · exact (cauchyKernelOffDiag_pos φ hij).le
  · have hsum : ∑ j : ι, cauchyKernelOffDiag φ i j =
        ∑ j ∈ Finset.univ.erase i,
          (1 + ‖φ i - φ j‖ ^ 2)⁻¹ / ∑ k ∈ Finset.univ.erase i, (1 + ‖φ i - φ k‖ ^ 2)⁻¹ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), cauchyKernelOffDiag_self,
        zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ cauchyKernelOffDiag_of_ne φ (Finset.mem_erase.mp hj).1
    obtain ⟨j₀, hj₀⟩ := exists_ne i
    have hden : 0 < ∑ k ∈ Finset.univ.erase i, (1 + ‖φ i - φ k‖ ^ 2)⁻¹ :=
      Finset.sum_pos (fun k _ ↦ inv_pos.mpr (by positivity))
        ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩⟩
    rw [hsum, ← Finset.sum_div, div_self hden.ne']

/-- Student-$t$ conditional kernel over candidate sets `S : ι → Finset κ` with scale `σ > 0` and
exponent `p : ℝ`: `(1 + ‖f i - g j‖² / σ) ^ (-p) / ∑_{k ∈ S i} (1 + ‖f i - g k‖² / σ) ^ (-p)`.
-/
noncomputable def studentTKernel [NormedAddCommGroup E] (S : ι → Finset κ) (f : ι → E)
    (g : κ → E) (σ p : ℝ) (i : ι) (j : κ) : ℝ := by
  classical
  exact if j ∈ S i then
    (1 + ‖f i - g j‖ ^ 2 / σ) ^ (-p) / ∑ k ∈ S i, (1 + ‖f i - g k‖ ^ 2 / σ) ^ (-p)
  else 0

@[simp, grind =]
lemma studentTKernel_of_mem [NormedAddCommGroup E] {S : ι → Finset κ} (f : ι → E) (g : κ → E)
    (σ p : ℝ) {i : ι} {j : κ} (hj : j ∈ S i) :
    studentTKernel S f g σ p i j =
      (1 + ‖f i - g j‖ ^ 2 / σ) ^ (-p) / ∑ k ∈ S i, (1 + ‖f i - g k‖ ^ 2 / σ) ^ (-p) := by
  classical
  simp [studentTKernel, hj]

@[simp, grind =]
lemma studentTKernel_of_notMem [NormedAddCommGroup E] {S : ι → Finset κ} (f : ι → E) (g : κ → E)
    (σ p : ℝ) {i : ι} {j : κ} (hj : j ∉ S i) :
    studentTKernel S f g σ p i j = 0 := by
  classical
  simp [studentTKernel, hj]

lemma studentTKernel_pos_of_mem [NormedAddCommGroup E] {S : ι → Finset κ} (f : ι → E)
    (g : κ → E) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) {i : ι} {j : κ} (hj : j ∈ S i) :
    0 < studentTKernel S f g σ p i j := by
  rw [studentTKernel_of_mem f g σ p hj]
  refine div_pos (Real.rpow_pos_of_pos (by positivity) _) ?_
  exact Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (by positivity) _) ⟨j, hj⟩

theorem isRowStochasticCond_studentTKernel [Fintype κ] [NormedAddCommGroup E] {S : ι → Finset κ}
    (hS : ∀ i, (S i).Nonempty) (f : ι → E) (g : κ → E) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) :
    IsRowStochasticCond (studentTKernel S f g σ p) := by
  rw [isRowStochasticCond_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · classical
    by_cases hj : j ∈ S i
    · exact (studentTKernel_pos_of_mem f g hσ p hj).le
    · simp [hj]
  · have hsum : ∑ j : κ, studentTKernel S f g σ p i j =
        ∑ j ∈ S i, (1 + ‖f i - g j‖ ^ 2 / σ) ^ (-p) /
          ∑ k ∈ S i, (1 + ‖f i - g k‖ ^ 2 / σ) ^ (-p) := by
      rw [← Finset.sum_subset (Finset.subset_univ (S i))
        (fun j _ hj ↦ studentTKernel_of_notMem f g σ p hj)]
      exact Finset.sum_congr rfl fun j hj ↦ studentTKernel_of_mem f g σ p hj
    have hden : 0 < ∑ k ∈ S i, (1 + ‖f i - g k‖ ^ 2 / σ) ^ (-p) :=
      Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (by positivity) _) (hS i)
    rw [hsum, ← Finset.sum_div, div_self hden.ne']

end GaussianAndStudentT

section SupervisoryAndClusterKernels

variable {ι κ γ : Type*}

/-- Uniform conditional distribution over a nonempty positive/neighbor set `S i : Finset κ`. -/
noncomputable def uniformSetKernel (S : ι → Finset κ) (i : ι) (j : κ) : ℝ := by
  classical
  exact if j ∈ S i then ((S i).card : ℝ)⁻¹ else 0

@[simp, grind =]
lemma uniformSetKernel_of_mem {S : ι → Finset κ} {i : ι} {j : κ} (hj : j ∈ S i) :
    uniformSetKernel S i j = ((S i).card : ℝ)⁻¹ := by
  classical
  simp [uniformSetKernel, hj]

@[simp, grind =]
lemma uniformSetKernel_of_notMem {S : ι → Finset κ} {i : ι} {j : κ} (hj : j ∉ S i) :
    uniformSetKernel S i j = 0 := by
  classical
  simp [uniformSetKernel, hj]

lemma uniformSetKernel_nonneg (S : ι → Finset κ) (i : ι) (j : κ) :
    0 ≤ uniformSetKernel S i j := by
  classical
  by_cases hj : j ∈ S i
  · simp [hj]
  · simp [hj]

theorem isRowStochasticCond_uniformSetKernel [Fintype κ] {S : ι → Finset κ}
    (hS : ∀ i, (S i).Nonempty) : IsRowStochasticCond (uniformSetKernel S) := by
  rw [isRowStochasticCond_iff]
  refine ⟨uniformSetKernel_nonneg S, fun i ↦ ?_⟩
  have hsum : ∑ j : κ, uniformSetKernel S i j = ∑ _j ∈ S i, ((S i).card : ℝ)⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ (S i))
      (fun j _ hj ↦ uniformSetKernel_of_notMem hj)]
    exact Finset.sum_congr rfl fun j hj ↦ uniformSetKernel_of_mem hj
  rw [hsum, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hS i).card_ne_zero)]

/-- Exact conditional entropy of `uniformSetKernel S`: `∑ i, log |(S i).card|`. -/
theorem iconEntropy_uniformSetKernel [Fintype ι] [Fintype κ] {S : ι → Finset κ}
    (hS : ∀ i, (S i).Nonempty) :
    iconEntropy (uniformSetKernel S) = ∑ i : ι, Real.log ((S i).card : ℝ) := by
  rw [iconEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ∑ j : κ, -(uniformSetKernel S i j) * Real.log (uniformSetKernel S i j) =
      ∑ _j ∈ S i, ((S i).card : ℝ)⁻¹ * Real.log ((S i).card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S i))
      (fun j _ hj ↦ by simp [uniformSetKernel_of_notMem hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [uniformSetKernel_of_mem hj, Real.log_inv]; ring
  rw [hsub, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hS i).card_ne_zero), one_mul]

/-- Deterministic point-mass conditional distribution `1[j = target i]`. -/
def pointMassKernel [DecidableEq κ] (target : ι → κ) (i : ι) (j : κ) : ℝ :=
  if j = target i then 1 else 0

@[simp, grind =]
lemma pointMassKernel_apply [DecidableEq κ] (target : ι → κ) (i : ι) (j : κ) :
    pointMassKernel target i j = if j = target i then 1 else 0 := by rfl

theorem isRowStochasticCond_pointMassKernel [Fintype κ] [DecidableEq κ] (target : ι → κ) :
    IsRowStochasticCond (pointMassKernel target) := by
  rw [isRowStochasticCond_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [pointMassKernel_apply]; split_ifs <;> norm_num
  · simp [pointMassKernel_apply]

@[simp, grind =]
theorem iconEntropy_pointMassKernel [Fintype ι] [Fintype κ] [DecidableEq κ] (target : ι → κ) :
    iconEntropy (pointMassKernel target) = 0 := by
  rw [iconEntropy_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [pointMassKernel_apply]
  split_ifs <;> simp

/-- Uniform mixture debiasing `p̃_α(j|i) = (1 - α) p(j|i) + α / |κ|` (`sections/3-methods.tex`
§3.3.2). -/
noncomputable def uniformDebias [Fintype κ] (p : ι → κ → ℝ) (α : ℝ) (i : ι) (j : κ) : ℝ :=
  (1 - α) * p i j + α / (Fintype.card κ : ℝ)

lemma uniformDebias_def [Fintype κ] (p : ι → κ → ℝ) (α : ℝ) :
    uniformDebias p α = fun i j ↦ (1 - α) * p i j + α / (Fintype.card κ : ℝ) := by rfl

@[simp, grind =]
lemma uniformDebias_apply [Fintype κ] (p : ι → κ → ℝ) (α : ℝ) (i : ι) (j : κ) :
    uniformDebias p α i j = (1 - α) * p i j + α / (Fintype.card κ : ℝ) := by rfl

theorem uniformDebias_nonneg [Fintype κ] {p : ι → κ → ℝ} (hp : IsRowStochasticCond p)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : ι) (j : κ) :
    0 ≤ uniformDebias p α i j := by
  rw [uniformDebias_apply]
  have h1 : 0 ≤ (1 - α) * p i j := mul_nonneg (sub_nonneg.mpr hα1) (hp.nonneg i j)
  have h2 : 0 ≤ α / (Fintype.card κ : ℝ) := div_nonneg hα0 (Nat.cast_nonneg _)
  linarith

theorem uniformDebias_pos [Fintype κ] [Nonempty κ] {p : ι → κ → ℝ} (hp : IsRowStochasticCond p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (i : ι) (j : κ) :
    0 < uniformDebias p α i j := by
  rw [uniformDebias_apply]
  have h1 : 0 ≤ (1 - α) * p i j := mul_nonneg (sub_nonneg.mpr hα1) (hp.nonneg i j)
  have h2 : 0 < α / (Fintype.card κ : ℝ) :=
    div_pos hα0 (Nat.cast_pos.mpr Fintype.card_pos)
  linarith

theorem isRowStochasticCond_uniformDebias [Fintype κ] [Nonempty κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsRowStochasticCond (uniformDebias p α) := by
  rw [isRowStochasticCond_iff]
  refine ⟨uniformDebias_nonneg hp hα0 hα1, fun i ↦ ?_⟩
  simp only [uniformDebias_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq i,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]
  ring

/-- Contrastive soft-clustering conditional neighborhood distribution
`q_φ(j|i) = ∑_c (φ_{ic} φ_{jc}) / (∑_k φ_{kc})` (`supplment/cluster-learning.tex`). -/
noncomputable def clusterCondProb [Fintype ι] [Fintype γ] (φ : ι → γ → ℝ) (i j : ι) : ℝ :=
  ∑ c : γ, φ i c * φ j c / ∑ k : ι, φ k c

lemma clusterCondProb_def [Fintype ι] [Fintype γ] (φ : ι → γ → ℝ) :
    clusterCondProb φ = fun i j ↦ ∑ c : γ, φ i c * φ j c / ∑ k : ι, φ k c := by rfl

@[simp, grind =]
lemma clusterCondProb_apply [Fintype ι] [Fintype γ] (φ : ι → γ → ℝ) (i j : ι) :
    clusterCondProb φ i j = ∑ c : γ, φ i c * φ j c / ∑ k : ι, φ k c := by rfl

/-- Symmetry of the intra-cluster neighborhood distribution: `q_φ(j|i) = q_φ(i|j)`. -/
theorem clusterCondProb_symm [Fintype ι] [Fintype γ] (φ : ι → γ → ℝ) (i j : ι) :
    clusterCondProb φ i j = clusterCondProb φ j i := by
  simp only [clusterCondProb_apply]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

theorem clusterCondProb_nonneg [Fintype ι] [Fintype γ] {φ : ι → γ → ℝ}
    (hφ0 : ∀ i c, 0 ≤ φ i c) (i j : ι) : 0 ≤ clusterCondProb φ i j := by
  rw [clusterCondProb_apply]
  exact Finset.sum_nonneg fun c _ ↦ div_nonneg (mul_nonneg (hφ0 i c) (hφ0 j c))
    (Finset.sum_nonneg fun k _ ↦ hφ0 k c)

/-- Unconditional row-stochasticity of `clusterCondProb`: even if some cluster `c` has zero total
mass `∑_k φ_{kc} = 0`, nonnegativity forces `φ_{ic} = 0` for all `i`, so `0 / 0 = 0` matches
`φ_{ic}` and the row sum equals `∑_c φ_{ic} = 1`. -/
theorem isRowStochasticCond_clusterCondProb [Fintype ι] [Fintype γ] {φ : ι → γ → ℝ}
    (hφ : IsRowStochasticCond φ) : IsRowStochasticCond (clusterCondProb φ) := by
  rw [isRowStochasticCond_iff]
  refine ⟨clusterCondProb_nonneg hφ.nonneg, fun i ↦ ?_⟩
  rw [clusterCondProb_def, Finset.sum_comm]
  have hcol : ∀ c : γ, ∑ j : ι, φ i c * φ j c / ∑ k : ι, φ k c = φ i c := fun c ↦ by
    by_cases hS : ∑ k : ι, φ k c = 0
    · have hi0 : φ i c = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hφ.nonneg k c)).mp hS i (Finset.mem_univ i)
      simp [hi0, hS]
    · rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self hS, mul_one]
  simp_rw [hcol, hφ.sum_eq i]

/-- Degree-weighted soft-clustering conditional neighborhood distribution used for Normalized Cuts:
`q_φ^deg(j|i) = ∑_c (φ_{ic} φ_{jc} d_j) / (∑_k φ_{kc} d_k)`. -/
noncomputable def degWeightedClusterCondProb [Fintype ι] [Fintype γ] (φ : ι → γ → ℝ) (d : ι → ℝ)
    (i j : ι) : ℝ :=
  ∑ c : γ, φ i c * φ j c * d j / ∑ k : ι, φ k c * d k

lemma degWeightedClusterCondProb_def [Fintype ι] [Fintype γ] (φ : ι → γ → ℝ) (d : ι → ℝ) :
    degWeightedClusterCondProb φ d = fun i j ↦
      ∑ c : γ, φ i c * φ j c * d j / ∑ k : ι, φ k c * d k := by rfl

@[simp, grind =]
lemma degWeightedClusterCondProb_apply [Fintype ι] [Fintype γ] (φ : ι → γ → ℝ) (d : ι → ℝ)
    (i j : ι) :
    degWeightedClusterCondProb φ d i j =
      ∑ c : γ, φ i c * φ j c * d j / ∑ k : ι, φ k c * d k := by rfl

theorem isRowStochasticCond_degWeightedClusterCondProb [Fintype ι] [Fintype γ] {φ : ι → γ → ℝ}
    (hφ : IsRowStochasticCond φ) {d : ι → ℝ} (hd : ∀ j, 0 < d j) :
    IsRowStochasticCond (degWeightedClusterCondProb φ d) := by
  rw [isRowStochasticCond_iff]
  refine ⟨fun i j ↦ Finset.sum_nonneg fun c _ ↦ div_nonneg
    (mul_nonneg (mul_nonneg (hφ.nonneg i c) (hφ.nonneg j c)) (hd j).le)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hφ.nonneg k c) (hd k).le), fun i ↦ ?_⟩
  rw [degWeightedClusterCondProb_def, Finset.sum_comm]
  have hcol : ∀ c : γ,
      ∑ j : ι, φ i c * φ j c * d j / ∑ k : ι, φ k c * d k = φ i c := fun c ↦ by
    by_cases hS : ∑ k : ι, φ k c * d k = 0
    · have hid : φ i c * d i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          mul_nonneg (hφ.nonneg k c) (hd k).le)).mp hS i (Finset.mem_univ i)
      have hi0 : φ i c = 0 := (mul_eq_zero.mp hid).resolve_right (hd i).ne'
      simp [hi0, hS]
    · calc
        ∑ j : ι, φ i c * φ j c * d j / ∑ k : ι, φ k c * d k
            = ∑ j : ι, φ i c * ((φ j c * d j) / ∑ k : ι, φ k c * d k) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        _ = φ i c * ((∑ j : ι, φ j c * d j) / ∑ k : ι, φ k c * d k) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = φ i c := by rw [div_self hS, mul_one]
  simp_rw [hcol, hφ.sum_eq i]

end SupervisoryAndClusterKernels

end Papers.arxiv_2504_16929
