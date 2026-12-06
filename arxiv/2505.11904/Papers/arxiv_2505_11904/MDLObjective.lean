module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Mahon, Mirella Lapata, "K*-Means: A
   Parameter-free Clustering Algorithm", arXiv:2505.11904 (v1),
   https://arxiv.org/abs/2505.11904v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.Statistics.Clustering.KMeans

/-!
# Minimum Description Length (MDL) Objective for $k^*$-Means Clustering

Formalizes Section 3.1, Equation (1),
the `MDLCost` specification in Algorithm 1, and Appendix B of Mahon and Lapata
(`arXiv:2505.11904v1`).

## Main declarations

- `Papers.arxiv_2505_11904.gaussianUnitPDF`: isotropic unit-variance Gaussian density
  $p(x \mid c) = (2\pi)^{-d/2} \exp(-\frac{1}{2}\|x - c\|^2)$ on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2505_11904.neg_log_gaussianUnitPDF`: exact negative log-likelihood identity
  $-\log p(x \mid c) = \frac{1}{2}(d \log(2\pi) + \|x - c\|^2)$.
- `Papers.arxiv_2505_11904.clusterSumSq`, `Papers.arxiv_2505_11904.sampleVariance`,
  `Papers.arxiv_2505_11904.clusterSumSq_eq_card_mul_sampleVariance`: within-cluster total sum
  of squares $Q(A) = |A| \mathrm{Var}(A)$ around the empirical centroid.
- `Papers.arxiv_2505_11904.mdlObjective`, `Papers.arxiv_2505_11904.fullGaussianDL`,
  `Papers.arxiv_2505_11904.mdlStateCost`: reduced MDL clustering objective, full Gaussian
  description length, and centroid-parameterized MDL state cost.
- `Papers.arxiv_2505_11904.fullGaussianDL_eq_mdlObjective_add_const`,
  `Papers.arxiv_2505_11904.isMinOn_fullGaussianDL_iff_mdlObjective`: Appendix B derivation showing
  that dropping the partition-independent constant $\frac{1}{2}|X| d \log(2\pi)$ preserves the
  exact minimizers over `Finpartition S`.
- `Papers.arxiv_2505_11904.mdlObjective_le_mdlStateCost`,
  `Papers.arxiv_2505_11904.mdlObjective_eq_mdlStateCost_iff`: optimality and uniqueness of
  empirical cluster centroids for `mdlStateCost`.

## Source correspondence (`main.tex`, `arXiv:2505.11904v1`)

- Section 3.1: `gaussianUnitPDF`, `neg_log_gaussianUnitPDF`,
  `clusterSumSq`, `sampleVariance`, `clusterSumSq_eq_card_mul_sampleVariance`, `mdlModelCost`,
  `mdlIndexCost`, `mdlResidualCost`, `mdlObjective`.
- Algorithm 1 (`MDLCost`): `fullGaussianDL`, `mdlStateCost`.
- Appendix B: `fullGaussianDL_eq_mdlObjective_add_const`,
  `fullGaussianDL_le_iff_mdlObjective_le`, `isMinOn_fullGaussianDL_iff_mdlObjective`.

## Formalization Notes
None in this module; see `README.md#formalization-notes` for algorithm heuristic discrepancies.
-/

public section

namespace Papers.arxiv_2505_11904

open ProbabilityTheory

section GaussianLikelihood

/-- Isotropic unit-variance Gaussian density
$p(x \mid c) = (2\pi)^{-d/2} \exp(-\frac{1}{2}\|x - c\|^2)$ on $\mathbb{R}^d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianUnitPDF (d : ℕ) (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x - c‖ ^ 2)

/-- Unfolding lemma for `gaussianUnitPDF`. -/
lemma gaussianUnitPDF_def (d : ℕ) (c x : EuclideanSpace ℝ (Fin d)) :
    gaussianUnitPDF d c x =
      ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x - c‖ ^ 2) := rfl

/-- The isotropic unit-variance Gaussian density is strictly positive everywhere. -/
theorem gaussianUnitPDF_pos (d : ℕ) (c x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianUnitPDF d c x := by
  rw [gaussianUnitPDF_def]
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos Real.two_pi_pos _)) (Real.exp_pos _)

/-- Negative log-likelihood identity $-\log p(x \mid c) = \frac{d \log(2\pi) + \|x - c\|^2}{2}$
for an isotropic unit-variance Gaussian cluster model. -/
theorem neg_log_gaussianUnitPDF (d : ℕ) (c x : EuclideanSpace ℝ (Fin d)) :
    -Real.log (gaussianUnitPDF d c x) =
      ((d : ℝ) * Real.log (2 * Real.pi) + ‖x - c‖ ^ 2) / 2 := by
  rw [gaussianUnitPDF_def]
  have h1 : 0 < ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ :=
    inv_pos.mpr (Real.rpow_pos_of_pos Real.two_pi_pos _)
  have h2 : 0 < Real.exp (-(1 / 2 : ℝ) * ‖x - c‖ ^ 2) := Real.exp_pos _
  rw [Real.log_mul h1.ne' h2.ne', Real.log_inv,
    Real.log_rpow Real.two_pi_pos, Real.log_exp]
  ring

end GaussianLikelihood

section ClusterSumOfSquares

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Within-cluster total sum of squares $Q(A) = \sum_{y \in A} \|x_y - \mu(A)\|^2$ around the
empirical centroid $\mu(A) = A.\mathrm{centroid}\;\mathbb{R}\;x$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clusterSumSq (A : Finset κ) (x : κ → E) : ℝ :=
  clusterWCSS A x (A.centroid ℝ x)

/-- Unfolding lemma for `clusterSumSq`. -/
lemma clusterSumSq_def (A : Finset κ) (x : κ → E) :
    clusterSumSq A x = clusterWCSS A x (A.centroid ℝ x) := rfl

/-- Pointwise evaluation of `clusterSumSq` as a sum of squared centroid deviations. -/
@[simp, grind =]
lemma clusterSumSq_apply (A : Finset κ) (x : κ → E) :
    clusterSumSq A x = ∑ y ∈ A, ‖x y - A.centroid ℝ x‖ ^ 2 := rfl

/-- On an empty cluster, `clusterSumSq` vanishes. -/
@[simp]
lemma clusterSumSq_empty (x : κ → E) : clusterSumSq (∅ : Finset κ) x = 0 := by
  simp

/-- Nonnegativity of `clusterSumSq`. -/
lemma clusterSumSq_nonneg (A : Finset κ) (x : κ → E) : 0 ≤ clusterSumSq A x :=
  clusterWCSS_nonneg A x (A.centroid ℝ x)

/-- Empirical within-cluster variance $\mathrm{Var}(A) = \frac{1}{|A|} Q(A)$, defaulting to
$0$ on empty clusters via totalized division. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sampleVariance (A : Finset κ) (x : κ → E) : ℝ :=
  clusterSumSq A x / (A.card : ℝ)

/-- Unfolding lemma for `sampleVariance`. -/
lemma sampleVariance_def (A : Finset κ) (x : κ → E) :
    sampleVariance A x = clusterSumSq A x / (A.card : ℝ) := rfl

/-- Identity $Q(A) = |A| \mathrm{Var}(A)$ for every nonempty cluster $A$. -/
theorem clusterSumSq_eq_card_mul_sampleVariance {A : Finset κ} (hA : A.Nonempty) (x : κ → E) :
    clusterSumSq A x = (A.card : ℝ) * sampleVariance A x := by
  rw [sampleVariance_def]
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  field_simp

/-- Total within-cluster sum of squares $\sum_{A \in P.\mathrm{parts}} Q(A)$ of a finite
partition `P : Finpartition S`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def totalSumSq [DecidableEq κ] {S : Finset κ} (P : Finpartition S) (x : κ → E) : ℝ :=
  ∑ A ∈ P.parts, clusterSumSq A x

/-- Unfolding lemma for `totalSumSq`. -/
lemma totalSumSq_def [DecidableEq κ] {S : Finset κ} (P : Finpartition S) (x : κ → E) :
    totalSumSq P x = ∑ A ∈ P.parts, clusterSumSq A x := rfl

/-- Nonnegativity of `totalSumSq`. -/
lemma totalSumSq_nonneg [DecidableEq κ] {S : Finset κ} (P : Finpartition S) (x : κ → E) :
    0 ≤ totalSumSq P x :=
  Finset.sum_nonneg fun A _ ↦ clusterSumSq_nonneg A x

/-- Every `Finpartition S` induces a valid `ProbabilityTheory.IsClusterPartition S P.parts id`. -/
theorem isClusterPartition_of_finpartition [DecidableEq κ] {S : Finset κ} (P : Finpartition S) :
    IsClusterPartition S P.parts id :=
  ⟨P.biUnion_parts, P.disjoint⟩

/-- `totalSumSq P x` coincides with `ProbabilityTheory.partitionWCSS` evaluated at empirical
centroids. -/
theorem totalSumSq_eq_partitionWCSS [DecidableEq κ] {S : Finset κ} (P : Finpartition S)
    (x : κ → E) :
    totalSumSq P x = partitionWCSS P.parts id x (fun A ↦ A.centroid ℝ x) := rfl

end ClusterSumOfSquares

section MDLDefinitions

variable {κ : Type*} [DecidableEq κ]

/-- Model description cost $|P| \cdot d \cdot m$ in bits for $|P|$ clusters in dimension $d$
at floating-point precision $m$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mdlModelCost (d : ℕ) (m : ℝ) {S : Finset κ} (P : Finpartition S) : ℝ :=
  (P.parts.card : ℝ) * (d : ℝ) * m

/-- Unfolding lemma for `mdlModelCost`. -/
lemma mdlModelCost_def (d : ℕ) (m : ℝ) {S : Finset κ} (P : Finpartition S) :
    mdlModelCost d m P = (P.parts.card : ℝ) * (d : ℝ) * m := rfl

/-- Cluster-index description cost $|S| \log |P|$ for encoding cluster assignments of $|S|$
points among $|P|$ clusters. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mdlIndexCost {S : Finset κ} (P : Finpartition S) : ℝ :=
  (S.card : ℝ) * Real.log (P.parts.card : ℝ)

/-- Unfolding lemma for `mdlIndexCost`. -/
lemma mdlIndexCost_def {S : Finset κ} (P : Finpartition S) :
    mdlIndexCost P = (S.card : ℝ) * Real.log (P.parts.card : ℝ) := rfl

/-- Reduced residual description cost $\frac{1}{2} \sum_{A \in P.\mathrm{parts}} Q(A)$ in
Equation (1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mdlResidualCost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset κ} (x : κ → E) (P : Finpartition S) : ℝ :=
  (1 / 2 : ℝ) * totalSumSq P x

/-- Unfolding lemma for `mdlResidualCost`. -/
lemma mdlResidualCost_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset κ} (x : κ → E) (P : Finpartition S) :
    mdlResidualCost x P = (1 / 2 : ℝ) * totalSumSq P x := rfl

/-- Reduced MDL clustering objective of Equation (1):
$$\mathrm{MDL}(P) = |P| d m + |S| \log |P| + \frac{1}{2} \sum_{A \in P.\mathrm{parts}} Q(A).$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def mdlObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E) (P : Finpartition S) : ℝ :=
  mdlModelCost d m P + mdlIndexCost P + mdlResidualCost x P

/-- Unfolding lemma for `mdlObjective`. -/
lemma mdlObjective_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E) (P : Finpartition S) :
    mdlObjective d m S x P = mdlModelCost d m P + mdlIndexCost P + mdlResidualCost x P := rfl

/-- Full Gaussian negative-log-likelihood description length on $\mathbb{R}^d$:
$$|P| d m + |S| \log |P| + \sum_{y \in S} \left(-\log p\bigl(x_y \mid c(P, y)\bigr)\right),$$
where $c(P, y) = (P.\mathrm{part}\;y).\mathrm{centroid}\;\mathbb{R}\;x$ is the empirical centroid
of the unique cluster in $P$ containing $y$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullGaussianDL (d : ℕ) (m : ℝ) (S : Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (P : Finpartition S) : ℝ :=
  mdlModelCost d m P + mdlIndexCost P +
    ∑ y ∈ S, (-Real.log (gaussianUnitPDF d ((P.part y).centroid ℝ x) (x y)))

/-- Unfolding lemma for `fullGaussianDL`. -/
lemma fullGaussianDL_def (d : ℕ) (m : ℝ) (S : Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (P : Finpartition S) :
    fullGaussianDL d m S x P = mdlModelCost d m P + mdlIndexCost P +
      ∑ y ∈ S, (-Real.log (gaussianUnitPDF d ((P.part y).centroid ℝ x) (x y))) := rfl

/-- State-level MDL cost parameterized by an explicit partition `P : Finpartition S` and
centroid table `μ : Finset κ → E`:
$$|P| d m + |S| \log |P| + \frac{1}{2} \sum_{A \in P.\mathrm{parts}} \mathrm{WCSS}(A, x, \mu(A)).$$
-/
@[expose, nolint defsWithUnderscore]
noncomputable def mdlStateCost {E : Type*} [NormedAddCommGroup E]
    (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E) (P : Finpartition S) (μ : Finset κ → E) : ℝ :=
  mdlModelCost d m P + mdlIndexCost P + (1 / 2 : ℝ) * partitionWCSS P.parts id x μ

/-- Unfolding lemma for `mdlStateCost`. -/
lemma mdlStateCost_def {E : Type*} [NormedAddCommGroup E]
    (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E) (P : Finpartition S) (μ : Finset κ → E) :
    mdlStateCost d m S x P μ =
      mdlModelCost d m P + mdlIndexCost P + (1 / 2 : ℝ) * partitionWCSS P.parts id x μ := rfl

end MDLDefinitions

section AppendixBDerivation

variable {κ : Type*} [DecidableEq κ]

/-- Each element $y \in A$ of a part $A \in P.\mathrm{parts}$ has `P.part y = A`. -/
private lemma part_eq_of_mem_parts {S : Finset κ} (P : Finpartition S)
    {A : Finset κ} (hA : A ∈ P.parts) {y : κ} (hy : y ∈ A) :
    P.part y = A := by
  have hyS : y ∈ S := P.subset hA hy
  obtain ⟨B, _, huniq⟩ := P.existsUnique_mem hyS
  exact (huniq (P.part y) ⟨P.part_mem.mpr hyS, P.mem_part_self.mpr hyS⟩).trans
    (huniq A ⟨hA, hy⟩).symm

/-- Pointwise sum over `S` decomposes across `P.parts` with constant cluster centroid
`A.centroid ℝ x` on each part `A ∈ P.parts`. -/
private lemma sum_sq_sub_part_centroid_eq_totalSumSq {S : Finset κ}
    (P : Finpartition S) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : κ → E) :
    ∑ y ∈ S, ‖x y - (P.part y).centroid ℝ x‖ ^ 2 = totalSumSq P x := by
  rw [(isClusterPartition_of_finpartition P).sum_biUnion
    (fun y ↦ ‖x y - (P.part y).centroid ℝ x‖ ^ 2), totalSumSq_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [clusterSumSq_apply]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [part_eq_of_mem_parts P hA hy]

/-- **Appendix B Derivation**: the full Gaussian
description length equals `mdlObjective` plus the partition-independent constant
$\frac{1}{2} |S| d \log(2\pi)$. -/
theorem fullGaussianDL_eq_mdlObjective_add_const (d : ℕ) (m : ℝ) (S : Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (P : Finpartition S) :
    fullGaussianDL d m S x P =
      mdlObjective d m S x P + ((S.card : ℝ) * (d : ℝ) * Real.log (2 * Real.pi)) / 2 := by
  rw [fullGaussianDL_def, mdlObjective_def, mdlResidualCost_def]
  have hsum :
      ∑ y ∈ S, (-Real.log (gaussianUnitPDF d ((P.part y).centroid ℝ x) (x y))) =
        ((S.card : ℝ) * (d : ℝ) * Real.log (2 * Real.pi)) / 2 +
          (1 / 2 : ℝ) * totalSumSq P x := by
    simp_rw [neg_log_gaussianUnitPDF, add_div]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
      sum_sq_sub_part_centroid_eq_totalSumSq]
    ring
  rw [hsum]
  ring

/-- **Appendix B Order Equivalence**: pairwise comparison of `fullGaussianDL` across partitions
is equivalent to comparison of `mdlObjective`. -/
theorem fullGaussianDL_le_iff_mdlObjective_le (d : ℕ) (m : ℝ) (S : Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (P₁ P₂ : Finpartition S) :
    fullGaussianDL d m S x P₁ ≤ fullGaussianDL d m S x P₂ ↔
      mdlObjective d m S x P₁ ≤ mdlObjective d m S x P₂ := by
  rw [fullGaussianDL_eq_mdlObjective_add_const, fullGaussianDL_eq_mdlObjective_add_const,
    add_le_add_iff_right]

/-- **Appendix B Argmin Equivalence**: a partition `P`
globally minimizes `fullGaussianDL` over `Finpartition S` if and only if it globally minimizes
`mdlObjective`. -/
theorem isMinOn_fullGaussianDL_iff_mdlObjective (d : ℕ) (m : ℝ) (S : Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (P : Finpartition S) :
    IsMinOn (fullGaussianDL d m S x) Set.univ P ↔
      IsMinOn (mdlObjective d m S x) Set.univ P := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    fullGaussianDL_le_iff_mdlObjective_le]

end AppendixBDerivation

section CentroidOptimalityBridge

variable {κ E : Type*} [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `mdlObjective` equals `mdlStateCost` evaluated at the empirical cluster centroids. -/
theorem mdlObjective_eq_mdlStateCost_centroid (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E)
    (P : Finpartition S) :
    mdlObjective d m S x P = mdlStateCost d m S x P (fun A ↦ A.centroid ℝ x) := by
  rw [mdlObjective_def, mdlResidualCost_def, totalSumSq_eq_partitionWCSS, mdlStateCost_def]

/-- For any fixed partition `P` and arbitrary centroid map `μ`, `mdlObjective` is bounded above
by `mdlStateCost d m S x P μ`. -/
theorem mdlObjective_le_mdlStateCost (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E)
    (P : Finpartition S) (μ : Finset κ → E) :
    mdlObjective d m S x P ≤ mdlStateCost d m S x P μ := by
  rw [mdlObjective_eq_mdlStateCost_centroid, mdlStateCost_def, mdlStateCost_def]
  have hwcss :
      partitionWCSS P.parts id x (fun A ↦ A.centroid ℝ x) ≤ partitionWCSS P.parts id x μ :=
    partitionWCSS_centroid_le P.parts id x μ
  linarith

/-- For any partition `P : Finpartition S` (all of whose parts are automatically nonempty),
`mdlStateCost d m S x P μ` attains `mdlObjective d m S x P` if and only if `μ A = A.centroid ℝ x`
for every cluster `A ∈ P.parts`. -/
theorem mdlObjective_eq_mdlStateCost_iff (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E)
    (P : Finpartition S) (μ : Finset κ → E) :
    mdlObjective d m S x P = mdlStateCost d m S x P μ ↔
      ∀ A ∈ P.parts, μ A = A.centroid ℝ x := by
  rw [mdlObjective_eq_mdlStateCost_centroid, mdlStateCost_def, mdlStateCost_def]
  simp only [add_right_inj, mul_eq_mul_left_iff, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
    or_false, partitionWCSS_apply, id_eq]
  have hle : ∀ A ∈ P.parts,
      clusterWCSS A x (A.centroid ℝ x) ≤ clusterWCSS A x (μ A) := fun A _ ↦
    clusterWCSS_centroid_le A x (μ A)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · exact (clusterWCSS_eq_centroid_iff (P.nonempty_of_mem_parts hA) x (μ A)).mp (h A hA).symm
  · exact ((clusterWCSS_eq_centroid_iff (P.nonempty_of_mem_parts hA) x (μ A)).mpr (h A hA)).symm

end CentroidOptimalityBridge

end Papers.arxiv_2505_11904
