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
public import Papers.arxiv_2504_16929.Kernels
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian

/-!
# Unifying Clustering Methods in I-Con

Formalization of clustering unification under standard Lean axioms: classical and probabilistic
K-means, zero-gap relaxation and `ProbabilityTheory.partitionWCSS` / `clusterWCSS_centroid_le`,
contrastive reformulations, repaired K-means I-Con theorem with counterexample refuting `1 / (2
* σ ^ 2)`, Spectral Clustering via
`SimpleGraph.normLapMatrix`, Normalized Cuts,
Mutual Information / PMI Clustering, and Debiased InfoNCE Clustering.

## Main declarations

- `classicalKMeansLoss`, `probKMeansLoss`, `classicalKMeansLoss_eq_partitionWCSS`,
  `classicalKMeansLoss_le_probKMeansLoss`, `probKMeansLoss_pointMassKernel`: WCSS bridge and
  zero-gap relaxation.
- `softCentroid`, `probKMeansLoss_ge_softCentroid`, `probKMeansLoss_softCentroid_eq`,
  `contrastiveKMeansLoss`, `contrastiveKMeans_equiv_kmeans`, `pairwiseSqClusterLoss`,
  `cor_1_pairwise_sq`, `pairwiseSqClusterLoss_le_iff_contrastiveKMeansLoss_le`,
  `cor_1_erratum_counterexample`: soft centroids, contrastive K-means equivalence, and
  repaired `\label{cor:1}` with sign counterexample.
- `thm_kmeans_repaired`, `thm_kmeans_erratum_counterexample`: exact K-means I-Con identity
  (`1 / σ ^ 2`) and counterexample refuting `1 / (2 * σ ^ 2)`.
- `affinityNormLapMatrix`, `affinitySpectralEmbedding`, `cor_spectral`, `cor_spectral_inner`,
  `spectralEmbedding`, `spectralEmbedding_coord_dirichletEnergy`, `simpleGraph_cor_spectral`:
  normalized Laplacian spectral embedding for symmetric real affinity matrices and simple graphs.
- `softCut`, `softVol`, `softNormCutLoss`, `thm_normcuts`: Normalized Cuts I-Con equivalence.
- `pmi_clustering_is_icon`, `pmi_crossEntropy_eq`, `debiasedInfoNCE_clustering_eq`: PMI
  clustering and Debiased InfoNCE clustering.

## Source correspondence & errata

- `supplment/cluster-learning.tex` and `sections/table.tex` (`(D) Clustering`),
  `arXiv:2504.16929v1`.
- In `\label{cor:1}`, the literal minus sign `-∑ i, ∑ j, ‖x i - x j‖ ^ 2 * clusterCondProb φ i j`
  reverses optimization direction (`cor_1_erratum_counterexample`); minimizing the positive
  sum `pairwiseSqClusterLoss x φ` is equivalent to K-means (`cor_1_pairwise_sq`,
  `pairwiseSqClusterLoss_le_iff_contrastiveKMeansLoss_le`).
- In `\label{thm:kmeans}`, the literal coefficient `1 / (2 * σ ^ 2)` is off by a factor of `2`:
  because `pairwiseSqClusterLoss x φ = 2 * probKMeansLoss ...`, the exact coefficient is
  `1 / σ ^ 2` (`thm_kmeans_repaired`), refuted by `thm_kmeans_erratum_counterexample` even up to
  any `φ`-independent additive constant.
-/

public section

open Real Filter Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2504_16929

section KMeansRelaxation

variable {ι γ E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Classical hard-assignment K-means objective `∑ i, ‖x i - μ (assign i)‖ ^ 2`. -/
noncomputable def classicalKMeansLoss (x : ι → E) (μ : γ → E) (assign : ι → γ) : ℝ :=
  ∑ i : ι, ‖x i - μ (assign i)‖ ^ 2

/-- Definitional unfolding of `classicalKMeansLoss`. -/
lemma classicalKMeansLoss_def (x : ι → E) (μ : γ → E) (assign : ι → γ) :
    classicalKMeansLoss x μ assign = ∑ i : ι, ‖x i - μ (assign i)‖ ^ 2 := by rfl

lemma classicalKMeansLoss_nonneg (x : ι → E) (μ : γ → E) (assign : ι → γ) :
    0 ≤ classicalKMeansLoss x μ assign := by
  rw [classicalKMeansLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Indicator-sum expansion of `classicalKMeansLoss`. -/
theorem classicalKMeansLoss_eq_sum_ite [Fintype γ] [DecidableEq γ] (x : ι → E) (μ : γ → E)
    (assign : ι → γ) :
    classicalKMeansLoss x μ assign =
      ∑ i : ι, ∑ c : γ, if assign i = c then ‖x i - μ c‖ ^ 2 else 0 := by
  rw [classicalKMeansLoss_def]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Probabilistic K-means relaxation loss `∑ i, ∑ c, φ i c * ‖x i - μ c‖ ^ 2`. -/
noncomputable def probKMeansLoss [Fintype γ] (x : ι → E) (μ : γ → E) (φ : ι → γ → ℝ) : ℝ :=
  ∑ i : ι, ∑ c : γ, φ i c * ‖x i - μ c‖ ^ 2

/-- Definitional unfolding of `probKMeansLoss`. -/
lemma probKMeansLoss_def [Fintype γ] (x : ι → E) (μ : γ → E) (φ : ι → γ → ℝ) :
    probKMeansLoss x μ φ = ∑ i : ι, ∑ c : γ, φ i c * ‖x i - μ c‖ ^ 2 := by rfl

lemma probKMeansLoss_nonneg [Fintype γ] (x : ι → E) (μ : γ → E) {φ : ι → γ → ℝ}
    (hφ0 : ∀ i c, 0 ≤ φ i c) : 0 ≤ probKMeansLoss x μ φ := by
  rw [probKMeansLoss_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun c _ ↦
    mul_nonneg (hφ0 i c) (sq_nonneg _)

/-- Hard assignments induce a finite `IsClusterPartition` via label-filtered Voronoi fibers. -/
theorem isClusterPartition_filter_assign [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (assign : ι → γ) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset γ)
      (fun c ↦ Finset.univ.filter fun i ↦ assign i = c) := by
  simpa only [ProbabilityTheory.voronoiCluster_def] using
    ProbabilityTheory.isClusterPartition_voronoiCluster (S := (Finset.univ : Finset ι))
      (C := (Finset.univ : Finset γ)) (assign := assign) fun _ _ ↦ Finset.mem_univ _

/-- Exact equality between `classicalKMeansLoss` and `ProbabilityTheory.partitionWCSS`. -/
theorem classicalKMeansLoss_eq_partitionWCSS [Fintype γ] [DecidableEq γ]
    (x : ι → E) (μ : γ → E) (assign : ι → γ) :
    classicalKMeansLoss x μ assign =
      ProbabilityTheory.partitionWCSS Finset.univ
        (fun c ↦ Finset.univ.filter fun i ↦ assign i = c) x μ := by
  classical
  rw [classicalKMeansLoss_def, (isClusterPartition_filter_assign assign).sum_biUnion,
    ProbabilityTheory.partitionWCSS_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ProbabilityTheory.clusterWCSS_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- For any fixed assignment `assign`, empirical cluster centroids minimize WCSS via
`ProbabilityTheory.clusterWCSS_centroid_le`. -/
theorem partitionWCSS_centroid_le_classicalKMeansLoss [Fintype γ] [DecidableEq γ]
    [InnerProductSpace ℝ E] (x : ι → E) (μ : γ → E) (assign : ι → γ) :
    let K : γ → Finset ι := fun c ↦ Finset.univ.filter fun i ↦ assign i = c
    ProbabilityTheory.partitionWCSS Finset.univ K x (fun c ↦ (K c).centroid ℝ x) ≤
      classicalKMeansLoss x μ assign := by
  intro K
  rw [classicalKMeansLoss_eq_partitionWCSS, ProbabilityTheory.partitionWCSS_apply,
    ProbabilityTheory.partitionWCSS_apply]
  exact Finset.sum_le_sum fun c _ ↦ ProbabilityTheory.clusterWCSS_centroid_le (K c) x (μ c)

/-- Any row-stochastic soft assignment has `probKMeansLoss` at least the optimal hard
assignment's `classicalKMeansLoss`. -/
theorem classicalKMeansLoss_le_probKMeansLoss [Fintype γ] (x : ι → E) (μ : γ → E)
    (assign : ι → γ) (hmin : ∀ i c, ‖x i - μ (assign i)‖ ^ 2 ≤ ‖x i - μ c‖ ^ 2)
    {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ) :
    classicalKMeansLoss x μ assign ≤ probKMeansLoss x μ φ := by
  rw [classicalKMeansLoss_def, probKMeansLoss_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ‖x i - μ (assign i)‖ ^ 2
      = (∑ c : γ, φ i c) * ‖x i - μ (assign i)‖ ^ 2 := by rw [hφ.sum_eq i, one_mul]
    _ = ∑ c : γ, φ i c * ‖x i - μ (assign i)‖ ^ 2 := Finset.sum_mul ..
    _ ≤ ∑ c : γ, φ i c * ‖x i - μ c‖ ^ 2 :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hmin i c) (hφ.nonneg i c)

/-- Deterministic point-mass assignments recover `classicalKMeansLoss` identically. -/
theorem probKMeansLoss_pointMassKernel [Fintype γ] [DecidableEq γ] (x : ι → E) (μ : γ → E)
    (assign : ι → γ) :
    probKMeansLoss x μ (pointMassKernel assign) = classicalKMeansLoss x μ assign := by
  rw [probKMeansLoss_def, classicalKMeansLoss_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [pointMassKernel_apply]

/-- Zero-gap relaxation: for any centers `μ` over nonempty `γ`, an optimal hard assignment
attains the global minimum of `probKMeansLoss` over all row-stochastic assignments. -/
theorem exists_optimal_hard_assignment [Fintype γ] [DecidableEq γ] [Nonempty γ] (x : ι → E)
    (μ : γ → E) :
    ∃ assign : ι → γ,
      (∀ i c, ‖x i - μ (assign i)‖ ^ 2 ≤ ‖x i - μ c‖ ^ 2) ∧
      ∀ φ : ι → γ → ℝ, IsRowStochasticCond φ →
        probKMeansLoss x μ (pointMassKernel assign) ≤ probKMeansLoss x μ φ := by
  have hex : ∀ i : ι, ∃ c₀ : γ, ∀ c : γ, ‖x i - μ c₀‖ ^ 2 ≤ ‖x i - μ c‖ ^ 2 := fun i ↦ by
    obtain ⟨c₀, _, hc₀⟩ :=
      Finset.exists_min_image Finset.univ (fun c : γ ↦ ‖x i - μ c‖ ^ 2) Finset.univ_nonempty
    exact ⟨c₀, fun c ↦ hc₀ c (Finset.mem_univ c)⟩
  refine ⟨fun i ↦ Classical.choose (hex i), fun i c ↦ Classical.choose_spec (hex i) c, ?_⟩
  intro φ hφ; rw [probKMeansLoss_pointMassKernel]
  exact classicalKMeansLoss_le_probKMeansLoss x μ _ (fun i c ↦ Classical.choose_spec (hex i) c) hφ

end KMeansRelaxation

section ContrastiveKMeans

variable {ι γ E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Probability-weighted soft cluster centroid `(∑ i, φ i c)⁻¹ • ∑ i, φ i c • x i`. -/
noncomputable def softCentroid [Module ℝ E] (φ : ι → γ → ℝ) (x : ι → E) (c : γ) : E :=
  (∑ i : ι, φ i c)⁻¹ • ∑ i : ι, φ i c • x i

/-- Definitional unfolding of `softCentroid`. -/
lemma softCentroid_def [Module ℝ E] (φ : ι → γ → ℝ) (x : ι → E) :
    softCentroid φ x = fun c ↦ (∑ i : ι, φ i c)⁻¹ • ∑ i : ι, φ i c • x i := by rfl

/-- Pointwise evaluation of `softCentroid`. -/
@[simp, grind =]
lemma softCentroid_apply [Module ℝ E] (φ : ι → γ → ℝ) (x : ι → E) (c : γ) :
    softCentroid φ x c = (∑ i : ι, φ i c)⁻¹ • ∑ i : ι, φ i c • x i := by rfl

private lemma sum_smul_sub_softCentroid [Module ℝ E] (φ : ι → γ → ℝ) (x : ι → E) {c : γ}
    (hS : ∑ i : ι, φ i c ≠ 0) : ∑ i : ι, φ i c • (x i - softCentroid φ x c) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, softCentroid_apply, smul_smul,
    mul_inv_cancel₀ hS, one_smul, sub_self]

variable [Fintype γ] [InnerProductSpace ℝ E]

/-- Contrastive inner-product K-means objective
`-∑ i, ∑ j, ⟪x i, x j⟫ * clusterCondProb φ i j`. -/
noncomputable def contrastiveKMeansLoss (x : ι → E) (φ : ι → γ → ℝ) : ℝ :=
  -∑ i : ι, ∑ j : ι, ⟪x i, x j⟫ * clusterCondProb φ i j

/-- Definitional unfolding of `contrastiveKMeansLoss`. -/
lemma contrastiveKMeansLoss_def (x : ι → E) (φ : ι → γ → ℝ) :
    contrastiveKMeansLoss x φ = -∑ i : ι, ∑ j : ι, ⟪x i, x j⟫ * clusterCondProb φ i j := by rfl

/-- Pythagorean decomposition of `probKMeansLoss` around `softCentroid φ x`. -/
theorem probKMeansLoss_eq_softCentroid_add (x : ι → E) (μ : γ → E) {φ : ι → γ → ℝ}
    (hφ0 : ∀ i c, 0 ≤ φ i c) :
    probKMeansLoss x μ φ =
      probKMeansLoss x (softCentroid φ x) φ +
        ∑ c : γ, (∑ i : ι, φ i c) * ‖softCentroid φ x c - μ c‖ ^ 2 := by
  rw [probKMeansLoss_def, probKMeansLoss_def, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i c ↦ φ i c * ‖x i - softCentroid φ x c‖ ^ 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hS : ∑ i : ι, φ i c = 0
  · have hzero : ∀ i : ι, φ i c = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hφ0 k c).mp hS i (Finset.mem_univ i)
    simp [hzero]
  · let μ₀ : E := softCentroid φ x c
    have hexp : ∀ i : ι, φ i c * ‖x i - μ c‖ ^ 2 = φ i c * ‖x i - μ₀‖ ^ 2 +
        2 * ⟪φ i c • (x i - μ₀), μ₀ - μ c⟫ + φ i c * ‖μ₀ - μ c‖ ^ 2 := fun i ↦ by
      rw [show x i - μ c = (x i - μ₀) + (μ₀ - μ c) by abel, norm_add_sq_real,
        real_inner_smul_left]; ring
    have hcross : ∑ i : ι, ⟪φ i c • (x i - μ₀), μ₀ - μ c⟫ = 0 := by
      rw [← sum_inner, sum_smul_sub_softCentroid φ x hS, inner_zero_left]
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
      ← Finset.sum_mul]; rfl

/-- Soft centroid optimality: `softCentroid φ x` minimizes `probKMeansLoss x μ φ` over all `μ`.
-/
theorem probKMeansLoss_ge_softCentroid (x : ι → E) (μ : γ → E) {φ : ι → γ → ℝ}
    (hφ0 : ∀ i c, 0 ≤ φ i c) :
    probKMeansLoss x (softCentroid φ x) φ ≤ probKMeansLoss x μ φ := by
  rw [probKMeansLoss_eq_softCentroid_add x μ hφ0]
  have hnn : 0 ≤ ∑ c : γ, (∑ i : ι, φ i c) * ‖softCentroid φ x c - μ c‖ ^ 2 :=
    Finset.sum_nonneg fun c _ ↦
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ hφ0 i c) (sq_nonneg _)
  linarith

/-- Contrastive inner-product formulation of probabilistic K-means at optimal soft centroids:
`probKMeansLoss x (softCentroid φ x) φ = ∑ i, ‖x i‖ ^ 2 + contrastiveKMeansLoss x φ`. -/
theorem probKMeansLoss_softCentroid_eq (x : ι → E) {φ : ι → γ → ℝ}
    (hφ : IsRowStochasticCond φ) :
    probKMeansLoss x (softCentroid φ x) φ =
      ∑ i : ι, ‖x i‖ ^ 2 + contrastiveKMeansLoss x φ := by
  have hcluster : ∀ c : γ,
      ∑ i : ι, φ i c * ‖x i - softCentroid φ x c‖ ^ 2 = ∑ i : ι, φ i c * ‖x i‖ ^ 2 -
        ∑ i : ι, ∑ j : ι, ⟪x i, x j⟫ * (φ i c * φ j c / ∑ k : ι, φ k c) := fun c ↦ by
    by_cases hS : ∑ k : ι, φ k c = 0
    · have hzero : ∀ i : ι, φ i c = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hφ.nonneg k c).mp hS i (Finset.mem_univ i)
      simp [hzero]
    · let S : ℝ := ∑ k : ι, φ k c
      let v : E := ∑ i : ι, φ i c • x i
      have hexp : ∀ i : ι, φ i c * ‖x i - softCentroid φ x c‖ ^ 2 = φ i c * ‖x i‖ ^ 2 -
          2 * ⟪φ i c • x i, softCentroid φ x c⟫ + φ i c * ‖softCentroid φ x c‖ ^ 2 := fun i ↦ by
        rw [norm_sub_sq_real, real_inner_smul_left]; ring
      have hmid : ∑ i : ι, ⟪φ i c • x i, softCentroid φ x c⟫ = S⁻¹ * ‖v‖ ^ 2 := by
        rw [← sum_inner, softCentroid_apply]
        change ⟪v, S⁻¹ • v⟫ = S⁻¹ * ‖v‖ ^ 2
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hlast : (∑ i : ι, φ i c) * ‖softCentroid φ x c‖ ^ 2 = S⁻¹ * ‖v‖ ^ 2 := by
        rw [softCentroid_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        change S * (S⁻¹ ^ 2 * ‖v‖ ^ 2) = S⁻¹ * ‖v‖ ^ 2; field_simp [hS]
      have hbilin :
          ∑ i : ι, ∑ j : ι, ⟪x i, x j⟫ * (φ i c * φ j c / S) = S⁻¹ * ‖v‖ ^ 2 := by
        have hterm : ∀ i j : ι,
            ⟪x i, x j⟫ * (φ i c * φ j c / S) = S⁻¹ * ⟪φ i c • x i, φ j c • x j⟫ :=
          fun i j ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
        simp_rw [hterm, ← Finset.mul_sum, ← inner_sum, ← sum_inner]
        change S⁻¹ * ⟪v, v⟫ = S⁻¹ * ‖v‖ ^ 2; rw [real_inner_self_eq_norm_sq]
      rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hmid, ← Finset.sum_mul, hlast, hbilin]; ring
  rw [probKMeansLoss_def, contrastiveKMeansLoss_def, Finset.sum_comm,
    Finset.sum_congr rfl fun c _ ↦ hcluster c, Finset.sum_sub_distrib, sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hφ.sum_eq i, one_mul]
  · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [clusterCondProb_apply, Finset.mul_sum]

/-- Order isomorphism between `contrastiveKMeansLoss` and centroid-optimal `probKMeansLoss`:
for any row-stochastic `φ₁, φ₂`, `contrastiveKMeansLoss x φ₁ ≤ contrastiveKMeansLoss x φ₂` iff
`probKMeansLoss x (softCentroid φ₁ x) φ₁ ≤ probKMeansLoss x (softCentroid φ₂ x) φ₂`. -/
theorem contrastiveKMeansLoss_le_iff_probKMeansLoss_le (x : ι → E) {φ₁ φ₂ : ι → γ → ℝ}
    (hφ₁ : IsRowStochasticCond φ₁) (hφ₂ : IsRowStochasticCond φ₂) :
    contrastiveKMeansLoss x φ₁ ≤ contrastiveKMeansLoss x φ₂ ↔
      probKMeansLoss x (softCentroid φ₁ x) φ₁ ≤ probKMeansLoss x (softCentroid φ₂ x) φ₂ := by
  rw [probKMeansLoss_softCentroid_eq x hφ₁, probKMeansLoss_softCentroid_eq x hφ₂]
  constructor <;> intro h <;> linarith

/-- Unnumbered Theorem (`supplment/cluster-learning.tex`, lines 53–59): minimizing
`contrastiveKMeansLoss x φ` over row-stochastic assignments `φ` is equivalent to joint
minimization of `probKMeansLoss x μ φ` and classical hard K-means `classicalKMeansLoss x μ assign`.
-/
theorem contrastiveKMeans_equiv_kmeans (x : ι → E) :
    (∀ {φ_star : ι → γ → ℝ}, IsRowStochasticCond φ_star →
      ((∀ φ : ι → γ → ℝ, IsRowStochasticCond φ →
          contrastiveKMeansLoss x φ_star ≤ contrastiveKMeansLoss x φ) ↔
        (∀ (μ : γ → E) (φ : ι → γ → ℝ), IsRowStochasticCond φ →
          probKMeansLoss x (softCentroid φ_star x) φ_star ≤ probKMeansLoss x μ φ))) ∧
    (∀ [DecidableEq γ] [Nonempty γ],
      (∀ (μ_star : γ → E) (assign_star : ι → γ),
        (∀ (μ : γ → E) (assign : ι → γ),
          classicalKMeansLoss x μ_star assign_star ≤ classicalKMeansLoss x μ assign) →
        ∀ φ : ι → γ → ℝ, IsRowStochasticCond φ →
          contrastiveKMeansLoss x (pointMassKernel assign_star) ≤ contrastiveKMeansLoss x φ) ∧
      (∀ {φ_star : ι → γ → ℝ}, IsRowStochasticCond φ_star →
        (∀ φ : ι → γ → ℝ, IsRowStochasticCond φ →
          contrastiveKMeansLoss x φ_star ≤ contrastiveKMeansLoss x φ) →
        ∃ assign_star : ι → γ,
          contrastiveKMeansLoss x (pointMassKernel assign_star) = contrastiveKMeansLoss x φ_star ∧
          ∀ (μ : γ → E) (assign : ι → γ),
            classicalKMeansLoss x (softCentroid φ_star x) assign_star ≤
              classicalKMeansLoss x μ assign)) := by
  refine ⟨fun {φ_star} hφ_star ↦ ⟨fun hmin μ φ hφ ↦ ?_, fun hmin φ hφ ↦ ?_⟩,
    fun [DecidableEq γ] [Nonempty γ] ↦ ⟨?_, ?_⟩⟩
  · exact ((contrastiveKMeansLoss_le_iff_probKMeansLoss_le x hφ_star hφ).mp (hmin φ hφ)).trans
      (probKMeansLoss_ge_softCentroid x μ hφ.nonneg)
  · exact (contrastiveKMeansLoss_le_iff_probKMeansLoss_le x hφ_star hφ).mpr
      (hmin (softCentroid φ x) φ hφ)
  · intro μ_star assign_star hopt φ hφ
    obtain ⟨assign, _, hassign⟩ := exists_optimal_hard_assignment x (softCentroid φ x)
    have h1 := probKMeansLoss_ge_softCentroid x μ_star
      (isRowStochasticCond_pointMassKernel assign_star).nonneg
    have h2 : probKMeansLoss x μ_star (pointMassKernel assign_star) ≤
        probKMeansLoss x (softCentroid φ x) (pointMassKernel assign) := by
      rw [probKMeansLoss_pointMassKernel, probKMeansLoss_pointMassKernel]
      exact hopt (softCentroid φ x) assign
    have h3 := hassign φ hφ
    exact (contrastiveKMeansLoss_le_iff_probKMeansLoss_le x
      (isRowStochasticCond_pointMassKernel assign_star) hφ).mpr (by linarith)
  · intro φ_star hφ_star hmin
    let μ_star := softCentroid φ_star x
    obtain ⟨assign_star, _, hassign⟩ := exists_optimal_hard_assignment x μ_star
    refine ⟨assign_star, ?_, fun μ assign ↦ ?_⟩
    · have hge :=
        hmin (pointMassKernel assign_star) (isRowStochasticCond_pointMassKernel assign_star)
      have hle := (contrastiveKMeansLoss_le_iff_probKMeansLoss_le x
        (isRowStochasticCond_pointMassKernel assign_star) hφ_star).mpr
        ((probKMeansLoss_ge_softCentroid x μ_star
          (isRowStochasticCond_pointMassKernel assign_star).nonneg).trans (hassign φ_star hφ_star))
      linarith
    · rw [← probKMeansLoss_pointMassKernel, ← probKMeansLoss_pointMassKernel]
      have h1 := hassign φ_star hφ_star
      have h2 := ((contrastiveKMeansLoss_le_iff_probKMeansLoss_le x hφ_star
        (isRowStochasticCond_pointMassKernel assign)).mp
        (hmin (pointMassKernel assign) (isRowStochasticCond_pointMassKernel assign))).trans
        (probKMeansLoss_ge_softCentroid x μ (isRowStochasticCond_pointMassKernel assign).nonneg)
      linarith

omit [InnerProductSpace ℝ E] in
/-- Pairwise squared-distance contrastive K-means objective
`∑ i, ∑ j, ‖x i - x j‖ ^ 2 * clusterCondProb φ i j` (with the sign error in Corollary `\ref{cor:1}`
corrected). -/
noncomputable def pairwiseSqClusterLoss (x : ι → E) (φ : ι → γ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖x i - x j‖ ^ 2 * clusterCondProb φ i j

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `pairwiseSqClusterLoss`. -/
lemma pairwiseSqClusterLoss_def (x : ι → E) (φ : ι → γ → ℝ) :
    pairwiseSqClusterLoss x φ = ∑ i : ι, ∑ j : ι, ‖x i - x j‖ ^ 2 * clusterCondProb φ i j := by rfl

/-- Repaired Corollary: `pairwiseSqClusterLoss x φ` equals twice
`probKMeansLoss x (softCentroid φ x) φ`. -/
theorem cor_1_pairwise_sq (x : ι → E) {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ) :
    pairwiseSqClusterLoss x φ = 2 * probKMeansLoss x (softCentroid φ x) φ := by
  have hq : IsRowStochasticCond (clusterCondProb φ) := isRowStochasticCond_clusterCondProb hφ
  have hexp : ∀ i j : ι, ‖x i - x j‖ ^ 2 * clusterCondProb φ i j =
      ‖x i‖ ^ 2 * clusterCondProb φ i j - 2 * (⟪x i, x j⟫ * clusterCondProb φ i j) +
        ‖x j‖ ^ 2 * clusterCondProb φ i j := fun i j ↦ by rw [norm_sub_sq_real]; ring
  have hfirst : ∑ i : ι, ∑ j : ι, ‖x i‖ ^ 2 * clusterCondProb φ i j = ∑ i : ι, ‖x i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hq.sum_eq i, mul_one]
  have hthird : ∑ i : ι, ∑ j : ι, ‖x j‖ ^ 2 * clusterCondProb φ i j = ∑ j : ι, ‖x j‖ ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : ∑ i : ι, clusterCondProb φ i j = 1 := by
      simp_rw [clusterCondProb_symm φ _ j]; exact hq.sum_eq j
    rw [← Finset.mul_sum, hsymm, mul_one]
  rw [pairwiseSqClusterLoss_def]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hfirst, hthird]; simp_rw [← Finset.mul_sum]; rw [probKMeansLoss_softCentroid_eq x hφ,
    contrastiveKMeansLoss_def]; ring

/-- Inner-product equivalence form of repaired Corollary `\ref{cor:1}`. -/
theorem cor_1_pairwise_sq_eq_inner (x : ι → E) {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ) :
    pairwiseSqClusterLoss x φ = 2 * (∑ i : ι, ‖x i‖ ^ 2 + contrastiveKMeansLoss x φ) := by
  rw [cor_1_pairwise_sq x hφ, probKMeansLoss_softCentroid_eq x hφ]

/-- Minimizer equivalence for repaired Corollary `\ref{cor:1}`: minimizing
`pairwiseSqClusterLoss x φ` over row-stochastic `φ` is equivalent to minimizing
`contrastiveKMeansLoss x φ` (and hence K-means). -/
theorem pairwiseSqClusterLoss_le_iff_contrastiveKMeansLoss_le (x : ι → E) {φ₁ φ₂ : ι → γ → ℝ}
    (hφ₁ : IsRowStochasticCond φ₁) (hφ₂ : IsRowStochasticCond φ₂) :
    pairwiseSqClusterLoss x φ₁ ≤ pairwiseSqClusterLoss x φ₂ ↔
      contrastiveKMeansLoss x φ₁ ≤ contrastiveKMeansLoss x φ₂ := by
  rw [cor_1_pairwise_sq_eq_inner x hφ₁, cor_1_pairwise_sq_eq_inner x hφ₂]
  constructor <;> intro h <;> linarith

/-- Erratum counterexample for Corollary `\ref{cor:1}` on `Fin 2` with `x = ![0, 2]`: the
literal negated formula `-pairwiseSqClusterLoss x φ` evaluates to `-4 < 0` on the suboptimal
merged 1-cluster assignment `φ₁ = ![![1, 0], ![1, 0]]` versus `0` on the optimal 2-cluster
assignment `φ₀ = ![![1, 0], ![0, 1]]`, so minimizing the literal negated objective reverses
K-means optimality. -/
theorem cor_1_erratum_counterexample :
    let x : Fin 2 → ℝ := ![0, 2]
    let φ₀ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let φ₁ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 0]]
    IsRowStochasticCond φ₀ ∧ IsRowStochasticCond φ₁ ∧
      probKMeansLoss x (softCentroid φ₀ x) φ₀ = 0 ∧
      probKMeansLoss x (softCentroid φ₁ x) φ₁ = 2 ∧
      pairwiseSqClusterLoss x φ₀ = 0 ∧
      pairwiseSqClusterLoss x φ₁ = 4 ∧
      -pairwiseSqClusterLoss x φ₁ < -pairwiseSqClusterLoss x φ₀ := by
  intro x φ₀ φ₁
  have hφ₀ : IsRowStochasticCond φ₀ :=
    (isRowStochasticCond_iff _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [φ₀],
      fun i ↦ by fin_cases i <;> simp [φ₀, Fin.sum_univ_two]⟩
  have hφ₁ : IsRowStochasticCond φ₁ :=
    (isRowStochasticCond_iff _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [φ₁],
      fun i ↦ by fin_cases i <;> simp [φ₁, Fin.sum_univ_two]⟩
  have hL₀ : probKMeansLoss x (softCentroid φ₀ x) φ₀ = 0 := by
    have hμ0 : softCentroid φ₀ x 0 = 0 := by simp [softCentroid_apply, φ₀, x, Fin.sum_univ_two]
    have hμ1 : softCentroid φ₀ x 1 = 2 := by simp [softCentroid_apply, φ₀, x, Fin.sum_univ_two]
    rw [probKMeansLoss_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hμ0, hμ1]
    norm_num [φ₀, x]
  have hL₁ : probKMeansLoss x (softCentroid φ₁ x) φ₁ = 2 := by
    have hμ0 : softCentroid φ₁ x 0 = 1 := by
      simp [softCentroid_apply, φ₁, x, Fin.sum_univ_two]; norm_num
    rw [probKMeansLoss_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hμ0]
    norm_num [φ₁, x]
  have hsq₀ : pairwiseSqClusterLoss x φ₀ = 0 := by rw [cor_1_pairwise_sq x hφ₀, hL₀]; ring
  have hsq₁ : pairwiseSqClusterLoss x φ₁ = 4 := by rw [cor_1_pairwise_sq x hφ₁, hL₁]; ring
  refine ⟨hφ₀, hφ₁, hL₀, hL₁, hsq₀, hsq₁, ?_⟩; linarith

end ContrastiveKMeans

section KMeansICon

variable {ι γ E : Type*} [Fintype ι] [Nonempty ι] [Fintype γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repaired Theorem: Probabilistic K-means as an instance of I-Con with
exact inverse-variance scale `1 / σ ^ 2` (correcting the paper's `1 / (2 * σ ^ 2)`). -/
theorem thm_kmeans_repaired (x : ι → E) {σ : ℝ} (hσ : σ ≠ 0) {φ : ι → γ → ℝ}
    (hφ : IsRowStochasticCond φ) :
    iconDiscreteLoss (clusterCondProb φ) (gaussianKernel x (fun _ ↦ σ)) =
      (1 / σ ^ 2) * probKMeansLoss x (softCentroid φ x) φ -
        iconEntropy (clusterCondProb φ) +
        ∑ i : ι, Real.log (∑ k : ι, Real.exp (-‖x i - x k‖ ^ 2 / (2 * σ ^ 2))) := by
  let q := clusterCondProb φ
  let p := gaussianKernel x (fun _ ↦ σ)
  let Z : ι → ℝ := fun i ↦ ∑ k : ι, Real.exp (-‖x i - x k‖ ^ 2 / (2 * σ ^ 2))
  have hq : IsRowStochasticCond q := isRowStochasticCond_clusterCondProb hφ
  have hsupp : ∀ i j, p i j = 0 → q i j = 0 :=
    fun i j hp0 ↦ absurd hp0 (gaussianKernel_pos x (fun _ ↦ σ) i j).ne'
  rw [iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp]
  have hZ_pos : ∀ i : ι, 0 < Z i :=
    fun i ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hce : iconCrossEntropy q p =
      pairwiseSqClusterLoss x φ / (2 * σ ^ 2) + ∑ i : ι, Real.log (Z i) := by
    rw [iconCrossEntropy_def, pairwiseSqClusterLoss_def]
    have hterm : ∀ i j : ι, -(q i j) * Real.log (p i j) =
        (‖x i - x j‖ ^ 2 * q i j) / (2 * σ ^ 2) + q i j * Real.log (Z i) := fun i j ↦ by
      have hlog : Real.log (p i j) = -‖x i - x j‖ ^ 2 / (2 * σ ^ 2) - Real.log (Z i) := by
        change Real.log (gaussianKernel x (fun _ ↦ σ) i j) = _
        rw [gaussianKernel_apply, Real.log_div (Real.exp_pos _).ne' (hZ_pos i).ne', Real.log_exp]
      rw [hlog]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hq.sum_eq,
      one_mul]; rfl
  rw [hce, cor_1_pairwise_sq x hφ]
  have hscale : (2 * probKMeansLoss x (softCentroid φ x) φ) / (2 * σ ^ 2) =
      (1 / σ ^ 2) * probKMeansLoss x (softCentroid φ x) φ := by field_simp [hσ]
  rw [hscale]; ring

/-- Erratum counterexample for `\label{thm:kmeans}` on `Fin 2` with `x = ![0, 2]` and `σ = 1`:
comparing split `φ₀ = ![![1, 0], ![0, 1]]` against merged `φ₁ = ![![1, 0], ![1, 0]]`, the true
difference `2 - 2 log 2` differs by `1` from the literal `1 / (2 * σ ^ 2)` formula `1 - 2 log 2`,
refuting the literal claim even up to an arbitrary `φ`-independent additive constant. -/
theorem thm_kmeans_erratum_counterexample :
    let x : Fin 2 → ℝ := ![0, 2]
    let φ₀ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let φ₁ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 0]]
    let σ : ℝ := 1
    IsRowStochasticCond φ₀ ∧ IsRowStochasticCond φ₁ ∧
      (iconDiscreteLoss (clusterCondProb φ₁) (gaussianKernel x (fun _ ↦ σ)) -
          iconDiscreteLoss (clusterCondProb φ₀) (gaussianKernel x (fun _ ↦ σ)) =
        2 - 2 * Real.log 2) ∧
      ((1 / (2 * σ ^ 2)) * probKMeansLoss x (softCentroid φ₁ x) φ₁ -
          iconEntropy (clusterCondProb φ₁) -
        ((1 / (2 * σ ^ 2)) * probKMeansLoss x (softCentroid φ₀ x) φ₀ -
          iconEntropy (clusterCondProb φ₀)) = 1 - 2 * Real.log 2) ∧
      (¬ ∃ C : ℝ,
        iconDiscreteLoss (clusterCondProb φ₀) (gaussianKernel x (fun _ ↦ σ)) =
          (1 / (2 * σ ^ 2)) * probKMeansLoss x (softCentroid φ₀ x) φ₀ -
            iconEntropy (clusterCondProb φ₀) + C ∧
        iconDiscreteLoss (clusterCondProb φ₁) (gaussianKernel x (fun _ ↦ σ)) =
          (1 / (2 * σ ^ 2)) * probKMeansLoss x (softCentroid φ₁ x) φ₁ -
            iconEntropy (clusterCondProb φ₁) + C) := by
  intro x φ₀ φ₁ σ
  have hφ₀ : IsRowStochasticCond φ₀ :=
    (isRowStochasticCond_iff _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [φ₀],
      fun i ↦ by fin_cases i <;> simp [φ₀, Fin.sum_univ_two]⟩
  have hφ₁ : IsRowStochasticCond φ₁ :=
    (isRowStochasticCond_iff _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [φ₁],
      fun i ↦ by fin_cases i <;> simp [φ₁, Fin.sum_univ_two]⟩
  have hL₀ : probKMeansLoss x (softCentroid φ₀ x) φ₀ = 0 := by
    have hμ0 : softCentroid φ₀ x 0 = 0 := by simp [softCentroid_apply, φ₀, x, Fin.sum_univ_two]
    have hμ1 : softCentroid φ₀ x 1 = 2 := by simp [softCentroid_apply, φ₀, x, Fin.sum_univ_two]
    rw [probKMeansLoss_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hμ0, hμ1]
    norm_num [φ₀, x]
  have hL₁ : probKMeansLoss x (softCentroid φ₁ x) φ₁ = 2 := by
    have hμ0 : softCentroid φ₁ x 0 = 1 := by
      simp [softCentroid_apply, φ₁, x, Fin.sum_univ_two]; norm_num
    rw [probKMeansLoss_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hμ0]
    norm_num [φ₁, x]
  have hH₀ : iconEntropy (clusterCondProb φ₀) = 0 := by
    have hq₀ : ∀ i j : Fin 2, clusterCondProb φ₀ i j = if i = j then 1 else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [clusterCondProb_apply, φ₀, Fin.sum_univ_two]
    rw [iconEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hq₀ 0 0, hq₀ 0 1, hq₀ 1 0, hq₀ 1 1]; simp
  have hH₁ : iconEntropy (clusterCondProb φ₁) = 2 * Real.log 2 := by
    have hq : ∀ i j : Fin 2, clusterCondProb φ₁ i j = 1 / 2 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [clusterCondProb_apply, φ₁, Fin.sum_univ_two] <;>
        norm_num
    rw [iconEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hq 0 0, hq 0 1, hq 1 0, hq 1 1, show Real.log (1 / 2 : ℝ) = -Real.log 2 by
        rw [one_div, Real.log_inv]]; ring
  have hT₀ := thm_kmeans_repaired x (by norm_num : σ ≠ 0) hφ₀
  have hT₁ := thm_kmeans_repaired x (by norm_num : σ ≠ 0) hφ₁
  have hdiff : iconDiscreteLoss (clusterCondProb φ₁) (gaussianKernel x (fun _ ↦ σ)) -
      iconDiscreteLoss (clusterCondProb φ₀) (gaussianKernel x (fun _ ↦ σ)) =
      2 - 2 * Real.log 2 := by rw [hT₁, hT₀, hL₁, hL₀, hH₁, hH₀]; norm_num [σ]
  have hlit : (1 / (2 * σ ^ 2)) * probKMeansLoss x (softCentroid φ₁ x) φ₁ -
      iconEntropy (clusterCondProb φ₁) -
      ((1 / (2 * σ ^ 2)) * probKMeansLoss x (softCentroid φ₀ x) φ₀ -
        iconEntropy (clusterCondProb φ₀)) = 1 - 2 * Real.log 2 := by
    rw [hL₁, hL₀, hH₁, hH₀]; norm_num [σ]
  refine ⟨hφ₀, hφ₁, hdiff, hlit, ?_⟩; rintro ⟨C, hC₀, hC₁⟩; linarith [hC₀, hC₁, hdiff, hlit]

end KMeansICon

section SpectralClustering

/-- Every RBF similarity matrix `A i j = exp(-‖x i - x j‖ ^ 2 / (2 * σ ^ 2))` is symmetric. -/
theorem isSymm_rbfAffinityMatrix {ι E : Type*} [NormedAddCommGroup E] (x : ι → E) (σ : ℝ) :
    (Matrix.of fun i j : ι ↦ Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2))).IsSymm := by
  ext i j; simp [norm_sub_rev]

variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric normalized Laplacian `I - D^{-1/2} A D^{-1/2}` (with Moore–Penrose convention `0`
at zero-degree nodes) for any real affinity matrix `A : Matrix ι ι ℝ`. -/
noncomputable def affinityNormLapMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    let di : ℝ := ∑ k : ι, A i k
    let dj : ℝ := ∑ k : ι, A j k
    (if i = j then (if di = 0 then 0 else 1) else 0) - A i j / Real.sqrt (di * dj)

/-- Definitional unfolding of `affinityNormLapMatrix`. -/
lemma affinityNormLapMatrix_def (A : Matrix ι ι ℝ) :
    affinityNormLapMatrix A = Matrix.of fun i j ↦
      let di : ℝ := ∑ k : ι, A i k
      let dj : ℝ := ∑ k : ι, A j k
      (if i = j then (if di = 0 then 0 else 1) else 0) - A i j / Real.sqrt (di * dj) := by rfl

/-- For a symmetric affinity matrix `A : Matrix ι ι ℝ`, `affinityNormLapMatrix A` is symmetric. -/
theorem isSymm_affinityNormLapMatrix {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (affinityNormLapMatrix A).IsSymm := by
  ext i j
  simp only [affinityNormLapMatrix_def, Matrix.transpose_apply, Matrix.of_apply]
  have hij : A j i = A i j := hA.apply i j
  rw [hij, mul_comm (∑ k : ι, A j k) (∑ k : ι, A i k)]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- For a symmetric affinity matrix `A : Matrix ι ι ℝ`, `affinityNormLapMatrix A` is Hermitian. -/
theorem isHermitian_affinityNormLapMatrix {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (affinityNormLapMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    isSymm_affinityNormLapMatrix hA]

/-- On the adjacency matrix `G.adjMatrix ℝ` of a finite simple graph `G`, `affinityNormLapMatrix`
coincides with `SimpleGraph.normLapMatrix`. -/
theorem affinityNormLapMatrix_adjMatrix_eq_normLapMatrix (G : SimpleGraph ι)
    [DecidableRel G.Adj] :
    affinityNormLapMatrix (G.adjMatrix ℝ) = G.normLapMatrix := by
  ext i j
  have hdeg : ∀ u : ι, (∑ k : ι, G.adjMatrix ℝ u k) = (G.degree u : ℝ) := fun u ↦ by
    simp [G.degree_eq_sum_if_adj]
  simp only [affinityNormLapMatrix_def, Matrix.of_apply, hdeg]
  by_cases hij : i = j
  · subst hij
    by_cases hd : G.degree i = 0 <;> simp [hd]
  · by_cases hadj : G.Adj i j
    · simp [hij, hadj, div_eq_inv_mul]
    · simp [hij, hadj]

/-- Spectral embedding of data points along an eigenvector index map `idx : κ → ι` of the
normalized Laplacian `affinityNormLapMatrix A` of a symmetric real affinity matrix `A`. -/
noncomputable def affinitySpectralEmbedding {A : Matrix ι ι ℝ} (hA : A.IsSymm) (idx : κ → ι)
    (i : ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun r ↦ ⇑((isHermitian_affinityNormLapMatrix hA).eigenvectorBasis (idx r)) i

/-- Definitional unfolding of `affinitySpectralEmbedding`. -/
lemma affinitySpectralEmbedding_def {A : Matrix ι ι ℝ} (hA : A.IsSymm) (idx : κ → ι) :
    affinitySpectralEmbedding hA idx = fun i ↦ WithLp.toLp 2 fun r ↦
      ⇑((isHermitian_affinityNormLapMatrix hA).eigenvectorBasis (idx r)) i := by rfl

/-- Coordinatewise evaluation of `affinitySpectralEmbedding`. -/
@[simp, grind =]
lemma affinitySpectralEmbedding_apply {A : Matrix ι ι ℝ} (hA : A.IsSymm) (idx : κ → ι)
    (i : ι) (r : κ) :
    affinitySpectralEmbedding hA idx i r =
      ⇑((isHermitian_affinityNormLapMatrix hA).eigenvectorBasis (idx r)) i := by rfl

/-- Each coordinate vector of `affinitySpectralEmbedding hA idx` is an eigenvector of
`affinityNormLapMatrix A`. -/
theorem affinitySpectralEmbedding_coord_eigenvector {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (idx : κ → ι) (r : κ) :
    (affinityNormLapMatrix A).mulVec (fun i ↦ affinitySpectralEmbedding hA idx i r) =
      (isHermitian_affinityNormLapMatrix hA).eigenvalues (idx r) •
        (fun i ↦ affinitySpectralEmbedding hA idx i r) := by
  simp_rw [affinitySpectralEmbedding_apply]
  exact (isHermitian_affinityNormLapMatrix hA).mulVec_eigenvectorBasis (idx r)

/-- The spectral embedding vectors of any symmetric affinity matrix have total squared norm equal
to `|κ|`. -/
theorem sum_norm_sq_affinitySpectralEmbedding [Fintype κ] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (idx : κ → ι) :
    ∑ i : ι, ‖affinitySpectralEmbedding hA idx i‖ ^ 2 = (Fintype.card κ : ℝ) := by
  have hnorm : ∀ i : ι, ‖affinitySpectralEmbedding hA idx i‖ ^ 2 =
      ∑ r : κ, (affinitySpectralEmbedding hA idx i r) ^ 2 := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  simp_rw [hnorm]; rw [Finset.sum_comm]
  have hunit : ∀ r : κ, ∑ i : ι, (affinitySpectralEmbedding hA idx i r) ^ 2 = 1 := fun r ↦ by
    have hb := (isHermitian_affinityNormLapMatrix hA).eigenvectorBasis.orthonormal.1 (idx r)
    rw [← one_pow 2, ← hb, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [affinitySpectralEmbedding_apply, Real.norm_eq_abs]
  simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Corollary: Spectral Clustering on `affinitySpectralEmbedding hA idx`
for any symmetric real affinity matrix `A` (such as an RBF similarity matrix) is an instance of
I-Con. -/
theorem cor_spectral [Nonempty ι] [Fintype κ] [Fintype γ] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (idx : κ → ι) {σ : ℝ} (hσ : σ ≠ 0) {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ) :
    let y := affinitySpectralEmbedding hA idx
    iconDiscreteLoss (clusterCondProb φ) (gaussianKernel y (fun _ ↦ σ)) =
      (1 / σ ^ 2) * probKMeansLoss y (softCentroid φ y) φ -
        iconEntropy (clusterCondProb φ) +
        ∑ i : ι, Real.log (∑ k : ι, Real.exp (-‖y i - y k‖ ^ 2 / (2 * σ ^ 2))) :=
  thm_kmeans_repaired (affinitySpectralEmbedding hA idx) hσ hφ

/-- Inner-product spectral objective identity for `affinitySpectralEmbedding hA idx`. -/
theorem cor_spectral_inner [Fintype κ] [Fintype γ] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (idx : κ → ι) {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ) :
    let y := affinitySpectralEmbedding hA idx
    probKMeansLoss y (softCentroid φ y) φ =
      (Fintype.card κ : ℝ) + contrastiveKMeansLoss y φ := by
  intro y
  rw [probKMeansLoss_softCentroid_eq y hφ, sum_norm_sq_affinitySpectralEmbedding hA idx]

/-- Spectral embedding of vertices of a finite simple graph `G` along an eigenvector index map
`idx : κ → ι` of `G.normLapMatrix`. -/
noncomputable def spectralEmbedding (G : SimpleGraph ι) [DecidableRel G.Adj] (idx : κ → ι)
    (i : ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun r ↦ ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (idx r)) i

/-- Definitional unfolding of `spectralEmbedding`. -/
lemma spectralEmbedding_def (G : SimpleGraph ι) [DecidableRel G.Adj] (idx : κ → ι) :
    spectralEmbedding G idx = fun i ↦ WithLp.toLp 2 fun r ↦
      ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (idx r)) i := by rfl

/-- Coordinatewise evaluation of `spectralEmbedding`. -/
@[simp, grind =]
lemma spectralEmbedding_apply (G : SimpleGraph ι) [DecidableRel G.Adj] (idx : κ → ι)
    (i : ι) (r : κ) :
    spectralEmbedding G idx i r = ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (idx r)) i := by
  rfl

/-- Each coordinate vector of `spectralEmbedding G idx` is an eigenvector of `G.normLapMatrix`. -/
theorem spectralEmbedding_coord_eigenvector (G : SimpleGraph ι) [DecidableRel G.Adj]
    (idx : κ → ι) (r : κ) :
    G.normLapMatrix.mulVec (fun i ↦ spectralEmbedding G idx i r) =
      G.isHermitian_normLapMatrix.eigenvalues (idx r) •
        (fun i ↦ spectralEmbedding G idx i r) := by
  simp_rw [spectralEmbedding_apply]
  exact G.isHermitian_normLapMatrix.mulVec_eigenvectorBasis (idx r)

/-- Normalized graph Dirichlet energy of each spectral coordinate via `G.posSemidef_normLapMatrix`
and `G.dotProduct_normLapMatrix_mulVec_eq_half_sum`. -/
theorem spectralEmbedding_coord_dirichletEnergy (G : SimpleGraph ι) [DecidableRel G.Adj]
    (idx : κ → ι) (r : κ) :
    0 ≤ dotProduct (fun i ↦ spectralEmbedding G idx i r)
        (G.normLapMatrix.mulVec fun i ↦ spectralEmbedding G idx i r) ∧
      dotProduct (fun i ↦ spectralEmbedding G idx i r)
          (G.normLapMatrix.mulVec fun i ↦ spectralEmbedding G idx i r) =
        2⁻¹ * ∑ u : ι, ∑ v : ι,
          if G.Adj u v then
            (spectralEmbedding G idx u r / Real.sqrt (G.degree u) -
              spectralEmbedding G idx v r / Real.sqrt (G.degree v)) ^ 2
          else 0 := by
  let f : ι → ℝ := fun i ↦ spectralEmbedding G idx i r
  have hpsd : 0 ≤ dotProduct f (G.normLapMatrix.mulVec f) := by
    simpa only [star_trivial] using G.posSemidef_normLapMatrix.dotProduct_mulVec_nonneg f
  exact ⟨hpsd, G.dotProduct_normLapMatrix_mulVec_eq_half_sum f⟩

/-- Simple-graph specialization of `cor_spectral` using `SimpleGraph.normLapMatrix`. -/
theorem simpleGraph_cor_spectral [Nonempty ι] [Fintype κ] [Fintype γ] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (idx : κ → ι) {σ : ℝ} (hσ : σ ≠ 0) {φ : ι → γ → ℝ}
    (hφ : IsRowStochasticCond φ) :
    let y := spectralEmbedding G idx
    iconDiscreteLoss (clusterCondProb φ) (gaussianKernel y (fun _ ↦ σ)) =
      (1 / σ ^ 2) * probKMeansLoss y (softCentroid φ y) φ -
        iconEntropy (clusterCondProb φ) +
        ∑ i : ι, Real.log (∑ k : ι, Real.exp (-‖y i - y k‖ ^ 2 / (2 * σ ^ 2))) :=
  thm_kmeans_repaired (spectralEmbedding G idx) hσ hφ

end SpectralClustering

section NormalizedCuts

variable {ι γ : Type*} [Fintype ι]

/-- Soft graph cut `∑ i, ∑ j, W i j * φ i c * (1 - φ j c)`. -/
noncomputable def softCut (W : ι → ι → ℝ) (φ : ι → γ → ℝ) (c : γ) : ℝ :=
  ∑ i : ι, ∑ j : ι, W i j * φ i c * (1 - φ j c)

/-- Definitional unfolding of `softCut`. -/
lemma softCut_def (W : ι → ι → ℝ) (φ : ι → γ → ℝ) :
    softCut W φ = fun c ↦ ∑ i : ι, ∑ j : ι, W i j * φ i c * (1 - φ j c) := by rfl

/-- Pointwise evaluation of `softCut`. -/
@[simp, grind =]
lemma softCut_apply (W : ι → ι → ℝ) (φ : ι → γ → ℝ) (c : γ) :
    softCut W φ c = ∑ i : ι, ∑ j : ι, W i j * φ i c * (1 - φ j c) := by rfl

/-- Soft degree-weighted cluster volume `∑ k, φ k c * d k`. -/
noncomputable def softVol (d : ι → ℝ) (φ : ι → γ → ℝ) (c : γ) : ℝ := ∑ k : ι, φ k c * d k

/-- Definitional unfolding of `softVol`. -/
lemma softVol_def (d : ι → ℝ) (φ : ι → γ → ℝ) :
    softVol d φ = fun c ↦ ∑ k : ι, φ k c * d k := by rfl

/-- Pointwise evaluation of `softVol`. -/
@[simp, grind =]
lemma softVol_apply (d : ι → ℝ) (φ : ι → γ → ℝ) (c : γ) :
    softVol d φ c = ∑ k : ι, φ k c * d k := by rfl

/-- Soft Normalized Cuts objective `∑ c, softCut W φ c / softVol (fun i ↦ ∑ j, W i j) φ c`. -/
noncomputable def softNormCutLoss [Fintype γ] (W : ι → ι → ℝ) (φ : ι → γ → ℝ) : ℝ :=
  ∑ c : γ, softCut W φ c / softVol (fun i ↦ ∑ j : ι, W i j) φ c

/-- Definitional unfolding of `softNormCutLoss`. -/
lemma softNormCutLoss_def [Fintype γ] (W : ι → ι → ℝ) (φ : ι → γ → ℝ) :
    softNormCutLoss W φ =
      ∑ c : γ, softCut W φ c / softVol (fun i ↦ ∑ j : ι, W i j) φ c := by rfl

lemma softNormCutLoss_nonneg [Fintype γ] {W : ι → ι → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ) : 0 ≤ softNormCutLoss W φ := by
  rw [softNormCutLoss_def]
  refine Finset.sum_nonneg fun c _ ↦ div_nonneg ?_ ?_
  · rw [softCut_apply]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hW i j) (hφ.nonneg i c)) (sub_nonneg.mpr (hφ.le_one j c))
  · rw [softVol_apply]; exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hφ.nonneg k c) (Finset.sum_nonneg fun j _ ↦ hW k j)

/-- On hard assignments `pointMassKernel assign`, `softCut` and `softVol` reduce to classical
graph cut and cluster volume. -/
theorem softCut_and_softVol_pointMassKernel [DecidableEq γ] (W : ι → ι → ℝ) (d : ι → ℝ)
    (assign : ι → γ) (c : γ) :
    softCut W (pointMassKernel assign) c =
        ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = c),
          ∑ j ∈ Finset.univ.filter (fun j ↦ assign j ≠ c), W i j ∧
      softVol d (pointMassKernel assign) c =
        ∑ k ∈ Finset.univ.filter (fun k ↦ assign k = c), d k := by
  constructor
  · rw [softCut_apply, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]; by_cases hi : assign i = c
    · simp only [hi, ↓reduceIte, pointMassKernel_apply, mul_one]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : assign j = c <;> simp [hj, Ne.symm]
    · simp [hi, pointMassKernel_apply, Ne.symm hi]
  · rw [softVol_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : assign k = c <;>
      simp [hk, pointMassKernel_apply, Ne.symm]

/-- Exact contrastive identity relating `softNormCutLoss` to `degWeightedClusterCondProb` when
every cluster has strictly positive soft volume `0 < softVol d φ c`. -/
theorem softNormCutLoss_eq_sub_degWeightedClusterCondProb [Fintype γ] {W : ι → ι → ℝ}
    (hd : ∀ i, 0 < ∑ j : ι, W i j) {φ : ι → γ → ℝ}
    (hvol : ∀ c : γ, 0 < softVol (fun i ↦ ∑ j : ι, W i j) φ c) :
    let d : ι → ℝ := fun i ↦ ∑ j : ι, W i j
    softNormCutLoss W φ =
      (Fintype.card γ : ℝ) -
        ∑ i : ι, ∑ j : ι, (W i j / d j) * degWeightedClusterCondProb φ d i j := by
  intro d
  have hcluster : ∀ c : γ, softCut W φ c / softVol d φ c =
      1 - ∑ i : ι, ∑ j : ι, (W i j / d j) * (φ i c * φ j c * d j / softVol d φ c) := fun c ↦ by
    have hvol_ne : softVol d φ c ≠ 0 := (hvol c).ne'
    have hcut :
        softCut W φ c = softVol d φ c - ∑ i : ι, ∑ j : ι, W i j * φ i c * φ j c := by
      rw [softCut_apply, softVol_apply]
      have hterm : ∀ i j : ι,
          W i j * φ i c * (1 - φ j c) = φ i c * W i j - W i j * φ i c * φ j c :=
        fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    have hratio :
        ∑ i : ι, ∑ j : ι, (W i j / d j) * (φ i c * φ j c * d j / softVol d φ c) =
          (∑ i : ι, ∑ j : ι, W i j * φ i c * φ j c) / softVol d φ c := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdj : d j ≠ 0 := (hd j).ne'; field_simp [hdj, hvol_ne]
    rw [hcut, sub_div, div_self hvol_ne, hratio]
  rw [softNormCutLoss_def]; change ∑ c : γ, softCut W φ c / softVol d φ c = _
  simp_rw [hcluster, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degWeightedClusterCondProb_apply, Finset.mul_sum]; rfl

/-- Theorem: Normalized Cuts as an instance of I-Con using
`degWeightedClusterCondProb φ d` and Table 1's exponential graph-weight affinity kernel, under
positive cluster volumes `0 < softVol d φ c`. -/
theorem thm_normcuts [Fintype γ] {W : ι → ι → ℝ} (hd : ∀ i, 0 < ∑ j : ι, W i j)
    {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ)
    (hvol : ∀ c : γ, 0 < softVol (fun i ↦ ∑ j : ι, W i j) φ c) :
    let d : ι → ℝ := fun i ↦ ∑ j : ι, W i j
    let p_ncut : ι → ι → ℝ := expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ W i j / d j)
    iconDiscreteLoss (degWeightedClusterCondProb φ d) p_ncut =
      softNormCutLoss W φ - (Fintype.card γ : ℝ) -
        iconEntropy (degWeightedClusterCondProb φ d) +
        ∑ i : ι, Real.log (∑ k : ι, Real.exp (W i k / d k)) := by
  intro d p_ncut
  let q := degWeightedClusterCondProb φ d
  have hq : IsRowStochasticCond q := isRowStochasticCond_degWeightedClusterCondProb hφ hd
  have hsupp : ∀ i j, p_ncut i j = 0 → q i j = 0 := fun i j hp0 ↦
    absurd hp0 (expScoreKernel_pos_of_mem (S := fun _ ↦ Finset.univ)
      (fun a b ↦ W a b / d b) (i := i) (Finset.mem_univ j)).ne'
  rw [iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp]
  have hce : iconCrossEntropy q p_ncut = -(∑ i : ι, ∑ j : ι, (W i j / d j) * q i j) +
      ∑ i : ι, Real.log (∑ k : ι, Real.exp (W i k / d k)) := by
    rw [iconCrossEntropy_def]
    have hterm : ∀ i j : ι, -(q i j) * Real.log (p_ncut i j) =
        -((W i j / d j) * q i j) + q i j * Real.log (∑ k : ι, Real.exp (W i k / d k)) :=
      fun i j ↦ by
        have hZ : 0 < ∑ k : ι, Real.exp (W i k / d k) :=
          Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
        have hlog : Real.log (p_ncut i j) =
            W i j / d j - Real.log (∑ k : ι, Real.exp (W i k / d k)) := by
          dsimp only [p_ncut]
          rw [expScoreKernel_of_mem (S := fun _ ↦ Finset.univ) (fun a b ↦ W a b / d b)
            (i := i) (Finset.mem_univ j), Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
        rw [hlog]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hq.sum_eq,
      one_mul]
  have hnc := softNormCutLoss_eq_sub_degWeightedClusterCondProb hd hvol
  change softNormCutLoss W φ = _ at hnc
  rw [hce]; linarith

end NormalizedCuts

section PMIClustering

variable {ι γ : Type*} [Fintype ι] [Fintype γ]

/-- Theorem: Mutual Information / PMI Clustering as an instance of I-Con. -/
theorem pmi_clustering_is_icon (S : ι → Finset ι) {φ : ι → γ → ℝ}
    (hsupp : ∀ i j, j ∈ S i → clusterCondProb φ i j ≠ 0) :
    iconDiscreteLoss (uniformSetKernel S) (clusterCondProb φ) =
      iconCrossEntropy (uniformSetKernel S) (clusterCondProb φ) -
        iconEntropy (uniformSetKernel S) :=
  iconDiscreteLoss_eq_crossEntropy_sub_entropy fun i j hq0 ↦ by
    by_cases hj : j ∈ S i
    · exact absurd hq0 (hsupp i j hj)
    · exact uniformSetKernel_of_notMem hj

/-- Nonnegativity (Gibbs' inequality) for the PMI Clustering I-Con loss. -/
theorem pmi_clustering_nonneg {S : ι → Finset ι} (hS : ∀ i, (S i).Nonempty) {φ : ι → γ → ℝ}
    (hφ : IsRowStochasticCond φ) (hsupp : ∀ i j, j ∈ S i → clusterCondProb φ i j ≠ 0) :
    0 ≤ iconDiscreteLoss (uniformSetKernel S) (clusterCondProb φ) :=
  iconDiscreteLoss_nonneg (isRowStochasticCond_uniformSetKernel hS)
    (isRowStochasticCond_clusterCondProb hφ) fun i j hq0 ↦ by
      by_cases hj : j ∈ S i
      · exact absurd hq0 (hsupp i j hj)
      · exact uniformSetKernel_of_notMem hj

/-- For uniform `k`-NN positive sets (`∀ i, (S i).card = k`), `uniformSetKernel S` has entropy
`|ι| * log k`. -/
theorem iconEntropy_uniformSetKernel_const_card {S : ι → Finset ι} {k : ℕ}
    (hcard : ∀ i, (S i).card = k) :
    iconEntropy (uniformSetKernel S) = (Fintype.card ι : ℝ) * Real.log k := by
  rw [iconEntropy_def]
  have hrow : ∀ i : ι, ∑ j : ι, -(uniformSetKernel S i j) * Real.log (uniformSetKernel S i j) =
      Real.log k := fun i ↦ by
    by_cases hk : k = 0
    · simp [hk, Finset.card_eq_zero.mp ((hcard i).trans hk)]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hsub : ∑ j : ι, -(uniformSetKernel S i j) * Real.log (uniformSetKernel S i j) =
          ∑ j ∈ S i, -((k : ℝ)⁻¹) * Real.log ((k : ℝ)⁻¹) := by
        rw [← Finset.sum_subset (Finset.subset_univ (S i)) fun j _ hj ↦ by
          rw [uniformSetKernel_of_notMem hj, neg_zero, zero_mul]]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [uniformSetKernel_of_mem hj, hcard i]
      rw [hsub, Finset.sum_const, hcard i, nsmul_eq_mul, Real.log_inv]; field_simp [hkpos.ne']
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact Bayes / PMI density ratio identity:
`|ι| * q_φ(j|i) = ∑ c, φ_{ic} * (φ_{jc} / (|ι|⁻¹ * ∑ k, φ_{kc}))`. -/
theorem card_mul_clusterCondProb_eq_bayes_ratio [Nonempty ι] (φ : ι → γ → ℝ) (i j : ι) :
    (Fintype.card ι : ℝ) * clusterCondProb φ i j =
      ∑ c : γ, φ i c * (φ j c / ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, φ k c)) := by
  rw [clusterCondProb_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hS : ∑ k : ι, φ k c = 0
  · simp [hS]
  · field_simp [hn, hS]

/-- Exact PMI cross-entropy formula linking `iconCrossEntropy p (clusterCondProb φ)` to the log
Bayes density ratio. -/
theorem pmi_crossEntropy_eq [Nonempty ι] {p : ι → ι → ℝ} (hp : IsRowStochasticCond p)
    {φ : ι → γ → ℝ} (hsupp : ∀ i j, p i j ≠ 0 → clusterCondProb φ i j ≠ 0) :
    iconCrossEntropy p (clusterCondProb φ) - (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) =
      ∑ i : ι, ∑ j : ι, -(p i j) * Real.log
        (∑ c : γ, φ i c * (φ j c / ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, φ k c))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [iconCrossEntropy_def]
  have hterm : ∀ i j : ι, -(p i j) * Real.log (clusterCondProb φ i j) =
      -(p i j) * Real.log
          (∑ c : γ, φ i c * (φ j c / ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, φ k c))) +
        p i j * Real.log (Fintype.card ι) := fun i j ↦ by
    by_cases hp0 : p i j = 0
    · simp [hp0]
    · rw [← card_mul_clusterCondProb_eq_bayes_ratio, Real.log_mul hn.ne' (hsupp i j hp0)]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring

/-- Exact PMI objective decomposition and variational bound: maximizing the expected log Bayes
density ratio minimizes the I-Con KL loss. -/
theorem pmi_clustering_bound [Nonempty ι] {S : ι → Finset ι} (hS : ∀ i, (S i).Nonempty)
    {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ)
    (hsupp : ∀ i j, j ∈ S i → clusterCondProb φ i j ≠ 0) :
    let p := uniformSetKernel S
    let pmiSum := ∑ i : ι, ∑ j : ι, p i j *
      Real.log (∑ c : γ, φ i c * (φ j c / ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, φ k c)))
    iconDiscreteLoss p (clusterCondProb φ) =
        (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) - iconEntropy p - pmiSum ∧
      pmiSum ≤ (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) - iconEntropy p := by
  intro p pmiSum
  have hsupp' : ∀ i j, p i j ≠ 0 → clusterCondProb φ i j ≠ 0 := fun i j hp0 ↦ by
    by_cases hj : j ∈ S i
    · exact hsupp i j hj
    · exact absurd (uniformSetKernel_of_notMem hj) hp0
  have hce := pmi_crossEntropy_eq (isRowStochasticCond_uniformSetKernel hS) hsupp'
  have hneg : ∑ i : ι, ∑ j : ι, -(p i j) * Real.log (∑ c : γ,
      φ i c * (φ j c / ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, φ k c))) = -pmiSum := by
    dsimp only [pmiSum]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg] at hce
  have hid : iconDiscreteLoss p (clusterCondProb φ) =
      (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) - iconEntropy p - pmiSum := by
    rw [pmi_clustering_is_icon S hsupp]; linarith
  exact ⟨hid, by linarith [pmi_clustering_nonneg hS hφ hsupp]⟩

/-- Debiased InfoNCE Clustering (`sections/table.tex`, `(D) Clustering`): mixing `uniformDebias`
with `0 < β ≤ 1` ensures unconditional row-stochasticity, strict positivity `0 < q̃_β i j`,
cross-entropy decomposition, Gibbs' inequality, zero-loss identifiability, and the exact
`ProbabilityTheory.Kernel` equivalence. -/
theorem debiasedInfoNCE_clustering_eq [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ι → ℝ} (hp : IsRowStochasticCond p)
    {φ : ι → γ → ℝ} (hφ : IsRowStochasticCond φ) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let p_tilde := uniformDebias p α
    let q_tilde := uniformDebias (clusterCondProb φ) β
    IsRowStochasticCond p_tilde ∧ IsRowStochasticCond q_tilde ∧ (∀ i j, 0 < q_tilde i j) ∧
      0 ≤ iconDiscreteLoss p_tilde q_tilde ∧
      iconDiscreteLoss p_tilde q_tilde = iconCrossEntropy p_tilde q_tilde - iconEntropy p_tilde ∧
      (iconDiscreteLoss p_tilde q_tilde = 0 ↔ p_tilde = q_tilde) ∧
      iconMeasureLoss (PMF.uniformFintype ι).toMeasure
          (ProbabilityTheory.Kernel.ofFunOfCountable fun i ↦
            (condProbToPMF (isRowStochasticCond_uniformDebias hp hα0 hα1) i).toMeasure)
          (ProbabilityTheory.Kernel.ofFunOfCountable fun i ↦
            (condProbToPMF (isRowStochasticCond_uniformDebias
              (isRowStochasticCond_clusterCondProb hφ) hβ0.le hβ1) i).toMeasure) =
        ENNReal.ofReal (iconAvgLoss p_tilde q_tilde) := by
  intro p_tilde q_tilde
  have hp' := isRowStochasticCond_uniformDebias hp hα0 hα1
  have hq' :=
    isRowStochasticCond_uniformDebias (isRowStochasticCond_clusterCondProb hφ) hβ0.le hβ1
  have hpos := uniformDebias_pos (isRowStochasticCond_clusterCondProb hφ) hβ0 hβ1
  have hsupp : ∀ i j, q_tilde i j = 0 → p_tilde i j = 0 :=
    fun i j hq0 ↦ absurd hq0 (hpos i j).ne'
  exact ⟨hp', hq', hpos, iconDiscreteLoss_nonneg hp' hq' hsupp,
    iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp,
    iconDiscreteLoss_eq_zero_iff hp' hq' hsupp,
    iconMeasureLoss_uniform_eq_ofReal_iconAvgLoss hp' hq' hpos⟩

end PMIClustering

end Papers.arxiv_2504_16929
