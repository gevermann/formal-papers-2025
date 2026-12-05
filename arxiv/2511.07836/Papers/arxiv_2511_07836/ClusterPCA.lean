module

/-
Source paper attribution (adapted work):
  Author: Julian G. Soltes.
  Title: "Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
    High-Dimensional Numerical Optimization", arXiv:2511.07836 (2026-08-11 revision),
    https://arxiv.org/abs/2511.07836.
  Copyright (c) 2026 Julian G. Soltes, retained under Creative Commons Attribution 4.0
    International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
    https://creativecommons.org/licenses/by/4.0/legalcode (including the Section 5
    disclaimer of warranties).
  Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by the original author is implied.
-/

public import PaperLib.Statistics.Clustering.SingleLinkage
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2511_07836.HyperellipsoidSampling
public import Papers.arxiv_2511_07836.SpaceAndQMC

/-!
# Hierarchical Centroid Estimation, Empirical Cluster PCA, and Hyperellipsoid Bridge

This module formalizes the clustering and Principal Component Analysis (PCA) geometry pipeline of
Julian G. Soltes, *Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
High-Dimensional Numerical Optimization* (arXiv:2511.07836, 2026-08-11 revision, Sections
2.2.4–2.2.7), and bridges it end-to-end to proportional sample allocation (Section 2.2.8) and
uniform hyperellipsoid sampling (Sections 2.2.9–2.2.12), proved under standard Lean axioms.

## Main declarations

- **Sections 2.2.4–2.2.5**: `defaultInitCentroidCount`, `scaledInitCentroidCount`,
  `scaledInitCentroidCount_le_left`, `scaledInitCentroidCount_le_right`,
  `scaledInitCentroidCount_initQmcCount_default`, `scaledInitCentroidCount_benchmark`,
  `dendrogramCutoffMidpoint`, `one_le_singleLinkCount_centroids`,
  `singleLinkCount_centroids_le_card`, `isClusterPartition_singleLinkPartition_centroids`,
  `exists_max_dendrogramGap_cutoff`, `singleLinkCount_dendrogramCutoffMidpoint_eq`.
- **Sections 2.2.6 & 2.2.8**: `clusterSampleCount`, `sum_clusterSampleCount_eq`,
  `sum_allocatedClusterSamples_clusterSampleCount_eq_of_dvd`,
  `abs_sum_allocatedClusterSamples_clusterSampleCount_sub_le`, `clusterOrigin`,
  `clusterOrigin_eq_inv_card_smul_sum`, `sum_sub_clusterOrigin`, `clusterWCSS_eq_clusterOrigin_add`,
  `clusterWCSS_clusterOrigin_le`, `clusterWCSS_eq_clusterOrigin_iff`,
  `partitionWCSS_clusterOrigin_le`, `partitionWCSS_lloydStep_clusterOrigin_le`.
- **Section 2.2.7 (Covariance & PCA)**: `clusterCovMatrix`, `posSemidef_clusterCovMatrix`,
  `isHermitian_clusterCovMatrix`, `isSymm_clusterCovMatrix`, `trace_clusterCovMatrix`,
  `trace_clusterCovMatrix_eq_inv_card_mul_clusterWCSS`, `pcaRotationMatrix`, `pcaVariances`,
  `pcaRotationMatrix_mem_orthogonalGroup`, `pcaVariances_nonneg`, `clusterCovMatrix_eq_pca`,
  `transpose_pcaRotationMatrix_mul_clusterCovMatrix_mul`, `sum_pcaVariances_eq_trace`,
  `sum_pcaVariances_eq_inv_card_mul_clusterWCSS`, `prod_pcaVariances_eq_det`.
- **Section 2.2.7 (Regularized Semi-Axes)**: `semiAxisLength`, `semiAxisLength_pos`,
  `sqrt_le_semiAxisLength`, `sqrt_var_le_semiAxisLength`, `sq_semiAxisLength`, `clusterSemiAxes`,
  `sq_clusterSemiAxes`, `clusterSemiAxes_pos`, `sqrt_eps_le_clusterSemiAxes`,
  `sqrt_pcaVariances_le_clusterSemiAxes`,
  `pcaRotationMatrix_mul_diagonal_clusterSemiAxes_sq_mul_transpose`,
  `posDef_clusterCovMatrix_add_smul_one`, `det_clusterCovMatrix_add_smul_one_eq_prod`,
  `inv_clusterCovMatrix_add_smul_one`.
- **End-to-end Hyperellipsoid Bridge & 2D Benchmark**: `pcaOpenHyperellipsoid`,
  `pcaClosedHyperellipsoid`, `isEllipsoid_pcaClosedHyperellipsoid`, `mahalanobisForm_eq_sum_sq`,
  `mem_pcaOpenHyperellipsoid_iff_mahalanobis`, `mem_pcaClosedHyperellipsoid_iff_mahalanobis`,
  `openHyperellipsoid_eq_pcaOpenHyperellipsoid_of_factorization`,
  `volume_real_pcaOpenHyperellipsoid`, `volume_real_pcaClosedHyperellipsoid`,
  `volume_real_pcaOpenHyperellipsoid_eq_sqrt_det`, `map_hdsClusterSample_pca_eq_cond_volume`,
  `map_hdsGaussianSample_pca_eq_cond_volume`,
  `map_hdsGaussianSample_pca_defaultScale_eq_cond_volume`, `anisotropicBenchmarkSamples`,
  `anisotropicBenchmarkSamples_mem_unitClosedCube`, `clusterOrigin_anisotropicBenchmark`,
  `clusterCovMatrix_anisotropicBenchmark`, `pcaVariances_anisotropicBenchmark`,
  `clusterSemiAxes_anisotropicBenchmark`, `clusterSemiAxes_anisotropicBenchmark_ne`,
  `prod_clusterSemiAxes_anisotropicBenchmark`,
  `clusterSemiAxes_anisotropicBenchmark_three_fiftieths`.

## Source correspondence

Source: `HDS.tex` (`arXiv:2511.07836`, 2026-08-11 revision),
Sections 2.2.4–2.2.8 (`\label{fig:dendrograms}`, ll. 95–129) and Section 2.2.12 (ll. 158–171).

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2511_07836

/-! ### 1. Initial Centroid Estimation and Dendrogram Cut-Off Selection -/

section CentroidSizingAndDendrogram

/-- Default initial MiniBatch-KMeans centroid count $K_{\mathrm{init}} = 100$. -/
def defaultInitCentroidCount : ℕ := 100
lemma defaultInitCentroidCount_def : defaultInitCentroidCount = 100 := rfl

/-- The default initial centroid count $K_{\mathrm{init}} = 100$ is strictly positive. -/
theorem defaultInitCentroidCount_pos : 0 < defaultInitCentroidCount := by
  rw [defaultInitCentroidCount_def]; decide

/-- Capped/scaled initial centroid count $\min(K_{\mathrm{base}}, N_{\mathrm{init}})$ ensuring the
requested centroid count never exceeds the initial QMC sample count $N_{\mathrm{init}}$. -/
def scaledInitCentroidCount (N_init K_base : ℕ) : ℕ := min K_base N_init
lemma scaledInitCentroidCount_def (N_init K_base : ℕ) :
    scaledInitCentroidCount N_init K_base = min K_base N_init := rfl

/-- `scaledInitCentroidCount N_init K_base` never exceeds the initial sample count `N_init`. -/
theorem scaledInitCentroidCount_le_left (N_init K_base : ℕ) :
    scaledInitCentroidCount N_init K_base ≤ N_init := min_le_right K_base N_init

/-- `scaledInitCentroidCount N_init K_base` never exceeds the base centroid count `K_base`. -/
theorem scaledInitCentroidCount_le_right (N_init K_base : ℕ) :
    scaledInitCentroidCount N_init K_base ≤ K_base := min_le_left K_base N_init

/-- Whenever $K_{\mathrm{base}} \le N_{\mathrm{init}}$, `scaledInitCentroidCount` equals
`K_base`. -/
theorem scaledInitCentroidCount_eq_right_of_le {N_init K_base : ℕ} (h : K_base ≤ N_init) :
    scaledInitCentroidCount N_init K_base = K_base := min_eq_left h

/-- For every positive dimension $D \ge 1$, `initQmcCount D ≥ 200 > 100`, so
`scaledInitCentroidCount (initQmcCount D) defaultInitCentroidCount = 100`. -/
theorem scaledInitCentroidCount_initQmcCount_default {D : ℕ} (hD : 0 < D) :
    scaledInitCentroidCount (initQmcCount D) defaultInitCentroidCount = 100 := by
  have h200 : 100 ≤ uncappedInitQmcCount D := by
    have hle := two_hundred_mul_le_uncappedInitQmcCount D; omega
  rw [scaledInitCentroidCount_def, initQmcCount_def, defaultInitCentroidCount_def]; omega

/-- Across all CEC2017 benchmark dimensions $D \in \{10, 30, 50, 100\}$,
`scaledInitCentroidCount (initQmcCount D) defaultInitCentroidCount = 100`. -/
@[simp] theorem scaledInitCentroidCount_benchmark {D : ℕ} (hD : D ∈ ({10, 30, 50, 100} : Set ℕ)) :
    scaledInitCentroidCount (initQmcCount D) defaultInitCentroidCount = 100 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hD
  rcases hD with rfl | rfl | rfl | rfl <;>
    exact scaledInitCentroidCount_initQmcCount_default (by decide)

/-- Midpoint threshold $(h_i + h_{i+1}) / 2$ bisecting the $i$-th consecutive merge-height interval
of a hierarchical clustering dendrogram. -/
noncomputable def dendrogramCutoffMidpoint {m : ℕ} (heights : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  (heights i.castSucc + heights i.succ) / 2
lemma dendrogramCutoffMidpoint_def {m : ℕ} (heights : Fin (m + 1) → ℝ) :
    dendrogramCutoffMidpoint heights = fun i ↦ (heights i.castSucc + heights i.succ) / 2 := rfl
@[simp, grind =]
lemma dendrogramCutoffMidpoint_apply {m : ℕ} (heights : Fin (m + 1) → ℝ) (i : Fin m) :
    dendrogramCutoffMidpoint heights i = (heights i.castSucc + heights i.succ) / 2 := rfl

/-- On any nonempty finite centroid set `S_cent` in `EuclideanSpace ℝ (Fin D)` and any cut-off `δ`,
single-linkage clustering produces at least `1` cluster. -/
theorem one_le_singleLinkCount_centroids {D : ℕ} {S_cent : Finset (EuclideanSpace ℝ (Fin D))}
    (hS : S_cent.Nonempty) (δ : ℝ) : 1 ≤ singleLinkCount S_cent dist δ :=
  singleLinkCount_pos hS dist δ

/-- On any finite centroid set `S_cent` in `EuclideanSpace ℝ (Fin D)` and any cut-off `δ`, the
single-linkage cluster count never exceeds `S_cent.card`. -/
theorem singleLinkCount_centroids_le_card {D : ℕ} (S_cent : Finset (EuclideanSpace ℝ (Fin D)))
    (δ : ℝ) : singleLinkCount S_cent dist δ ≤ S_cent.card :=
  singleLinkCount_le_card S_cent dist δ

/-- For any finite centroid set `S_cent` in `EuclideanSpace ℝ (Fin D)` and any cut-off `δ`,
`singleLinkPartition S_cent dist δ` forms a cluster partition of `S_cent`. -/
theorem isClusterPartition_singleLinkPartition_centroids {D : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin D))]
    (S_cent : Finset (EuclideanSpace ℝ (Fin D))) (δ : ℝ) :
    IsClusterPartition S_cent (singleLinkPartition S_cent dist δ) id :=
  isClusterPartition_singleLinkPartition_dist S_cent δ

/-- **Maximal dendrogram-gap cut-off theorem.** Given $m \ge 1$ consecutive merge intervals
`heights : Fin (m + 1) → ℝ` and any nonempty finite centroid set `S_cent` in `ℝ^D`, some `i : Fin m`
maximizes `dendrogramGap heights` and its midpoint `δ = dendrogramCutoffMidpoint heights i` yields
`1 ≤ singleLinkCount S_cent dist δ ≤ S_cent.card` with cluster sizes summing to `S_cent.card`. -/
theorem exists_max_dendrogramGap_cutoff {D m : ℕ} (hm : 0 < m) (heights : Fin (m + 1) → ℝ)
    {S_cent : Finset (EuclideanSpace ℝ (Fin D))} (hS : S_cent.Nonempty) :
    ∃ i : Fin m,
      (∀ j : Fin m, dendrogramGap heights j ≤ dendrogramGap heights i) ∧
      1 ≤ singleLinkCount S_cent dist (dendrogramCutoffMidpoint heights i) ∧
      singleLinkCount S_cent dist (dendrogramCutoffMidpoint heights i) ≤ S_cent.card ∧
      ∑ C ∈ singleLinkPartition S_cent dist (dendrogramCutoffMidpoint heights i), C.card =
        S_cent.card := by
  obtain ⟨i, hi⟩ := exists_max_dendrogramGap hm heights
  exact ⟨i, hi, one_le_singleLinkCount_centroids hS _, singleLinkCount_centroids_le_card S_cent _,
    sum_card_singleLinkPartition fun x _ y _ ↦ dist_comm x y⟩

/-- Whenever the $i$-th dendrogram gap is positive and no pairwise centroid distance lies in
`(heights i.castSucc, heights i.succ)`, cutting at `dendrogramCutoffMidpoint heights i` preserves
the cluster count at `heights i.castSucc`. -/
theorem singleLinkCount_dendrogramCutoffMidpoint_eq {D m : ℕ} {heights : Fin (m + 1) → ℝ}
    {i : Fin m} {S_cent : Finset (EuclideanSpace ℝ (Fin D))} (hpos : 0 < dendrogramGap heights i)
    (hgap : ∀ x ∈ S_cent, ∀ y ∈ S_cent, dist x y < heights i.succ → dist x y ≤ heights i.castSucc) :
    singleLinkCount S_cent dist (dendrogramCutoffMidpoint heights i) =
      singleLinkCount S_cent dist (heights i.castSucc) := by
  have hmem := midpoint_mem_Ioo_of_dendrogramGap_pos hpos
  rw [dendrogramCutoffMidpoint_apply]
  exact singleLinkCount_eq_of_mem_Ico hgap ⟨hmem.1.le, hmem.2⟩

end CentroidSizingAndDendrogram

/-! ### 2. Final Cluster Sample Counts, Allocation Bridge, and Cluster Origins -/

section FinalClustersAndOrigins

/-- Initial QMC sample count $n_k = |C_k|$ belonging to the $k$-th final cluster. -/
def clusterSampleCount {N_init K : ℕ} (clusters : Fin K → Finset (Fin N_init)) (k : Fin K) : ℕ :=
  (clusters k).card
lemma clusterSampleCount_def {N_init K : ℕ} (clusters : Fin K → Finset (Fin N_init)) :
    clusterSampleCount clusters = fun k ↦ (clusters k).card := rfl
@[simp, grind =]
lemma clusterSampleCount_apply {N_init K : ℕ} (clusters : Fin K → Finset (Fin N_init)) (k : Fin K) :
    clusterSampleCount clusters k = (clusters k).card := rfl

/-- When `clusters` partitions `Fin N_init` across `Fin K`, `clusterSampleCount clusters` sums to
`N_init`. -/
theorem sum_clusterSampleCount_eq {N_init K : ℕ} {clusters : Fin K → Finset (Fin N_init)}
    (hpart : IsClusterPartition (Finset.univ : Finset (Fin N_init))
      (Finset.univ : Finset (Fin K)) clusters) :
    ∑ k : Fin K, clusterSampleCount clusters k = N_init := by
  simpa only [clusterSampleCount_apply, Finset.card_univ, Fintype.card_fin] using hpart.card_sum

/-- When `clusters` partitions `Fin N_init` with `0 < N_init` and `N_init` divides every
`N * clusterSampleCount clusters k`, proportional allocation conserves `N` exactly. -/
theorem sum_allocatedClusterSamples_clusterSampleCount_eq_of_dvd {N_init K : ℕ} (N : ℕ)
    {clusters : Fin K → Finset (Fin N_init)}
    (hpart : IsClusterPartition (Finset.univ : Finset (Fin N_init))
      (Finset.univ : Finset (Fin K)) clusters)
    (hN_init : 0 < N_init) (hdvd : ∀ k : Fin K, N_init ∣ N * clusterSampleCount clusters k) :
    ∑ k : Fin K, allocatedClusterSamples N (clusterSampleCount clusters) k = N := by
  have hsum : ∑ i : Fin K, clusterSampleCount clusters i = N_init := sum_clusterSampleCount_eq hpart
  exact sum_allocatedClusterSamples_eq_of_dvd N (hsum.symm ▸ hN_init) fun k ↦ hsum.symm ▸ hdvd k

/-- When `clusters` partitions `Fin N_init` with `0 < N_init`, total allocated samples across the
`K` clusters deviate from `N` by at most `K / 2`. -/
theorem abs_sum_allocatedClusterSamples_clusterSampleCount_sub_le {N_init K : ℕ} (N : ℕ)
    {clusters : Fin K → Finset (Fin N_init)}
    (hpart : IsClusterPartition (Finset.univ : Finset (Fin N_init))
      (Finset.univ : Finset (Fin K)) clusters)
    (hN_init : 0 < N_init) :
    |(∑ k : Fin K, (allocatedClusterSamples N (clusterSampleCount clusters) k : ℝ)) - (N : ℝ)| ≤
      (K : ℝ) / 2 := by
  have hsum : ∑ i : Fin K, clusterSampleCount clusters i = N_init := sum_clusterSampleCount_eq hpart
  exact abs_sum_allocatedClusterSamples_sub_le N (hsum.symm ▸ hN_init)

/-- Empirical centroid $\mathbf{c}_k = \frac{1}{|C|} \sum_{s \in C} \mathbf{x}_s$ of a finite
cluster `C`, serving as the hyperellipsoid origin. -/
noncomputable def clusterOrigin {ι : Type*} {D : ℕ}
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) : EuclideanSpace ℝ (Fin D) :=
  C.centroid ℝ samples
lemma clusterOrigin_def {ι : Type*} {D : ℕ}
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    clusterOrigin samples C = C.centroid ℝ samples := rfl

@[simp] theorem clusterOrigin_singleton {ι : Type*} {D : ℕ} (samples : ι → EuclideanSpace ℝ (Fin D))
    (s₀ : ι) : clusterOrigin samples ({s₀} : Finset ι) = samples s₀ := by
  rw [clusterOrigin_def, Finset.centroid_singleton]

/-- On any nonempty finite cluster `C`, `clusterOrigin samples C` equals the sample mean
`(|C| : ℝ)⁻¹ • ∑ s ∈ C, samples s`. -/
theorem clusterOrigin_eq_inv_card_smul_sum {ι : Type*} {D : ℕ}
    (samples : ι → EuclideanSpace ℝ (Fin D)) {C : Finset ι} (hC : C.Nonempty) :
    clusterOrigin samples C = (C.card : ℝ)⁻¹ • ∑ s ∈ C, samples s := by
  have h := C.centroid_vsub_eq_smul_sum_vsub ℝ (p := samples) hC 0
  simpa only [clusterOrigin_def, vsub_eq_sub, sub_zero] using h

/-- For any nonempty finite cluster `C`, displacements `samples s - clusterOrigin` sum to zero. -/
theorem sum_sub_clusterOrigin {ι : Type*} {D : ℕ} (samples : ι → EuclideanSpace ℝ (Fin D))
    {C : Finset ι} (hC : C.Nonempty) :
    ∑ s ∈ C, (samples s - clusterOrigin samples C) = 0 := by
  rw [clusterOrigin_def]; exact C.sum_sub_centroid ℝ hC samples

/-- **Pythagorean decomposition around `clusterOrigin`.** On any nonempty cluster `C`, the WCSS
around `z` splits into the WCSS around `clusterOrigin samples C` plus `|C| * ‖c - z‖ ^ 2`. -/
theorem clusterWCSS_eq_clusterOrigin_add {ι : Type*} {D : ℕ}
    (samples : ι → EuclideanSpace ℝ (Fin D)) {C : Finset ι} (hC : C.Nonempty)
    (z : EuclideanSpace ℝ (Fin D)) :
    clusterWCSS C samples z =
      clusterWCSS C samples (clusterOrigin samples C) +
        (C.card : ℝ) * ‖clusterOrigin samples C - z‖ ^ 2 := by
  rw [clusterOrigin_def]; exact clusterWCSS_eq_centroid_add hC samples z

/-- **Optimality of `clusterOrigin`.** For every finite cluster `C`, `clusterOrigin samples C`
minimizes `clusterWCSS C samples z` over all `z ∈ ℝ^D`. -/
theorem clusterWCSS_clusterOrigin_le {ι : Type*} {D : ℕ} (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) (z : EuclideanSpace ℝ (Fin D)) :
    clusterWCSS C samples (clusterOrigin samples C) ≤ clusterWCSS C samples z := by
  rw [clusterOrigin_def]; exact clusterWCSS_centroid_le C samples z

/-- On any nonempty cluster `C`, `clusterOrigin samples C` is the unique minimizer of
`clusterWCSS C samples`. -/
theorem clusterWCSS_eq_clusterOrigin_iff {ι : Type*} {D : ℕ}
    (samples : ι → EuclideanSpace ℝ (Fin D)) {C : Finset ι} (hC : C.Nonempty)
    (z : EuclideanSpace ℝ (Fin D)) :
    clusterWCSS C samples z = clusterWCSS C samples (clusterOrigin samples C) ↔
      z = clusterOrigin samples C := by
  rw [clusterOrigin_def]; exact clusterWCSS_eq_centroid_iff hC samples z

/-- Replacing arbitrary centers `μ` with `clusterOrigin` never increases `partitionWCSS`. -/
theorem partitionWCSS_clusterOrigin_le {ι α : Type*} {D : ℕ} (labels : Finset α)
    (clusters : α → Finset ι) (samples : ι → EuclideanSpace ℝ (Fin D))
    (μ : α → EuclideanSpace ℝ (Fin D)) :
    partitionWCSS labels clusters samples (fun k ↦ clusterOrigin samples (clusters k)) ≤
      partitionWCSS labels clusters samples μ := by
  simp_rw [clusterOrigin_def]; exact partitionWCSS_centroid_le labels clusters samples μ

/-- One-step Lloyd reassignment and `clusterOrigin` update monotonically decreases `partitionWCSS`
across `Fin N_init` and `Fin K`. -/
theorem partitionWCSS_lloydStep_clusterOrigin_le {N_init K D : ℕ}
    {clusters : Fin K → Finset (Fin N_init)}
    (hpart : IsClusterPartition (Finset.univ : Finset (Fin N_init))
      (Finset.univ : Finset (Fin K)) clusters)
    (assign : Fin N_init → Fin K) (samples : Fin N_init → EuclideanSpace ℝ (Fin D))
    (μ : Fin K → EuclideanSpace ℝ (Fin D))
    (hvor : ∀ s : Fin N_init, ∀ k : Fin K, ‖samples s - μ (assign s)‖ ≤ ‖samples s - μ k‖) :
    partitionWCSS Finset.univ (voronoiCluster Finset.univ assign) samples
      (fun k ↦ clusterOrigin samples (voronoiCluster Finset.univ assign k)) ≤
      partitionWCSS Finset.univ clusters samples μ := by
  simp_rw [clusterOrigin_def]
  exact partitionWCSS_lloydStep_le hpart (fun _ _ ↦ Finset.mem_univ _) samples μ
    fun s _ k _ ↦ hvor s k

end FinalClustersAndOrigins

/-! ### 3. Empirical Cluster Covariance and Spectral PCA Decomposition -/

section EmpiricalCovarianceAndPCA

variable {ι : Type*} {D : ℕ}

/-- Empirical $D \times D$ covariance matrix
$\Sigma_C = |C|^{-1} \sum_{s \in C} (\mathbf{x}_s - \mathbf{c})(\mathbf{x}_s - \mathbf{c})^\top$
around `clusterOrigin samples C` (evaluating to `0` when `C` is empty or a singleton). -/
noncomputable def clusterCovMatrix (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    Matrix (Fin D) (Fin D) ℝ :=
  (C.card : ℝ)⁻¹ • ∑ s ∈ C,
    Matrix.vecMulVec (samples s - clusterOrigin samples C).ofLp
      (samples s - clusterOrigin samples C).ofLp
lemma clusterCovMatrix_def (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    clusterCovMatrix samples C =
      (C.card : ℝ)⁻¹ • ∑ s ∈ C,
        Matrix.vecMulVec (samples s - clusterOrigin samples C).ofLp
          (samples s - clusterOrigin samples C).ofLp := rfl
lemma clusterCovMatrix_apply (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    (i j : Fin D) :
    clusterCovMatrix samples C i j =
      (C.card : ℝ)⁻¹ * ∑ s ∈ C,
        (samples s - clusterOrigin samples C).ofLp i *
          (samples s - clusterOrigin samples C).ofLp j := by
  simp [clusterCovMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp] theorem clusterCovMatrix_empty (samples : ι → EuclideanSpace ℝ (Fin D)) :
    clusterCovMatrix samples (∅ : Finset ι) = 0 := by rw [clusterCovMatrix_def]; simp

@[simp] theorem clusterCovMatrix_singleton (samples : ι → EuclideanSpace ℝ (Fin D)) (s₀ : ι) :
    clusterCovMatrix samples ({s₀} : Finset ι) = 0 := by
  rw [clusterCovMatrix_def, Finset.card_singleton, Finset.sum_singleton, clusterOrigin_singleton,
    sub_self]
  simp

/-- `clusterCovMatrix samples C` is positive semidefinite. -/
theorem posSemidef_clusterCovMatrix (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    (clusterCovMatrix samples C).PosSemidef := by
  rw [clusterCovMatrix_def]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum C fun s _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg C.card))
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (samples s - clusterOrigin samples C).ofLp

/-- `clusterCovMatrix samples C` is Hermitian over `ℝ`. -/
theorem isHermitian_clusterCovMatrix (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    (clusterCovMatrix samples C).IsHermitian :=
  (posSemidef_clusterCovMatrix samples C).isHermitian

/-- `clusterCovMatrix samples C` is symmetric. -/
theorem isSymm_clusterCovMatrix (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    (clusterCovMatrix samples C).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_clusterCovMatrix samples C)

/-- **Trace–WCSS identity.** `(clusterCovMatrix samples C).trace` equals
`(|C| : ℝ)⁻¹ * ∑ s ∈ C, ‖samples s - clusterOrigin samples C‖ ^ 2`. -/
theorem trace_clusterCovMatrix (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    (clusterCovMatrix samples C).trace =
      (C.card : ℝ)⁻¹ * ∑ s ∈ C, ‖samples s - clusterOrigin samples C‖ ^ 2 := by
  rw [clusterCovMatrix_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sq]

/-- Reformulation of `trace_clusterCovMatrix` in terms of `ProbabilityTheory.clusterWCSS`. -/
theorem trace_clusterCovMatrix_eq_inv_card_mul_clusterWCSS
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    (clusterCovMatrix samples C).trace =
      (C.card : ℝ)⁻¹ * clusterWCSS C samples (clusterOrigin samples C) := by
  rw [trace_clusterCovMatrix, clusterWCSS_apply]

/-- Orthogonal PCA rotation matrix $\mathbf{P}$ whose columns form an orthonormal eigenbasis of
`clusterCovMatrix samples C`. -/
noncomputable def pcaRotationMatrix (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    Matrix (Fin D) (Fin D) ℝ :=
  ((isHermitian_clusterCovMatrix samples C).eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
lemma pcaRotationMatrix_def (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    pcaRotationMatrix samples C =
      ((isHermitian_clusterCovMatrix samples C).eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) :=
  rfl

/-- Principal component variances $\mathrm{Var}_{i,k}$ given by the eigenvalues of
`clusterCovMatrix samples C`. -/
noncomputable def pcaVariances (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    Fin D → ℝ :=
  (isHermitian_clusterCovMatrix samples C).eigenvalues
lemma pcaVariances_def (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    pcaVariances samples C = (isHermitian_clusterCovMatrix samples C).eigenvalues := rfl

@[simp] theorem pcaVariances_empty (samples : ι → EuclideanSpace ℝ (Fin D)) :
    pcaVariances samples (∅ : Finset ι) = 0 := by
  rw [pcaVariances_def, (isHermitian_clusterCovMatrix samples ∅).eigenvalues_eq_zero_iff,
    clusterCovMatrix_empty]

@[simp] theorem pcaVariances_singleton (samples : ι → EuclideanSpace ℝ (Fin D)) (s₀ : ι) :
    pcaVariances samples ({s₀} : Finset ι) = 0 := by
  rw [pcaVariances_def, (isHermitian_clusterCovMatrix samples {s₀}).eigenvalues_eq_zero_iff,
    clusterCovMatrix_singleton]

/-- `pcaRotationMatrix samples C` belongs to `Matrix.orthogonalGroup (Fin D) ℝ`. -/
theorem pcaRotationMatrix_mem_orthogonalGroup (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) :
    pcaRotationMatrix samples C ∈ Matrix.orthogonalGroup (Fin D) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, pcaRotationMatrix_def]
  have h := Unitary.coe_mul_star_self (isHermitian_clusterCovMatrix samples C).eigenvectorUnitary
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Right-orthogonality identity `P * Pᵀ = 1` for `pcaRotationMatrix`. -/
theorem pcaRotationMatrix_mul_transpose (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    pcaRotationMatrix samples C * (pcaRotationMatrix samples C).transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp (pcaRotationMatrix_mem_orthogonalGroup samples C)

/-- Left-orthogonality identity `Pᵀ * P = 1` for `pcaRotationMatrix`. -/
theorem transpose_mul_pcaRotationMatrix (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    (pcaRotationMatrix samples C).transpose * pcaRotationMatrix samples C = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).mp (pcaRotationMatrix_mem_orthogonalGroup samples C)

/-- Every PCA variance `pcaVariances samples C i` is nonnegative. -/
theorem pcaVariances_nonneg (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) (i : Fin D) :
    0 ≤ pcaVariances samples C i := by
  rw [pcaVariances_def]; exact (posSemidef_clusterCovMatrix samples C).eigenvalues_nonneg i

/-- **PCA spectral factorization.** `clusterCovMatrix = P * diag(pcaVariances) * Pᵀ`. -/
theorem clusterCovMatrix_eq_pca (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    clusterCovMatrix samples C =
      pcaRotationMatrix samples C * Matrix.diagonal (pcaVariances samples C) *
        (pcaRotationMatrix samples C).transpose := by
  have hspec := (isHermitian_clusterCovMatrix samples C).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa only [pcaRotationMatrix_def, pcaVariances_def, RCLike.ofReal_real_eq_id, Function.id_comp,
    Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

/-- Rotating `clusterCovMatrix samples C` into the PCA eigenbasis yields
`Matrix.diagonal (pcaVariances samples C)`. -/
theorem transpose_pcaRotationMatrix_mul_clusterCovMatrix_mul
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    (pcaRotationMatrix samples C).transpose * clusterCovMatrix samples C *
      pcaRotationMatrix samples C = Matrix.diagonal (pcaVariances samples C) := by
  calc
    (pcaRotationMatrix samples C).transpose * clusterCovMatrix samples C *
        pcaRotationMatrix samples C
        = ((pcaRotationMatrix samples C).transpose * pcaRotationMatrix samples C) *
            Matrix.diagonal (pcaVariances samples C) *
            ((pcaRotationMatrix samples C).transpose * pcaRotationMatrix samples C) := by
          conv_lhs => rw [clusterCovMatrix_eq_pca]
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (pcaVariances samples C) := by
          rw [transpose_mul_pcaRotationMatrix, Matrix.one_mul, Matrix.mul_one]

/-- The sum of PCA variances equals `(clusterCovMatrix samples C).trace`. -/
theorem sum_pcaVariances_eq_trace (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    ∑ i : Fin D, pcaVariances samples C i = (clusterCovMatrix samples C).trace := by
  simpa only [pcaVariances_def, RCLike.ofReal_real_eq_id, id_eq] using
    (isHermitian_clusterCovMatrix samples C).trace_eq_sum_eigenvalues.symm

/-- The sum of PCA variances equals `(|C| : ℝ)⁻¹ * clusterWCSS C samples (clusterOrigin samples C)`.
-/
theorem sum_pcaVariances_eq_inv_card_mul_clusterWCSS
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    ∑ i : Fin D, pcaVariances samples C i =
      (C.card : ℝ)⁻¹ * clusterWCSS C samples (clusterOrigin samples C) := by
  rw [sum_pcaVariances_eq_trace, trace_clusterCovMatrix_eq_inv_card_mul_clusterWCSS]

/-- The product of PCA variances equals `(clusterCovMatrix samples C).det`. -/
theorem prod_pcaVariances_eq_det (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) :
    ∏ i : Fin D, pcaVariances samples C i = (clusterCovMatrix samples C).det := by
  simpa only [pcaVariances_def, RCLike.ofReal_real_eq_id, id_eq] using
    (isHermitian_clusterCovMatrix samples C).det_eq_prod_eigenvalues.symm

end EmpiricalCovarianceAndPCA

/-! ### 4. Regularized Semi-Axis Lengths and Positive-Definite Regularized Covariance -/

section RegularizedSemiAxes

/-- Regularized semi-axis length $\sigma = \sqrt{\mathrm{var} + \epsilon}$ adding $\epsilon > 0$ for
numerical stability under zero or rank-deficient variance. -/
noncomputable def semiAxisLength (var ε : ℝ) : ℝ := Real.sqrt (var + ε)
lemma semiAxisLength_def (var ε : ℝ) : semiAxisLength var ε = Real.sqrt (var + ε) := rfl

/-- `semiAxisLength var ε` is always nonnegative. -/
theorem semiAxisLength_nonneg (var ε : ℝ) : 0 ≤ semiAxisLength var ε := Real.sqrt_nonneg (var + ε)

/-- For `0 ≤ var` and `0 < ε`, `semiAxisLength var ε` is strictly positive. -/
theorem semiAxisLength_pos {var ε : ℝ} (hvar : 0 ≤ var) (hε : 0 < ε) :
    0 < semiAxisLength var ε := by
  rw [semiAxisLength_def]; exact Real.sqrt_pos.mpr (by linarith)

/-- For `0 ≤ var` and `0 ≤ ε`, `Real.sqrt ε ≤ semiAxisLength var ε`. -/
theorem sqrt_le_semiAxisLength {var ε : ℝ} (hvar : 0 ≤ var) (hε : 0 ≤ ε) :
    Real.sqrt ε ≤ semiAxisLength var ε := by
  rw [semiAxisLength_def, Real.le_sqrt (Real.sqrt_nonneg ε) (add_nonneg hvar hε), Real.sq_sqrt hε]
  linarith

/-- For `0 ≤ var` and `0 ≤ ε`, `Real.sqrt var ≤ semiAxisLength var ε`. -/
theorem sqrt_var_le_semiAxisLength {var ε : ℝ} (hvar : 0 ≤ var) (hε : 0 ≤ ε) :
    Real.sqrt var ≤ semiAxisLength var ε := by
  rw [semiAxisLength_def, Real.le_sqrt (Real.sqrt_nonneg var) (add_nonneg hvar hε),
    Real.sq_sqrt hvar]
  linarith

@[simp] theorem sq_semiAxisLength {var ε : ℝ} (h : 0 ≤ var + ε) :
    semiAxisLength var ε ^ 2 = var + ε := by rw [semiAxisLength_def, Real.sq_sqrt h]

variable {ι : Type*} {D : ℕ}

/-- Regularized semi-axis vector $\sigma_{i,k} = \sqrt{\mathrm{Var}_{i,k} + \epsilon}$ of cluster
`C` across principal components `i : Fin D`. -/
noncomputable def clusterSemiAxes (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    (ε : ℝ) (i : Fin D) : ℝ :=
  semiAxisLength (pcaVariances samples C i) ε
lemma clusterSemiAxes_def (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) (ε : ℝ)
    (i : Fin D) :
    clusterSemiAxes samples C ε i = semiAxisLength (pcaVariances samples C i) ε := rfl

@[simp] theorem sq_clusterSemiAxes (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε : ℝ}
    (hε : 0 ≤ ε) (i : Fin D) :
    clusterSemiAxes samples C ε i ^ 2 = pcaVariances samples C i + ε :=
  sq_semiAxisLength (add_nonneg (pcaVariances_nonneg samples C i) hε)

/-- On an empty cluster, every regularized semi-axis equals $\sqrt{\epsilon}$. -/
@[simp] theorem clusterSemiAxes_empty (samples : ι → EuclideanSpace ℝ (Fin D)) (ε : ℝ) (i : Fin D) :
    clusterSemiAxes samples (∅ : Finset ι) ε i = Real.sqrt ε := by
  rw [clusterSemiAxes_def, pcaVariances_empty, Pi.zero_apply, semiAxisLength_def, zero_add]

/-- On a singleton cluster (zero variance), every regularized semi-axis equals $\sqrt{\epsilon}$. -/
@[simp] theorem clusterSemiAxes_singleton (samples : ι → EuclideanSpace ℝ (Fin D)) (s₀ : ι) (ε : ℝ)
    (i : Fin D) :
    clusterSemiAxes samples ({s₀} : Finset ι) ε i = Real.sqrt ε := by
  rw [clusterSemiAxes_def, pcaVariances_singleton, Pi.zero_apply, semiAxisLength_def, zero_add]

/-- **Unconditional semi-axis positivity.** Whenever `0 < ε`, `0 < clusterSemiAxes samples C ε i`
holds for any finite cluster `C` (including empty, singleton, or collinear clusters). -/
theorem clusterSemiAxes_pos (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε : ℝ}
    (hε : 0 < ε) (i : Fin D) : 0 < clusterSemiAxes samples C ε i :=
  semiAxisLength_pos (pcaVariances_nonneg samples C i) hε

/-- Whenever `0 ≤ ε`, every regularized semi-axis is bounded below by `Real.sqrt ε`. -/
theorem sqrt_eps_le_clusterSemiAxes (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin D) : Real.sqrt ε ≤ clusterSemiAxes samples C ε i :=
  sqrt_le_semiAxisLength (pcaVariances_nonneg samples C i) hε

/-- Whenever `0 ≤ ε`, every regularized semi-axis dominates `Real.sqrt (pcaVariances samples C i)`.
-/
theorem sqrt_pcaVariances_le_clusterSemiAxes (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) (i : Fin D) :
    Real.sqrt (pcaVariances samples C i) ≤ clusterSemiAxes samples C ε i :=
  sqrt_var_le_semiAxisLength (pcaVariances_nonneg samples C i) hε

/-- **Regularized covariance spectral identity.** For `0 ≤ ε`,
`P * diag(clusterSemiAxes) ^ 2 * Pᵀ = clusterCovMatrix samples C + ε • 1`. -/
theorem pcaRotationMatrix_mul_diagonal_clusterSemiAxes_sq_mul_transpose
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    pcaRotationMatrix samples C * (Matrix.diagonal (clusterSemiAxes samples C ε)) ^ 2 *
        (pcaRotationMatrix samples C).transpose =
      clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ) := by
  have hdiag : (Matrix.diagonal (clusterSemiAxes samples C ε)) ^ 2 =
      Matrix.diagonal (pcaVariances samples C) + ε • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    ext i j; rw [Matrix.diagonal_pow]
    by_cases hij : i = j
    · subst hij; simp [sq_clusterSemiAxes samples C hε]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, ← clusterCovMatrix_eq_pca]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, pcaRotationMatrix_mul_transpose]

/-- **Positive definiteness of regularized covariance.** For `0 < ε`,
`clusterCovMatrix samples C + ε • 1` is strictly positive definite regardless of cluster rank. -/
theorem posDef_clusterCovMatrix_add_smul_one (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    (clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_clusterCovMatrix samples C) (Matrix.PosDef.one.smul hε)

/-- Determinant identity `(clusterCovMatrix samples C + ε • 1).det = ∏ i, (Var_i + ε)`. -/
theorem det_clusterCovMatrix_add_smul_one_eq_prod (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    (clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ)).det =
      ∏ i : Fin D, (pcaVariances samples C i + ε) := by
  rw [← pcaRotationMatrix_mul_diagonal_clusterSemiAxes_sq_mul_transpose samples C hε,
    Matrix.mul_assoc, Matrix.det_mul_comm, Matrix.mul_assoc,
    transpose_mul_pcaRotationMatrix, Matrix.mul_one, Matrix.diagonal_pow, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun i _ ↦ sq_clusterSemiAxes samples C hε i

private lemma inv_eq_of_orthogonal_diagonal_sq {M P : Matrix (Fin D) (Fin D) ℝ} {σ : Fin D → ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ : ∀ i, 0 < σ i)
    (hM : P * (Matrix.diagonal σ) ^ 2 * P.transpose = M) :
    M⁻¹ = P * Matrix.diagonal (fun i ↦ (σ i ^ 2)⁻¹) * P.transpose := by
  have hPtP : P.transpose * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).mp hP
  have hPPt : P * P.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hP
  apply Matrix.inv_eq_right_inv
  rw [← hM, Matrix.diagonal_pow]
  calc
    (P * Matrix.diagonal (σ ^ 2) * P.transpose) *
        (P * Matrix.diagonal (fun i ↦ (σ i ^ 2)⁻¹) * P.transpose)
        = P * (Matrix.diagonal (σ ^ 2) * (P.transpose * P) *
            Matrix.diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * P.transpose := by
          simp only [Matrix.mul_assoc]
    _ = P * 1 * P.transpose := by
          rw [hPtP, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have h1 : (fun i : Fin D ↦ (σ ^ 2) i * (σ i ^ 2)⁻¹) = fun _ ↦ 1 := by
            funext i; exact mul_inv_cancel₀ (pow_ne_zero 2 (hσ i).ne')
          rw [h1, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hPPt]

/-- For `0 < ε`, `(clusterCovMatrix samples C + ε • 1)⁻¹ = P * diag((σ_i ^ 2)⁻¹) * Pᵀ`. -/
theorem inv_clusterCovMatrix_add_smul_one (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    {ε : ℝ} (hε : 0 < ε) :
    (clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ =
      pcaRotationMatrix samples C *
        Matrix.diagonal (fun i ↦ (clusterSemiAxes samples C ε i ^ 2)⁻¹) *
        (pcaRotationMatrix samples C).transpose :=
  inv_eq_of_orthogonal_diagonal_sq (pcaRotationMatrix_mem_orthogonalGroup samples C)
    (clusterSemiAxes_pos samples C hε)
    (pcaRotationMatrix_mul_diagonal_clusterSemiAxes_sq_mul_transpose samples C hε.le)

end RegularizedSemiAxes

/-! ### 5. End-to-End Bridge from Cluster PCA to `HyperellipsoidSampling` -/

section PCAHyperellipsoidBridge

variable {ι : Type*} {D : ℕ}

/-- Open PCA cluster hyperellipsoid generated from empirical `clusterSemiAxes`,
`pcaRotationMatrix`, `clusterOrigin`, and radial scaling `lam`. -/
noncomputable def pcaOpenHyperellipsoid (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    (ε lam : ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  openHyperellipsoid (clusterSemiAxes samples C ε) (pcaRotationMatrix samples C)
    (clusterOrigin samples C) lam
lemma pcaOpenHyperellipsoid_def (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    (ε lam : ℝ) :
    pcaOpenHyperellipsoid samples C ε lam =
      openHyperellipsoid (clusterSemiAxes samples C ε) (pcaRotationMatrix samples C)
        (clusterOrigin samples C) lam := rfl

/-- Closed PCA cluster hyperellipsoid generated from empirical `clusterSemiAxes`,
`pcaRotationMatrix`, `clusterOrigin`, and radial scaling `lam`. -/
noncomputable def pcaClosedHyperellipsoid (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    (ε lam : ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  closedHyperellipsoid (clusterSemiAxes samples C ε) (pcaRotationMatrix samples C)
    (clusterOrigin samples C) lam
lemma pcaClosedHyperellipsoid_def (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    (ε lam : ℝ) :
    pcaClosedHyperellipsoid samples C ε lam =
      closedHyperellipsoid (clusterSemiAxes samples C ε) (pcaRotationMatrix samples C)
        (clusterOrigin samples C) lam := rfl

/-- `pcaOpenHyperellipsoid` is contained in `pcaClosedHyperellipsoid`. -/
theorem pcaOpenHyperellipsoid_subset_pcaClosedHyperellipsoid
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) (ε lam : ℝ) :
    pcaOpenHyperellipsoid samples C ε lam ⊆ pcaClosedHyperellipsoid samples C ε lam :=
  openHyperellipsoid_subset_closedHyperellipsoid _ _ _ _

/-- For `0 < lam`, `clusterOrigin samples C` lies inside `pcaOpenHyperellipsoid samples C ε lam`. -/
theorem clusterOrigin_mem_pcaOpenHyperellipsoid (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) (ε : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    clusterOrigin samples C ∈ pcaOpenHyperellipsoid samples C ε lam := by
  rw [pcaOpenHyperellipsoid_def, openHyperellipsoid_def]
  exact ⟨0, mem_ball_self hlam, hyperellipsoidMap_zero _ _ _⟩

/-- For `0 < ε`, `pcaOpenHyperellipsoid samples C ε lam` is Borel measurable. -/
theorem measurableSet_pcaOpenHyperellipsoid (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε : ℝ} (hε : 0 < ε) (lam : ℝ) :
    MeasurableSet (pcaOpenHyperellipsoid samples C ε lam) :=
  measurableSet_openHyperellipsoid (pcaRotationMatrix_mem_orthogonalGroup samples C)
    (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) lam

/-- **Affine ellipsoid theorem for PCA clusters.** For `0 < ε` and `0 < lam`,
`pcaClosedHyperellipsoid samples C ε lam` is an affine ellipsoid (`Convex.IsEllipsoid`). -/
theorem isEllipsoid_pcaClosedHyperellipsoid (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    Convex.IsEllipsoid (pcaClosedHyperellipsoid samples C ε lam) := by
  rw [pcaClosedHyperellipsoid_def]
  exact isEllipsoid_closedHyperellipsoid (pcaRotationMatrix_mem_orthogonalGroup samples C)
    (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) hlam

private lemma quadForm_inv_eq_sum_sq {M P : Matrix (Fin D) (Fin D) ℝ} {σ : Fin D → ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ : ∀ i, 0 < σ i)
    (hM : P * (Matrix.diagonal σ) ^ 2 * P.transpose = M) (v : Fin D → ℝ) :
    v ⬝ᵥ (M⁻¹ *ᵥ v) = ∑ i : Fin D, ((P.transpose *ᵥ v) i / σ i) ^ 2 := by
  rw [inv_eq_of_orthogonal_diagonal_sq hP hσ hM, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [(hσ i).ne']

/-- **Regularized Mahalanobis quadratic-form identity.** For `0 < ε`, the standardized PCA sum of
squares equals `(x - c)ᵀ (clusterCovMatrix + ε • 1)⁻¹ (x - c)`. -/
theorem mahalanobisForm_eq_sum_sq (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε : ℝ}
    (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin D)) :
    (x - clusterOrigin samples C).ofLp ⬝ᵥ
      ((clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ
        (x - clusterOrigin samples C).ofLp) =
      ∑ i : Fin D, (((pcaRotationMatrix samples C).transpose *ᵥ
        (x - clusterOrigin samples C).ofLp) i / clusterSemiAxes samples C ε i) ^ 2 :=
  quadForm_inv_eq_sum_sq (pcaRotationMatrix_mem_orthogonalGroup samples C)
    (clusterSemiAxes_pos samples C hε)
    (pcaRotationMatrix_mul_diagonal_clusterSemiAxes_sq_mul_transpose samples C hε.le) _

/-- **Basis-free Mahalanobis characterization of `pcaOpenHyperellipsoid`.** For `0 < ε` and
`0 < lam`, `x ∈ pcaOpenHyperellipsoid samples C ε lam` holds iff its regularized Mahalanobis
squared distance from `clusterOrigin samples C` is strictly less than `lam ^ 2`. -/
theorem mem_pcaOpenHyperellipsoid_iff_mahalanobis (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ pcaOpenHyperellipsoid samples C ε lam ↔
      (x - clusterOrigin samples C).ofLp ⬝ᵥ
        ((clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ
          (x - clusterOrigin samples C).ofLp) < lam ^ 2 := by
  rw [pcaOpenHyperellipsoid_def,
    mem_openHyperellipsoid_iff (pcaRotationMatrix_mem_orthogonalGroup samples C)
      (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) hlam,
    mahalanobisForm_eq_sum_sq samples C hε x]

/-- **Basis-free Mahalanobis characterization of `pcaClosedHyperellipsoid`.** For `0 < ε` and
`0 < lam`, `x ∈ pcaClosedHyperellipsoid samples C ε lam` holds iff its regularized Mahalanobis
squared distance from `clusterOrigin samples C` is at most `lam ^ 2`. -/
theorem mem_pcaClosedHyperellipsoid_iff_mahalanobis (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ pcaClosedHyperellipsoid samples C ε lam ↔
      (x - clusterOrigin samples C).ofLp ⬝ᵥ
        ((clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ *ᵥ
          (x - clusterOrigin samples C).ofLp) ≤ lam ^ 2 := by
  rw [pcaClosedHyperellipsoid_def,
    mem_closedHyperellipsoid_iff (pcaRotationMatrix_mem_orthogonalGroup samples C)
      (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) hlam,
    mahalanobisForm_eq_sum_sq samples C hε x]

/-- **Canonical eigenbasis invariance.** Any orthogonal `P'` and positive `σ'` factoring
`P' * diag(σ') ^ 2 * P'ᵀ = clusterCovMatrix samples C + ε • 1` define the exact same open
hyperellipsoid as `pcaOpenHyperellipsoid samples C ε lam`. -/
theorem openHyperellipsoid_eq_pcaOpenHyperellipsoid_of_factorization
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) {σ' : Fin D → ℝ} {P' : Matrix (Fin D) (Fin D) ℝ}
    (hP' : P' ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ' : ∀ i, 0 < σ' i)
    (hfac : P' * (Matrix.diagonal σ') ^ 2 * P'.transpose =
      clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ)) :
    openHyperellipsoid σ' P' (clusterOrigin samples C) lam =
      pcaOpenHyperellipsoid samples C ε lam := by
  ext x
  rw [mem_openHyperellipsoid_iff hP' hσ' (clusterOrigin samples C) hlam,
    ← quadForm_inv_eq_sum_sq hP' hσ' hfac,
    mem_pcaOpenHyperellipsoid_iff_mahalanobis samples C hε hlam]

/-- **Lebesgue volume of `pcaOpenHyperellipsoid`.** For `0 < ε` and `0 < lam`, the real Lebesgue
volume equals `(lam ^ D * ∏ i, √(pcaVariances samples C i + ε)) * vol(B_D(0, 1))`. -/
theorem volume_real_pcaOpenHyperellipsoid (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    volume.real (pcaOpenHyperellipsoid samples C ε lam) =
      (lam ^ D * ∏ i : Fin D, Real.sqrt (pcaVariances samples C i + ε)) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [pcaOpenHyperellipsoid_def,
    volume_real_openHyperellipsoid (pcaRotationMatrix_mem_orthogonalGroup samples C)
      (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) hlam]
  rfl

/-- **Lebesgue volume of `pcaClosedHyperellipsoid`.** For `0 < ε` and `0 < lam`, the real Lebesgue
volume agrees with `volume_real_pcaOpenHyperellipsoid`. -/
theorem volume_real_pcaClosedHyperellipsoid (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    volume.real (pcaClosedHyperellipsoid samples C ε lam) =
      (lam ^ D * ∏ i : Fin D, Real.sqrt (pcaVariances samples C i + ε)) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [pcaClosedHyperellipsoid_def,
    volume_real_closedHyperellipsoid (pcaRotationMatrix_mem_orthogonalGroup samples C)
      (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) hlam]
  rfl

/-- **Determinant formula for `pcaOpenHyperellipsoid` volume.** For `0 < ε` and `0 < lam`, the
volume equals `(lam ^ D * √det(clusterCovMatrix + ε • 1)) * vol(B_D(0, 1))`. -/
theorem volume_real_pcaOpenHyperellipsoid_eq_sqrt_det (samples : ι → EuclideanSpace ℝ (Fin D))
    (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    volume.real (pcaOpenHyperellipsoid samples C ε lam) =
      (lam ^ D * Real.sqrt (clusterCovMatrix samples C + ε • (1 : Matrix (Fin D) (Fin D) ℝ)).det) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [volume_real_pcaOpenHyperellipsoid samples C hε hlam,
    det_clusterCovMatrix_add_smul_one_eq_prod samples C hε.le,
    Real.sqrt_prod _ fun i _ ↦ add_nonneg (pcaVariances_nonneg samples C i) hε.le]

/-- **End-to-end sphere-initialized PCA cluster uniformity.** For `D ≥ 1`, `0 < ε`, and `0 < lam`,
pushing `Unif([0, 1]) × Unif(S^{D - 1})` forward under `hdsClusterSample` yields
`volume[|pcaOpenHyperellipsoid samples C ε lam]`. -/
theorem map_hdsClusterSample_pca_eq_cond_volume [NeZero D]
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))).map
      (fun p ↦ hdsClusterSample (clusterSemiAxes samples C ε) (pcaRotationMatrix samples C)
        (clusterOrigin samples C) lam p.1 p.2) =
      volume[|pcaOpenHyperellipsoid samples C ε lam] := by
  rw [pcaOpenHyperellipsoid_def]
  exact map_hdsClusterSample_eq_cond_volume (pcaRotationMatrix_mem_orthogonalGroup samples C)
    (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) hlam

/-- **End-to-end Gaussian-initialized PCA cluster uniformity.** For `D ≥ 1`, `0 < ε`, and `0 < lam`,
pushing `(volume.restrict (Set.Icc 0 1)).prod (stdGaussian (EuclideanSpace ℝ (Fin D)))` forward
under `hdsGaussianSample` yields `volume[|pcaOpenHyperellipsoid samples C ε lam]`. -/
theorem map_hdsGaussianSample_pca_eq_cond_volume [NeZero D]
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin D)))).map
      (fun p ↦ hdsGaussianSample (clusterSemiAxes samples C ε) (pcaRotationMatrix samples C)
        (clusterOrigin samples C) lam p.1 p.2) =
      volume[|pcaOpenHyperellipsoid samples C ε lam] := by
  rw [pcaOpenHyperellipsoid_def]
  exact map_hdsGaussianSample_eq_cond_volume (pcaRotationMatrix_mem_orthogonalGroup samples C)
    (clusterSemiAxes_pos samples C hε) (clusterOrigin samples C) hlam

/-- **Default-scale HDS PCA cluster uniformity.** For `1 ≤ D < 2 ^ 55` and `0 < ε`, using
`lam = hdsRadialScale D defaultConfidenceLevel` yields uniform Lebesgue sampling conditioned on
`pcaOpenHyperellipsoid`. -/
theorem map_hdsGaussianSample_pca_defaultScale_eq_cond_volume [NeZero D] (hD : D < 2 ^ 55)
    (samples : ι → EuclideanSpace ℝ (Fin D)) (C : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin D)))).map
      (fun p ↦ hdsGaussianSample (clusterSemiAxes samples C ε) (pcaRotationMatrix samples C)
        (clusterOrigin samples C) (hdsRadialScale D defaultConfidenceLevel) p.1 p.2) =
      volume[|pcaOpenHyperellipsoid samples C ε (hdsRadialScale D defaultConfidenceLevel)] :=
  map_hdsGaussianSample_pca_eq_cond_volume samples C hε
    (hdsRadialScale_defaultConfidenceLevel_pos hD)

end PCAHyperellipsoidBridge

/-! ### 6. Concrete Non-Degenerate $2D$ Anisotropic Cluster Benchmark -/

section AnisotropicClusterBenchmark

/-- Concrete four-point tilted anisotropic sample family in `EuclideanSpace ℝ (Fin 2)` inside
`[0, 1]^2`: `q_0 = (3/4, 3/4)`, `q_1 = (1/4, 1/4)`, `q_2 = (3/8, 5/8)`, `q_3 = (5/8, 3/8)`. -/
noncomputable def anisotropicBenchmarkSamples : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[3 / 4, 3 / 4]
  | 1 => !₂[1 / 4, 1 / 4]
  | 2 => !₂[3 / 8, 5 / 8]
  | 3 => !₂[5 / 8, 3 / 8]

/-- Every point of `anisotropicBenchmarkSamples` lies inside `unitClosedCube 2`. -/
theorem anisotropicBenchmarkSamples_mem_unitClosedCube (s : Fin 4) :
    (anisotropicBenchmarkSamples s).ofLp ∈ unitClosedCube 2 := by
  rw [mem_unitClosedCube]
  intro i
  fin_cases s <;> fin_cases i <;>
    simp [anisotropicBenchmarkSamples, Set.mem_Icc] <;> norm_num

/-- Explicit evaluation of `clusterOrigin` on `anisotropicBenchmarkSamples`: `(1/2, 1/2)`. -/
theorem clusterOrigin_anisotropicBenchmark :
    clusterOrigin anisotropicBenchmarkSamples Finset.univ = !₂[1 / 2, 1 / 2] := by
  rw [clusterOrigin_eq_inv_card_smul_sum anisotropicBenchmarkSamples Finset.univ_nonempty]
  ext i
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_four]
  fin_cases i <;> simp [anisotropicBenchmarkSamples] <;> norm_num

/-- Explicit evaluation of `clusterCovMatrix` on `anisotropicBenchmarkSamples`:
`[[5/128, 3/128], [3/128, 5/128]]`. -/
theorem clusterCovMatrix_anisotropicBenchmark :
    clusterCovMatrix anisotropicBenchmarkSamples Finset.univ =
      Matrix.of ![![5 / 128, 3 / 128], ![3 / 128, 5 / 128]] := by
  ext i j
  rw [clusterCovMatrix_apply, clusterOrigin_anisotropicBenchmark, Finset.card_univ,
    Fintype.card_fin, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [anisotropicBenchmarkSamples] <;> norm_num

/-- The trace of `clusterCovMatrix anisotropicBenchmarkSamples Finset.univ` equals `5 / 64`. -/
theorem trace_clusterCovMatrix_anisotropicBenchmark :
    (clusterCovMatrix anisotropicBenchmarkSamples Finset.univ).trace = 5 / 64 := by
  rw [clusterCovMatrix_anisotropicBenchmark, Matrix.trace_fin_two]; norm_num

/-- The determinant of `clusterCovMatrix anisotropicBenchmarkSamples Finset.univ` equals `1 / 1024`.
-/
theorem det_clusterCovMatrix_anisotropicBenchmark :
    (clusterCovMatrix anisotropicBenchmarkSamples Finset.univ).det = 1 / 1024 := by
  rw [clusterCovMatrix_anisotropicBenchmark, Matrix.det_fin_two]; norm_num

/-- Explicit evaluation of `pcaVariances` on `anisotropicBenchmarkSamples`: the two eigenvalues are
`1 / 16` and `1 / 64`. -/
theorem pcaVariances_anisotropicBenchmark :
    (pcaVariances anisotropicBenchmarkSamples Finset.univ 0 = 1 / 16 ∧
      pcaVariances anisotropicBenchmarkSamples Finset.univ 1 = 1 / 64) ∨
    (pcaVariances anisotropicBenchmarkSamples Finset.univ 0 = 1 / 64 ∧
      pcaVariances anisotropicBenchmarkSamples Finset.univ 1 = 1 / 16) := by
  set v := pcaVariances anisotropicBenchmarkSamples Finset.univ
  have hsum : v 0 + v 1 = 5 / 64 := by
    have h := sum_pcaVariances_eq_trace anisotropicBenchmarkSamples Finset.univ
    rwa [Fin.sum_univ_two, trace_clusterCovMatrix_anisotropicBenchmark] at h
  have hprod : v 0 * v 1 = 1 / 1024 := by
    have h := prod_pcaVariances_eq_det anisotropicBenchmarkSamples Finset.univ
    rwa [Fin.prod_univ_two, det_clusterCovMatrix_anisotropicBenchmark] at h
  have hquad : (v 0 - 1 / 16) * (v 0 - 1 / 64) = 0 := by
    calc
      (v 0 - 1 / 16) * (v 0 - 1 / 64)
          = v 0 * (v 0 + v 1 - 5 / 64) - (v 0 * v 1 - 1 / 1024) := by ring
      _ = 0 := by rw [hsum, hprod]; norm_num
  rcases mul_eq_zero.mp hquad with h0 | h0
  · left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

/-- Explicit evaluation of `clusterSemiAxes` on `anisotropicBenchmarkSamples`: `√(1 / 16 + ε)` and
`√(1 / 64 + ε)`. -/
theorem clusterSemiAxes_anisotropicBenchmark (ε : ℝ) :
    (clusterSemiAxes anisotropicBenchmarkSamples Finset.univ ε 0 = Real.sqrt (1 / 16 + ε) ∧
      clusterSemiAxes anisotropicBenchmarkSamples Finset.univ ε 1 = Real.sqrt (1 / 64 + ε)) ∨
    (clusterSemiAxes anisotropicBenchmarkSamples Finset.univ ε 0 = Real.sqrt (1 / 64 + ε) ∧
      clusterSemiAxes anisotropicBenchmarkSamples Finset.univ ε 1 = Real.sqrt (1 / 16 + ε)) := by
  simp only [clusterSemiAxes_def, semiAxisLength_def]
  rcases pcaVariances_anisotropicBenchmark with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; rw [h0, h1]; exact ⟨rfl, rfl⟩
  · right; rw [h0, h1]; exact ⟨rfl, rfl⟩

/-- Strict anisotropy witness: for `0 ≤ ε`, the two semi-axes of `anisotropicBenchmarkSamples` are
distinct. -/
theorem clusterSemiAxes_anisotropicBenchmark_ne {ε : ℝ} (hε : 0 ≤ ε) :
    clusterSemiAxes anisotropicBenchmarkSamples Finset.univ ε 0 ≠
      clusterSemiAxes anisotropicBenchmarkSamples Finset.univ ε 1 := by
  have hne : Real.sqrt (1 / 16 + ε) ≠ Real.sqrt (1 / 64 + ε) := by
    intro heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at hsq
    linarith
  rcases clusterSemiAxes_anisotropicBenchmark ε with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact hne
  · rw [h0, h1]; exact hne.symm

/-- Exact semi-axis product on `anisotropicBenchmarkSamples`:
`∏ i, clusterSemiAxes ... ε i = √(1 / 16 + ε) * √(1 / 64 + ε)`. -/
theorem prod_clusterSemiAxes_anisotropicBenchmark (ε : ℝ) :
    ∏ i : Fin 2, clusterSemiAxes anisotropicBenchmarkSamples Finset.univ ε i =
      Real.sqrt (1 / 16 + ε) * Real.sqrt (1 / 64 + ε) := by
  rw [Fin.prod_univ_two]
  rcases clusterSemiAxes_anisotropicBenchmark ε with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1, mul_comm]

/-- At `ε = 3 / 50 > 0`, both regularized semi-axes of `anisotropicBenchmarkSamples` evaluate to
exact distinct rationals `7 / 20` and `11 / 40`, with product `77 / 800`. -/
theorem clusterSemiAxes_anisotropicBenchmark_three_fiftieths :
    ((clusterSemiAxes anisotropicBenchmarkSamples Finset.univ (3 / 50) 0 = 7 / 20 ∧
      clusterSemiAxes anisotropicBenchmarkSamples Finset.univ (3 / 50) 1 = 11 / 40) ∨
     (clusterSemiAxes anisotropicBenchmarkSamples Finset.univ (3 / 50) 0 = 11 / 40 ∧
      clusterSemiAxes anisotropicBenchmarkSamples Finset.univ (3 / 50) 1 = 7 / 20)) ∧
    ∏ i : Fin 2, clusterSemiAxes anisotropicBenchmarkSamples Finset.univ (3 / 50) i = 77 / 800 := by
  have hs1 : Real.sqrt (1 / 16 + (3 / 50 : ℝ)) = 7 / 20 := by
    rw [show (1 / 16 + (3 / 50 : ℝ)) = (7 / 20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 / 64 + (3 / 50 : ℝ)) = 11 / 40 := by
    rw [show (1 / 64 + (3 / 50 : ℝ)) = (11 / 40 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · simpa only [hs1, hs2] using clusterSemiAxes_anisotropicBenchmark (3 / 50)
  · rw [prod_clusterSemiAxes_anisotropicBenchmark, hs1, hs2]; norm_num

end AnisotropicClusterBenchmark

end Papers.arxiv_2511_07836
