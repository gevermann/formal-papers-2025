module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.Formulation
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import PaperLib.Statistics.Clustering.Standardization

/-!
# K-Means and K-Medoids Clustering Heuristics (`arXiv:2510.10953`)

Standardized patient-type feature representations, K-Means within-cluster sum-of-squares (WCSS)
reformulation, K-Medoids generalized Voronoi energy bridge, Lloyd step descent guarantees, fixed
point CVT optimality, schedule extraction (`scheduleOfClusterAssign`), and Mayo Clinic benchmark
verifications for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **K-Means**: `standardizedPatientFeatures`, `IsKMeansPartition`, `kMeansWcssObj`,
  `assignOfKMeans`, `kMeansWcssObj_eq_partitionWCSS`, `kMeansWcssObj_voronoi_le`,
  `kMeansWcssObj_centroid_le`, `kMeansWcssObj_lloydStep_le`, `scheduleOfClusterAssign`,
  `isFeasibleSchedule_scheduleOfClusterAssign`, `mayoClinic_kmeans_verification`.
- **K-Medoids**: `IsKMedoidsFeasible`, `kMedoidsObj`, `medoidsOfFeasible`, `assignOfKMedoids`,
  `kMedoidsObj_eq_indexedGenCVTEnergy`, `kMedoidsObj_voronoi_le`, `kMedoidsObj_medoidUpdate_le`,
  `kMedoidsBestIdx`, `antitone_kMedoids_iterate`, `isIndexedGenCVT_of_kMedoids_stopped`,
  `mayoClinic_kmedoids_verification`.

## Source correspondence

Corresponds to `main.tex`:
- Section 4 (`\label{sec: heuristic}`, `\label{eq:wcss}`, `\label{eq:kmedoids obj}`,
  lines 1312–1493): K-Means WCSS objective, K-Medoids objective, feature standardization, and
  clustering-to-schedule assignment.

-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2510_10953

/-! ### 1. K-Means Clustering Heuristic and Schedule Extraction -/
section KMeansHeuristic
/-- Standardized patient feature vectors in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def standardizedPatientFeatures {d L : ℕ} (F : Matrix (Fin d) (Fin L) ℝ) :
    Fin L → EuclideanSpace ℝ (Fin d) :=
  fun l ↦ WithLp.toLp 2 (fun j ↦ ProbabilityTheory.standardizeRows F j l)
lemma standardizedPatientFeatures_def {d L : ℕ} (F : Matrix (Fin d) (Fin L) ℝ) :
    standardizedPatientFeatures F =
      fun l ↦ WithLp.toLp 2 (fun j ↦ ProbabilityTheory.standardizeRows F j l) := rfl
@[simp, grind =] lemma standardizedPatientFeatures_apply {d L : ℕ} (F : Matrix (Fin d) (Fin L) ℝ)
    (l : Fin L) (j : Fin d) :
    standardizedPatientFeatures F l j = ProbabilityTheory.standardizeRows F j l := rfl

/-- Each standardized feature coordinate sums to zero across all patient types. -/
theorem sum_standardizedPatientFeatures_coord {d L : ℕ} (F : Matrix (Fin d) (Fin L) ℝ)
    (j : Fin d) : ∑ l : Fin L, standardizedPatientFeatures F l j = 0 := by
  simp only [standardizedPatientFeatures_apply, ProbabilityTheory.sum_row_standardizeRows]

/-- Every nonconstant feature row yields unit $\ell_2$ norm in `standardizedPatientFeatures`. -/
theorem sum_sq_standardizedPatientFeatures_coord {d L : ℕ} (F : Matrix (Fin d) (Fin L) ℝ)
    {j : Fin d} (hj : ∃ l₁ l₂ : Fin L, F j l₁ ≠ F j l₂) :
    ∑ l : Fin L, standardizedPatientFeatures F l j ^ 2 = 1 := by
  simp only [standardizedPatientFeatures_apply, ProbabilityTheory.sum_sq_row_standardizeRows F hj]

/-- K-Means partition constraint: every patient type `l` belongs to a unique cluster `k`. -/
def IsKMeansPartition {L K : ℕ} (x : Fin L → Fin K → Bool) : Prop :=
  ∀ l : Fin L, ∃! k : Fin K, x l k = true
lemma isKMeansPartition_def {L K : ℕ} (x : Fin L → Fin K → Bool) :
    IsKMeansPartition x = (∀ l : Fin L, ∃! k : Fin K, x l k = true) := rfl
@[simp, grind =] lemma isKMeansPartition_iff {L K : ℕ} {x : Fin L → Fin K → Bool} :
    IsKMeansPartition x ↔ ∀ l : Fin L, ∃! k : Fin K, x l k = true := .rfl

/-- Characterization of `IsKMeansPartition` via `{0, 1}` row-sum constraints. -/
theorem isKMeansPartition_iff_sum_eq_one {L K : ℕ} {x : Fin L → Fin K → Bool} :
    IsKMeansPartition x ↔ ∀ l : Fin L, ∑ k : Fin K, boolIndicator (x l k) = 1 := by
  rw [isKMeansPartition_iff]; refine ⟨fun huniq l ↦ ?_, fun hsum l ↦ ?_⟩
  · obtain ⟨k₀, hk₀, huniq₀⟩ := huniq l; rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hne; cases hval : x l k <;> [simp; exact False.elim (hne (huniq₀ k hval))]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ k₀))
  · have hex : ∃ k, x l k = true := by
      by_contra hall; push Not at hall
      linarith [hsum l, show ∑ k : Fin K, boolIndicator (x l k) = 0 from
        Finset.sum_eq_zero fun k _ ↦ by simp [Bool.eq_false_iff.mpr (hall k)]]
    obtain ⟨k₀, hk₀⟩ := hex; refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩; by_contra hne; classical
    have hpair : boolIndicator (x l k₁) + boolIndicator (x l k₀) ≤
        ∑ k : Fin K, boolIndicator (x l k) := (Finset.sum_pair hne).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ boolIndicator (x l k))
        (Finset.subset_univ _) fun _ _ _ ↦ boolIndicator_nonneg _)
    have h2 : boolIndicator (x l k₁) + boolIndicator (x l k₀) = 2 := by simp [hk₁, hk₀]; norm_num
    linarith [hsum l]

/-- Within-cluster sum of squares (WCSS) objective for K-Means clustering. -/
noncomputable def kMeansWcssObj {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    (x : Fin L → Fin K → Bool) (μ : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l : Fin L, ∑ k : Fin K, boolIndicator (x l k) * ‖P l - μ k‖ ^ 2
lemma kMeansWcssObj_def {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    (x : Fin L → Fin K → Bool) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansWcssObj P x μ = ∑ l : Fin L, ∑ k : Fin K, boolIndicator (x l k) * ‖P l - μ k‖ ^ 2 := rfl
@[simp, grind =] lemma kMeansWcssObj_apply {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    (x : Fin L → Fin K → Bool) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansWcssObj P x μ = ∑ l : Fin L, ∑ k : Fin K, boolIndicator (x l k) * ‖P l - μ k‖ ^ 2 := rfl

/-- Unique cluster index assigned to patient type `l` by a K-Means partition `x`. -/
noncomputable def assignOfKMeans {L K : ℕ} {x : Fin L → Fin K → Bool}
    (hx : IsKMeansPartition x) (l : Fin L) : Fin K := (hx l).choose
lemma assignOfKMeans_spec {L K : ℕ} {x : Fin L → Fin K → Bool} (hx : IsKMeansPartition x)
    (l : Fin L) : x l (assignOfKMeans hx l) = true := (hx l).choose_spec.1

/-- Characterization `assignOfKMeans hx l = k ↔ x l k = true`. -/
theorem assignOfKMeans_eq_iff {L K : ℕ} {x : Fin L → Fin K → Bool} (hx : IsKMeansPartition x)
    (l : Fin L) (k : Fin K) : assignOfKMeans hx l = k ↔ x l k = true :=
  ⟨fun h ↦ h ▸ assignOfKMeans_spec hx l, fun hk ↦ ((hx l).choose_spec.2 k hk).symm⟩

/-- Boolean indicator matrix induced by cluster assignment `assign : Fin L → Fin K`. -/
def kMeansAssignMatrix {L K : ℕ} (assign : Fin L → Fin K) : Fin L → Fin K → Bool :=
  fun l k ↦ decide (assign l = k)
lemma kMeansAssignMatrix_def {L K : ℕ} (assign : Fin L → Fin K) :
    kMeansAssignMatrix assign = fun l k ↦ decide (assign l = k) := rfl
@[simp, grind =] lemma kMeansAssignMatrix_apply {L K : ℕ} (assign : Fin L → Fin K)
    (l : Fin L) (k : Fin K) : kMeansAssignMatrix assign l k = decide (assign l = k) := rfl

/-- Any cluster assignment map induces a valid `IsKMeansPartition`. -/
theorem isKMeansPartition_kMeansAssignMatrix {L K : ℕ} (assign : Fin L → Fin K) :
    IsKMeansPartition (kMeansAssignMatrix assign) := fun l ↦ ⟨assign l, by simp, fun k hk ↦ by
  simp only [kMeansAssignMatrix_apply, decide_eq_true_eq] at hk; exact hk.symm⟩

/-- Recovering `assign` from `kMeansAssignMatrix assign`. -/
theorem assignOfKMeans_kMeansAssignMatrix {L K : ℕ} (assign : Fin L → Fin K) :
    assignOfKMeans (isKMeansPartition_kMeansAssignMatrix assign) = assign := by
  ext l; exact congrArg Fin.val ((assignOfKMeans_eq_iff
    (isKMeansPartition_kMeansAssignMatrix assign) l (assign l)).mpr (by simp))

/-- Exact bridge equating `kMeansWcssObj` to `ProbabilityTheory.partitionWCSS`. -/
theorem kMeansWcssObj_eq_partitionWCSS {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    {x : Fin L → Fin K → Bool} (hx : IsKMeansPartition x) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansWcssObj P x μ = ProbabilityTheory.partitionWCSS Finset.univ
      (ProbabilityTheory.voronoiCluster Finset.univ (assignOfKMeans hx)) P μ := by
  have hpart := ProbabilityTheory.isClusterPartition_voronoiCluster (S := Finset.univ)
    (C := Finset.univ) (assign := assignOfKMeans hx) fun _ _ ↦ Finset.mem_univ _
  have hlhs : kMeansWcssObj P x μ = ∑ l : Fin L, ‖P l - μ (assignOfKMeans hx l)‖ ^ 2 := by
    rw [kMeansWcssObj_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single (assignOfKMeans hx l)]
    · simp [assignOfKMeans_spec hx l]
    · intro k _ hne
      simp [Bool.eq_false_iff.mpr fun ht ↦ hne ((assignOfKMeans_eq_iff hx l k).mpr ht).symm]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  rw [hlhs, ProbabilityTheory.partitionWCSS_apply,
    hpart.sum_biUnion (fun l ↦ ‖P l - μ (assignOfKMeans hx l)‖ ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  rw [(ProbabilityTheory.mem_voronoiCluster_iff Finset.univ (assignOfKMeans hx) k l).mp hl |>.2]

/-- **K-Means assignment optimality**: nearest-centroid reassignment never increases WCSS. -/
theorem kMeansWcssObj_voronoi_le {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    {x : Fin L → Fin K → Bool} (hx : IsKMeansPartition x) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {assign' : Fin L → Fin K} (hvor : ∀ l k, ‖P l - μ (assign' l)‖ ≤ ‖P l - μ k‖) :
    kMeansWcssObj P (kMeansAssignMatrix assign') μ ≤ kMeansWcssObj P x μ := by
  rw [kMeansWcssObj_eq_partitionWCSS P (isKMeansPartition_kMeansAssignMatrix assign') μ,
    kMeansWcssObj_eq_partitionWCSS P hx μ, assignOfKMeans_kMeansAssignMatrix assign']
  exact ProbabilityTheory.partitionWCSS_voronoiCluster_le
    (ProbabilityTheory.isClusterPartition_voronoiCluster (S := Finset.univ) (C := Finset.univ)
      (assign := assignOfKMeans hx) fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) P μ fun l _ k _ ↦ hvor l k

/-- **K-Means centroid update optimality**: empirical centroids minimize WCSS for fixed `x`. -/
theorem kMeansWcssObj_centroid_le {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    {x : Fin L → Fin K → Bool} (hx : IsKMeansPartition x) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansWcssObj P x (fun k ↦ (ProbabilityTheory.voronoiCluster Finset.univ
        (assignOfKMeans hx) k).centroid ℝ P) ≤ kMeansWcssObj P x μ := by
  rw [kMeansWcssObj_eq_partitionWCSS P hx, kMeansWcssObj_eq_partitionWCSS P hx]
  exact ProbabilityTheory.partitionWCSS_centroid_le Finset.univ _ P μ

/-- **K-Means Lloyd one-step descent**: assignment + centroid update never increases WCSS. -/
theorem kMeansWcssObj_lloydStep_le {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    {x : Fin L → Fin K → Bool} (hx : IsKMeansPartition x) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {assign' : Fin L → Fin K} (hvor : ∀ l k, ‖P l - μ (assign' l)‖ ≤ ‖P l - μ k‖) :
    kMeansWcssObj P (kMeansAssignMatrix assign') (fun k ↦
        (ProbabilityTheory.voronoiCluster Finset.univ assign' k).centroid ℝ P) ≤
      kMeansWcssObj P x μ := by
  rw [kMeansWcssObj_eq_partitionWCSS P (isKMeansPartition_kMeansAssignMatrix assign'),
    kMeansWcssObj_eq_partitionWCSS P hx, assignOfKMeans_kMeansAssignMatrix assign']
  exact ProbabilityTheory.partitionWCSS_lloydStep_le
    (ProbabilityTheory.isClusterPartition_voronoiCluster (S := Finset.univ) (C := Finset.univ)
      (assign := assignOfKMeans hx) fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) P μ fun l _ k _ ↦ hvor l k

/-- Empirical cluster centroid equals the assignment-weighted average on any nonempty cluster. -/
theorem centroid_voronoiCluster_eq_weighted_sum {L K d : ℕ} (P : Fin L → EuclideanSpace ℝ (Fin d))
    {x : Fin L → Fin K → Bool} (hx : IsKMeansPartition x) {k : Fin K}
    (hne : ∃ l : Fin L, x l k = true) :
    (ProbabilityTheory.voronoiCluster Finset.univ (assignOfKMeans hx) k).centroid ℝ P =
      (∑ l : Fin L, boolIndicator (x l k))⁻¹ • ∑ l : Fin L, boolIndicator (x l k) • P l := by
  let C := ProbabilityTheory.voronoiCluster Finset.univ (assignOfKMeans hx) k
  have hmem : ∀ l : Fin L, l ∈ C ↔ x l k = true := fun l ↦ by simp [C, assignOfKMeans_eq_iff]
  have hC_ne : C.Nonempty := by obtain ⟨l, hl⟩ := hne; exact ⟨l, (hmem l).mpr hl⟩
  have hbi : ∀ l, boolIndicator (x l k) = if l ∈ C then 1 else 0 := fun l ↦ by
    by_cases hl : l ∈ C <;> [simp [hl, (hmem l).mp hl];
      simp [hl, Bool.eq_false_iff.mpr fun h ↦ hl ((hmem l).mpr h)]]
  have hcard : ∑ l : Fin L, boolIndicator (x l k) = (C.card : ℝ) := by
    simp_rw [hbi, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : ∑ l : Fin L, boolIndicator (x l k) • P l = ∑ l ∈ C, P l := by
    simp_rw [hbi, ite_smul, one_smul, zero_smul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsub := Finset.sum_sub_centroid ℝ hC_ne P
  rw [Finset.sum_sub_distrib, Finset.sum_const, sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℝ] at hsub
  change C.centroid ℝ P = _; rw [hcard, hsum, hsub, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hC_ne.card_ne_zero), one_smul]

/-- Nearest-centroid assignment map for squared Euclidean distance (`[NeZero K]`). -/
noncomputable def kMeansNearestAssign {L K d : ℕ} [NeZero K]
    (P : Fin L → EuclideanSpace ℝ (Fin d)) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    Fin L → Fin K := fun l ↦ ProbabilityTheory.genVoronoiAssign (fun u c ↦ ‖u - c‖ ^ 2) μ (P l)
lemma kMeansNearestAssign_def {L K d : ℕ} [NeZero K] (P : Fin L → EuclideanSpace ℝ (Fin d))
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) : kMeansNearestAssign P μ =
      fun l ↦ ProbabilityTheory.genVoronoiAssign (fun u c ↦ ‖u - c‖ ^ 2) μ (P l) := rfl
@[simp, grind =] lemma kMeansNearestAssign_apply {L K d : ℕ} [NeZero K]
    (P : Fin L → EuclideanSpace ℝ (Fin d)) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    kMeansNearestAssign P μ l =
      ProbabilityTheory.genVoronoiAssign (fun u c ↦ ‖u - c‖ ^ 2) μ (P l) := rfl

/-- `kMeansNearestAssign P μ` satisfies the nearest-centroid Euclidean norm inequality. -/
theorem norm_sub_kMeansNearestAssign_le {L K d : ℕ} [NeZero K]
    (P : Fin L → EuclideanSpace ℝ (Fin d)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (l : Fin L) (k : Fin K) : ‖P l - μ (kMeansNearestAssign P μ l)‖ ≤ ‖P l - μ k‖ :=
  le_of_sq_le_sq (by rw [kMeansNearestAssign_apply]; exact
    ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign (fun u c ↦ ‖u - c‖ ^ 2) μ (P l) k)
    (norm_nonneg _)

/-- Extracts `(x, y)` of MMA-DRO assignment and group activation from `assign : Fin L → Fin G`. -/
def scheduleOfClusterAssign {L G : ℕ} (assign : Fin L → Fin G) :
    (Fin L → Fin G → Bool) × (Fin G → Bool) :=
  (fun l g ↦ decide (assign l = g), fun g ↦ decide (∃ l : Fin L, assign l = g))
lemma scheduleOfClusterAssign_def {L G : ℕ} (assign : Fin L → Fin G) :
    scheduleOfClusterAssign assign =
      (fun l g ↦ decide (assign l = g), fun g ↦ decide (∃ l : Fin L, assign l = g)) := rfl
@[simp, grind =] lemma scheduleOfClusterAssign_fst {L G : ℕ} (assign : Fin L → Fin G)
    (l : Fin L) (g : Fin G) : (scheduleOfClusterAssign assign).1 l g = decide (assign l = g) := rfl
@[simp, grind =] lemma scheduleOfClusterAssign_snd {L G : ℕ} (assign : Fin L → Fin G)
    (g : Fin G) : (scheduleOfClusterAssign assign).2 g = decide (∃ l : Fin L, assign l = g) := rfl

/-- Every cluster assignment paired with bounded slot durations yields `IsFeasibleSchedule T`. -/
theorem isFeasibleSchedule_scheduleOfClusterAssign {L G : ℕ} {T : ℝ} (assign : Fin L → Fin G)
    {t : Fin G → ℝ} (ht : ∀ g : Fin G, 0 ≤ t g ∧ t g ≤ T) : IsFeasibleSchedule T
      (scheduleOfClusterAssign assign).1 (scheduleOfClusterAssign assign).2 t := by
  rw [isFeasibleSchedule_iff]
  refine ⟨fun l ↦ ⟨assign l, by simp, fun g hg ↦ by
      simp only [scheduleOfClusterAssign_fst, decide_eq_true_eq] at hg; exact hg.symm⟩,
    fun l g hlg ↦ ?_, fun g hg ↦ ?_, ht⟩
  · rw [scheduleOfClusterAssign_fst, decide_eq_true_eq] at hlg
    rw [scheduleOfClusterAssign_snd, decide_eq_true_eq]; exact ⟨l, hlg⟩
  · rw [scheduleOfClusterAssign_snd, decide_eq_true_eq] at hg
    obtain ⟨l, hl⟩ := hg; exact ⟨l, by simp [hl]⟩

/-- Mayo Clinic 3-group assignment vector `{0, 0, 1, 1, 2, 2, 2}` for K-Means verification. -/
def mayoAssignIdx3 : Fin 7 → Fin 3 := ![0, 0, 1, 1, 2, 2, 2]
lemma mayoAssignIdx3_def : mayoAssignIdx3 = ![0, 0, 1, 1, 2, 2, 2] := rfl
@[simp, grind =] lemma mayoAssignIdx3_apply (l : Fin 7) :
    mayoAssignIdx3 l = (![0, 0, 1, 1, 2, 2, 2] : Fin 7 → Fin 3) l := rfl

/-- Mayo Clinic 3-moment feature matrix verification: standardization, feasible schedule
matching `mayoAssign3`, and Lloyd one-step WCSS descent on `mayoMean`. -/
theorem mayoClinic_kmeans_verification :
    let F : Matrix (Fin 3) (Fin 7) ℝ := Matrix.of ![mayoMean, mayoStd, mayoSemivar]
    let P := standardizedPatientFeatures F
    let Pmean : Fin 7 → EuclideanSpace ℝ (Fin 1) := fun l ↦ WithLp.toLp 2 ![mayoMean l]
    let μ₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun g ↦ WithLp.toLp 2 ![mayoSlot3 g]
    let assign' := kMeansNearestAssign Pmean μ₀
    (∀ j : Fin 3, ∑ l : Fin 7, P l j = 0) ∧ (∀ j : Fin 3, ∑ l : Fin 7, P l j ^ 2 = 1) ∧
    (scheduleOfClusterAssign mayoAssignIdx3).1 = mayoAssign3 ∧
    (scheduleOfClusterAssign mayoAssignIdx3).2 = mayoActive3 ∧
    IsFeasibleSchedule 360 (scheduleOfClusterAssign mayoAssignIdx3).1
      (scheduleOfClusterAssign mayoAssignIdx3).2 mayoSlot3 ∧
    kMeansWcssObj Pmean (kMeansAssignMatrix assign') (fun k ↦ (ProbabilityTheory.voronoiCluster
      Finset.univ assign' k).centroid ℝ Pmean) ≤ kMeansWcssObj Pmean
      (kMeansAssignMatrix mayoAssignIdx3) μ₀ := by
  intro F P Pmean μ₀ assign'
  have hne : ∀ j : Fin 3, ∃ l₁ l₂ : Fin 7, F j l₁ ≠ F j l₂ := fun j ↦ ⟨0, 1, by
    fin_cases j <;> norm_num [F, mayoMean_apply, mayoStd_apply, mayoSemivar_apply]⟩
  exact ⟨fun j ↦ sum_standardizedPatientFeatures_coord F j,
    fun j ↦ sum_sq_standardizedPatientFeatures_coord F (hne j),
    by ext l g; fin_cases l <;> fin_cases g <;> simp [mayoAssignIdx3_apply, mayoAssign3_apply],
    by ext g; fin_cases g <;> [exact decide_eq_true ⟨0, by simp [mayoAssignIdx3_apply]⟩;
      exact decide_eq_true ⟨2, by simp [mayoAssignIdx3_apply]⟩;
      exact decide_eq_true ⟨4, by simp [mayoAssignIdx3_apply]⟩],
    isFeasibleSchedule_scheduleOfClusterAssign mayoAssignIdx3 fun g ↦ by
      fin_cases g <;> norm_num [mayoSlot3_apply],
    kMeansWcssObj_lloydStep_le Pmean (isKMeansPartition_kMeansAssignMatrix mayoAssignIdx3) μ₀
      (norm_sub_kMeansNearestAssign_le Pmean μ₀)⟩
end KMeansHeuristic

/-! ### 2. K-Medoids Clustering Heuristic and Generalized Lloyd Bridge -/
section KMedoidsHeuristic
/-- Feasibility constraints for K-Medoids: unique assignment to selected medoids, total `K`. -/
def IsKMedoidsFeasible {L : ℕ} (K : ℕ) (r : Fin L → Fin L → Bool) (z : Fin L → Bool) : Prop :=
  (∀ l : Fin L, ∃! i : Fin L, r l i = true) ∧ (∀ l i : Fin L, r l i = true → z i = true) ∧
    ∑ i : Fin L, boolIndicator (z i) = (K : ℝ)
lemma isKMedoidsFeasible_def {L : ℕ} (K : ℕ) (r : Fin L → Fin L → Bool) (z : Fin L → Bool) :
    IsKMedoidsFeasible K r z = ((∀ l : Fin L, ∃! i : Fin L, r l i = true) ∧
      (∀ l i : Fin L, r l i = true → z i = true) ∧
      ∑ i : Fin L, boolIndicator (z i) = (K : ℝ)) := rfl
@[simp, grind =] lemma isKMedoidsFeasible_iff {L : ℕ} {K : ℕ} {r : Fin L → Fin L → Bool}
    {z : Fin L → Bool} : IsKMedoidsFeasible K r z ↔ (∀ l : Fin L, ∃! i : Fin L, r l i = true) ∧
      (∀ l i : Fin L, r l i = true → z i = true) ∧
      ∑ i : Fin L, boolIndicator (z i) = (K : ℝ) := .rfl

/-- Total within-cluster dissimilarity objective for K-Medoids clustering. -/
def kMedoidsObj {α : Type*} {L : ℕ} (dist : α → α → ℝ) (P : Fin L → α)
    (r : Fin L → Fin L → Bool) : ℝ :=
  ∑ l : Fin L, ∑ i : Fin L, boolIndicator (r l i) * dist (P l) (P i)
lemma kMedoidsObj_def {α : Type*} {L : ℕ} (dist : α → α → ℝ) (P : Fin L → α)
    (r : Fin L → Fin L → Bool) : kMedoidsObj dist P r =
      ∑ l : Fin L, ∑ i : Fin L, boolIndicator (r l i) * dist (P l) (P i) := rfl
@[simp, grind =] lemma kMedoidsObj_apply {α : Type*} {L : ℕ} (dist : α → α → ℝ) (P : Fin L → α)
    (r : Fin L → Fin L → Bool) : kMedoidsObj dist P r =
      ∑ l : Fin L, ∑ i : Fin L, boolIndicator (r l i) * dist (P l) (P i) := rfl

/-- Cardinality of `{i : Fin L | z i = true}` equals `K`. -/
theorem card_filter_medoids_eq {L K : ℕ} {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) :
    (Finset.univ.filter fun i : Fin L ↦ z i = true).card = K := by
  have hsum : (∑ i : Fin L, boolIndicator (z i)) =
      ((Finset.univ.filter fun i : Fin L ↦ z i = true).card : ℝ) := by
    have ht : ∀ i, boolIndicator (z i) = if z i = true then 1 else 0 :=
      fun i ↦ by cases z i <;> simp
    simp_rw [ht, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_injective (R := ℝ) (hsum.symm.trans hfeas.2.2)

/-- Any `IsKMedoidsFeasible K r z` configuration with `0 < K` forces `NeZero L`. -/
theorem neZero_of_isKMedoidsFeasible {L K : ℕ} [NeZero K] {r : Fin L → Fin L → Bool}
    {z : Fin L → Bool} (hfeas : IsKMedoidsFeasible K r z) : NeZero L :=
  ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos K) ((card_filter_medoids_eq hfeas).symm.trans_le
    ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin L))))⟩

/-- Canonical ordered enumeration `Fin K → Fin L` of the `K` medoids selected by `z`. -/
noncomputable def medoidsOfFeasible {L K : ℕ} {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) : Fin K → Fin L := fun k ↦
  ((Finset.univ.filter fun i : Fin L ↦ z i = true).orderIsoOfFin
    (card_filter_medoids_eq hfeas) k).1
lemma medoidsOfFeasible_mem {L K : ℕ} {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) (k : Fin K) : z (medoidsOfFeasible hfeas k) = true :=
  (Finset.mem_filter.mp ((Finset.univ.filter fun i : Fin L ↦ z i = true).orderIsoOfFin
    (card_filter_medoids_eq hfeas) k).2).2

/-- `medoidsOfFeasible` is injective onto `{i : Fin L | z i = true}`. -/
theorem medoidsOfFeasible_injective {L K : ℕ} {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) : Function.Injective (medoidsOfFeasible hfeas) :=
  fun _ _ h ↦ ((Finset.univ.filter fun i : Fin L ↦ z i = true).orderIsoOfFin
    (card_filter_medoids_eq hfeas)).injective (Subtype.ext h)

/-- Characterization of the image of `medoidsOfFeasible`. -/
theorem exists_medoidsOfFeasible_eq_iff {L K : ℕ} {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) (i : Fin L) :
    (∃ k : Fin K, medoidsOfFeasible hfeas k = i) ↔ z i = true := by
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ medoidsOfFeasible_mem hfeas k, fun hi ↦ ?_⟩
  let S := Finset.univ.filter fun j : Fin L ↦ z j = true
  let e := S.orderIsoOfFin (card_filter_medoids_eq hfeas)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact ⟨e.symm ⟨i, hiS⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)⟩

/-- Canonical cluster index `Fin K` assigned to patient type `l` under `IsKMedoidsFeasible`. -/
noncomputable def assignOfKMedoids {L K : ℕ} {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) (l : Fin L) : Fin K :=
  ((exists_medoidsOfFeasible_eq_iff hfeas (hfeas.1 l).choose).mpr
    (hfeas.2.1 l _ (hfeas.1 l).choose_spec.1)).choose

/-- The medoid selected by `assignOfKMedoids` is the unique representative assigned to `l`. -/
theorem r_medoidsOfFeasible_assignOfKMedoids {L K : ℕ} {r : Fin L → Fin L → Bool}
    {z : Fin L → Bool} (hfeas : IsKMedoidsFeasible K r z) (l : Fin L) :
    r l (medoidsOfFeasible hfeas (assignOfKMedoids hfeas l)) = true := by
  have heq : medoidsOfFeasible hfeas (assignOfKMedoids hfeas l) = (hfeas.1 l).choose :=
    ((exists_medoidsOfFeasible_eq_iff hfeas (hfeas.1 l).choose).mpr
      (hfeas.2.1 l _ (hfeas.1 l).choose_spec.1)).choose_spec
  rw [heq]; exact (hfeas.1 l).choose_spec.1

/-- Characterization `r l i = true ↔ i = medoidsOfFeasible hfeas (assignOfKMedoids hfeas l)`. -/
theorem r_eq_true_iff_medoid {L K : ℕ} {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) (l i : Fin L) :
    r l i = true ↔ i = medoidsOfFeasible hfeas (assignOfKMedoids hfeas l) :=
  ⟨fun h ↦ ((hfeas.1 l).choose_spec.2 i h).trans
      ((hfeas.1 l).choose_spec.2 _ (r_medoidsOfFeasible_assignOfKMedoids hfeas l)).symm,
    fun h ↦ h ▸ r_medoidsOfFeasible_assignOfKMedoids hfeas l⟩

/-- Boolean assignment matrix induced by cluster assignment `c` and medoids `g`. -/
def kMedoidsMatrix {L K : ℕ} (c : Fin L → Fin K) (g : Fin K → Fin L) : Fin L → Fin L → Bool :=
  fun l i ↦ decide (i = g (c l))
lemma kMedoidsMatrix_def {L K : ℕ} (c : Fin L → Fin K) (g : Fin K → Fin L) :
    kMedoidsMatrix c g = fun l i ↦ decide (i = g (c l)) := rfl
@[simp, grind =] lemma kMedoidsMatrix_apply {L K : ℕ} (c : Fin L → Fin K) (g : Fin K → Fin L)
    (l i : Fin L) : kMedoidsMatrix c g l i = decide (i = g (c l)) := rfl

/-- Boolean medoid indicator vector induced by generator tuple `g : Fin K → Fin L`. -/
def medoidIndicator {L K : ℕ} (g : Fin K → Fin L) : Fin L → Bool :=
  fun i ↦ decide (∃ k : Fin K, g k = i)
lemma medoidIndicator_def {L K : ℕ} (g : Fin K → Fin L) :
    medoidIndicator g = fun i ↦ decide (∃ k : Fin K, g k = i) := rfl
@[simp, grind =] lemma medoidIndicator_apply {L K : ℕ} (g : Fin K → Fin L) (i : Fin L) :
    medoidIndicator g i = decide (∃ k : Fin K, g k = i) := rfl

/-- Any assignment `c` and injective medoid tuple `g` yield a feasible K-Medoids pair. -/
theorem isKMedoidsFeasible_kMedoidsMatrix {L K : ℕ} (c : Fin L → Fin K) {g : Fin K → Fin L}
    (hg : Function.Injective g) :
    IsKMedoidsFeasible K (kMedoidsMatrix c g) (medoidIndicator g) := by
  rw [isKMedoidsFeasible_iff]
  refine ⟨fun l ↦ ⟨g (c l), by simp, fun i hi ↦ by simpa using hi⟩, fun l i hli ↦ ?_, ?_⟩
  · rw [kMedoidsMatrix_apply, decide_eq_true_eq] at hli
    rw [medoidIndicator_apply, decide_eq_true_eq]; exact ⟨c l, hli.symm⟩
  · have ht : ∀ i, boolIndicator (medoidIndicator g i) = if i ∈ Finset.univ.image g then 1
        else 0 := fun i ↦ by by_cases hi : ∃ k : Fin K, g k = i <;> simp [hi]
    simp_rw [ht, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injective Finset.univ hg, Finset.card_univ, Fintype.card_fin]

/-- `kMedoidsObj dist P (kMedoidsMatrix c g)` equals `indexedGenCVTEnergy`. -/
theorem kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy {α : Type*} {L K : ℕ}
    (dist : α → α → ℝ) (P : Fin L → α) (c : Fin L → Fin K) (g : Fin K → Fin L) :
    kMedoidsObj dist P (kMedoidsMatrix c g) =
      ProbabilityTheory.indexedGenCVTEnergy (fun a i ↦ dist a (P i)) P c g := by
  rw [kMedoidsObj_apply, ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_eq_single (g (c l))]
  · simp
  · intro i _ hne; simp [hne]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Exact bridge equating `kMedoidsObj dist P r` for feasible `(r, z)` to `indexedGenCVTEnergy`. -/
theorem kMedoidsObj_eq_indexedGenCVTEnergy {α : Type*} {L K : ℕ} (dist : α → α → ℝ)
    (P : Fin L → α) {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) : kMedoidsObj dist P r =
      ProbabilityTheory.indexedGenCVTEnergy (fun a i ↦ dist a (P i)) P
        (assignOfKMedoids hfeas) (medoidsOfFeasible hfeas) := by
  have hr_eq : r = kMedoidsMatrix (assignOfKMedoids hfeas) (medoidsOfFeasible hfeas) := by
    ext l i; by_cases h : r l i = true
    · rw [h, kMedoidsMatrix_apply, decide_eq_true ((r_eq_true_iff_medoid hfeas l i).mp h)]
    · rw [Bool.eq_false_iff.mpr h, kMedoidsMatrix_apply,
        decide_eq_false (fun heq ↦ h ((r_eq_true_iff_medoid hfeas l i).mpr heq))]
  rw [congrArg (kMedoidsObj dist P) hr_eq, kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy]

/-- **K-Medoids assignment optimality**: nearest-medoid reassignment preserves feasibility and
never increases `kMedoidsObj`. -/
theorem kMedoidsObj_voronoi_le {α : Type*} {L K : ℕ} [NeZero K] (dist : α → α → ℝ)
    (P : Fin L → α) {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) :
    let g := medoidsOfFeasible hfeas
    let c' : Fin L → Fin K := ProbabilityTheory.genVoronoiAssign (fun a i ↦ dist a (P i)) g ∘ P
    IsKMedoidsFeasible K (kMedoidsMatrix c' g) (medoidIndicator g) ∧
      kMedoidsObj dist P (kMedoidsMatrix c' g) ≤ kMedoidsObj dist P r := by
  intro g c'; refine ⟨isKMedoidsFeasible_kMedoidsMatrix c' (medoidsOfFeasible_injective hfeas), ?_⟩
  rw [kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy,
    kMedoidsObj_eq_indexedGenCVTEnergy dist P hfeas]
  exact ProbabilityTheory.indexedGenCVTEnergy_voronoi_le
    (ProbabilityTheory.isGenVoronoiAssignment_comp_genVoronoiAssign (fun a i ↦ dist a (P i)) g P)

/-- **K-Medoids medoid update optimality**: generalized centroid update never increases
`kMedoidsObj`. -/
theorem kMedoidsObj_medoidUpdate_le {α : Type*} {L K : ℕ} (dist : α → α → ℝ) (P : Fin L → α)
    (c : Fin L → Fin K) {A : Fin K → Set (Fin L)} {g g' : Fin K → Fin L} (hg : ∀ k, g k ∈ A k)
    (hg' : ∀ k, ProbabilityTheory.IsIndexedGenCentroid (fun a i ↦ dist a (P i)) P (A k)
      (ProbabilityTheory.clusterFiber c k) (g' k)) :
    kMedoidsObj dist P (kMedoidsMatrix c g') ≤ kMedoidsObj dist P (kMedoidsMatrix c g) := by
  rw [kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy,
    kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy]
  exact ProbabilityTheory.indexedGenCVTEnergy_centroid_le hg hg'

/-- Canonical medoid-update oracle selecting a minimizing index in `Fin L` (`[NeZero L]`). -/
noncomputable def kMedoidsBestIdx {α : Type*} {L : ℕ} [NeZero L] (dist : α → α → ℝ)
    (P : Fin L → α) (s : Finset (Fin L)) : Fin L :=
  ProbabilityTheory.genVoronoiAssign (fun s' i ↦ ∑ l ∈ s', dist (P l) (P i)) id s
lemma kMedoidsBestIdx_def {α : Type*} {L : ℕ} [NeZero L] (dist : α → α → ℝ) (P : Fin L → α)
    (s : Finset (Fin L)) : kMedoidsBestIdx dist P s =
      ProbabilityTheory.genVoronoiAssign (fun s' i ↦ ∑ l ∈ s', dist (P l) (P i)) id s := rfl

/-- `kMedoidsBestIdx dist P s` is a generalized centroid over `Set.univ : Set (Fin L)`. -/
theorem isIndexedGenCentroid_kMedoidsBestIdx {α : Type*} {L : ℕ} [NeZero L] (dist : α → α → ℝ)
    (P : Fin L → α) (s : Finset (Fin L)) : ProbabilityTheory.IsIndexedGenCentroid
      (fun a i ↦ dist a (P i)) P Set.univ s (kMedoidsBestIdx dist P s) := by
  rw [ProbabilityTheory.isIndexedGenCentroid_iff]; refine ⟨Set.mem_univ _, fun i _ ↦ ?_⟩
  rw [ProbabilityTheory.indexedGenClusterLoss_apply, ProbabilityTheory.indexedGenClusterLoss_apply]
  exact ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
    (fun s' j ↦ ∑ l ∈ s', dist (P l) (P j)) id s i

/-- **Antitone K-Medoids Lloyd iteration**: iterating `lloydGenStep` yields nonincreasing
`kMedoidsObj` energies and feasible schedules via `scheduleOfClusterAssign`. -/
theorem antitone_kMedoids_iterate {α : Type*} {L K : ℕ} [NeZero L] [NeZero K]
    (dist : α → α → ℝ) (P : Fin L → α) {r : Fin L → Fin L → Bool} {z : Fin L → Bool}
    (hfeas : IsKMedoidsFeasible K r z) :
    let step := ProbabilityTheory.lloydGenStep (fun a i ↦ dist a (P i)) P
      (fun _ s ↦ kMedoidsBestIdx dist P s)
    let state₀ := (assignOfKMedoids hfeas, medoidsOfFeasible hfeas)
    Antitone (fun n : ℕ ↦ kMedoidsObj dist P (kMedoidsMatrix (step^[n] state₀).1
        (step^[n] state₀).2)) ∧ ∀ (n : ℕ) {T : ℝ} {t : Fin K → ℝ}, (∀ k, 0 ≤ t k ∧ t k ≤ T) →
      IsFeasibleSchedule T (scheduleOfClusterAssign (step^[n] state₀).1).1
        (scheduleOfClusterAssign (step^[n] state₀).1).2 t := by
  intro step state₀
  have hanti := ProbabilityTheory.antitone_indexedGenCVTEnergy_iterate
    (loss := fun a i ↦ dist a (P i)) (u := P) (A := fun _ : Fin K ↦ Set.univ)
    (φ := fun _ s ↦ kMedoidsBestIdx dist P s) (state := state₀) (fun _ ↦ Set.mem_univ _)
    fun _ s ↦ isIndexedGenCentroid_kMedoidsBestIdx dist P s
  refine ⟨fun m n hmn ↦ ?_, fun n _ _ ht ↦ isFeasibleSchedule_scheduleOfClusterAssign _ ht⟩
  dsimp only; rw [kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy,
    kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy]; exact hanti hmn

/-- Fixed point of `lloydGenStep` in K-Medoids yields an `IsIndexedGenCVT`. -/
theorem isIndexedGenCVT_of_kMedoids_stopped {α : Type*} {L K : ℕ} [NeZero L] [NeZero K]
    (dist : α → α → ℝ) (P : Fin L → α) (state : (Fin L → Fin K) × (Fin K → Fin L))
    (hstop : ProbabilityTheory.IsGenCVTStopped (fun a i ↦ dist a (P i)) P
      (fun _ s ↦ kMedoidsBestIdx dist P s) state) : ProbabilityTheory.IsIndexedGenCVT
      (fun a i ↦ dist a (P i)) P (fun _ : Fin K ↦ Set.univ) state.1 state.2 :=
  ProbabilityTheory.isIndexedGenCVT_of_isGenCVTStopped hstop
    fun _ s ↦ isIndexedGenCentroid_kMedoidsBestIdx dist P s

/-- Mayo Clinic K-Medoids verification on medoid seed `{0, 3, 5}` and `mayoAssignIdx3`. -/
theorem mayoClinic_kmedoids_verification :
    let P := standardizedPatientFeatures (Matrix.of ![mayoMean, mayoStd, mayoSemivar])
    let dist : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun a b ↦ ‖a - b‖
    let g0 : Fin 3 → Fin 7 := ![0, 3, 5]
    IsKMedoidsFeasible 3 (kMedoidsMatrix mayoAssignIdx3 g0) (medoidIndicator g0) ∧
      kMedoidsObj dist P (kMedoidsMatrix mayoAssignIdx3 g0) = ProbabilityTheory.indexedGenCVTEnergy
        (fun a i ↦ dist a (P i)) P mayoAssignIdx3 g0 ∧ IsFeasibleSchedule 360
        (scheduleOfClusterAssign mayoAssignIdx3).1 (scheduleOfClusterAssign mayoAssignIdx3).2
        mayoSlot3 := by
  intro P dist g0
  exact ⟨isKMedoidsFeasible_kMedoidsMatrix mayoAssignIdx3 (fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [g0]),
    kMedoidsObj_kMedoidsMatrix_eq_indexedGenCVTEnergy dist P mayoAssignIdx3 g0,
    isFeasibleSchedule_scheduleOfClusterAssign mayoAssignIdx3 fun g ↦ by
      fin_cases g <;> norm_num [mayoSlot3_apply]⟩
end KMedoidsHeuristic

end Papers.arxiv_2510_10953
