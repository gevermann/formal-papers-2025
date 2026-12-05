module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Slepova, Ivan Etoku Oiye, Martin B.
   van Gijzen, "Multi-stage PDE-based image processing techniques for noisy MRI scans",
   arXiv:2509.02342, https://arxiv.org/abs/2509.02342v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.SymmDiff

/-!
# Jenks Natural Breaks Univariate Clustering and Segmentation Evaluation Metrics

Formalization under standard Lean axioms of the univariate $k$-means / Jenks natural breaks
segmentation method and quantitative segmentation evaluation criteria for MRI scan processing.

Given a finite pixel domain $S$ and scalar image intensity $u : \iota \to \mathbb{R}$, we define
`sdam`, `sdcm`, `betweenClusterSS`, and `gvf` on `ProbabilityTheory.IsClusterPartition`,
`ProbabilityTheory.clusterWCSS`, `ProbabilityTheory.partitionWCSS`, and
`ProbabilityTheory.voronoiCluster`. We prove the Huygens / ANOVA variance decomposition
$\mathrm{SDAM} = \mathrm{SDCM} + \mathrm{BCSS}$, sharp $\mathrm{GVF} \in [0, 1]$ bounds, monotone
$\mathrm{SDCM}$ descent and $\mathrm{GVF}$ ascent under 1D Voronoi regrouping and cluster
splitting, finite-cluster achievability of the Jenks tolerance via intensity level sets, the
midpoint-interval and intensity order-convexity properties of 1D Voronoi clustering, threshold
segmentation (`thresholdCluster`), and class-centroid image reconstruction
(`clusterSegmentedImage`). We then formalize `jaccardScore`, `diceCoeff`, and `segAccuracy`,
proving symmetry, `[0, 1]` bounds, exact conversions $\mathrm{DSC} = 2\,\mathrm{JS}/(1 +
\mathrm{JS})$ and $\mathrm{JS} = \mathrm{DSC}/(2 - \mathrm{DSC})$, universal comparison
$\mathrm{JS} \le \mathrm{DSC}$, strict order equivalence, $\mathrm{SA}(A, B) = 1 - |A \triangle
B|/|\iota|$, and concrete `Fin 4` benchmarks.

## Main declarations

- `Papers.arxiv_2509_02342.sdam`, `Papers.arxiv_2509_02342.sdcm`,
  `Papers.arxiv_2509_02342.betweenClusterSS`,
  `Papers.arxiv_2509_02342.sdam_eq_sdcm_add_betweenClusterSS`,
  `Papers.arxiv_2509_02342.sdcm_le_sdam`, `Papers.arxiv_2509_02342.sdcm_eq_sdam_iff`,
  `Papers.arxiv_2509_02342.gvf`, `Papers.arxiv_2509_02342.gvf_eq_betweenClusterSS_div`:
  univariate sums of squared deviations, ANOVA decomposition, and goodness of variance fit.
- `Papers.arxiv_2509_02342.sdcm_voronoiRegroup_le`,
  `Papers.arxiv_2509_02342.gvf_le_gvf_voronoiRegroup`, `Papers.arxiv_2509_02342.splitCluster`,
  `Papers.arxiv_2509_02342.sdcm_split_le`, `Papers.arxiv_2509_02342.gvf_le_gvf_split`,
  `Papers.arxiv_2509_02342.jenksContinues`, `Papers.arxiv_2509_02342.intensityLevelCluster`:
  Jenks regrouping descent, cluster splitting, stopping condition, and level-set achievability.
- `Papers.arxiv_2509_02342.voronoiMinimizers`, `Papers.arxiv_2509_02342.voronoiAssign1D`,
  `Papers.arxiv_2509_02342.mem_voronoiCluster_voronoiAssign1D_iff`,
  `Papers.arxiv_2509_02342.mem_voronoiCluster_voronoiAssign1D_of_mem_Icc`,
  `Papers.arxiv_2509_02342.thresholdCluster`,
  `Papers.arxiv_2509_02342.isClusterPartition_thresholdCluster`,
  `Papers.arxiv_2509_02342.clusterSegmentedImage`,
  `Papers.arxiv_2509_02342.clusterSegmentedImage_mem_Icc`: 1D midpoint-interval Voronoi
  characterization, order-convexity, threshold segmentation, and piecewise-constant reconstruction.
- `Papers.arxiv_2509_02342.jaccardScore`, `Papers.arxiv_2509_02342.diceCoeff`,
  `Papers.arxiv_2509_02342.segAccuracy`, `Papers.arxiv_2509_02342.card_add_card_compl`,
  `Papers.arxiv_2509_02342.diceCoeff_eq_two_mul_jaccardScore_div`,
  `Papers.arxiv_2509_02342.jaccardScore_eq_diceCoeff_div`,
  `Papers.arxiv_2509_02342.jaccardScore_le_diceCoeff`,
  `Papers.arxiv_2509_02342.jaccardScore_lt_jaccardScore_iff_diceCoeff_lt`,
  `Papers.arxiv_2509_02342.segAccuracy_eq_one_sub_symmDiff`: segmentation evaluation metrics,
  algebraic conversions, order equivalence, and symmetric-difference formula.

## Source correspondence (`slepova_jcam.tex`)

- Section 3.4 (, , , ,
  lines 441–458): `sdam`, `sdcm`, `betweenClusterSS`, `sdam_eq_sdcm_add_betweenClusterSS`, `gvf`,
  `sdcm_voronoiRegroup_le`, `gvf_le_gvf_voronoiRegroup`, `sdcm_split_le`, `gvf_le_gvf_split`,
  `jenksContinues`, `intensityLevelCluster`, `voronoiAssign1D`, `thresholdCluster`,
  `clusterSegmentedImage`.
- Section 3.6.1 (, lines 476–496): `jaccardScore`, `diceCoeff`, `segAccuracy`,
  `card_add_card_compl`, `diceCoeff_eq_two_mul_jaccardScore_div`, `jaccardScore_eq_diceCoeff_div`,
  `jaccardScore_le_diceCoeff`, `jaccardScore_lt_jaccardScore_iff_diceCoeff_lt`,
  `segAccuracy_eq_one_sub_symmDiff`, `exists_fin4_metrics_strict_chain`,
  `exists_fin4_jenks_nontrivial_gvf`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2509_02342

section JenksVarianceAndGVF
variable {ι α : Type*}

private lemma centroid_real_eq_inv_card_mul_sum {s : Finset ι} (hs : s.Nonempty) (u : ι → ℝ) :
    s.centroid ℝ u = (s.card : ℝ)⁻¹ * ∑ i ∈ s, u i := by
  simpa only [vsub_eq_sub, sub_zero, smul_eq_mul] using
    s.centroid_vsub_eq_smul_sum_vsub ℝ (p := u) hs (0 : ℝ)

private lemma centroid_real_mem_Icc {s : Finset ι} (hs : s.Nonempty) {u : ι → ℝ} {a b : ℝ}
    (hu : ∀ i ∈ s, u i ∈ Set.Icc a b) : s.centroid ℝ u ∈ Set.Icc a b := by
  have ha := s.centroid_vsub_eq_smul_sum_vsub ℝ (p := u) hs a
  have hb := s.centroid_vsub_eq_smul_sum_vsub ℝ (p := u) hs b
  simp only [vsub_eq_sub, smul_eq_mul] at ha hb
  have hlo : 0 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, (u i - a) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (hu i hi).1)
  have hhi : (s.card : ℝ)⁻¹ * ∑ i ∈ s, (u i - b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Finset.sum_nonpos fun i hi ↦ sub_nonpos.mpr (hu i hi).2)
  exact ⟨by linarith, by linarith⟩

/-- Sum of squared deviations from the dataset mean $\mathrm{SDAM}(S, u)$. -/
noncomputable def sdam (S : Finset ι) (u : ι → ℝ) : ℝ :=
  ProbabilityTheory.clusterWCSS S u (S.centroid ℝ u)
/-- Unfolding lemma for `sdam`. -/
lemma sdam_def (S : Finset ι) (u : ι → ℝ) :
    sdam S u = ProbabilityTheory.clusterWCSS S u (S.centroid ℝ u) := rfl
/-- Explicit squared-deviation sum formula for `sdam`. -/
@[simp, grind =]
lemma sdam_apply (S : Finset ι) (u : ι → ℝ) :
    sdam S u = ∑ i ∈ S, (u i - S.centroid ℝ u) ^ 2 := by
  rw [sdam_def, ProbabilityTheory.clusterWCSS_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
/-- Nonnegativity of `sdam`. -/
lemma sdam_nonneg (S : Finset ι) (u : ι → ℝ) : 0 ≤ sdam S u :=
  ProbabilityTheory.clusterWCSS_nonneg S u (S.centroid ℝ u)
/-- On the empty pixel set, `sdam` vanishes. -/
lemma sdam_empty (u : ι → ℝ) : sdam (∅ : Finset ι) u = 0 :=
  ProbabilityTheory.clusterWCSS_empty u _
/-- `sdam S u = 0` holds if and only if `u` is constant across `S`. -/
theorem sdam_eq_zero_iff (S : Finset ι) (u : ι → ℝ) :
    sdam S u = 0 ↔ ∀ i ∈ S, ∀ j ∈ S, u i = u j := by
  rw [sdam_def, ProbabilityTheory.clusterWCSS_eq_zero_iff]
  refine ⟨fun h i hi j hj ↦ (h i hi).trans (h j hj).symm, fun h ↦ ?_⟩
  by_cases hS : S.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hS
    have hm := centroid_real_mem_Icc ⟨j₀, hj₀⟩ (a := u j₀) (b := u j₀) fun i hi ↦
      ⟨(h i hi j₀ hj₀).ge, (h i hi j₀ hj₀).le⟩
    exact fun i hi ↦ (le_antisymm hm.2 hm.1).symm ▸ h i hi j₀ hj₀
  · exact fun i hi ↦ absurd ⟨i, hi⟩ hS
/-- Strict positivity characterization of `sdam`. -/
theorem sdam_pos_iff (S : Finset ι) (u : ι → ℝ) :
    0 < sdam S u ↔ S.Nonempty ∧ ∃ i ∈ S, ∃ j ∈ S, u i ≠ u j := by
  rw [lt_iff_le_and_ne, and_iff_right (sdam_nonneg S u), ne_comm, ne_eq, sdam_eq_zero_iff]
  push Not
  exact ⟨fun ⟨i, hi, j, hj, hne⟩ ↦ ⟨⟨i, hi⟩, i, hi, j, hj, hne⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Sum of squared deviations from the class means $\mathrm{SDCM}(C, K, u)$. -/
noncomputable def sdcm (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) : ℝ :=
  ProbabilityTheory.partitionWCSS C K u (fun c ↦ (K c).centroid ℝ u)
/-- Unfolding lemma for `sdcm`. -/
lemma sdcm_def (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    sdcm C K u = ProbabilityTheory.partitionWCSS C K u (fun c ↦ (K c).centroid ℝ u) := rfl
/-- `sdcm` decomposes as the sum of per-cluster `sdam` values. -/
lemma sdcm_eq_sum_sdam (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    sdcm C K u = ∑ c ∈ C, sdam (K c) u := by
  rw [sdcm_def, ProbabilityTheory.partitionWCSS_apply]; rfl
/-- Explicit double-sum formula for `sdcm`. -/
@[simp, grind =]
lemma sdcm_apply (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    sdcm C K u = ∑ c ∈ C, ∑ i ∈ K c, (u i - (K c).centroid ℝ u) ^ 2 := by
  rw [sdcm_eq_sum_sdam]; exact Finset.sum_congr rfl fun c _ ↦ sdam_apply (K c) u
/-- Nonnegativity of `sdcm`. -/
lemma sdcm_nonneg (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) : 0 ≤ sdcm C K u :=
  ProbabilityTheory.partitionWCSS_nonneg C K u _
/-- On an empty cluster-label set, `sdcm` vanishes. -/
lemma sdcm_empty_clusters (K : α → Finset ι) (u : ι → ℝ) : sdcm (∅ : Finset α) K u = 0 :=
  ProbabilityTheory.partitionWCSS_empty_clusters K u _
/-- `sdcm C K u = 0` holds if and only if `u` is constant within every cluster `K c` (`c ∈ C`). -/
theorem sdcm_eq_zero_iff (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    sdcm C K u = 0 ↔ ∀ c ∈ C, ∀ i ∈ K c, ∀ j ∈ K c, u i = u j := by
  rw [sdcm_eq_sum_sdam, Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sdam_nonneg (K c) u]
  exact forall₂_congr fun c _ ↦ sdam_eq_zero_iff (K c) u

/-- Between-cluster sum of squares $\mathrm{BCSS}(S, C, K, u)$. -/
noncomputable def betweenClusterSS (S : Finset ι) (C : Finset α) (K : α → Finset ι)
    (u : ι → ℝ) : ℝ :=
  ∑ c ∈ C, ((K c).card : ℝ) * ((K c).centroid ℝ u - S.centroid ℝ u) ^ 2
/-- Unfolding lemma for `betweenClusterSS`. -/
lemma betweenClusterSS_def (S : Finset ι) (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    betweenClusterSS S C K u =
      ∑ c ∈ C, ((K c).card : ℝ) * ((K c).centroid ℝ u - S.centroid ℝ u) ^ 2 := rfl
/-- Pointwise evaluation of `betweenClusterSS`. -/
@[simp, grind =]
lemma betweenClusterSS_apply (S : Finset ι) (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    betweenClusterSS S C K u =
      ∑ c ∈ C, ((K c).card : ℝ) * ((K c).centroid ℝ u - S.centroid ℝ u) ^ 2 := rfl
/-- Nonnegativity of `betweenClusterSS`. -/
lemma betweenClusterSS_nonneg (S : Finset ι) (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    0 ≤ betweenClusterSS S C K u :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
/-- `betweenClusterSS S C K u = 0` holds iff every nonempty cluster shares `S.centroid ℝ u`. -/
theorem betweenClusterSS_eq_zero_iff (S : Finset ι) (C : Finset α) (K : α → Finset ι)
    (u : ι → ℝ) : betweenClusterSS S C K u = 0 ↔
      ∀ c ∈ C, (K c).Nonempty → (K c).centroid ℝ u = S.centroid ℝ u := by
  rw [betweenClusterSS_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun c _ ↦ ⟨fun h hc ↦ ?_, fun h ↦ ?_⟩
  · exact (mul_eq_zero.mp h).elim (fun h0 ↦ absurd (Nat.cast_eq_zero.mp h0) hc.card_ne_zero)
      fun hsq ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · by_cases hc : (K c).Nonempty
    · rw [h hc, sub_self, zero_pow two_ne_zero, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- **Exact Huygens / ANOVA variance decomposition**: for any `IsClusterPartition S C K` (even with
empty clusters), total `sdam` splits as `sdcm` plus `betweenClusterSS`. -/
theorem sdam_eq_sdcm_add_betweenClusterSS [DecidableEq ι] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K) (u : ι → ℝ) :
    sdam S u = sdcm C K u + betweenClusterSS S C K u := by
  rw [sdam_def, ProbabilityTheory.clusterWCSS_apply, hpart.sum_biUnion, sdcm_def,
    ProbabilityTheory.partitionWCSS_apply, betweenClusterSS_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← ProbabilityTheory.clusterWCSS_apply]
  by_cases hc : (K c).Nonempty
  · rw [ProbabilityTheory.clusterWCSS_eq_centroid_add hc u (S.centroid ℝ u), Real.norm_eq_abs,
      sq_abs]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc, ProbabilityTheory.clusterWCSS_empty,
      ProbabilityTheory.clusterWCSS_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
/-- For any cluster partition of `S`, within-cluster `sdcm` never exceeds total `sdam`. -/
theorem sdcm_le_sdam [DecidableEq ι] {S : Finset ι} {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition S C K) (u : ι → ℝ) :
    sdcm C K u ≤ sdam S u := by
  rw [sdam_eq_sdcm_add_betweenClusterSS hpart u]; linarith [betweenClusterSS_nonneg S C K u]
/-- Equality `sdcm C K u = sdam S u` holds for a cluster partition iff every nonempty cluster
`K c` (`c ∈ C`) has centroid equal to `S.centroid ℝ u`. -/
theorem sdcm_eq_sdam_iff [DecidableEq ι] {S : Finset ι} {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition S C K) (u : ι → ℝ) :
    sdcm C K u = sdam S u ↔
      ∀ c ∈ C, (K c).Nonempty → (K c).centroid ℝ u = S.centroid ℝ u := by
  rw [sdam_eq_sdcm_add_betweenClusterSS hpart u, ← betweenClusterSS_eq_zero_iff S C K u]
  constructor <;> intro h <;> linarith

/-- Goodness of variance fit $\mathrm{GVF} = (\mathrm{SDAM} - \mathrm{SDCM}) / \mathrm{SDAM}$. -/
noncomputable def gvf (S : Finset ι) (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) : ℝ :=
  (sdam S u - sdcm C K u) / sdam S u
/-- Unfolding lemma for `gvf`. -/
lemma gvf_def (S : Finset ι) (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    gvf S C K u = (sdam S u - sdcm C K u) / sdam S u := rfl
/-- Pointwise evaluation of `gvf`. -/
@[simp, grind =]
lemma gvf_apply (S : Finset ι) (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    gvf S C K u = (sdam S u - sdcm C K u) / sdam S u := rfl
/-- Under `IsClusterPartition S C K`, `gvf` equals `betweenClusterSS / sdam`. -/
theorem gvf_eq_betweenClusterSS_div [DecidableEq ι] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K) (u : ι → ℝ) :
    gvf S C K u = betweenClusterSS S C K u / sdam S u := by
  have h := sdam_eq_sdcm_add_betweenClusterSS hpart u; rw [gvf_def]; congr 1; linarith
/-- When `0 < sdam S u`, `gvf S C K u = 1 - sdcm C K u / sdam S u`. -/
theorem gvf_eq_one_sub_div {S : Finset ι} (C : Finset α) (K : α → Finset ι) {u : ι → ℝ}
    (hpos : 0 < sdam S u) : gvf S C K u = 1 - sdcm C K u / sdam S u := by
  rw [gvf_def, sub_div, div_self hpos.ne']
/-- Nonnegativity of `gvf` for any cluster partition of `S`. -/
theorem gvf_nonneg [DecidableEq ι] {S : Finset ι} {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition S C K) (u : ι → ℝ) : 0 ≤ gvf S C K u := by
  rw [gvf_eq_betweenClusterSS_div hpart u]
  exact div_nonneg (betweenClusterSS_nonneg S C K u) (sdam_nonneg S u)
/-- Upper bound `gvf S C K u ≤ 1`. -/
theorem gvf_le_one (S : Finset ι) (C : Finset α) (K : α → Finset ι) (u : ι → ℝ) :
    gvf S C K u ≤ 1 := by
  rw [gvf_def]
  by_cases h0 : sdam S u = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (sdam_nonneg S u) (Ne.symm h0))]; linarith [sdcm_nonneg C K u]
/-- When `0 < sdam S u`, `gvf S C K u = 1` holds if and only if `sdcm C K u = 0`. -/
theorem gvf_eq_one_iff {S : Finset ι} (C : Finset α) (K : α → Finset ι) {u : ι → ℝ}
    (hpos : 0 < sdam S u) : gvf S C K u = 1 ↔ sdcm C K u = 0 := by
  rw [gvf_def, div_eq_one_iff_eq hpos.ne']; constructor <;> intro h <;> linarith
/-- When `0 < sdam S u` and `IsClusterPartition S C K`, `gvf S C K u = 0` holds iff every
nonempty cluster has centroid equal to `S.centroid ℝ u`. -/
theorem gvf_eq_zero_iff [DecidableEq ι] {S : Finset ι} {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition S C K) {u : ι → ℝ} (hpos : 0 < sdam S u) :
    gvf S C K u = 0 ↔
      ∀ c ∈ C, (K c).Nonempty → (K c).centroid ℝ u = S.centroid ℝ u := by
  rw [gvf_def, div_eq_zero_iff, or_iff_left hpos.ne', sub_eq_zero, eq_comm,
    sdcm_eq_sdam_iff hpart u]
/-- A single cluster `{c₀}` mapping to `S` forms a valid `IsClusterPartition` of `S`. -/
lemma isClusterPartition_singleton [DecidableEq ι] (S : Finset ι) (c₀ : α) :
    ProbabilityTheory.IsClusterPartition S {c₀} (fun _ ↦ S) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  exact ⟨Finset.singleton_biUnion, by
    rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton c₀ _⟩
/-- Initial single-cluster ($k = 1$) identity: `sdcm {c₀} (fun _ ↦ S) u = sdam S u`. -/
theorem sdcm_singleton (S : Finset ι) (c₀ : α) (u : ι → ℝ) :
    sdcm {c₀} (fun _ ↦ S) u = sdam S u := by rw [sdcm_eq_sum_sdam, Finset.sum_singleton]
/-- Initial single-cluster ($k = 1$) identity: `gvf S {c₀} (fun _ ↦ S) u = 0`. -/
theorem gvf_singleton (S : Finset ι) (c₀ : α) (u : ι → ℝ) :
    gvf S {c₀} (fun _ ↦ S) u = 0 := by rw [gvf_def, sdcm_singleton, sub_self, zero_div]

/-- **Jenks / Lloyd regrouping SDCM descent**: regrouping `S` into Voronoi clusters around current
class centroids monotonically decreases (or preserves) `sdcm`. -/
theorem sdcm_voronoiRegroup_le [DecidableEq ι] [DecidableEq α] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K) {assign : ι → α}
    (hassign : ∀ i ∈ S, assign i ∈ C) (u : ι → ℝ)
    (hvor : ∀ i ∈ S, ∀ c ∈ C,
      |u i - (K (assign i)).centroid ℝ u| ≤ |u i - (K c).centroid ℝ u|) :
    sdcm C (ProbabilityTheory.voronoiCluster S assign) u ≤ sdcm C K u := by
  rw [sdcm_def, sdcm_def]
  refine ProbabilityTheory.partitionWCSS_lloydStep_le hpart hassign u
    (fun c ↦ (K c).centroid ℝ u) fun i hi c hc ↦ ?_
  simpa only [Real.norm_eq_abs] using hvor i hi c hc
/-- **Jenks / Lloyd regrouping GVF ascent**: when `0 < sdam S u`, regrouping `S` into Voronoi
clusters around current class centroids monotonically increases (or preserves) `gvf`. -/
theorem gvf_le_gvf_voronoiRegroup [DecidableEq ι] [DecidableEq α] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K) {assign : ι → α}
    (hassign : ∀ i ∈ S, assign i ∈ C) {u : ι → ℝ} (hpos : 0 < sdam S u)
    (hvor : ∀ i ∈ S, ∀ c ∈ C,
      |u i - (K (assign i)).centroid ℝ u| ≤ |u i - (K c).centroid ℝ u|) :
    gvf S C K u ≤ gvf S C (ProbabilityTheory.voronoiCluster S assign) u := by
  rw [gvf_def, gvf_def, div_le_div_iff_of_pos_right hpos]
  linarith [sdcm_voronoiRegroup_le hpart hassign u hvor]
/-- Splitting any finite set `A₁ ∪ A₂` into two disjoint subsets decreases or preserves `sdam`. -/
theorem sdam_add_sdam_le_sdam_union [DecidableEq ι] {A₁ A₂ : Finset ι} (hdisj : Disjoint A₁ A₂)
    (u : ι → ℝ) : sdam A₁ u + sdam A₂ u ≤ sdam (A₁ ∪ A₂) u := by
  let μ : ℝ := (A₁ ∪ A₂).centroid ℝ u
  rw [sdam_def (A₁ ∪ A₂) u, ProbabilityTheory.clusterWCSS_apply, Finset.sum_union hdisj,
    ← ProbabilityTheory.clusterWCSS_apply, ← ProbabilityTheory.clusterWCSS_apply, sdam_def,
    sdam_def]
  exact add_le_add (ProbabilityTheory.clusterWCSS_centroid_le A₁ u μ)
    (ProbabilityTheory.clusterWCSS_centroid_le A₂ u μ)

/-- Cluster family obtained by splitting cluster `c₀` into `A₁` (at `c₀`) and `A₂` (at `c₁`). -/
def splitCluster [DecidableEq α] (K : α → Finset ι) (c₀ c₁ : α) (A₁ A₂ : Finset ι) :
    α → Finset ι := Function.update (Function.update K c₀ A₁) c₁ A₂
/-- Unfolding lemma for `splitCluster`. -/
lemma splitCluster_def [DecidableEq α] (K : α → Finset ι) (c₀ c₁ : α) (A₁ A₂ : Finset ι) :
    splitCluster K c₀ c₁ A₁ A₂ = Function.update (Function.update K c₀ A₁) c₁ A₂ := rfl
/-- Evaluation of `splitCluster` at the newly added label `c₁`. -/
@[simp, grind =]
lemma splitCluster_apply_new [DecidableEq α] (K : α → Finset ι) (c₀ c₁ : α)
    (A₁ A₂ : Finset ι) : splitCluster K c₀ c₁ A₁ A₂ c₁ = A₂ := by simp [splitCluster_def]
/-- Evaluation of `splitCluster` at `c₀` when `c₁ ≠ c₀`. -/
lemma splitCluster_apply_old [DecidableEq α] (K : α → Finset ι) {c₀ c₁ : α} (hne : c₁ ≠ c₀)
    (A₁ A₂ : Finset ι) : splitCluster K c₀ c₁ A₁ A₂ c₀ = A₁ := by
  simp [splitCluster_def, hne.symm]
/-- Evaluation of `splitCluster` at any untouched label `c` distinct from `c₀` and `c₁`. -/
lemma splitCluster_apply_other [DecidableEq α] (K : α → Finset ι) {c₀ c₁ c : α} (hc₀ : c ≠ c₀)
    (hc₁ : c ≠ c₁) (A₁ A₂ : Finset ι) : splitCluster K c₀ c₁ A₁ A₂ c = K c := by
  simp [splitCluster_def, hc₀, hc₁]
/-- Splitting cluster `c₀ ∈ C` (`K c₀ = A₁ ∪ A₂`, `Disjoint A₁ A₂`) with a fresh label `c₁ ∉ C`
preserves `IsClusterPartition` over `insert c₁ C`. -/
theorem isClusterPartition_splitCluster [DecidableEq ι] [DecidableEq α] {S : Finset ι}
    {C : Finset α} {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K)
    {c₀ c₁ : α} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∉ C) {A₁ A₂ : Finset ι} (hsplit : K c₀ = A₁ ∪ A₂)
    (hdisj : Disjoint A₁ A₂) :
    ProbabilityTheory.IsClusterPartition S (insert c₁ C) (splitCluster K c₀ c₁ A₁ A₂) := by
  have hne : c₁ ≠ c₀ := fun h ↦ hc₁ (h ▸ hc₀)
  have hK'o : ∀ c ∈ C.erase c₀, splitCluster K c₀ c₁ A₁ A₂ c = K c := fun c hc ↦
    splitCluster_apply_other K (Finset.ne_of_mem_erase hc)
      (by rintro rfl; exact hc₁ (Finset.mem_of_mem_erase hc)) A₁ A₂
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.biUnion_insert, ← Finset.insert_erase hc₀, Finset.biUnion_insert,
      splitCluster_apply_new, splitCluster_apply_old K hne, Finset.biUnion_congr rfl hK'o,
      ← Finset.union_assoc, Finset.union_comm A₂ A₁, ← hsplit, ← Finset.biUnion_insert,
      Finset.insert_erase hc₀, hpart.biUnion_eq]
  · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hc₁]
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [Function.onFun]
      by_cases hx₀ : x = c₀ <;> by_cases hy₀ : y = c₀
      · exact absurd (hx₀.trans hy₀.symm) hxy
      · rw [hx₀, splitCluster_apply_old K hne, hK'o y (Finset.mem_erase.mpr ⟨hy₀, hy⟩)]
        exact (hpart.disjoint hc₀ hy (Ne.symm hy₀)).mono_left (hsplit ▸ Finset.subset_union_left)
      · rw [hy₀, splitCluster_apply_old K hne, hK'o x (Finset.mem_erase.mpr ⟨hx₀, hx⟩)]
        exact (hpart.disjoint hx hc₀ hx₀).mono_right (hsplit ▸ Finset.subset_union_left)
      · rw [hK'o x (Finset.mem_erase.mpr ⟨hx₀, hx⟩), hK'o y (Finset.mem_erase.mpr ⟨hy₀, hy⟩)]
        exact hpart.disjoint hx hy hxy
    · rw [splitCluster_apply_new]
      by_cases hx₀ : x = c₀
      · rw [hx₀, splitCluster_apply_old K hne]; exact hdisj.symm
      · rw [hK'o x (Finset.mem_erase.mpr ⟨hx₀, hx⟩)]
        exact (hpart.disjoint hc₀ hx (Ne.symm hx₀)).mono_left (hsplit ▸ Finset.subset_union_right)
/-- **Cluster-splitting SDCM monotonicity**: splitting cluster `c₀ ∈ C` (`K c₀ = A₁ ∪ A₂`,
`Disjoint A₁ A₂`) into two clusters decreases or preserves `sdcm`. -/
theorem sdcm_split_le [DecidableEq ι] [DecidableEq α] {C : Finset α} {K : α → Finset ι}
    {c₀ c₁ : α} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∉ C) {A₁ A₂ : Finset ι} (hsplit : K c₀ = A₁ ∪ A₂)
    (hdisj : Disjoint A₁ A₂) (u : ι → ℝ) :
    sdcm (insert c₁ C) (splitCluster K c₀ c₁ A₁ A₂) u ≤ sdcm C K u := by
  have hne : c₁ ≠ c₀ := fun h ↦ hc₁ (h ▸ hc₀)
  rw [sdcm_eq_sum_sdam, sdcm_eq_sum_sdam, Finset.sum_insert hc₁,
    ← Finset.add_sum_erase C (fun c ↦ sdam (splitCluster K c₀ c₁ A₁ A₂ c) u) hc₀,
    ← Finset.add_sum_erase C (fun c ↦ sdam (K c) u) hc₀]
  have herase : ∑ c ∈ C.erase c₀, sdam (splitCluster K c₀ c₁ A₁ A₂ c) u =
      ∑ c ∈ C.erase c₀, sdam (K c) u := Finset.sum_congr rfl fun c hc ↦ by
    rw [splitCluster_apply_other K (Finset.ne_of_mem_erase hc)
      (by rintro rfl; exact hc₁ (Finset.mem_of_mem_erase hc)) A₁ A₂]
  rw [herase, splitCluster_apply_new, splitCluster_apply_old K hne, hsplit]
  linarith [sdam_add_sdam_le_sdam_union hdisj u]
/-- **Cluster-splitting GVF monotonicity**: when `0 < sdam S u`, splitting cluster `c₀ ∈ C` into
two disjoint clusters increases or preserves `gvf`. -/
theorem gvf_le_gvf_split [DecidableEq ι] [DecidableEq α] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} {c₀ c₁ : α} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∉ C) {A₁ A₂ : Finset ι}
    (hsplit : K c₀ = A₁ ∪ A₂) (hdisj : Disjoint A₁ A₂) {u : ι → ℝ} (hpos : 0 < sdam S u) :
    gvf S C K u ≤ gvf S (insert c₁ C) (splitCluster K c₀ c₁ A₁ A₂) u := by
  rw [gvf_def, gvf_def, div_le_div_iff_of_pos_right hpos]
  linarith [sdcm_split_le hc₀ hc₁ hsplit hdisj u]

/-- Continuation condition $k < n_{\mathrm{cl.}} \land \mathrm{GVF} < \tau$ of the Jenks loop. -/
def jenksContinues (nCl : ℕ) (τ : ℝ) (k : ℕ) (gvfVal : ℝ) : Prop := k < nCl ∧ gvfVal < τ
/-- Unfolding lemma for `jenksContinues`. -/
lemma jenksContinues_def (nCl : ℕ) (τ : ℝ) (k : ℕ) (gvfVal : ℝ) :
    jenksContinues nCl τ k gvfVal = (k < nCl ∧ gvfVal < τ) := rfl
/-- Characterization of `jenksContinues`. -/
@[simp, grind =]
lemma jenksContinues_iff (nCl : ℕ) (τ : ℝ) (k : ℕ) (gvfVal : ℝ) :
    jenksContinues nCl τ k gvfVal ↔ k < nCl ∧ gvfVal < τ := Iff.rfl
/-- Stopping characterization for the Jenks loop (`nCl ≤ k ∨ τ ≤ gvfVal`). -/
theorem not_jenksContinues_iff (nCl : ℕ) (τ : ℝ) (k : ℕ) (gvfVal : ℝ) :
    ¬ jenksContinues nCl τ k gvfVal ↔ nCl ≤ k ∨ τ ≤ gvfVal := by
  rw [jenksContinues_iff, not_and_or, not_lt, not_lt]

/-- Finite set of distinct intensity values attained by `u` on `S`. -/
noncomputable def intensityLevelValues (S : Finset ι) (u : ι → ℝ) : Finset ℝ := by
  classical exact S.image u
/-- Level-set cluster `{i ∈ S | u i = y}` associated with intensity value `y : ℝ`. -/
noncomputable def intensityLevelCluster (S : Finset ι) (u : ι → ℝ) (y : ℝ) : Finset ι := by
  classical exact S.filter fun i ↦ u i = y
/-- Membership in `intensityLevelValues S u`. -/
@[simp, grind =]
lemma mem_intensityLevelValues_iff (S : Finset ι) (u : ι → ℝ) (y : ℝ) :
    y ∈ intensityLevelValues S u ↔ ∃ i ∈ S, u i = y := by classical simp [intensityLevelValues]
/-- Membership in `intensityLevelCluster S u y`. -/
@[simp, grind =]
lemma mem_intensityLevelCluster_iff (S : Finset ι) (u : ι → ℝ) (y : ℝ) (i : ι) :
    i ∈ intensityLevelCluster S u y ↔ i ∈ S ∧ u i = y := by classical simp [intensityLevelCluster]
/-- The number of distinct intensity levels in `S` is at most `S.card`. -/
theorem card_intensityLevelValues_le (S : Finset ι) (u : ι → ℝ) :
    (intensityLevelValues S u).card ≤ S.card := by classical exact Finset.card_image_le
/-- Partitioning `S` into intensity level sets yields a valid `IsClusterPartition`. -/
theorem isClusterPartition_intensityLevelCluster [DecidableEq ι] (S : Finset ι) (u : ι → ℝ) :
    ProbabilityTheory.IsClusterPartition S (intensityLevelValues S u)
      (intensityLevelCluster S u) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun i ↦ ?_, fun y₁ _ y₂ _ hne ↦ ?_⟩
  · simp only [Finset.mem_biUnion, mem_intensityLevelValues_iff, mem_intensityLevelCluster_iff]
    exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨u i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
  · dsimp only [Function.onFun]
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ?_
    exact ((mem_intensityLevelCluster_iff S u y₁ i).mp hi₁).2.symm.trans
      ((mem_intensityLevelCluster_iff S u y₂ i).mp hi₂).2
/-- On the intensity level-set partition, `sdcm` vanishes identically. -/
theorem sdcm_intensityLevelCluster (S : Finset ι) (u : ι → ℝ) :
    sdcm (intensityLevelValues S u) (intensityLevelCluster S u) u = 0 := by
  rw [sdcm_eq_zero_iff]; intro y _ i hi j hj
  exact ((mem_intensityLevelCluster_iff S u y i).mp hi).2.trans
    ((mem_intensityLevelCluster_iff S u y j).mp hj).2.symm
/-- When `0 < sdam S u`, the intensity level-set partition achieves exact fit `gvf = 1`. -/
theorem gvf_intensityLevelCluster {S : Finset ι} {u : ι → ℝ} (hpos : 0 < sdam S u) :
    gvf S (intensityLevelValues S u) (intensityLevelCluster S u) u = 1 :=
  (gvf_eq_one_iff _ _ hpos).mpr (sdcm_intensityLevelCluster S u)
/-- **Finite-cluster achievability of the Jenks tolerance**: for any `τ ≤ 1` and `0 < sdam S u`,
the level-set partition uses at most `S.card` clusters, achieves `τ ≤ gvf`, and stops. -/
theorem not_jenksContinues_intensityLevelCluster {S : Finset ι} {u : ι → ℝ}
    (hpos : 0 < sdam S u) (nCl : ℕ) {τ : ℝ} (hτ : τ ≤ 1) :
    (intensityLevelValues S u).card ≤ S.card ∧
      τ ≤ gvf S (intensityLevelValues S u) (intensityLevelCluster S u) u ∧
      ¬ jenksContinues nCl τ (intensityLevelValues S u).card
        (gvf S (intensityLevelValues S u) (intensityLevelCluster S u) u) := by
  have hgvf := gvf_intensityLevelCluster hpos
  exact ⟨card_intensityLevelValues_le S u, hgvf ▸ hτ,
    (not_jenksContinues_iff _ _ _ _).mpr (Or.inr (hgvf ▸ hτ))⟩
end JenksVarianceAndGVF

section UnivariateVoronoiAndThresholds
variable {ι α : Type*}

private lemma abs_sub_le_abs_sub_iff_le_midpoint {a b : ℝ} (hab : a < b) (x : ℝ) :
    |x - a| ≤ |x - b| ↔ x ≤ (a + b) / 2 := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith
private lemma abs_sub_le_abs_sub_iff_midpoint_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    |x - b| ≤ |x - a| ↔ (a + b) / 2 ≤ x := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith
private lemma abs_sub_lt_abs_sub_iff_midpoint_lt {a b : ℝ} (hab : a < b) (x : ℝ) :
    |x - b| < |x - a| ↔ (a + b) / 2 < x := by
  rw [← sq_lt_sq]; constructor <;> intro h <;> nlinarith

/-- For strictly increasing 1D centers `μ : Fin (k + 1) → ℝ`, `j` minimizes `|x - μ j|` over all
`j'` iff `x` lies in the closed midpoint interval around `μ j`. -/
theorem forall_abs_sub_le_iff_midpoint {k : ℕ} {μ : Fin (k + 1) → ℝ} (hμ : StrictMono μ)
    (x : ℝ) (j : Fin (k + 1)) :
    (∀ j' : Fin (k + 1), |x - μ j| ≤ |x - μ j'|) ↔
      (∀ h : 0 < j.val, (μ ⟨j.val - 1, by omega⟩ + μ j) / 2 ≤ x) ∧
        (∀ h : j.val < k, x ≤ (μ j + μ ⟨j.val + 1, by omega⟩) / 2) := by
  refine ⟨fun hall ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun ⟨hleft, hright⟩ j' ↦ ?_⟩
  · have hlt : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) < j := by change j.val - 1 < j.val; omega
    exact (abs_sub_le_abs_sub_iff_midpoint_le (hμ hlt) x).mp (hall _)
  · have hlt : j < (⟨j.val + 1, by omega⟩ : Fin (k + 1)) := by change j.val < j.val + 1; omega
    exact (abs_sub_le_abs_sub_iff_le_midpoint (hμ hlt) x).mp (hall _)
  · rcases lt_trichotomy j' j with hlt | rfl | hgt
    · have hle : j' ≤ ⟨j.val - 1, by omega⟩ := by
        change j'.val ≤ j.val - 1; have : j'.val < j.val := hlt; omega
      rw [abs_sub_le_abs_sub_iff_midpoint_le (hμ hlt) x]
      linarith [hμ.monotone hle, hleft (Nat.zero_lt_of_lt hlt)]
    · exact le_rfl
    · have hjlt : j.val < k := by have : j.val < j'.val := hgt; omega
      have hle : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) ≤ j' := by
        change j.val + 1 ≤ j'.val; have : j.val < j'.val := hgt; omega
      rw [abs_sub_le_abs_sub_iff_le_midpoint (hμ hgt) x]
      linarith [hμ.monotone hle, hright hjlt]

/-- Finite set of cluster indices in `Fin (k + 1)` minimizing `|x - μ j|`. -/
noncomputable def voronoiMinimizers {k : ℕ} (μ : Fin (k + 1) → ℝ) (x : ℝ) :
    Finset (Fin (k + 1)) := by
  classical exact Finset.univ.filter fun j ↦ ∀ j', |x - μ j| ≤ |x - μ j'|
/-- Membership characterization for `voronoiMinimizers`. -/
@[simp, grind =]
lemma mem_voronoiMinimizers_iff {k : ℕ} (μ : Fin (k + 1) → ℝ) (x : ℝ) (j : Fin (k + 1)) :
    j ∈ voronoiMinimizers μ x ↔ ∀ j', |x - μ j| ≤ |x - μ j'| := by
  classical simp [voronoiMinimizers]
/-- `voronoiMinimizers μ x` is nonempty for every `μ : Fin (k + 1) → ℝ` and `x : ℝ`. -/
lemma voronoiMinimizers_nonempty {k : ℕ} (μ : Fin (k + 1) → ℝ) (x : ℝ) :
    (voronoiMinimizers μ x).Nonempty := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin (k + 1) ↦ |x - μ j|) Finset.univ_nonempty
  exact ⟨j₀, (mem_voronoiMinimizers_iff μ x j₀).mpr fun j' ↦ hj₀ j' (Finset.mem_univ j')⟩

/-- Canonical 1D Voronoi cluster assignment breaking ties by smallest index in `Fin (k + 1)`. -/
noncomputable def voronoiAssign1D {k : ℕ} (μ : Fin (k + 1) → ℝ) (u : ι → ℝ) (i : ι) :
    Fin (k + 1) := (voronoiMinimizers μ (u i)).min' (voronoiMinimizers_nonempty μ (u i))
/-- Unfolding lemma for `voronoiAssign1D`. -/
lemma voronoiAssign1D_def {k : ℕ} (μ : Fin (k + 1) → ℝ) (u : ι → ℝ) (i : ι) :
    voronoiAssign1D μ u i =
      (voronoiMinimizers μ (u i)).min' (voronoiMinimizers_nonempty μ (u i)) := rfl
/-- `voronoiAssign1D μ u i` minimizes `|u i - μ j|` over all `j : Fin (k + 1)`. -/
theorem voronoiAssign1D_dist_le {k : ℕ} (μ : Fin (k + 1) → ℝ) (u : ι → ℝ) (i : ι)
    (j' : Fin (k + 1)) : |u i - μ (voronoiAssign1D μ u i)| ≤ |u i - μ j'| :=
  (mem_voronoiMinimizers_iff μ (u i) _).mp (Finset.min'_mem _ _) j'
/-- Smallest-index tie-breaking property of `voronoiAssign1D`. -/
theorem voronoiAssign1D_le_of_dist_le {k : ℕ} (μ : Fin (k + 1) → ℝ) {u : ι → ℝ} {i : ι}
    {j : Fin (k + 1)} (hj : ∀ j', |u i - μ j| ≤ |u i - μ j'|) : voronoiAssign1D μ u i ≤ j :=
  Finset.min'_le _ j ((mem_voronoiMinimizers_iff μ (u i) j).mpr hj)
/-- `voronoiAssign1D μ u i = j` holds iff `j` strictly beats all smaller indices and beats or ties
all indices in `Fin (k + 1)`. -/
theorem voronoiAssign1D_eq_iff {k : ℕ} (μ : Fin (k + 1) → ℝ) (u : ι → ℝ) (i : ι)
    (j : Fin (k + 1)) :
    voronoiAssign1D μ u i = j ↔
      (∀ j' < j, |u i - μ j| < |u i - μ j'|) ∧ ∀ j', |u i - μ j| ≤ |u i - μ j'| := by
  refine ⟨?_, fun ⟨hstrict, hall⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨fun j' hj' ↦ lt_of_le_of_ne (voronoiAssign1D_dist_le μ u i j') fun heq ↦ ?_,
      voronoiAssign1D_dist_le μ u i⟩
    exact not_lt_of_ge
      (voronoiAssign1D_le_of_dist_le μ fun m ↦ heq ▸ voronoiAssign1D_dist_le μ u i m) hj'
  · rcases lt_or_eq_of_le (voronoiAssign1D_le_of_dist_le μ hall) with hlt | heq
    · exact absurd (voronoiAssign1D_dist_le μ u i j) (not_le_of_gt (hstrict _ hlt))
    · exact heq

/-- **1D Voronoi midpoint-interval characterization**: for `StrictMono μ`, `voronoiAssign1D μ u i`
equals `j` iff `u i` lies in `(μ (j - 1) + μ j) / 2 < u i ≤ (μ j + μ (j + 1)) / 2`. -/
theorem voronoiAssign1D_eq_iff_midpoint {k : ℕ} {μ : Fin (k + 1) → ℝ} (hμ : StrictMono μ)
    (u : ι → ℝ) (i : ι) (j : Fin (k + 1)) :
    voronoiAssign1D μ u i = j ↔
      (∀ h : 0 < j.val, (μ ⟨j.val - 1, by omega⟩ + μ j) / 2 < u i) ∧
        (∀ h : j.val < k, u i ≤ (μ j + μ ⟨j.val + 1, by omega⟩) / 2) := by
  rw [voronoiAssign1D_eq_iff, forall_abs_sub_le_iff_midpoint hμ]
  refine ⟨fun ⟨hstrict, _, hright⟩ ↦ ⟨fun h ↦ ?_, hright⟩,
    fun ⟨hleft, hright⟩ ↦ ⟨fun j' hj' ↦ ?_, fun h ↦ (hleft h).le, hright⟩⟩
  · have hlt : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) < j := by change j.val - 1 < j.val; omega
    exact (abs_sub_lt_abs_sub_iff_midpoint_lt (hμ hlt) (u i)).mp (hstrict _ hlt)
  · have hle : j' ≤ ⟨j.val - 1, by omega⟩ := by
      change j'.val ≤ j.val - 1; have : j'.val < j.val := hj'; omega
    rw [abs_sub_lt_abs_sub_iff_midpoint_lt (hμ hj') (u i)]
    linarith [hμ.monotone hle, hleft (Nat.zero_lt_of_lt hj')]
/-- Membership in `voronoiCluster S (voronoiAssign1D μ u) j` under `StrictMono μ` is characterized
by lying in the contiguous midpoint interval of `μ`. -/
theorem mem_voronoiCluster_voronoiAssign1D_iff {k : ℕ} {μ : Fin (k + 1) → ℝ} (hμ : StrictMono μ)
    (S : Finset ι) (u : ι → ℝ) (j : Fin (k + 1)) (i : ι) :
    i ∈ ProbabilityTheory.voronoiCluster S (voronoiAssign1D μ u) j ↔
      i ∈ S ∧ (∀ h : 0 < j.val, (μ ⟨j.val - 1, by omega⟩ + μ j) / 2 < u i) ∧
        (∀ h : j.val < k, u i ≤ (μ j + μ ⟨j.val + 1, by omega⟩) / 2) := by
  rw [ProbabilityTheory.mem_voronoiCluster_iff, voronoiAssign1D_eq_iff_midpoint hμ]
/-- **Order-convexity of 1D Voronoi optimality**: for any nearest-center assignment under
`StrictMono μ`, if `i₁, i₂` belong to cluster `j` and `u i₁ ≤ u i ≤ u i₂`, `j` minimizes distance
for `i`. -/
theorem abs_sub_le_of_mem_voronoiCluster_of_mem_Icc {k : ℕ} {μ : Fin (k + 1) → ℝ}
    (hμ : StrictMono μ) {S : Finset ι} {assign : ι → Fin (k + 1)} {u : ι → ℝ}
    (hvor : ∀ p ∈ S, ∀ j', |u p - μ (assign p)| ≤ |u p - μ j'|) {j : Fin (k + 1)}
    {i₁ i₂ i : ι} (hi₁ : i₁ ∈ ProbabilityTheory.voronoiCluster S assign j)
    (hi₂ : i₂ ∈ ProbabilityTheory.voronoiCluster S assign j)
    (hu : u i₁ ≤ u i ∧ u i ≤ u i₂) (j' : Fin (k + 1)) : |u i - μ j| ≤ |u i - μ j'| := by
  rw [ProbabilityTheory.mem_voronoiCluster_iff] at hi₁ hi₂
  have h₁ := (forall_abs_sub_le_iff_midpoint hμ (u i₁) j).mp (hi₁.2 ▸ hvor i₁ hi₁.1)
  have h₂ := (forall_abs_sub_le_iff_midpoint hμ (u i₂) j).mp (hi₂.2 ▸ hvor i₂ hi₂.1)
  exact ((forall_abs_sub_le_iff_midpoint hμ (u i) j).mpr
    ⟨fun h ↦ (h₁.1 h).trans hu.1, fun h ↦ hu.2.trans (h₂.2 h)⟩) j'
/-- **Order-convexity of 1D Jenks / Voronoi clusters**: under `StrictMono μ` and `voronoiAssign1D`,
each cluster is convex with respect to pixel intensity order. -/
theorem mem_voronoiCluster_voronoiAssign1D_of_mem_Icc {k : ℕ} {μ : Fin (k + 1) → ℝ}
    (hμ : StrictMono μ) {S : Finset ι} {u : ι → ℝ} {j : Fin (k + 1)} {i₁ i₂ i : ι}
    (hi₁ : i₁ ∈ ProbabilityTheory.voronoiCluster S (voronoiAssign1D μ u) j)
    (hi₂ : i₂ ∈ ProbabilityTheory.voronoiCluster S (voronoiAssign1D μ u) j)
    (hi : i ∈ S) (hu : u i₁ ≤ u i ∧ u i ≤ u i₂) :
    i ∈ ProbabilityTheory.voronoiCluster S (voronoiAssign1D μ u) j := by
  rw [mem_voronoiCluster_voronoiAssign1D_iff hμ] at hi₁ hi₂ ⊢
  exact ⟨hi, fun h ↦ lt_of_lt_of_le (hi₁.2.1 h) hu.1, fun h ↦ hu.2.trans (hi₂.2.2 h)⟩

/-- Threshold-based 1D segmentation partitioning `S` into `k + 1` intensity-interval clusters from
`k` breakpoints `b : Fin k → ℝ`. -/
noncomputable def thresholdCluster {k : ℕ} (S : Finset ι) (b : Fin k → ℝ) (u : ι → ℝ)
    (j : Fin (k + 1)) : Finset ι := by
  classical exact S.filter fun i ↦
    (∀ h : 0 < j.val, b ⟨j.val - 1, by omega⟩ < u i) ∧ (∀ h : j.val < k, u i ≤ b ⟨j.val, h⟩)
/-- Membership characterization for `thresholdCluster`. -/
@[simp, grind =]
lemma mem_thresholdCluster_iff {k : ℕ} (S : Finset ι) (b : Fin k → ℝ) (u : ι → ℝ)
    (j : Fin (k + 1)) (i : ι) :
    i ∈ thresholdCluster S b u j ↔
      i ∈ S ∧ (∀ h : 0 < j.val, b ⟨j.val - 1, by omega⟩ < u i) ∧
        (∀ h : j.val < k, u i ≤ b ⟨j.val, h⟩) := by classical simp [thresholdCluster]
/-- For `Monotone b`, `thresholdCluster S b u` forms a valid `IsClusterPartition` of `S`. -/
theorem isClusterPartition_thresholdCluster [DecidableEq ι] {k : ℕ} (S : Finset ι)
    {b : Fin k → ℝ} (hb : Monotone b) (u : ι → ℝ) :
    ProbabilityTheory.IsClusterPartition S Finset.univ (thresholdCluster S b u) := by
  classical
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun i ↦ ?_, fun j₁ _ j₂ _ hne ↦ ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_thresholdCluster_iff]
    refine ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦ ?_⟩
    let A : Finset (Fin k) := Finset.univ.filter fun m ↦ u i ≤ b m
    by_cases hA : A.Nonempty
    · let m₀ : Fin k := A.min' hA
      refine ⟨m₀.castSucc, hi, fun hpos ↦ ?_, fun _ ↦ ?_⟩
      · have hlt : (⟨m₀.val - 1, by omega⟩ : Fin k) < m₀ := by
          change m₀.val - 1 < m₀.val; rw [Fin.val_castSucc] at hpos; omega
        by_contra hle; push Not at hle
        have hmem : (⟨m₀.val - 1, by omega⟩ : Fin k) ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa only [Fin.val_castSucc] using hle
        exact not_lt_of_ge (Finset.min'_le A _ hmem) hlt
      · have hm₀ : m₀ ∈ A := Finset.min'_mem A hA
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm₀; exact hm₀
    · refine ⟨Fin.last k, hi, fun hpos ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl k)⟩
      by_contra hle; push Not at hle
      exact hA ⟨⟨k - 1, by simp [Fin.val_last] at hpos; omega⟩,
        by simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] using hle⟩
  · dsimp only [Function.onFun]
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have haux : ∀ {p q : Fin (k + 1)}, p < q →
        i ∈ thresholdCluster S b u p → i ∈ thresholdCluster S b u q → False := by
      intro p q hlt hp hq
      rw [mem_thresholdCluster_iff] at hp hq
      have hp_lt : p.val < k := by have : p.val < q.val := hlt; omega
      have hle_idx : (⟨p.val, hp_lt⟩ : Fin k) ≤ ⟨q.val - 1, by omega⟩ := by
        change p.val ≤ q.val - 1; have : p.val < q.val := hlt; omega
      linarith [hb hle_idx, hp.2.2 hp_lt, hq.2.1 (Nat.zero_lt_of_lt hlt)]
    exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ haux hlt hi₁ hi₂) fun hgt ↦ haux hgt hi₂ hi₁

/-- Midpoint thresholds `(μ m + μ (m + 1)) / 2` between consecutive 1D cluster centers. -/
noncomputable def voronoiMidpoints {k : ℕ} (μ : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun m ↦ (μ m.castSucc + μ m.succ) / 2
/-- Pointwise evaluation of `voronoiMidpoints`. -/
@[simp, grind =]
lemma voronoiMidpoints_apply {k : ℕ} (μ : Fin (k + 1) → ℝ) (m : Fin k) :
    voronoiMidpoints μ m = (μ m.castSucc + μ m.succ) / 2 := rfl
/-- Strictly increasing centers induce strictly increasing midpoint thresholds. -/
theorem strictMono_voronoiMidpoints {k : ℕ} {μ : Fin (k + 1) → ℝ} (hμ : StrictMono μ) :
    StrictMono (voronoiMidpoints μ) := fun m₁ m₂ hlt ↦ by
  simp only [voronoiMidpoints_apply]
  linarith [hμ (Fin.castSucc_lt_castSucc_iff.mpr hlt), hμ (Fin.succ_lt_succ_iff.mpr hlt)]
/-- Under `StrictMono μ`, 1D Voronoi clusters coincide with `thresholdCluster` at midpoints. -/
theorem voronoiCluster_voronoiAssign1D_eq_thresholdCluster {k : ℕ} {μ : Fin (k + 1) → ℝ}
    (hμ : StrictMono μ) (S : Finset ι) (u : ι → ℝ) (j : Fin (k + 1)) :
    ProbabilityTheory.voronoiCluster S (voronoiAssign1D μ u) j =
      thresholdCluster S (voronoiMidpoints μ) u j := by
  ext i
  rw [mem_voronoiCluster_voronoiAssign1D_iff hμ, mem_thresholdCluster_iff]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun h ↦ ?_) (forall_congr' fun h ↦ ?_)
  · have hsucc : (⟨j.val - 1, by omega⟩ : Fin k).succ = j := by ext; simp; omega
    simp only [voronoiMidpoints_apply, Fin.castSucc_mk, hsucc]
  · have hcast : (⟨j.val, h⟩ : Fin k).castSucc = j := by ext; simp
    have hsucc : (⟨j.val, h⟩ : Fin k).succ = ⟨j.val + 1, by omega⟩ := by ext; simp
    simp only [voronoiMidpoints_apply, hcast, hsucc]

/-- Piecewise-constant segmented image assigning `i ∈ K c` its centroid `(K c).centroid ℝ u`. -/
noncomputable def clusterSegmentedImage [DecidableEq ι] (C : Finset α) (K : α → Finset ι)
    (u : ι → ℝ) (i : ι) : ℝ :=
  if ∃ c ∈ C, i ∈ K c then ∑ c ∈ C, if i ∈ K c then (K c).centroid ℝ u else 0 else u i
/-- Unfolding lemma for `clusterSegmentedImage`. -/
lemma clusterSegmentedImage_def [DecidableEq ι] (C : Finset α) (K : α → Finset ι)
    (u : ι → ℝ) (i : ι) :
    clusterSegmentedImage C K u i =
      if ∃ c ∈ C, i ∈ K c then ∑ c ∈ C, if i ∈ K c then (K c).centroid ℝ u else 0 else u i := rfl
/-- On pairwise disjoint clusters, `clusterSegmentedImage` equals `(K c).centroid ℝ u` on `K c`. -/
theorem clusterSegmentedImage_eq_centroid [DecidableEq ι] {C : Finset α} {K : α → Finset ι}
    (hdisj : (C : Set α).PairwiseDisjoint K) (u : ι → ℝ) {c : α} (hc : c ∈ C) {i : ι}
    (hi : i ∈ K c) : clusterSegmentedImage C K u i = (K c).centroid ℝ u := by
  classical
  rw [clusterSegmentedImage_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨c, hc, hi⟩ h,
    Finset.sum_eq_single c]
  · simp [hi]
  · intro c' hc' hne
    have hnot : i ∉ K c' := fun hi' ↦ Finset.disjoint_left.mp (hdisj hc' hc hne) hi' hi
    simp [hnot]
  · exact fun hc_not ↦ absurd hc hc_not
/-- For `IsClusterPartition S C K`, `clusterSegmentedImage` equals `(K c).centroid ℝ u` on `K c`. -/
theorem clusterSegmentedImage_apply_of_mem [DecidableEq ι] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K) (u : ι → ℝ) {c : α}
    (hc : c ∈ C) {i : ι} (hi : i ∈ K c) : clusterSegmentedImage C K u i = (K c).centroid ℝ u :=
  clusterSegmentedImage_eq_centroid hpart.pairwiseDisjoint u hc hi
/-- Under `IsClusterPartition S C K`, `clusterSegmentedImage` preserves `[a, b]` bounds on `S`. -/
theorem clusterSegmentedImage_mem_Icc_of_mem [DecidableEq ι] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K) {u : ι → ℝ}
    {a b : ℝ} (hu : ∀ j ∈ S, u j ∈ Set.Icc a b) {i : ι} (hi : i ∈ S) :
    clusterSegmentedImage C K u i ∈ Set.Icc a b := by
  obtain ⟨c, hc, hic⟩ := hpart.exists_mem_of_mem hi
  rw [clusterSegmentedImage_apply_of_mem hpart u hc hic]
  exact centroid_real_mem_Icc ⟨i, hic⟩ fun j hj ↦ hu j (hpart.subset hc hj)
/-- If `u` globally takes values in `[a, b]` and `(C : Set α).PairwiseDisjoint K`, then
`clusterSegmentedImage C K u i ∈ [a, b]` for every `i : ι`. -/
theorem clusterSegmentedImage_mem_Icc [DecidableEq ι] {C : Finset α} {K : α → Finset ι}
    (hdisj : (C : Set α).PairwiseDisjoint K) {u : ι → ℝ} {a b : ℝ}
    (hu : ∀ j, u j ∈ Set.Icc a b) (i : ι) : clusterSegmentedImage C K u i ∈ Set.Icc a b := by
  by_cases hex : ∃ c ∈ C, i ∈ K c
  · obtain ⟨c, hc, hic⟩ := hex
    rw [clusterSegmentedImage_eq_centroid hdisj u hc hic]
    exact centroid_real_mem_Icc ⟨i, hic⟩ fun j _ ↦ hu j
  · rw [clusterSegmentedImage_def, ite_eq_right_iff.mpr fun h ↦ absurd h hex]; exact hu i
/-- Squared reconstruction error between `u` and `clusterSegmentedImage` over `S` equals `sdcm`. -/
theorem sum_sq_sub_clusterSegmentedImage_eq_sdcm [DecidableEq ι] {S : Finset ι} {C : Finset α}
    {K : α → Finset ι} (hpart : ProbabilityTheory.IsClusterPartition S C K) (u : ι → ℝ) :
    ∑ i ∈ S, (u i - clusterSegmentedImage C K u i) ^ 2 = sdcm C K u := by
  rw [hpart.sum_biUnion, sdcm_apply]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [clusterSegmentedImage_apply_of_mem hpart u hc hi]
end UnivariateVoronoiAndThresholds

section SegmentationMetrics
variable {ι : Type*} [DecidableEq ι]

/-- Jaccard score (Intersection-over-Union) $\mathrm{JS}(A, B) = |A \cap B| / |A \cup B|$. -/
noncomputable def jaccardScore (A B : Finset ι) : ℝ := ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)
/-- Unfolding lemma for `jaccardScore`. -/
lemma jaccardScore_def (A B : Finset ι) :
    jaccardScore A B = ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := rfl
/-- Pointwise evaluation of `jaccardScore`. -/
@[simp, grind =]
lemma jaccardScore_apply (A B : Finset ι) :
    jaccardScore A B = ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := rfl

/-- Dice similarity coefficient $\mathrm{DSC}(A, B) = 2 |A \cap B| / (|A| + |B|)$. -/
noncomputable def diceCoeff (A B : Finset ι) : ℝ :=
  (2 * ((A ∩ B).card : ℝ)) / ((A.card + B.card : ℝ))
/-- Unfolding lemma for `diceCoeff`. -/
lemma diceCoeff_def (A B : Finset ι) :
    diceCoeff A B = (2 * ((A ∩ B).card : ℝ)) / ((A.card + B.card : ℝ)) := rfl
/-- Pointwise evaluation of `diceCoeff`. -/
@[simp, grind =]
lemma diceCoeff_apply (A B : Finset ι) :
    diceCoeff A B = (2 * ((A ∩ B).card : ℝ)) / ((A.card + B.card : ℝ)) := rfl

/-- Segmentation accuracy $\mathrm{SA}(A, B) = (|A \cap B| + |A^c \cap B^c|) / (|A| + |A^c|)$. -/
noncomputable def segAccuracy [Fintype ι] (A B : Finset ι) : ℝ :=
  (((A ∩ B).card + (Aᶜ ∩ Bᶜ).card : ℕ) : ℝ) / ((A.card + Aᶜ.card : ℕ) : ℝ)
/-- Unfolding lemma for `segAccuracy`. -/
lemma segAccuracy_def [Fintype ι] (A B : Finset ι) :
    segAccuracy A B =
      (((A ∩ B).card + (Aᶜ ∩ Bᶜ).card : ℕ) : ℝ) / ((A.card + Aᶜ.card : ℕ) : ℝ) := rfl
/-- Pointwise evaluation of `segAccuracy`. -/
@[simp, grind =]
lemma segAccuracy_apply [Fintype ι] (A B : Finset ι) :
    segAccuracy A B =
      (((A ∩ B).card + (Aᶜ ∩ Bᶜ).card : ℕ) : ℝ) / ((A.card + Aᶜ.card : ℕ) : ℝ) := rfl

/-- Symmetry of `jaccardScore`. -/
theorem jaccardScore_comm (A B : Finset ι) : jaccardScore A B = jaccardScore B A := by
  rw [jaccardScore_def, jaccardScore_def, Finset.inter_comm, Finset.union_comm]
/-- Symmetry of `diceCoeff`. -/
theorem diceCoeff_comm (A B : Finset ι) : diceCoeff A B = diceCoeff B A := by
  rw [diceCoeff_def, diceCoeff_def, Finset.inter_comm, add_comm]
/-- Nonnegativity of `jaccardScore`. -/
lemma jaccardScore_nonneg (A B : Finset ι) : 0 ≤ jaccardScore A B := by
  rw [jaccardScore_def]; positivity
/-- Upper bound `jaccardScore A B ≤ 1`. -/
lemma jaccardScore_le_one (A B : Finset ι) : jaccardScore A B ≤ 1 := by
  rw [jaccardScore_def]
  by_cases h : (A ∪ B).card = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_left.trans
      Finset.subset_union_left))
/-- When `(A ∪ B).Nonempty`, `jaccardScore A B = 1` holds if and only if `A = B`. -/
theorem jaccardScore_eq_one_iff {A B : Finset ι} (hAB : (A ∪ B).Nonempty) :
    jaccardScore A B = 1 ↔ A = B := by
  have hpos : ((A ∪ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAB.card_ne_zero
  rw [jaccardScore_def, div_eq_one_iff_eq hpos, Nat.cast_inj]
  refine ⟨fun hcard ↦ ?_, fun h ↦ by rw [h, Finset.inter_self, Finset.union_self]⟩
  have heq : A ∩ B = A ∪ B := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_left.trans Finset.subset_union_left) hcard.ge
  exact (Finset.Subset.antisymm (Finset.subset_union_left.trans heq.symm.subset)
    Finset.inter_subset_left).trans (Finset.Subset.antisymm
      (Finset.subset_union_right.trans heq.symm.subset) Finset.inter_subset_right).symm
/-- When `(A ∪ B).Nonempty`, `jaccardScore A B = 0` holds if and only if `Disjoint A B`. -/
theorem jaccardScore_eq_zero_iff {A B : Finset ι} (hAB : (A ∪ B).Nonempty) :
    jaccardScore A B = 0 ↔ Disjoint A B := by
  have hpos : ((A ∪ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAB.card_ne_zero
  rw [jaccardScore_def, div_eq_zero_iff, or_iff_left hpos, Nat.cast_eq_zero,
    Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]

/-- Nonnegativity of `diceCoeff`. -/
lemma diceCoeff_nonneg (A B : Finset ι) : 0 ≤ diceCoeff A B := by rw [diceCoeff_def]; positivity
/-- Upper bound `diceCoeff A B ≤ 1`. -/
lemma diceCoeff_le_one (A B : Finset ι) : diceCoeff A B ≤ 1 := by
  rw [diceCoeff_def]
  by_cases h : A.card + B.card = 0
  · have hR : (A.card : ℝ) + (B.card : ℝ) = 0 := by exact_mod_cast h
    simp [hR]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)]
    have hA := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    have hB := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
    exact_mod_cast (by omega : 2 * (A ∩ B).card ≤ A.card + B.card)

/-- **Exact DSC-from-JS conversion**: `diceCoeff = 2 * jaccardScore / (1 + jaccardScore)` when
`(A ∪ B).Nonempty`. -/
theorem diceCoeff_eq_two_mul_jaccardScore_div {A B : Finset ι} (hAB : (A ∪ B).Nonempty) :
    diceCoeff A B = 2 * jaccardScore A B / (1 + jaccardScore A B) := by
  have hu : ((A ∪ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAB.card_ne_zero
  have hie : (A.card : ℝ) + (B.card : ℝ) = ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) := by
    exact_mod_cast (Finset.card_union_add_card_inter A B).symm
  have hden : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) ≠ 0 := by
    have : 0 < ((A ∪ B).card : ℝ) := Nat.cast_pos.mpr hAB.card_pos; positivity
  have h1j : 1 + jaccardScore A B ≠ 0 := by linarith [jaccardScore_nonneg A B]
  rw [diceCoeff_def, jaccardScore_def, hie]; field_simp [hu, hden, h1j]
/-- **Exact JS-from-DSC conversion**: `jaccardScore A B = diceCoeff A B / (2 - diceCoeff A B)`
when `(A ∪ B).Nonempty`. -/
theorem jaccardScore_eq_diceCoeff_div {A B : Finset ι} (hAB : (A ∪ B).Nonempty) :
    jaccardScore A B = diceCoeff A B / (2 - diceCoeff A B) := by
  have h1j : 1 + jaccardScore A B ≠ 0 := by linarith [jaccardScore_nonneg A B]
  have h2d : 2 - diceCoeff A B ≠ 0 := by linarith [diceCoeff_le_one A B]
  rw [diceCoeff_eq_two_mul_jaccardScore_div hAB]; field_simp [h1j, h2d]; ring
/-- When `(A ∪ B).Nonempty`, `diceCoeff A B = 1` holds if and only if `A = B`. -/
theorem diceCoeff_eq_one_iff {A B : Finset ι} (hAB : (A ∪ B).Nonempty) :
    diceCoeff A B = 1 ↔ A = B := by
  have h1j : 1 + jaccardScore A B ≠ 0 := by linarith [jaccardScore_nonneg A B]
  rw [diceCoeff_eq_two_mul_jaccardScore_div hAB, div_eq_one_iff_eq h1j,
    ← jaccardScore_eq_one_iff hAB]
  constructor <;> intro h <;> linarith
/-- When `(A ∪ B).Nonempty`, `diceCoeff A B = 0` holds if and only if `Disjoint A B`. -/
theorem diceCoeff_eq_zero_iff {A B : Finset ι} (hAB : (A ∪ B).Nonempty) :
    diceCoeff A B = 0 ↔ Disjoint A B := by
  have h1j : 1 + jaccardScore A B ≠ 0 := by linarith [jaccardScore_nonneg A B]
  rw [diceCoeff_eq_two_mul_jaccardScore_div hAB, div_eq_zero_iff, or_iff_left h1j, mul_eq_zero,
    or_iff_right (two_ne_zero' ℝ), jaccardScore_eq_zero_iff hAB]
/-- **Universal comparison**: `jaccardScore A B ≤ diceCoeff A B` for all finite sets `A, B`. -/
theorem jaccardScore_le_diceCoeff (A B : Finset ι) : jaccardScore A B ≤ diceCoeff A B := by
  by_cases hAB : (A ∪ B).Nonempty
  · rw [diceCoeff_eq_two_mul_jaccardScore_div hAB]
    have hj0 := jaccardScore_nonneg A B; have hj1 := jaccardScore_le_one A B
    rw [le_div_iff₀ (by linarith : 0 < 1 + jaccardScore A B)]; nlinarith
  · obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hAB); simp
/-- On nonempty unions, `jaccardScore A B = diceCoeff A B` holds iff `A = B` or `Disjoint A B`. -/
theorem jaccardScore_eq_diceCoeff_iff {A B : Finset ι} (hAB : (A ∪ B).Nonempty) :
    jaccardScore A B = diceCoeff A B ↔ A = B ∨ Disjoint A B := by
  rw [diceCoeff_eq_two_mul_jaccardScore_div hAB]
  have hpos : (1 + jaccardScore A B) ≠ 0 := by linarith [jaccardScore_nonneg A B]
  rw [eq_div_iff hpos]
  have halg : jaccardScore A B * (1 + jaccardScore A B) = 2 * jaccardScore A B ↔
      jaccardScore A B = 1 ∨ jaccardScore A B = 0 := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hmul : (jaccardScore A B - 1) * jaccardScore A B = 0 := by linarith
      exact (mul_eq_zero.mp hmul).imp sub_eq_zero.mp id
    · rintro (h1 | h0) <;> [rw [h1]; rw [h0]] <;> norm_num
  rw [halg, jaccardScore_eq_one_iff hAB, jaccardScore_eq_zero_iff hAB]
/-- **Strict order equivalence of JS and DSC** on nonempty unions. -/
theorem jaccardScore_lt_jaccardScore_iff_diceCoeff_lt {A₁ B₁ A₂ B₂ : Finset ι}
    (hAB₁ : (A₁ ∪ B₁).Nonempty) (hAB₂ : (A₂ ∪ B₂).Nonempty) :
    jaccardScore A₁ B₁ < jaccardScore A₂ B₂ ↔ diceCoeff A₁ B₁ < diceCoeff A₂ B₂ := by
  rw [diceCoeff_eq_two_mul_jaccardScore_div hAB₁, diceCoeff_eq_two_mul_jaccardScore_div hAB₂]
  have hp₁ : 0 < 1 + jaccardScore A₁ B₁ := by linarith [jaccardScore_nonneg A₁ B₁]
  have hp₂ : 0 < 1 + jaccardScore A₂ B₂ := by linarith [jaccardScore_nonneg A₂ B₂]
  rw [div_lt_div_iff₀ hp₁ hp₂]; constructor <;> intro h <;> nlinarith

/-- On any `[Fintype ι]`, `A.card + Aᶜ.card = Fintype.card ι`. -/
theorem card_add_card_compl [Fintype ι] (A : Finset ι) : A.card + Aᶜ.card = Fintype.card ι := by
  rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl, Finset.card_univ]

private lemma card_inter_add_card_compl_inter_add_symmDiff [Fintype ι] (A B : Finset ι) :
    ((A ∩ B).card + (Aᶜ ∩ Bᶜ).card) + (symmDiff A B).card = Fintype.card ι := by
  have hdisj : Disjoint (A ∩ B) (Aᶜ ∩ Bᶜ) := Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp hi₂).1) (Finset.mem_inter.mp hi₁).1
  have hunion : (A ∩ B) ∪ (Aᶜ ∩ Bᶜ) = (symmDiff A B)ᶜ := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_symmDiff]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, add_comm, card_add_card_compl]

/-- Symmetry of `segAccuracy`. -/
theorem segAccuracy_comm [Fintype ι] (A B : Finset ι) : segAccuracy A B = segAccuracy B A := by
  rw [segAccuracy_def, segAccuracy_def, card_add_card_compl A, card_add_card_compl B,
    Finset.inter_comm A B, Finset.inter_comm Aᶜ Bᶜ]
/-- Complement invariance of `segAccuracy`: `segAccuracy Aᶜ Bᶜ = segAccuracy A B`. -/
theorem segAccuracy_compl [Fintype ι] (A B : Finset ι) : segAccuracy Aᶜ Bᶜ = segAccuracy A B := by
  rw [segAccuracy_def, segAccuracy_def, compl_compl, compl_compl, add_comm Aᶜ.card A.card,
    add_comm (Aᶜ ∩ Bᶜ).card (A ∩ B).card]
/-- Nonnegativity of `segAccuracy`. -/
lemma segAccuracy_nonneg [Fintype ι] (A B : Finset ι) : 0 ≤ segAccuracy A B := by
  rw [segAccuracy_def]; positivity
/-- Upper bound `segAccuracy A B ≤ 1`. -/
lemma segAccuracy_le_one [Fintype ι] (A B : Finset ι) : segAccuracy A B ≤ 1 := by
  rw [segAccuracy_def, card_add_card_compl]
  by_cases h : Fintype.card ι = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)), Nat.cast_le]
    have := card_inter_add_card_compl_inter_add_symmDiff A B; omega
/-- **Symmetric-difference formula for segmentation accuracy** on `[Fintype ι] [Nonempty ι]`. -/
theorem segAccuracy_eq_one_sub_symmDiff [Fintype ι] [Nonempty ι] (A B : Finset ι) :
    segAccuracy A B = 1 - ((symmDiff A B).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (((A ∩ B).card + (Aᶜ ∩ Bᶜ).card : ℕ) : ℝ) + ((symmDiff A B).card : ℝ) =
      (Fintype.card ι : ℝ) := by exact_mod_cast card_inter_add_card_compl_inter_add_symmDiff A B
  rw [segAccuracy_def, card_add_card_compl]; field_simp [hpos]; linarith
/-- On a nonempty finite pixel domain, `segAccuracy A B = 1` holds if and only if `A = B`. -/
theorem segAccuracy_eq_one_iff [Fintype ι] [Nonempty ι] (A B : Finset ι) :
    segAccuracy A B = 1 ↔ A = B := by
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [segAccuracy_eq_one_sub_symmDiff, sub_eq_self, div_eq_zero_iff, or_iff_left hpos,
    Nat.cast_eq_zero, Finset.card_eq_zero, Finset.symmDiff_eq_empty]
/-- `segAccuracy A B` equals `ProbabilityTheory.classificationAccuracy` on `Finset.univ`. -/
theorem segAccuracy_eq_classificationAccuracy [Fintype ι] (A B : Finset ι) :
    segAccuracy A B =
      ProbabilityTheory.classificationAccuracy Finset.univ
        (fun i ↦ decide (i ∈ A)) (fun i ↦ decide (i ∈ B)) := by
  rw [segAccuracy_def, ProbabilityTheory.classificationAccuracy_apply, card_add_card_compl,
    Finset.card_univ]
  congr 2
  have hdisj : Disjoint (A ∩ B) (Aᶜ ∩ Bᶜ) := Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp hi₂).1) (Finset.mem_inter.mp hi₁).1
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_decide]
  tauto

/-- Concrete non-vacuity benchmark on `Fin 4` demonstrating `0 < jaccardScore < diceCoeff < 1`. -/
theorem exists_fin4_metrics_strict_chain :
    ∃ A B : Finset (Fin 4), (A ∪ B).Nonempty ∧ jaccardScore A B = 1 / 3 ∧
      diceCoeff A B = 1 / 2 ∧ segAccuracy A B = 1 / 2 ∧ 0 < jaccardScore A B ∧
      jaccardScore A B < diceCoeff A B ∧ diceCoeff A B < 1 := by
  have hj : jaccardScore ({0, 1} : Finset (Fin 4)) {1, 2} = 1 / 3 := by
    rw [jaccardScore_def, (by decide : (({0, 1} : Finset (Fin 4)) ∩ {1, 2}).card = 1),
      (by decide : (({0, 1} : Finset (Fin 4)) ∪ {1, 2}).card = 3)]; norm_num
  have hd : diceCoeff ({0, 1} : Finset (Fin 4)) {1, 2} = 1 / 2 := by
    rw [diceCoeff_def, (by decide : (({0, 1} : Finset (Fin 4)) ∩ {1, 2}).card = 1),
      (by decide : ({0, 1} : Finset (Fin 4)).card = 2),
      (by decide : ({1, 2} : Finset (Fin 4)).card = 2)]; norm_num
  have hsa : segAccuracy ({0, 1} : Finset (Fin 4)) {1, 2} = 1 / 2 := by
    rw [segAccuracy_eq_one_sub_symmDiff,
      (by decide : (symmDiff ({0, 1} : Finset (Fin 4)) {1, 2}).card = 2), Fintype.card_fin]
    norm_num
  exact ⟨{0, 1}, {1, 2}, ⟨0, by decide⟩, hj, hd, hsa, by linarith, by linarith, by linarith⟩

/-- Concrete non-vacuity Jenks benchmark on `Fin 4` with `0 < gvf = 25 / 26 < 1`. -/
theorem exists_fin4_jenks_nontrivial_gvf :
    ∃ (u : Fin 4 → ℝ) (K : Fin 2 → Finset (Fin 4)),
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K ∧
      sdam Finset.univ u = 104 ∧ sdcm Finset.univ K u = 4 ∧
      betweenClusterSS Finset.univ Finset.univ K u = 100 ∧
      gvf Finset.univ Finset.univ K u = 25 / 26 ∧
      0 < gvf Finset.univ Finset.univ K u ∧ gvf Finset.univ Finset.univ K u < 1 ∧
      ∀ i : Fin 4, clusterSegmentedImage Finset.univ K u i ∈ Set.Icc 0 12 := by
  let u : Fin 4 → ℝ := ![0, 2, 10, 12]
  let K : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  have hpart : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨by decide, fun c₁ _ c₂ _ hne ↦ ?_⟩
    fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd rfl hne | decide
  have hcS : (Finset.univ : Finset (Fin 4)).centroid ℝ u = 6 := by
    rw [centroid_real_eq_inv_card_mul_sum Finset.univ_nonempty u, Finset.card_fin,
      Fin.sum_univ_four]; simp [u]; norm_num
  have hc0 : ({0, 1} : Finset (Fin 4)).centroid ℝ u = 1 := by
    rw [centroid_real_eq_inv_card_mul_sum ⟨0, by decide⟩ u,
      (by decide : ({0, 1} : Finset (Fin 4)).card = 2), Finset.sum_pair (by decide)]; simp [u]
  have hc1 : ({2, 3} : Finset (Fin 4)).centroid ℝ u = 11 := by
    rw [centroid_real_eq_inv_card_mul_sum ⟨2, by decide⟩ u,
      (by decide : ({2, 3} : Finset (Fin 4)).card = 2), Finset.sum_pair (by decide)]
    simp [u]; norm_num
  have hsdam : sdam Finset.univ u = 104 := by
    rw [sdam_apply, hcS, Fin.sum_univ_four]; simp [u]; norm_num
  have hsdcm : sdcm Finset.univ K u = 4 := by
    rw [sdcm_apply, Fin.sum_univ_two]
    simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1]
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]; simp [u]; norm_num
  have hbcss : betweenClusterSS Finset.univ Finset.univ K u = 100 := by
    linarith [sdam_eq_sdcm_add_betweenClusterSS hpart u]
  have hgvf : gvf Finset.univ Finset.univ K u = 25 / 26 := by rw [gvf_def, hsdam, hsdcm]; norm_num
  refine ⟨u, K, hpart, hsdam, hsdcm, hbcss, hgvf, by linarith, by linarith, fun i ↦ ?_⟩
  refine clusterSegmentedImage_mem_Icc hpart.pairwiseDisjoint (fun j ↦ ?_) i
  fin_cases j <;> simp [u] <;> norm_num
end SegmentationMetrics

end Papers.arxiv_2509_02342
