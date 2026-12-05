module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "A Radius of
   Robust Feasibility Approach to Directional Sensors in Uncertain Terrain", arXiv:2510.19407,
   https://arxiv.org/abs/2510.19407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19407.RobustVoronoiRRF
public import Papers.arxiv_2510_19407.SensingGeometry

/-!
# Sections 4.2 & 5.2–6: Collaborative Orientation Optimization (LV-ROO and IV-ROO)

This module formalizes Sections 4.2, 5.2, 5.3, 5.4, and 6 of Vanshika Datta and C. Nahak,
*A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain*
(`arXiv:2510.19407`), under standard Lean axioms:

1. **RRF clamping, incremental coverage gain, and boundary avoidance filtering**: `clampRRF`
   with interval containment and idempotence (`clampRRF_mem_Icc`, `clampRRF_eq_self`),
   `incrementalCoverageGain` (`incrementalCoverageGain_lt_iff`), `filterBoundaryVertices`, and
   rectangular domain boundary distance `rectBoundaryDist` with `le_rectBoundaryDist_iff`.
2. **Localized Voronoi-based robust orientation optimization (LV-ROO)**: `vertexAngle`,
   `candidateCoverage`, finite candidate maximizer `lvrooSelectVertex` (`lvrooSelectVertex_mem`,
   `le_score_lvrooSelectVertex`), and `lvrooOptimalOrientation`.
3. **Collaborative directional adjustment and IV-ROO termination**: inter-sensor sector
   disjointness under actual and nominal separation (`disjoint_sensingSector_of_dist_gt`,
   `disjoint_sensingSector_of_nominal_dist_gt`), the 20 m overlap buffer witness
   `example_overlapping_sensors_buffer`, and the finite-state IV-ROO rank-profile transition
   system (`selectedVertex`, `RankProfileInBounds`, `HasResolvableConflict`, `ivrooStep`,
   `remainingBudget`, `rankProfileInBounds_ivrooStep`, `mono_ivrooStep`,
   `remainingBudget_ivrooStep_lt`, `ivrooRun`, `ivrooRun_terminates_without_resolvableConflict`).
4. **Oracle performance ratio and four-sensor `[0, 1000] × [0, 1000]` deployment witness**:
   `oraclePerformanceRatio`, `oraclePerformanceRatio_bounds`, `intendedFourSensorSites`,
   `intendedFourSensorSites_injective`, `voronoiCellOf_intendedFourSensorSites_zero`,
   `centerVertex_mem_voronoiCellOf_intendedFourSensorSites`, `rectBoundaryDist_centerVertex_ge`,
   `dsnRRF_intendedFourSensorSites_pos`, `hundred_lt_dsnRRF_intendedFourSensorSites`, and
   `ivrooRun_intendedConflict_resolves`.

## Main declarations

- `Papers.arxiv_2510_19407.clampRRF`, `Papers.arxiv_2510_19407.clampRRF_def`,
  `Papers.arxiv_2510_19407.clampRRF_mem_Icc`, `Papers.arxiv_2510_19407.clampRRF_eq_self`,
  `Papers.arxiv_2510_19407.incrementalCoverageGain`,
  `Papers.arxiv_2510_19407.incrementalCoverageGain_def`,
  `Papers.arxiv_2510_19407.incrementalCoverageGain_lt_iff`,
  `Papers.arxiv_2510_19407.filterBoundaryVertices`,
  `Papers.arxiv_2510_19407.mem_filterBoundaryVertices_iff`,
  `Papers.arxiv_2510_19407.rectBoundaryDist`,
  `Papers.arxiv_2510_19407.le_rectBoundaryDist_iff`.
- `Papers.arxiv_2510_19407.vertexAngle`, `Papers.arxiv_2510_19407.candidateCoverage`,
  `Papers.arxiv_2510_19407.lvrooSelectVertex`,
  `Papers.arxiv_2510_19407.lvrooSelectVertex_mem`,
  `Papers.arxiv_2510_19407.le_score_lvrooSelectVertex`,
  `Papers.arxiv_2510_19407.lvrooOptimalOrientation`.
- `Papers.arxiv_2510_19407.disjoint_sensingSector_of_dist_gt`,
  `Papers.arxiv_2510_19407.disjoint_sensingSector_of_nominal_dist_gt`,
  `Papers.arxiv_2510_19407.example_overlapping_sensors_buffer`,
  `Papers.arxiv_2510_19407.selectedVertex`,
  `Papers.arxiv_2510_19407.RankProfileInBounds`,
  `Papers.arxiv_2510_19407.HasResolvableConflict`,
  `Papers.arxiv_2510_19407.ivrooStep`, `Papers.arxiv_2510_19407.remainingBudget`,
  `Papers.arxiv_2510_19407.rankProfileInBounds_ivrooStep`,
  `Papers.arxiv_2510_19407.mono_ivrooStep`,
  `Papers.arxiv_2510_19407.remainingBudget_ivrooStep_lt`,
  `Papers.arxiv_2510_19407.ivrooRun`,
  `Papers.arxiv_2510_19407.ivrooRun_terminates_without_resolvableConflict`.
- `Papers.arxiv_2510_19407.oraclePerformanceRatio`,
  `Papers.arxiv_2510_19407.oraclePerformanceRatio_bounds`,
  `Papers.arxiv_2510_19407.intendedFourSensorSites`,
  `Papers.arxiv_2510_19407.intendedFourSensorSites_injective`,
  `Papers.arxiv_2510_19407.voronoiCellOf_intendedFourSensorSites_zero`,
  `Papers.arxiv_2510_19407.centerVertex_mem_voronoiCellOf_intendedFourSensorSites`,
  `Papers.arxiv_2510_19407.rectBoundaryDist_centerVertex_ge`,
  `Papers.arxiv_2510_19407.dsnRRF_intendedFourSensorSites_pos`,
  `Papers.arxiv_2510_19407.hundred_lt_dsnRRF_intendedFourSensorSites`,
  `Papers.arxiv_2510_19407.ivrooRun_intendedConflict_resolves`.

## Source correspondence

`main.tex` (Sections 4.2 & 5.2–6):
- Section 4.2(3) & Section 5.3 (RRF bounds `[r_min, r_max]` and incremental coverage stopping
  criterion): `clampRRF`, `clampRRF_def`, `clampRRF_mem_Icc`, `clampRRF_eq_self`,
  `incrementalCoverageGain`, `incrementalCoverageGain_def`, `incrementalCoverageGain_lt_iff`.
- Section 4.2(3), Section 5.2.2 & Section 5.4 (Algorithm 2 Step 1):
  `filterBoundaryVertices`, `mem_filterBoundaryVertices_iff`, `rectBoundaryDist`,
  `le_rectBoundaryDist_iff`.
- Section 4.2(1) & Section 5.1 (Algorithm 1, LV-ROO): `vertexAngle`,
  `candidateCoverage`, `lvrooSelectVertex`, `lvrooSelectVertex_mem`,
  `le_score_lvrooSelectVertex`, `lvrooOptimalOrientation`.
- Section 4.2(2), Example 4.2, Section 5.2.1 & Section 5.4 (Algorithm 2 Step 3,
  IV-ROO): `disjoint_sensingSector_of_dist_gt`, `disjoint_sensingSector_of_nominal_dist_gt`,
  `example_overlapping_sensors_buffer`, `selectedVertex`, `RankProfileInBounds`,
  `HasResolvableConflict`, `ivrooStep`, `remainingBudget`, `rankProfileInBounds_ivrooStep`,
  `mono_ivrooStep`, `remainingBudget_ivrooStep_lt`, `ivrooRun`,
  `ivrooRun_terminates_without_resolvableConflict`.
- Section 6.2 & Section 6.3 (Performance metric and `[0, 1000] × [0, 1000]` deployment):
  `oraclePerformanceRatio`, `oraclePerformanceRatio_bounds`, `intendedFourSensorSites`,
  `intendedFourSensorSites_injective`, `voronoiCellOf_intendedFourSensorSites_zero`,
  `centerVertex_mem_voronoiCellOf_intendedFourSensorSites`, `rectBoundaryDist_centerVertex_ge`,
  `dsnRRF_intendedFourSensorSites_pos`, `hundred_lt_dsnRRF_intendedFourSensorSites`,
  `ivrooRun_intendedConflict_resolves`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2510_19407

private lemma dist_planar_eq (x₀ y₀ x₁ y₁ : ℝ) :
    dist (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) !₂[x₁, y₁] =
      Real.sqrt ((x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]

/-! ### 1. RRF Clamping and Boundary Avoidance Filtering -/

section ClampingAndBoundary

/-- Clamps a computed radius of robust feasibility `ρ` to the admissible interval
`[rMin, rMax]` via `min rMax (max rMin ρ)`. -/
noncomputable def clampRRF (rMin rMax ρ : ℝ) : ℝ :=
  min rMax (max rMin ρ)

/-- Definitional unfolding of `clampRRF`. -/
theorem clampRRF_def (rMin rMax ρ : ℝ) :
    clampRRF rMin rMax ρ = min rMax (max rMin ρ) :=
  rfl

/-- Whenever `rMin ≤ rMax`, the clamped value `clampRRF rMin rMax ρ` belongs to
`Set.Icc rMin rMax`. -/
theorem clampRRF_mem_Icc {rMin rMax ρ : ℝ} (h : rMin ≤ rMax) :
    clampRRF rMin rMax ρ ∈ Set.Icc rMin rMax := by
  rw [clampRRF_def, Set.mem_Icc]
  exact ⟨le_min h (le_max_left rMin ρ), min_le_left rMax _⟩

/-- When `ρ` already lies in `Set.Icc rMin rMax`, clamping leaves `ρ` unchanged. -/
theorem clampRRF_eq_self {rMin rMax ρ : ℝ} (h : ρ ∈ Set.Icc rMin rMax) :
    clampRRF rMin rMax ρ = ρ := by
  rw [clampRRF_def, max_eq_right h.1, min_eq_right h.2]

/-- Incremental coverage area gain `A₂ - A₁` obtained by adding a sensor (Section 5.3). -/
def incrementalCoverageGain (A₁ A₂ : ℝ) : ℝ :=
  A₂ - A₁

/-- Definitional unfolding of `incrementalCoverageGain`. -/
theorem incrementalCoverageGain_def (A₁ A₂ : ℝ) :
    incrementalCoverageGain A₁ A₂ = A₂ - A₁ :=
  rfl

/-- Incremental coverage stopping condition `incrementalCoverageGain A₁ A₂ < δ ↔ A₂ - A₁ < δ`. -/
@[simp, grind =]
theorem incrementalCoverageGain_lt_iff {A₁ A₂ δ : ℝ} :
    incrementalCoverageGain A₁ A₂ < δ ↔ A₂ - A₁ < δ :=
  Iff.rfl

/-- Filters a finite set of candidate Voronoi vertices to retain only those at boundary distance
at least `ε`. -/
noncomputable def filterBoundaryVertices (vertices : Finset (EuclideanSpace ℝ (Fin 2)))
    (bdryDist : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  vertices.filter (fun v ↦ ε ≤ bdryDist v)

/-- Definitional unfolding of `filterBoundaryVertices`. -/
theorem filterBoundaryVertices_def (vertices : Finset (EuclideanSpace ℝ (Fin 2)))
    (bdryDist : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) :
    filterBoundaryVertices vertices bdryDist ε = vertices.filter (fun v ↦ ε ≤ bdryDist v) :=
  rfl

/-- Membership characterization for `filterBoundaryVertices`. -/
@[simp, grind =]
theorem mem_filterBoundaryVertices_iff {vertices : Finset (EuclideanSpace ℝ (Fin 2))}
    {bdryDist : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ filterBoundaryVertices vertices bdryDist ε ↔ v ∈ vertices ∧ ε ≤ bdryDist v := by
  rw [filterBoundaryVertices_def, Finset.mem_filter]

/-- Signed distance from a planar point `p` to the boundary of the axis-aligned rectangle
`[0, L] × [0, W]`. -/
noncomputable def rectBoundaryDist (L W : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (min (p 0) (L - p 0)) (min (p 1) (W - p 1))

/-- Definitional unfolding of `rectBoundaryDist`. -/
theorem rectBoundaryDist_def (L W : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rectBoundaryDist L W p = min (min (p 0) (L - p 0)) (min (p 1) (W - p 1)) :=
  rfl

/-- Equivalence between `ε ≤ rectBoundaryDist L W p` and membership of `(p 0, p 1)` in the
inset rectangle `Set.Icc ε (L - ε) ×ˢ Set.Icc ε (W - ε)`. -/
theorem le_rectBoundaryDist_iff {L W ε : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    ε ≤ rectBoundaryDist L W p ↔ p 0 ∈ Set.Icc ε (L - ε) ∧ p 1 ∈ Set.Icc ε (W - ε) := by
  rw [rectBoundaryDist_def, le_min_iff, le_min_iff, le_min_iff, Set.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩

end ClampingAndBoundary

/-! ### 2. Localized Voronoi-Based Robust Orientation Optimization (LV-ROO) -/

section LocalizedOrientationOptimization

/-- Boresight angle `Real.arctan2 (v 1 - s₀ 1) (v 0 - s₀ 0)` in `(-π, π]` from nominal sensor
position `s₀` toward candidate vertex `v`. -/
noncomputable def vertexAngle (s₀ v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan2 (v 1 - s₀ 1) (v 0 - s₀ 0)

/-- Definitional unfolding of `vertexAngle`. -/
theorem vertexAngle_def (s₀ v : EuclideanSpace ℝ (Fin 2)) :
    vertexAngle s₀ v = Real.arctan2 (v 1 - s₀ 1) (v 0 - s₀ 0) :=
  rfl

/-- `vertexAngle s₀ v` always lies in `Set.Ioc (-π) π`. -/
theorem vertexAngle_mem_Ioc (s₀ v : EuclideanSpace ℝ (Fin 2)) :
    vertexAngle s₀ v ∈ Set.Ioc (-Real.pi) Real.pi :=
  Real.arctan2_mem_Ioc _ _

/-- Worst-case cell coverage area of a sensor nominally at `s₀` with robustness radius `ρ`,
sensing range `r`, and field of view `θ` when oriented toward vertex `v` inside cell `VC`. -/
noncomputable def candidateCoverage (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ r θ : ℝ)
    (VC : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sectorCellArea (robustSensorPosToward s₀ v ρ) r (vertexAngle s₀ v) θ VC

/-- Definitional unfolding of `candidateCoverage`. -/
theorem candidateCoverage_def (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ r θ : ℝ)
    (VC : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    candidateCoverage s₀ ρ r θ VC v =
      sectorCellArea (robustSensorPosToward s₀ v ρ) r (vertexAngle s₀ v) θ VC :=
  rfl

/-- Selects a candidate vertex from a nonempty finite candidate set `candidates` maximizing
`score`. -/
noncomputable def lvrooSelectVertex (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (Finset.exists_max_image candidates score hcand)

/-- Definitional unfolding of `lvrooSelectVertex`. -/
theorem lvrooSelectVertex_def (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lvrooSelectVertex candidates hcand score =
      Classical.choose (Finset.exists_max_image candidates score hcand) :=
  rfl

/-- The vertex chosen by `lvrooSelectVertex` belongs to `candidates`. -/
theorem lvrooSelectVertex_mem (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lvrooSelectVertex candidates hcand score ∈ candidates :=
  (Classical.choose_spec (Finset.exists_max_image candidates score hcand)).1

/-- Every vertex in `candidates` has score at most that of `lvrooSelectVertex`. -/
theorem le_score_lvrooSelectVertex (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ v ∈ candidates, score v ≤ score (lvrooSelectVertex candidates hcand score) :=
  (Classical.choose_spec (Finset.exists_max_image candidates score hcand)).2

/-- Optimal localized orientation angle from nominal sensor position `s₀` toward the highest-scoring
candidate vertex in `candidates`. -/
noncomputable def lvrooOptimalOrientation (s₀ : EuclideanSpace ℝ (Fin 2))
    (candidates : Finset (EuclideanSpace ℝ (Fin 2))) (hcand : candidates.Nonempty)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  vertexAngle s₀ (lvrooSelectVertex candidates hcand score)

/-- Definitional unfolding of `lvrooOptimalOrientation`. -/
theorem lvrooOptimalOrientation_def (s₀ : EuclideanSpace ℝ (Fin 2))
    (candidates : Finset (EuclideanSpace ℝ (Fin 2))) (hcand : candidates.Nonempty)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lvrooOptimalOrientation s₀ candidates hcand score =
      vertexAngle s₀ (lvrooSelectVertex candidates hcand score) :=
  rfl

end LocalizedOrientationOptimization

/-! ### 3. Collaborative Directional Adjustment and Overlap Separation (IV-ROO) -/

section CollaborativeAdjustment

/-- Two directional sensing sectors are disjoint whenever the Euclidean distance between their
centers strictly exceeds the sum of their sensing radii. -/
theorem disjoint_sensingSector_of_dist_gt {s₁ s₂ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ o₁ o₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hdist : r₁ + r₂ < dist s₁ s₂) :
    Disjoint (sensingSector s₁ r₁ o₁ θ₁) (sensingSector s₂ r₂ o₂ θ₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_sensingSector_iff] at hp₁ hp₂
  have htri : dist s₁ s₂ ≤ dist s₁ p + dist p s₂ := dist_triangle s₁ p s₂
  rw [dist_comm s₁ p] at htri
  have hsum_nn : 0 ≤ r₁ + r₂ := add_nonneg hr₁ hr₂
  have hsq_lt : (r₁ + r₂) ^ 2 < dist s₁ s₂ ^ 2 := (sq_lt_sq₀ hsum_nn dist_nonneg).mpr hdist
  have hsq_le : dist s₁ s₂ ^ 2 ≤ (r₁ + r₂) ^ 2 :=
    (sq_le_sq₀ dist_nonneg hsum_nn).mpr (by linarith [hp₁.1, hp₂.1])
  exact lt_irrefl _ (lt_of_lt_of_le hsq_lt hsq_le)

/-- Two directional sensing sectors remain disjoint under bounded positional perturbations
`dist s₁ s₀₁ ≤ ρ₁` and `dist s₂ s₀₂ ≤ ρ₂` whenever `ρ₁ + ρ₂ + r₁ + r₂ < dist s₀₁ s₀₂`. -/
theorem disjoint_sensingSector_of_nominal_dist_gt {s₁ s₂ s₀₁ s₀₂ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ ρ₁ ρ₂ o₁ o₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hs₁ : dist s₁ s₀₁ ≤ ρ₁) (hs₂ : dist s₂ s₀₂ ≤ ρ₂)
    (hdist : ρ₁ + ρ₂ + r₁ + r₂ < dist s₀₁ s₀₂) :
    Disjoint (sensingSector s₁ r₁ o₁ θ₁) (sensingSector s₂ r₂ o₂ θ₂) := by
  refine disjoint_sensingSector_of_dist_gt hr₁ hr₂ ?_
  have htri1 : dist s₀₁ s₀₂ ≤ dist s₀₁ s₁ + dist s₁ s₀₂ := dist_triangle s₀₁ s₁ s₀₂
  have htri2 : dist s₁ s₀₂ ≤ dist s₁ s₂ + dist s₂ s₀₂ := dist_triangle s₁ s₂ s₀₂
  rw [dist_comm s₀₁ s₁] at htri1
  linarith

/-- Concrete overlap-buffer witness: sensors at `(0, 0)` and `(150, 0)` with ranges `80` and
`90` have a `20` m range overlap containing `(75, 0)`, while shifting the second sensor to
`(171, 0)` makes their sectors disjoint. -/
theorem example_overlapping_sensors_buffer :
    let s₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let s₂ : EuclideanSpace ℝ (Fin 2) := !₂[150, 0]
    let r₁ : ℝ := 80
    let r₂ : ℝ := 90
    r₁ + r₂ - dist s₁ s₂ = 20 ∧
      !₂[75, 0] ∈ sensingSector s₁ r₁ 0 (Real.pi / 3) ∩
        sensingSector s₂ r₂ Real.pi (Real.pi / 3) ∧
      Disjoint (sensingSector s₁ r₁ 0 (Real.pi / 3))
        (sensingSector !₂[171, 0] r₂ Real.pi (Real.pi / 3)) := by
  intro s₁ s₂ r₁ r₂
  have hdist12 : dist s₁ s₂ = 150 := by
    rw [dist_planar_eq]
    rw [show ((0 : ℝ) - 150) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 150 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hp1 : (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) ∈ sensingSector s₁ r₁ 0 (Real.pi / 3) := by
    rw [mem_sensingSector_iff]
    have hdp : dist (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) s₁ = 75 := by
      rw [dist_planar_eq]
      rw [show ((75 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 75 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hin : ⟪EuclideanGeometry.unitDir 0,
        (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) - s₁⟫_ℝ = 75 := by
      rw [EuclideanGeometry.unitDir_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [s₁]
    refine ⟨by rw [hdp]; norm_num [r₁], ?_⟩
    rw [← dist_eq_norm, hdp, hin]
    have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / 3 / 2))
      (by norm_num : (0 : ℝ) ≤ 75)
    linarith
  have hp2 : (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      sensingSector s₂ r₂ Real.pi (Real.pi / 3) := by
    rw [mem_sensingSector_iff]
    have hdp : dist (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) s₂ = 75 := by
      rw [dist_planar_eq]
      rw [show ((75 : ℝ) - 150) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 75 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hin : ⟪EuclideanGeometry.unitDir Real.pi,
        (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) - s₂⟫_ℝ = 75 := by
      rw [EuclideanGeometry.unitDir_pi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [s₂]
      norm_num
    refine ⟨by rw [hdp]; norm_num [r₂], ?_⟩
    rw [← dist_eq_norm, hdp, hin]
    have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / 3 / 2))
      (by norm_num : (0 : ℝ) ≤ 75)
    linarith
  have hdisj : Disjoint (sensingSector s₁ r₁ 0 (Real.pi / 3))
      (sensingSector !₂[171, 0] r₂ Real.pi (Real.pi / 3)) := by
    refine disjoint_sensingSector_of_dist_gt (by norm_num [r₁]) (by norm_num [r₂]) ?_
    have hdist13 : dist s₁ (!₂[171, 0] : EuclideanSpace ℝ (Fin 2)) = 171 := by
      rw [dist_planar_eq]
      rw [show ((0 : ℝ) - 171) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 171 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hdist13]
    norm_num [r₁, r₂]
  exact ⟨by rw [hdist12]; norm_num [r₁, r₂], ⟨hp1, hp2⟩, hdisj⟩

/-- Currently selected candidate vertex for sensor `i` under rank profile `ranks` (defaulting to
`0` when `ranks i` is out of bounds). -/
def selectedVertex {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  (cands i).getD (ranks i) 0

/-- Definitional unfolding of `selectedVertex`. -/
theorem selectedVertex_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) (i : Fin m) :
    selectedVertex cands ranks i = (cands i).getD (ranks i) 0 :=
  rfl

/-- Predicate asserting that every sensor's candidate rank `ranks i` is strictly within the
length of its candidate list `cands i`. -/
def RankProfileInBounds {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, ranks i < (cands i).length

/-- Definitional unfolding of `RankProfileInBounds`. -/
theorem rankProfileInBounds_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) :
    RankProfileInBounds cands ranks = (∀ i : Fin m, ranks i < (cands i).length) :=
  rfl

/-- Unfolding equivalence for `RankProfileInBounds`. -/
@[simp, grind =]
theorem rankProfileInBounds_iff {m : ℕ}
    {cands : Fin m → List (EuclideanSpace ℝ (Fin 2))} {ranks : Fin m → ℕ} :
    RankProfileInBounds cands ranks ↔ ∀ i : Fin m, ranks i < (cands i).length :=
  Iff.rfl

/-- Predicate asserting that some pair of distinct sensors `(i, j)` selects the same vertex,
lies within the nominal overlap threshold `dist (s₀ i) (s₀ j) ≤ ρ i + ρ j + r i + r j`,
has strictly smaller score for `i` than `j`, and admits a next candidate rank for `i`. -/
def HasResolvableConflict {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ) : Prop :=
  ∃ i j : Fin m, i ≠ j ∧
    selectedVertex cands ranks i = selectedVertex cands ranks j ∧
    dist (s₀ i) (s₀ j) ≤ ρ i + ρ j + r i + r j ∧
    score i (selectedVertex cands ranks i) < score j (selectedVertex cands ranks j) ∧
    ranks i + 1 < (cands i).length

/-- Definitional unfolding of `HasResolvableConflict`. -/
theorem hasResolvableConflict_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ) :
    HasResolvableConflict cands s₀ ρ r score ranks =
      (∃ i j : Fin m, i ≠ j ∧
        selectedVertex cands ranks i = selectedVertex cands ranks j ∧
        dist (s₀ i) (s₀ j) ≤ ρ i + ρ j + r i + r j ∧
        score i (selectedVertex cands ranks i) < score j (selectedVertex cands ranks j) ∧
        ranks i + 1 < (cands i).length) :=
  rfl

/-- Unfolding equivalence for `HasResolvableConflict`. -/
@[simp, grind =]
theorem hasResolvableConflict_iff {m : ℕ}
    {cands : Fin m → List (EuclideanSpace ℝ (Fin 2))}
    {s₀ : Fin m → EuclideanSpace ℝ (Fin 2)} {ρ r : Fin m → ℝ}
    {score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ} {ranks : Fin m → ℕ} :
    HasResolvableConflict cands s₀ ρ r score ranks ↔
      ∃ i j : Fin m, i ≠ j ∧
        selectedVertex cands ranks i = selectedVertex cands ranks j ∧
        dist (s₀ i) (s₀ j) ≤ ρ i + ρ j + r i + r j ∧
        score i (selectedVertex cands ranks i) < score j (selectedVertex cands ranks j) ∧
        ranks i + 1 < (cands i).length :=
  Iff.rfl

/-- Single collaborative conflict-resolution transition step: if a resolvable conflict exists,
advances the lower-scoring conflicting sensor's rank by `1`; otherwise leaves `ranks`
unchanged. -/
noncomputable def ivrooStep {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ) : Fin m → ℕ := by
  classical
  exact if h : HasResolvableConflict cands s₀ ρ r score ranks then
    let i := Classical.choose h
    fun k ↦ if k = i then ranks i + 1 else ranks k
  else
    ranks

/-- Definitional unfolding of `ivrooStep`. -/
theorem ivrooStep_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ) :
    ivrooStep cands s₀ ρ r score ranks =
      by
        classical
        exact if h : HasResolvableConflict cands s₀ ρ r score ranks then
          let i := Classical.choose h
          fun k ↦ if k = i then ranks i + 1 else ranks k
        else
          ranks :=
  rfl

private lemma ivrooStep_of_conflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ)
    (h : HasResolvableConflict cands s₀ ρ r score ranks) :
    ivrooStep cands s₀ ρ r score ranks =
      fun k ↦ if k = Classical.choose h then ranks (Classical.choose h) + 1 else ranks k := by
  rw [ivrooStep_def]
  split_ifs
  rfl

private lemma ivrooStep_of_not_conflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ)
    (h : ¬ HasResolvableConflict cands s₀ ρ r score ranks) :
    ivrooStep cands s₀ ρ r score ranks = ranks := by
  rw [ivrooStep_def]
  split_ifs
  rfl

/-- Remaining candidate advancement budget `∑ i, ((cands i).length - 1 - ranks i)` across all
sensors. -/
def remainingBudget {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, ((cands i).length - 1 - ranks i)

/-- Definitional unfolding of `remainingBudget`. -/
theorem remainingBudget_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) :
    remainingBudget cands ranks = ∑ i : Fin m, ((cands i).length - 1 - ranks i) :=
  rfl

/-- `ivrooStep` preserves `RankProfileInBounds`. -/
theorem rankProfileInBounds_ivrooStep {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) {ranks : Fin m → ℕ}
    (hvalid : RankProfileInBounds cands ranks) :
    RankProfileInBounds cands (ivrooStep cands s₀ ρ r score ranks) := by
  by_cases h : HasResolvableConflict cands s₀ ρ r score ranks
  · rw [ivrooStep_of_conflict cands s₀ ρ r score ranks h]
    obtain ⟨_, _, _, _, _, hi_lt⟩ := Classical.choose_spec h
    intro k
    dsimp only
    split_ifs with hk
    · subst hk
      exact hi_lt
    · exact hvalid k
  · rwa [ivrooStep_of_not_conflict cands s₀ ρ r score ranks h]

/-- Each step of `ivrooStep` is componentwise monotone nondecreasing on sensor ranks. -/
theorem mono_ivrooStep {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ) :
    ∀ k : Fin m, ranks k ≤ ivrooStep cands s₀ ρ r score ranks k := by
  intro k
  by_cases h : HasResolvableConflict cands s₀ ρ r score ranks
  · rw [ivrooStep_of_conflict cands s₀ ρ r score ranks h]
    dsimp only
    split_ifs with hk
    · subst hk
      exact Nat.le_succ _
    · exact le_rfl
  · rw [ivrooStep_of_not_conflict cands s₀ ρ r score ranks h]

/-- Whenever `ranks` is valid and has a resolvable conflict, one step of `ivrooStep` strictly
decreases `remainingBudget`. -/
theorem remainingBudget_ivrooStep_lt {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) {ranks : Fin m → ℕ}
    (hvalid : RankProfileInBounds cands ranks)
    (hconf : HasResolvableConflict cands s₀ ρ r score ranks) :
    remainingBudget cands (ivrooStep cands s₀ ρ r score ranks) <
      remainingBudget cands ranks := by
  rw [remainingBudget_def, remainingBudget_def,
    ivrooStep_of_conflict cands s₀ ρ r score ranks hconf]
  set i := Classical.choose hconf
  obtain ⟨_, _, _, _, _, hi_lt⟩ := Classical.choose_spec hconf
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · dsimp only
    split_ifs with hk
    · subst hk
      exact Nat.sub_le_sub_left (Nat.le_succ _) _
    · exact le_rfl
  · dsimp only
    split_ifs with hne
    · have hi_lt' : ranks i + 1 < (cands i).length := hi_lt
      have h1 : ranks i < (cands i).length := hvalid i
      omega
    · exact absurd rfl hne

/-- Executes `ivrooStep` iteratively for `remainingBudget cands ranks` steps starting from `ranks`.
-/
noncomputable def ivrooRun {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ) : Fin m → ℕ :=
  Nat.iterate (ivrooStep cands s₀ ρ r score) (remainingBudget cands ranks) ranks

/-- Definitional unfolding of `ivrooRun`. -/
theorem ivrooRun_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ) :
    ivrooRun cands s₀ ρ r score ranks =
      Nat.iterate (ivrooStep cands s₀ ρ r score) (remainingBudget cands ranks) ranks :=
  rfl

private lemma iterate_ivrooStep_valid_and_mono {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ n : ℕ, ∀ ranks : Fin m → ℕ, RankProfileInBounds cands ranks →
      RankProfileInBounds cands (Nat.iterate (ivrooStep cands s₀ ρ r score) n ranks) ∧
        ∀ k : Fin m, ranks k ≤ Nat.iterate (ivrooStep cands s₀ ρ r score) n ranks k
  | 0, ranks, hvalid => ⟨hvalid, fun _ ↦ le_rfl⟩
  | n + 1, ranks, hvalid => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hv', hm'⟩ := iterate_ivrooStep_valid_and_mono cands s₀ ρ r score n
      (ivrooStep cands s₀ ρ r score ranks) (rankProfileInBounds_ivrooStep cands s₀ ρ r score hvalid)
    exact ⟨hv', fun k ↦ le_trans (mono_ivrooStep cands s₀ ρ r score ranks k) (hm' k)⟩

private lemma iterate_ivrooStep_fixed {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (ranks : Fin m → ℕ)
    (hfix : ivrooStep cands s₀ ρ r score ranks = ranks) :
    ∀ n : ℕ, Nat.iterate (ivrooStep cands s₀ ρ r score) n ranks = ranks
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply, hfix,
      iterate_ivrooStep_fixed cands s₀ ρ r score ranks hfix n]

private lemma iterate_ivrooStep_no_conflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ n : ℕ, ∀ ranks : Fin m → ℕ, RankProfileInBounds cands ranks →
      remainingBudget cands ranks ≤ n →
      ¬ HasResolvableConflict cands s₀ ρ r score
        (Nat.iterate (ivrooStep cands s₀ ρ r score) n ranks)
  | 0, ranks, hvalid, hbud => by
    intro hconf
    have hlt := remainingBudget_ivrooStep_lt cands s₀ ρ r score hvalid hconf
    omega
  | n + 1, ranks, hvalid, hbud => by
    by_cases hconf : HasResolvableConflict cands s₀ ρ r score ranks
    · rw [Function.iterate_succ_apply]
      have hvalid' := rankProfileInBounds_ivrooStep cands s₀ ρ r score hvalid
      have hlt := remainingBudget_ivrooStep_lt cands s₀ ρ r score hvalid hconf
      exact iterate_ivrooStep_no_conflict cands s₀ ρ r score n
        (ivrooStep cands s₀ ρ r score ranks) hvalid' (by omega)
    · have hfix := ivrooStep_of_not_conflict cands s₀ ρ r score ranks hconf
      rwa [iterate_ivrooStep_fixed cands s₀ ρ r score ranks hfix (n + 1)]

/-- Starting from any valid rank profile `ranks`, `ivrooRun` produces a valid rank profile that
componentwise dominates `ranks` and admits no remaining resolvable conflict. -/
theorem ivrooRun_terminates_without_resolvableConflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) {ranks : Fin m → ℕ}
    (hvalid : RankProfileInBounds cands ranks) :
    RankProfileInBounds cands (ivrooRun cands s₀ ρ r score ranks) ∧
      (∀ k : Fin m, ranks k ≤ ivrooRun cands s₀ ρ r score ranks k) ∧
      ¬ HasResolvableConflict cands s₀ ρ r score (ivrooRun cands s₀ ρ r score ranks) := by
  rw [ivrooRun_def]
  obtain ⟨hv, hm⟩ := iterate_ivrooStep_valid_and_mono cands s₀ ρ r score
    (remainingBudget cands ranks) ranks hvalid
  exact ⟨hv, hm, iterate_ivrooStep_no_conflict cands s₀ ρ r score
    (remainingBudget cands ranks) ranks hvalid le_rfl⟩

end CollaborativeAdjustment

/-! ### 4. Performance Metric and Intended-Domain Four-Sensor Deployment Witness -/

section PerformanceAndDeployment

/-- Percentage ratio `(methodCov / oracleCov) * 100` comparing achieved coverage `methodCov`
against the idealized oracle benchmark `oracleCov`. -/
noncomputable def oraclePerformanceRatio (methodCov oracleCov : ℝ) : ℝ :=
  (methodCov / oracleCov) * 100

/-- Definitional unfolding of `oraclePerformanceRatio`. -/
theorem oraclePerformanceRatio_def (methodCov oracleCov : ℝ) :
    oraclePerformanceRatio methodCov oracleCov = (methodCov / oracleCov) * 100 :=
  rfl

/-- When `0 ≤ methodCov ≤ oracleCov` and `0 < oracleCov`, the percentage performance ratio lies
in `[0, 100]`. -/
theorem oraclePerformanceRatio_bounds {methodCov oracleCov : ℝ}
    (h0 : 0 ≤ methodCov) (hle : methodCov ≤ oracleCov) (horacle : 0 < oracleCov) :
    0 ≤ oraclePerformanceRatio methodCov oracleCov ∧
      oraclePerformanceRatio methodCov oracleCov ≤ 100 := by
  rw [oraclePerformanceRatio_def]
  exact ⟨mul_nonneg (div_nonneg h0 horacle.le) (by norm_num),
    mul_le_of_le_one_left (by norm_num) ((div_le_one horacle).mpr hle)⟩

/-- Symmetric four-sensor nominal deployment `{(250, 250), (750, 250), (750, 750), (250, 750)}`
on the `[0, 1000] × [0, 1000]` region of interest. -/
noncomputable def intendedFourSensorSites : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[250, 250], !₂[750, 250], !₂[750, 750], !₂[250, 750]]

/-- The four sites of `intendedFourSensorSites` are pairwise distinct. -/
theorem intendedFourSensorSites_injective : Function.Injective intendedFourSensorSites := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [intendedFourSensorSites] at hij ⊢

/-- The nominal Voronoi cell of sensor `0` in `intendedFourSensorSites` is the lower-left
quadrant `{p | p 0 ≤ 500 ∧ p 1 ≤ 500}`. -/
theorem voronoiCellOf_intendedFourSensorSites_zero :
    voronoiCellOf intendedFourSensorSites 0 = {p | p 0 ≤ 500 ∧ p 1 ≤ 500} := by
  rw [voronoiCellOf_eq_halfSpaces]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, ne_eq,
    IsEmpty.forall_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [intendedFourSensorSites, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceEq, not_false_eq_true, forall_true_left, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma voronoiCellOf_intendedFourSensorSites_one :
    voronoiCellOf intendedFourSensorSites 1 = {p | 500 ≤ p 0 ∧ p 1 ≤ 500} := by
  rw [voronoiCellOf_eq_halfSpaces]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, ne_eq,
    IsEmpty.forall_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [intendedFourSensorSites, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceEq, not_false_eq_true, forall_true_left, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  constructor
  · rintro ⟨h0, h2, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The shared center vertex `(500, 500)` belongs to every sensor's Voronoi cell in
`intendedFourSensorSites`. -/
theorem centerVertex_mem_voronoiCellOf_intendedFourSensorSites :
    ∀ i : Fin 4, !₂[500, 500] ∈ voronoiCellOf intendedFourSensorSites i := by
  intro i
  rw [voronoiCellOf_eq_halfSpaces]
  intro j _
  fin_cases i <;> fin_cases j <;>
    simp [intendedFourSensorSites, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, EuclideanSpace.norm_sq_eq] <;> norm_num

/-- The shared center vertex `(500, 500)` satisfies the `50`-unit perimeter clearance
constraint on `[0, 1000] × [0, 1000]`. -/
theorem rectBoundaryDist_centerVertex_ge :
    (50 : ℝ) ≤ rectBoundaryDist 1000 1000 !₂[500, 500] := by
  rw [le_rectBoundaryDist_iff]
  norm_num

/-- In `intendedFourSensorSites`, sensor `0` has strictly positive linearized radius of
robust feasibility bounded above by half its inter-sensor spacing `250`. -/
theorem dsnRRF_intendedFourSensorSites_pos :
    0 < dsnRRF intendedFourSensorSites 0 ∧ dsnRRF intendedFourSensorSites 0 ≤ 250 := by
  rw [dsnRRF_eq_sSup_dsnMinMargin (by norm_num) intendedFourSensorSites_injective 0]
  have hdist01 : dist (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500 := by
    rw [intendedFourSensorSites]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dist_planar_eq, show ((250 : ℝ) - 750) ^ 2 + ((250 : ℝ) - 250) ^ 2 = 500 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hbdd : BddAbove (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) := by
    refine ⟨250, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hle := dsnMinMargin_le_half_dist (by norm_num) intendedFourSensorSites 0 1
      (by decide) x
    rwa [hdist01, show (500 : ℝ) / 2 = 250 by norm_num] at hle
  have hle250 : sSup (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) ≤ 250 := by
    refine csSup_le ⟨_, ⟨intendedFourSensorSites 0,
      self_mem_voronoiCellOf intendedFourSensorSites 0, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    have hle := dsnMinMargin_le_half_dist (by norm_num) intendedFourSensorSites 0 1
      (by decide) x
    rwa [hdist01, show (500 : ℝ) / 2 = 250 by norm_num] at hle
  have hmargin_pos : 0 < dsnMinMargin (by norm_num) intendedFourSensorSites 0
      (intendedFourSensorSites 0) := by
    rw [dsnMinMargin_def, Finset.lt_inf'_iff]
    intro j hj
    have hj_ne : j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine div_pos ?_ (dsnSupportFun_pos
      (fun hij ↦ hj_ne (intendedFourSensorSites_injective hij.symm)) _)
    fin_cases j
    · exact absurd rfl hj_ne
    all_goals
      rw [voronoiCoeffB_def, voronoiCoeffA_def]
      simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
  have hlt : 0 < sSup (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) :=
    lt_of_lt_of_le hmargin_pos
      (le_csSup hbdd ⟨intendedFourSensorSites 0,
        self_mem_voronoiCellOf intendedFourSensorSites 0, rfl⟩)
  exact ⟨hlt, hle250⟩

/-- In `intendedFourSensorSites`, sensor `0` has linearized radius of robust feasibility strictly
exceeding `100`, certifying that `ρ = 100` in `ivrooRun_intendedConflict_resolves` lies well within
the feasible RRF regime. -/
theorem hundred_lt_dsnRRF_intendedFourSensorSites :
    (100 : ℝ) < dsnRRF intendedFourSensorSites 0 := by
  rw [dsnRRF_eq_sSup_dsnMinMargin (by norm_num) intendedFourSensorSites_injective 0]
  have hdist01 : dist (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500 := by
    rw [intendedFourSensorSites]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dist_planar_eq, show ((250 : ℝ) - 750) ^ 2 + ((250 : ℝ) - 250) ^ 2 = 500 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hbdd : BddAbove (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) := by
    refine ⟨250, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hle := dsnMinMargin_le_half_dist (by norm_num) intendedFourSensorSites 0 1
      (by decide) x
    rwa [hdist01, show (500 : ℝ) / 2 = 250 by norm_num] at hle
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ voronoiCellOf intendedFourSensorSites 0 := by
    rw [voronoiCellOf_intendedFourSensorSites_zero, Set.mem_ofPred_eq]
    simp only [PiLp.zero_apply]
    norm_num
  have hnorm0 : ‖intendedFourSensorSites 0‖ < 400 := by
    have hsq : ‖intendedFourSensorSites 0‖ ^ 2 < 400 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val_zero, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 0)]
  have hnorm1 : ‖intendedFourSensorSites 1‖ < 800 := by
    have hsq : ‖intendedFourSensorSites 1‖ ^ 2 < 800 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 1)]
  have hnorm2 : ‖intendedFourSensorSites 2‖ < 1100 := by
    have hsq : ‖intendedFourSensorSites 2‖ ^ 2 < 1100 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val, Fin.isValue,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 2)]
  have hnorm3 : ‖intendedFourSensorSites 3‖ < 800 := by
    have hsq : ‖intendedFourSensorSites 3‖ ^ 2 < 800 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val, Fin.isValue,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 3)]
  have hmargin_gt : (100 : ℝ) < dsnMinMargin (by norm_num) intendedFourSensorSites 0 0 := by
    rw [dsnMinMargin_def, Finset.lt_inf'_iff]
    intro j hj
    have hj_ne : j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hsup_pos :
        0 < dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites j) 0 :=
      dsnSupportFun_pos (fun hij ↦ hj_ne (intendedFourSensorSites_injective hij.symm)) 0
    rw [lt_div_iff₀ hsup_pos, inner_zero_right, sub_zero]
    fin_cases j
    · exact absurd rfl hj_ne
    · change 100 * dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites 1) 0 <
        voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 1)
      have hb :
          voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500000 := by
        rw [voronoiCoeffB_def]
        simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one,
          EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        norm_num
      have hsup : dsnSupportFun (intendedFourSensorSites 0)
        (intendedFourSensorSites 1) 0 < 2400 := by
        rw [dsnSupportFun_def, norm_zero]
        linarith
      rw [hb]
      linarith
    · change 100 * dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites 2) 0 <
        voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 2)
      have hb :
          voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 2) = 1000000 := by
        rw [voronoiCoeffB_def]
        simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val,
          Fin.isValue, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        norm_num
      have hsup : dsnSupportFun (intendedFourSensorSites 0)
        (intendedFourSensorSites 2) 0 < 3000 := by
        rw [dsnSupportFun_def, norm_zero]
        linarith
      rw [hb]
      linarith
    · change 100 * dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites 3) 0 <
        voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 3)
      have hb :
          voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 3) = 500000 := by
        rw [voronoiCoeffB_def]
        simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val,
          Fin.isValue, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        norm_num
      have hsup : dsnSupportFun (intendedFourSensorSites 0)
        (intendedFourSensorSites 3) 0 < 2400 := by
        rw [dsnSupportFun_def, norm_zero]
        linarith
      rw [hb]
      linarith
  exact lt_of_lt_of_le hmargin_gt (le_csSup hbdd ⟨0, hzero_mem, rfl⟩)

private lemma sector_intended0_subset :
    sensingSector (robustSensorPosToward (intendedFourSensorSites 0) !₂[500, 500] 100) 150
      (vertexAngle (intendedFourSensorSites 0) !₂[500, 500]) (Real.pi / 3) ⊆
      voronoiCellOf intendedFourSensorSites 0 := by
  intro p hp
  rw [mem_sensingSector_iff] at hp
  rw [voronoiCellOf_intendedFourSensorSites_zero, Set.mem_ofPred_eq]
  set s_w := robustSensorPosToward (intendedFourSensorSites 0) !₂[500, 500] 100
  have hd_gt : (350 : ℝ) < Real.sqrt (((500 : ℝ) - 250) ^ 2 + ((500 : ℝ) - 250) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsw0 : s_w 0 < 325 := by
    rw [robustSensorPosToward_apply_zero]
    simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 250) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    linarith
  have hsw1 : s_w 1 < 325 := by
    rw [robustSensorPosToward_apply_one]
    simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 250) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    linarith
  have hp0_le : p 0 - s_w 0 ≤ 150 := by
    have h1 : |p 0 - s_w 0| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 0
    rw [← dist_eq_norm] at h1
    linarith [le_abs_self (p 0 - s_w 0), hp.1]
  have hp1_le : p 1 - s_w 1 ≤ 150 := by
    have h1 : |p 1 - s_w 1| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 1
    rw [← dist_eq_norm] at h1
    linarith [le_abs_self (p 1 - s_w 1), hp.1]
  exact ⟨by linarith, by linarith⟩

private lemma sector_intended1_subset :
    sensingSector (robustSensorPosToward (intendedFourSensorSites 1) !₂[500, 500] 100) 175
      (vertexAngle (intendedFourSensorSites 1) !₂[500, 500]) (Real.pi / 3) ⊆
      voronoiCellOf intendedFourSensorSites 1 := by
  intro p hp
  rw [mem_sensingSector_iff] at hp
  rw [voronoiCellOf_intendedFourSensorSites_one, Set.mem_ofPred_eq]
  set s_w := robustSensorPosToward (intendedFourSensorSites 1) !₂[500, 500] 100
  have hd_gt : (350 : ℝ) < Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsw0 : 675 < s_w 0 := by
    rw [robustSensorPosToward_apply_zero]
    simp only [intendedFourSensorSites, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    have hneg : ((500 : ℝ) - 750) /
        Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) =
        -(250 / Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2)) := by
      ring
    linarith
  have hsw1 : s_w 1 < 325 := by
    rw [robustSensorPosToward_apply_one]
    simp only [intendedFourSensorSites, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    linarith
  have hp0_ge : -(175 : ℝ) ≤ p 0 - s_w 0 := by
    have h1 : |p 0 - s_w 0| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 0
    rw [← dist_eq_norm] at h1
    linarith [neg_abs_le (p 0 - s_w 0), hp.1]
  have hp1_le : p 1 - s_w 1 ≤ 175 := by
    have h1 : |p 1 - s_w 1| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 1
    rw [← dist_eq_norm] at h1
    linarith [le_abs_self (p 1 - s_w 1), hp.1]
  exact ⟨by linarith, by linarith⟩

/-- Concrete four-sensor conflict-resolution witness on `[0, 1000] × [0, 1000]`: when sensors `0`
and `1` both initially select the shared center vertex `(500, 500)` and sensor `0` has strictly
smaller robust cell coverage (`r₀ = 150 < 175 = r₁`), `ivrooRun` reassigns sensor `0` to its
secondary candidate `(100, 500)` while leaving sensor `1` oriented toward `(500, 500)`. -/
theorem ivrooRun_intendedConflict_resolves :
    let cands : Fin 4 → List (EuclideanSpace ℝ (Fin 2)) :=
      ![[!₂[500, 500], !₂[100, 500]], [!₂[500, 500], !₂[900, 500]],
        [!₂[900, 900]], [!₂[100, 900]]]
    let ρ : Fin 4 → ℝ := fun _ ↦ 100
    let r : Fin 4 → ℝ := ![150, 175, 150, 150]
    let score : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i v ↦
      candidateCoverage (intendedFourSensorSites i) (ρ i) (r i) (Real.pi / 3)
        (voronoiCellOf intendedFourSensorSites i) v
    let ranks₀ : Fin 4 → ℕ := fun _ ↦ 0
    let ranksStar := ivrooRun cands intendedFourSensorSites ρ r score ranks₀
    RankProfileInBounds cands ranksStar ∧
      ¬ HasResolvableConflict cands intendedFourSensorSites ρ r score ranksStar ∧
      selectedVertex cands ranks₀ 0 = !₂[500, 500] ∧
      selectedVertex cands ranksStar 0 = !₂[100, 500] ∧
      selectedVertex cands ranksStar 0 ≠ !₂[500, 500] ∧
      selectedVertex cands ranksStar 1 = !₂[500, 500] := by
  intro cands ρ r score ranks₀ ranksStar
  have hvalid₀ : RankProfileInBounds cands ranks₀ := by
    intro i
    fin_cases i <;> simp [cands, ranks₀]
  have hbud : remainingBudget cands ranks₀ = 2 := by
    simp [remainingBudget_def, Fin.sum_univ_four, cands, ranks₀]
  have hscore_lt : score 0 !₂[500, 500] < score 1 !₂[500, 500] := by
    have hs0 : score 0 !₂[500, 500] = (Real.pi / 3 / 2) * (150 : ℝ) ^ 2 := by
      dsimp only [score, ρ, r]
      rw [candidateCoverage_def]
      exact sectorCellArea_eq_full_of_subset sector_intended0_subset (by norm_num) (by positivity)
        (by linarith [Real.pi_pos])
    have hs1 : score 1 !₂[500, 500] = (Real.pi / 3 / 2) * (175 : ℝ) ^ 2 := by
      dsimp only [score, ρ, r]
      rw [candidateCoverage_def]
      exact sectorCellArea_eq_full_of_subset sector_intended1_subset (by norm_num) (by positivity)
        (by linarith [Real.pi_pos])
    rw [hs0, hs1]
    nlinarith [Real.pi_pos]
  have hconf₀ : HasResolvableConflict cands intendedFourSensorSites ρ r score ranks₀ := by
    refine ⟨0, 1, by decide, ?_, ?_, ?_, ?_⟩
    · simp [selectedVertex_def, cands, ranks₀]
    · have hdist : dist (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500 := by
        rw [intendedFourSensorSites]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [dist_planar_eq,
          show ((250 : ℝ) - 750) ^ 2 + ((250 : ℝ) - 250) ^ 2 = 500 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hdist]
      norm_num [ρ, r]
    · simpa [selectedVertex_def, cands, ranks₀] using hscore_lt
    · simp [cands, ranks₀]
  have hchoose : Classical.choose hconf₀ = 0 := by
    have hspec := Classical.choose_spec hconf₀
    generalize Classical.choose hconf₀ = i at hspec ⊢
    obtain ⟨j, hij, hsel, _, hsc, _⟩ := hspec
    fin_cases i <;> fin_cases j <;>
      solve
      | rfl
      | exact absurd rfl hij
      | (exfalso; simp [selectedVertex_def, cands, ranks₀] at hsel)
      | (have hsc' : score 1 !₂[500, 500] < score 0 !₂[500, 500] := by
           simpa [selectedVertex_def, cands, ranks₀] using hsc
         linarith)
  let ranks₁ : Fin 4 → ℕ := fun k ↦ if k = 0 then 1 else 0
  have hstep₀ : ivrooStep cands intendedFourSensorSites ρ r score ranks₀ = ranks₁ := by
    rw [ivrooStep_of_conflict cands intendedFourSensorSites ρ r score ranks₀ hconf₀]
    ext k
    rw [hchoose]
  have hno_conf₁ : ¬ HasResolvableConflict cands intendedFourSensorSites ρ r score ranks₁ := by
    rintro ⟨i, j, hij, hsel, _, _, _⟩
    fin_cases i <;> fin_cases j <;> simp [selectedVertex_def, cands, ranks₁] at hsel <;>
      exact hij rfl
  have hranksStar : ranksStar = ranks₁ := by
    dsimp only [ranksStar]
    rw [ivrooRun_def, hbud, Function.iterate_succ_apply, hstep₀, Function.iterate_one,
      ivrooStep_of_not_conflict cands intendedFourSensorSites ρ r score ranks₁ hno_conf₁]
  have hvalid₁ : RankProfileInBounds cands ranks₁ := by
    intro i
    fin_cases i <;> simp [cands, ranks₁]
  refine ⟨hranksStar ▸ hvalid₁, hranksStar ▸ hno_conf₁, ?_, ?_, ?_, ?_⟩
  · simp [selectedVertex_def, cands, ranks₀]
  · rw [hranksStar]
    simp [selectedVertex_def, cands, ranks₁]
  · rw [hranksStar]
    simp [selectedVertex_def, cands, ranks₁]
  · rw [hranksStar]
    simp [selectedVertex_def, cands, ranks₁]

end PerformanceAndDeployment

end Papers.arxiv_2510_19407

end
