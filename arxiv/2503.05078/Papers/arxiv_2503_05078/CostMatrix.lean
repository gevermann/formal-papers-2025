module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangli Ge, Xiaojie Yang, Jinyu Chen,
   Francesco Flammini, and Noboru Koshizuka, "A Traffic Evacuation Model for Enhancing Resilience
   During Railway Disruption", arXiv:2503.05078v1, https://arxiv.org/abs/2503.05078v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.GeographicChart
public import PaperLib.Geometry.Sphere.GreatSubsphere
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import PaperLib.Geometry.Sphere.Covering

/-!
# Dynamic Cost Matrix Generation for Railway Disruption Evacuation

This module formalizes the geographical and topological cost matrix constructions from Sections
III-A and III-B of Ge, Yang, Chen, Flammini, and Koshizuka (`arXiv:2503.05078v1`):

1. **Physical constants and railway connection matrix**: Earth radius `earthRadiusKm` (`6371` km),
   walking speeds `defaultWalkSpeedKmPerHour` (`5` km/h) and `defaultWalkSpeedKmPerMin`
   (`5 / 60` km/min), and the `0`-`1` adjacency matrix `connMatrix G` of an `n`-station simple
   graph `G : SimpleGraph (Fin n)`.
2. **Haversine distance and spherical geodesic identity**: the Haversine radicand
   `haversineRadicand`, great-circle Haversine distance `haversineDist`, and inter-station distance
   matrix `distMatrix`, bridged to `Geometry.Sphere.unitNormal`, `Geometry.Sphere.spherePoint`, and
   intrinsic spherical arc-length `Metric.sphericalDist` on `EuclideanSpace ℝ (Fin 3)` together
   with unconditional `[0, 1]` domain bounds on the radicand and metric properties (symmetry,
   nonnegativity, `R * π` upper bound, triangle inequality, and strict positivity on distinct
   latitude-longitude coordinates).
3. **Fused travel cost matrix and literal-formula statement discrepancy**: both the literal matrix
   expression `fusedCostRawLiteral` using the identity matrix `1` and the intended entrywise convex
   fusion `fusedCostRaw` using the all-ones matrix `Matrix.of 1` (equivalently `Acon.compl` when
   `Adis` has zero diagonal), together with a concrete `3`-station geographic witness demonstrating
   that the literal identity-matrix formula produces negative costs on connected station pairs and
   zero walking costs on unconnected distinct station pairs.
4. **Duration-thresholded dynamic cost matrix in `ℝ≥0∞`**: the `⊤`-thresholded cost matrix
   `thresholdedCostMatrix`, the finite-duration support predicate `IsWithinDuration`, the `ℝ≥0∞`
   flow lift `ennrealFlowMatrix`, and the extended total evacuation travel cost
   `extendedTotalCost`, proving exact finiteness (`extendedTotalCost_ne_top_iff`) and `.toReal`
   reduction (`toReal_extendedTotalCost_eq`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_05078.earthRadiusKm`, `Papers.arxiv_2503_05078.defaultWalkSpeedKmPerHour`,
  `Papers.arxiv_2503_05078.defaultWalkSpeedKmPerMin`,
  `Papers.arxiv_2503_05078.sixty_mul_defaultWalkSpeedKmPerMin_eq`: physical Earth radius and walking
  speed constants with unit conversion.
* `Papers.arxiv_2503_05078.connMatrix`, `Papers.arxiv_2503_05078.isAdjMatrix_connMatrix`,
  `Papers.arxiv_2503_05078.isSymm_connMatrix`, `Papers.arxiv_2503_05078.connMatrix_diag`: `0`-`1`
  railway connection matrix of `G : SimpleGraph (Fin n)`.
* `Papers.arxiv_2503_05078.haversineRadicand`, `Papers.arxiv_2503_05078.haversineDist`,
  `Papers.arxiv_2503_05078.distMatrix`, `Papers.arxiv_2503_05078.unitNormalLp`,
  `Papers.arxiv_2503_05078.spherePointSphere`: Haversine distance, station distance matrix, and
  ambient `EuclideanSpace ℝ (Fin 3)` sphere embeddings.
* `Papers.arxiv_2503_05078.four_mul_haversineRadicand_eq_norm_sub_sq`,
  `Papers.arxiv_2503_05078.haversineRadicand_nonneg`,
  `Papers.arxiv_2503_05078.haversineRadicand_le_one`,
  `Papers.arxiv_2503_05078.sqrt_haversineRadicand_eq_half_norm_sub`,
  `Papers.arxiv_2503_05078.haversineDist_eq_sphericalDist`: exact chordal-norm identity, `[0, 1]`
  domain guards for `Real.sqrt` and `Real.arcsin`, and equality with `Metric.sphericalDist`.
* `Papers.arxiv_2503_05078.haversineDist_self`, `Papers.arxiv_2503_05078.haversineDist_comm`,
  `Papers.arxiv_2503_05078.haversineDist_nonneg`, `Papers.arxiv_2503_05078.haversineDist_le_mul_pi`,
  `Papers.arxiv_2503_05078.haversineDist_triangle`,
  `Papers.arxiv_2503_05078.haversineDist_eq_zero_iff_unitNormal_eq`,
  `Papers.arxiv_2503_05078.haversineDist_pos_of_ne`, `Papers.arxiv_2503_05078.distMatrix_self`,
  `Papers.arxiv_2503_05078.isSymm_distMatrix`, `Papers.arxiv_2503_05078.distMatrix_nonneg`,
  `Papers.arxiv_2503_05078.distMatrix_triangle`, `Papers.arxiv_2503_05078.distMatrix_pos_of_ne`:
  geodesic pseudometric and strict positivity properties of `haversineDist` and `distMatrix`.
* `Papers.arxiv_2503_05078.fusedCostRawLiteral`, `Papers.arxiv_2503_05078.fusedCostRaw`,
  `Papers.arxiv_2503_05078.fusedCostRaw_eq_add_compl`,
  `Papers.arxiv_2503_05078.fusedCostRaw_connMatrix_of_adj`,
  `Papers.arxiv_2503_05078.fusedCostRaw_connMatrix_of_not_adj`,
  `Papers.arxiv_2503_05078.fusedCostRaw_connMatrix_self`,
  `Papers.arxiv_2503_05078.fusedCostRaw_connMatrix_nonneg`: literal and repaired unthresholded
  fused travel cost matrices and piecewise evaluation on `connMatrix G`.
* `Papers.arxiv_2503_05078.fusedCostRawLiteral_connMatrix_of_not_adj`,
  `Papers.arxiv_2503_05078.fusedCostRawLiteral_connMatrix_of_adj`,
  `Papers.arxiv_2503_05078.fusedCostRawLiteral_discrepancy_witness`: formalization and concrete
  `3`-station witness of the identity-matrix vs. all-ones-matrix discrepancy.
* `Papers.arxiv_2503_05078.thresholdedCostMatrix`, `Papers.arxiv_2503_05078.IsWithinDuration`,
  `Papers.arxiv_2503_05078.ennrealFlowMatrix`, `Papers.arxiv_2503_05078.extendedTotalCost`,
  `Papers.arxiv_2503_05078.extendedTotalCost_ne_top_iff`,
  `Papers.arxiv_2503_05078.toReal_extendedTotalCost_eq`: `ℝ≥0∞`-valued disruption-duration
  thresholding and exact finiteness/real-sum characterization.

## Source correspondence

* `conference_101719.tex`, Section III-A ("Input of Railway
  Network", lines 197–208) and Section III-B ("Dynamic Cost Matrix Generation", lines 209–267):
  - Equation (1) (lines 213–220): `connMatrix`, `connMatrix_apply`,
    `isAdjMatrix_connMatrix`, `isSymm_connMatrix`, `connMatrix_diag`.
  - Equation (2) (lines 237–243): `earthRadiusKm`, `haversineRadicand`,
    `haversineDist`, `distMatrix`, `haversineDist_eq_sphericalDist`, and geodesic distance lemmas.
  - Equation (3) (lines 253–267): `defaultWalkSpeedKmPerHour`,
    `defaultWalkSpeedKmPerMin`, `fusedCostRawLiteral`, `fusedCostRaw`, `fusedCostRaw_eq_add_compl`,
    `thresholdedCostMatrix`, `IsWithinDuration`, `ennrealFlowMatrix`, `extendedTotalCost`,
    `extendedTotalCost_ne_top_iff`, `toReal_extendedTotalCost_eq`.
-/

public section

open scoped Matrix ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_05078

/-! ### Physical Constants and Railway Connection Matrix -/

/-- Approximate mean radius of the Earth in kilometers (`6371` km). -/
def earthRadiusKm : ℝ := 6371

/-- Definitional value of `Papers.arxiv_2503_05078.earthRadiusKm`. -/
theorem earthRadiusKm_def : earthRadiusKm = 6371 := by rfl

/-- The Earth radius constant `earthRadiusKm` is strictly positive. -/
theorem earthRadiusKm_pos : 0 < earthRadiusKm := by
  norm_num [earthRadiusKm_def]

/-- Default average pedestrian walking speed in kilometers per hour (`5` km/h). -/
def defaultWalkSpeedKmPerHour : ℝ := 5

/-- Definitional value of `Papers.arxiv_2503_05078.defaultWalkSpeedKmPerHour`. -/
theorem defaultWalkSpeedKmPerHour_def : defaultWalkSpeedKmPerHour = 5 := by rfl

/-- The walking speed `defaultWalkSpeedKmPerHour` is strictly positive. -/
theorem defaultWalkSpeedKmPerHour_pos : 0 < defaultWalkSpeedKmPerHour := by
  norm_num [defaultWalkSpeedKmPerHour_def]

/-- Default average pedestrian walking speed in kilometers per minute (`5 / 60` km/min), matching
minute-scale disruption durations `T_lm` and train travel times `T_train`. -/
noncomputable def defaultWalkSpeedKmPerMin : ℝ := 5 / 60

/-- Definitional value of `Papers.arxiv_2503_05078.defaultWalkSpeedKmPerMin`. -/
theorem defaultWalkSpeedKmPerMin_def : defaultWalkSpeedKmPerMin = 5 / 60 := by rfl

/-- The walking speed `defaultWalkSpeedKmPerMin` is strictly positive. -/
theorem defaultWalkSpeedKmPerMin_pos : 0 < defaultWalkSpeedKmPerMin := by
  norm_num [defaultWalkSpeedKmPerMin_def]

/-- Unit-conversion identity `60 * defaultWalkSpeedKmPerMin = defaultWalkSpeedKmPerHour`. -/
theorem sixty_mul_defaultWalkSpeedKmPerMin_eq :
    60 * defaultWalkSpeedKmPerMin = defaultWalkSpeedKmPerHour := by
  norm_num [defaultWalkSpeedKmPerMin_def, defaultWalkSpeedKmPerHour_def]

/-- Real `0`-`1` railway connection matrix `A_con` of an `n`-station simple graph `G`. -/
def connMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

/-- Definitional unfolding of `Papers.arxiv_2503_05078.connMatrix` as `G.adjMatrix ℝ`. -/
theorem connMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    connMatrix G = G.adjMatrix ℝ := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_05078.connMatrix`. -/
@[simp, grind =]
theorem connMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    connMatrix G i j = if G.Adj i j then 1 else 0 := by
  rw [connMatrix_def, SimpleGraph.adjMatrix_apply]

/-- For every simple graph `G`, `connMatrix G` is a `0`-`1` symmetric zero-diagonal adjacency
matrix (`Matrix.IsAdjMatrix`). -/
theorem isAdjMatrix_connMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (connMatrix G).IsAdjMatrix := by
  rw [connMatrix_def]
  exact G.isAdjMatrix_adjMatrix ℝ

/-- Symmetry of the railway connection matrix `connMatrix G`. -/
theorem isSymm_connMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (connMatrix G).IsSymm :=
  (isAdjMatrix_connMatrix G).symm

/-- Every diagonal entry of `connMatrix G` vanishes since a `SimpleGraph` is loopless. -/
theorem connMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    connMatrix G i i = 0 :=
  (isAdjMatrix_connMatrix G).apply_diag i

/-! ### Haversine Distance Formula and Spherical Geodesic Identity -/

/-- Radicand `sin²((lat₁ - lat₂) / 2) + cos lat₁ * cos lat₂ * sin²((lon₁ - lon₂) / 2)` inside the
Haversine great-circle distance formula (angles in radians). -/
noncomputable def haversineRadicand (lat₁ lon₁ lat₂ lon₂ : ℝ) : ℝ :=
  Real.sin ((lat₁ - lat₂) / 2) ^ 2 +
    Real.cos lat₁ * Real.cos lat₂ * Real.sin ((lon₁ - lon₂) / 2) ^ 2

/-- Definitional formula for `Papers.arxiv_2503_05078.haversineRadicand`. -/
theorem haversineRadicand_def (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineRadicand lat₁ lon₁ lat₂ lon₂ =
      Real.sin ((lat₁ - lat₂) / 2) ^ 2 +
        Real.cos lat₁ * Real.cos lat₂ * Real.sin ((lon₁ - lon₂) / 2) ^ 2 := by rfl

/-- Haversine great-circle distance `2 * R * arcsin (√(haversineRadicand lat₁ lon₁ lat₂ lon₂))` on
a sphere of radius `R` between geographic coordinates `(lat₁, lon₁)` and `(lat₂, lon₂)` (in
radians). -/
noncomputable def haversineDist (R lat₁ lon₁ lat₂ lon₂ : ℝ) : ℝ :=
  2 * R * Real.arcsin (Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂))

/-- Definitional formula for `Papers.arxiv_2503_05078.haversineDist`. -/
theorem haversineDist_def (R lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist R lat₁ lon₁ lat₂ lon₂ =
      2 * R * Real.arcsin (Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂)) := by rfl

/-- Pairwise Haversine distance matrix `A_dis` for `n` stations at latitudes `lat` and longitudes
`lon` on a sphere of radius `R`. -/
noncomputable def distMatrix {n : ℕ} (R : ℝ) (lat lon : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ haversineDist R (lat i) (lon i) (lat j) (lon j)

/-- Definitional formula for `Papers.arxiv_2503_05078.distMatrix`. -/
theorem distMatrix_def {n : ℕ} (R : ℝ) (lat lon : Fin n → ℝ) :
    distMatrix R lat lon =
      Matrix.of fun i j ↦ haversineDist R (lat i) (lon i) (lat j) (lon j) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_05078.distMatrix`. -/
@[simp, grind =]
theorem distMatrix_apply {n : ℕ} (R : ℝ) (lat lon : Fin n → ℝ) (i j : Fin n) :
    distMatrix R lat lon i j = haversineDist R (lat i) (lon i) (lat j) (lon j) := by rfl

/-- `L²` Euclidean embedding in `EuclideanSpace ℝ (Fin 3)` of the outward unit normal vector
`Geometry.Sphere.unitNormal lat lon` at latitude `lat` and longitude `lon`. -/
noncomputable def unitNormalLp (lat lon : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Geometry.Sphere.unitNormal lat lon)

/-- Definitional formula for `Papers.arxiv_2503_05078.unitNormalLp`. -/
theorem unitNormalLp_def (lat lon : ℝ) :
    unitNormalLp lat lon = WithLp.toLp 2 (Geometry.Sphere.unitNormal lat lon) := by rfl

/-- Every geographic normal `unitNormalLp lat lon` has unit Euclidean norm `1`. -/
@[simp]
theorem norm_unitNormalLp (lat lon : ℝ) : ‖unitNormalLp lat lon‖ = 1 := by
  have hsq : ‖unitNormalLp lat lon‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, unitNormalLp_def, EuclideanSpace.inner_toLp_toLp,
      star_trivial, Geometry.Sphere.unitNormal_dot_self]
  nlinarith [norm_nonneg (unitNormalLp lat lon)]

/-- Geographic point `Geometry.Sphere.spherePoint R lat lon` bundled on the radius-`R` Euclidean
`2`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R` for `0 ≤ R`. -/
noncomputable def spherePointSphere {R : ℝ} (hR : 0 ≤ R) (lat lon : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R :=
  ⟨WithLp.toLp 2 (Geometry.Sphere.spherePoint R lat lon), by
    rw [mem_sphere_zero_iff_norm, Geometry.Sphere.spherePoint_def, WithLp.toLp_smul,
       ← unitNormalLp_def, norm_smul, Real.norm_of_nonneg hR, norm_unitNormalLp, mul_one]⟩

/-- Definitional unfolding of `Papers.arxiv_2503_05078.spherePointSphere`. -/
theorem spherePointSphere_def {R : ℝ} (hR : 0 ≤ R) (lat lon : ℝ) :
    (spherePointSphere hR lat lon : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (Geometry.Sphere.spherePoint R lat lon) := by rfl

/-- Ambient coercion of `spherePointSphere hR lat lon` as `R • unitNormalLp lat lon`. -/
@[simp, grind =]
theorem coe_spherePointSphere {R : ℝ} (hR : 0 ≤ R) (lat lon : ℝ) :
    (spherePointSphere hR lat lon : EuclideanSpace ℝ (Fin 3)) = R • unitNormalLp lat lon := by
  rw [spherePointSphere_def, Geometry.Sphere.spherePoint_def, WithLp.toLp_smul, unitNormalLp_def]

/-- Exact chordal-norm identity: four times `haversineRadicand lat₁ lon₁ lat₂ lon₂` equals the
squared Euclidean chordal distance `‖unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂‖ ^ 2`. -/
theorem four_mul_haversineRadicand_eq_norm_sub_sq (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    4 * haversineRadicand lat₁ lon₁ lat₂ lon₂ =
      ‖unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_unitNormalLp, norm_unitNormalLp]
  have hinner :
      ⟪unitNormalLp lat₁ lon₁, unitNormalLp lat₂ lon₂⟫ =
        Real.cos lat₁ * Real.cos lat₂ * Real.cos (lon₁ - lon₂) +
          Real.sin lat₁ * Real.sin lat₂ := by
    rw [unitNormalLp_def, unitNormalLp_def, EuclideanSpace.inner_toLp_toLp, star_trivial,
      Geometry.Sphere.unitNormal_def, Geometry.Sphere.unitNormal_def, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    rw [Real.cos_sub]
    ring
  have hcos_lat : Real.cos (lat₁ - lat₂) = 1 - 2 * Real.sin ((lat₁ - lat₂) / 2) ^ 2 := by
    conv_lhs => rw [show lat₁ - lat₂ = 2 * ((lat₁ - lat₂) / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq ((lat₁ - lat₂) / 2)]
  have hcos_lon : Real.cos (lon₁ - lon₂) = 1 - 2 * Real.sin ((lon₁ - lon₂) / 2) ^ 2 := by
    conv_lhs => rw [show lon₁ - lon₂ = 2 * ((lon₁ - lon₂) / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq ((lon₁ - lon₂) / 2)]
  have hlat_sub :
      Real.cos lat₁ * Real.cos lat₂ + Real.sin lat₁ * Real.sin lat₂ =
        Real.cos (lat₁ - lat₂) := (Real.cos_sub lat₁ lat₂).symm
  rw [hinner, hcos_lon, haversineRadicand_def]
  linear_combination 2 * hlat_sub + 2 * hcos_lat

/-- Domain guard for `Real.sqrt`: `haversineRadicand lat₁ lon₁ lat₂ lon₂` is unconditionally
nonnegative for all real coordinates. -/
theorem haversineRadicand_nonneg (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    0 ≤ haversineRadicand lat₁ lon₁ lat₂ lon₂ := by
  have h := four_mul_haversineRadicand_eq_norm_sub_sq lat₁ lon₁ lat₂ lon₂
  nlinarith [sq_nonneg ‖unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂‖]

/-- Domain guard for `Real.arcsin`: `haversineRadicand lat₁ lon₁ lat₂ lon₂ ≤ 1` unconditionally for
all real coordinates. -/
theorem haversineRadicand_le_one (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineRadicand lat₁ lon₁ lat₂ lon₂ ≤ 1 := by
  have htri : ‖unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_unitNormalLp, norm_unitNormalLp]; norm_num)
  have hsq : ‖unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂)]
  linarith [four_mul_haversineRadicand_eq_norm_sub_sq lat₁ lon₁ lat₂ lon₂]

/-- Domain guard: `√(haversineRadicand lat₁ lon₁ lat₂ lon₂)` is nonnegative. -/
theorem sqrt_haversineRadicand_nonneg (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    0 ≤ Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂) :=
  Real.sqrt_nonneg _

/-- Domain guard for `Real.arcsin`: `√(haversineRadicand lat₁ lon₁ lat₂ lon₂) ≤ 1`, ensuring the
argument to `Real.arcsin` always lies in `[0, 1] ⊆ [-1, 1]`. -/
theorem sqrt_haversineRadicand_le_one (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂) ≤ 1 :=
  Real.sqrt_le_one.2 (haversineRadicand_le_one lat₁ lon₁ lat₂ lon₂)

/-- Half-chordal identity: `√(haversineRadicand lat₁ lon₁ lat₂ lon₂)` equals half the ambient
Euclidean distance between `unitNormalLp lat₁ lon₁` and `unitNormalLp lat₂ lon₂`. -/
theorem sqrt_haversineRadicand_eq_half_norm_sub (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂) =
      ‖unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂‖ / 2 := by
  have hsq : haversineRadicand lat₁ lon₁ lat₂ lon₂ =
      (‖unitNormalLp lat₁ lon₁ - unitNormalLp lat₂ lon₂‖ / 2) ^ 2 := by
    linarith [four_mul_haversineRadicand_eq_norm_sub_sq lat₁ lon₁ lat₂ lon₂]
  rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) zero_le_two)]

private lemma arcsin_sqrt_haversineRadicand (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    Real.arcsin (Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂)) =
      InnerProductGeometry.angle (unitNormalLp lat₁ lon₁) (unitNormalLp lat₂ lon₂) / 2 := by
  rw [sqrt_haversineRadicand_eq_half_norm_sub,
    InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle
      (norm_unitNormalLp lat₁ lon₁) (norm_unitNormalLp lat₂ lon₂),
    mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.arcsin_sin
    (by linarith [InnerProductGeometry.angle_nonneg
          (unitNormalLp lat₁ lon₁) (unitNormalLp lat₂ lon₂), Real.pi_pos])
    (by linarith [InnerProductGeometry.angle_le_pi
          (unitNormalLp lat₁ lon₁) (unitNormalLp lat₂ lon₂)])

/-- Spherical geodesic identity: for `0 ≤ R`, the Haversine distance formula coincides with the
intrinsic arc-length distance `Metric.sphericalDist R` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem haversineDist_eq_sphericalDist {R : ℝ} (hR : 0 ≤ R) (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist R lat₁ lon₁ lat₂ lon₂ =
      Metric.sphericalDist R (spherePointSphere hR lat₁ lon₁) (spherePointSphere hR lat₂ lon₂) := by
  rw [haversineDist_def, arcsin_sqrt_haversineRadicand, Metric.sphericalDist_apply,
    coe_spherePointSphere, coe_spherePointSphere]
  rcases hR.eq_or_lt with rfl | hRpos
  · simp
  · rw [InnerProductGeometry.angle_smul_smul hRpos.ne']
    ring

/-- The Haversine distance from any coordinate pair `(lat, lon)` to itself is `0`. -/
@[simp, grind =]
theorem haversineDist_self (R lat lon : ℝ) : haversineDist R lat lon lat lon = 0 := by
  simp [haversineDist_def, haversineRadicand_def]

/-- Symmetry of the Haversine distance in the two geographic coordinate pairs. -/
theorem haversineDist_comm (R lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist R lat₁ lon₁ lat₂ lon₂ = haversineDist R lat₂ lon₂ lat₁ lon₁ := by
  rw [haversineDist_def, haversineDist_def, arcsin_sqrt_haversineRadicand,
    arcsin_sqrt_haversineRadicand, InnerProductGeometry.angle_comm]

/-- For `0 ≤ R`, `haversineDist R lat₁ lon₁ lat₂ lon₂` is nonnegative. -/
theorem haversineDist_nonneg {R : ℝ} (hR : 0 ≤ R) (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    0 ≤ haversineDist R lat₁ lon₁ lat₂ lon₂ := by
  rw [haversineDist_eq_sphericalDist hR]
  exact Metric.sphericalDist_nonneg hR _ _

/-- For `0 ≤ R`, `haversineDist R lat₁ lon₁ lat₂ lon₂` is at most the antipodal half-circumference
`R * π`. -/
theorem haversineDist_le_mul_pi {R : ℝ} (hR : 0 ≤ R) (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist R lat₁ lon₁ lat₂ lon₂ ≤ R * Real.pi := by
  rw [haversineDist_eq_sphericalDist hR]
  exact Metric.sphericalDist_le_mul_pi hR _ _

/-- Triangle inequality for `haversineDist` on a sphere of radius `R ≥ 0`. -/
theorem haversineDist_triangle {R : ℝ} (hR : 0 ≤ R) (lat₁ lon₁ lat₂ lon₂ lat₃ lon₃ : ℝ) :
    haversineDist R lat₁ lon₁ lat₃ lon₃ ≤
      haversineDist R lat₁ lon₁ lat₂ lon₂ + haversineDist R lat₂ lon₂ lat₃ lon₃ := by
  simp only [haversineDist_eq_sphericalDist hR]
  exact Metric.sphericalDist_triangle hR _ _ _

/-- For `0 < R`, `haversineDist R lat₁ lon₁ lat₂ lon₂ = 0` if and only if the two coordinate pairs
map to the same outward unit normal vector on `S²`. -/
theorem haversineDist_eq_zero_iff_unitNormal_eq {R : ℝ} (hR : 0 < R) (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist R lat₁ lon₁ lat₂ lon₂ = 0 ↔
      Geometry.Sphere.unitNormal lat₁ lon₁ = Geometry.Sphere.unitNormal lat₂ lon₂ := by
  rw [haversineDist_eq_sphericalDist hR.le, Metric.sphericalDist_eq_zero_iff hR, Subtype.ext_iff,
    coe_spherePointSphere, coe_spherePointSphere, smul_right_inj hR.ne', unitNormalLp_def,
    unitNormalLp_def, (WithLp.toLp_injective 2).eq_iff]

private lemma eq_zero_of_sin_eq_zero {x : ℝ} (h₁ : -Real.pi < x) (h₂ : x < Real.pi)
    (hs : Real.sin x = 0) : x = 0 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hlt) (by linarith)
    rw [Real.sin_neg, hs, neg_zero] at hpos
    exact (lt_irrefl 0 hpos).elim
  · rfl
  · exact (lt_irrefl 0 (hs ▸ Real.sin_pos_of_pos_of_lt_pi hgt h₂)).elim

/-- Strict positivity of `haversineDist` on distinct geographic coordinates in the standard chart
`lat₁, lat₂ ∈ (-π / 2, π / 2)` and `lon₁, lon₂ ∈ (-π, π]` for `0 < R`. -/
theorem haversineDist_pos_of_ne {R lat₁ lon₁ lat₂ lon₂ : ℝ} (hR : 0 < R)
    (hlat₁ : lat₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlat₂ : lat₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlon₁ : lon₁ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hlon₂ : lon₂ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hne : (lat₁, lon₁) ≠ (lat₂, lon₂)) :
    0 < haversineDist R lat₁ lon₁ lat₂ lon₂ := by
  refine (haversineDist_nonneg hR.le lat₁ lon₁ lat₂ lon₂).lt_of_ne' fun hzero ↦ hne ?_
  have hu : unitNormalLp lat₁ lon₁ = unitNormalLp lat₂ lon₂ := by
    rw [unitNormalLp_def, unitNormalLp_def,
      (haversineDist_eq_zero_iff_unitNormal_eq hR lat₁ lon₁ lat₂ lon₂).1 hzero]
  have hrad : haversineRadicand lat₁ lon₁ lat₂ lon₂ = 0 := by
    have h4 := four_mul_haversineRadicand_eq_norm_sub_sq lat₁ lon₁ lat₂ lon₂
    rw [hu, sub_self, norm_zero, sq, mul_zero] at h4
    linarith
  have hcos₁ : 0 < Real.cos lat₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hlat₁.1], hlat₁.2⟩
  have hcos₂ : 0 < Real.cos lat₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hlat₂.1], hlat₂.2⟩
  rw [haversineRadicand_def] at hrad
  have hsin_lat_sq : Real.sin ((lat₁ - lat₂) / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sin ((lat₁ - lat₂) / 2)),
      mul_nonneg (mul_pos hcos₁ hcos₂).le (sq_nonneg (Real.sin ((lon₁ - lon₂) / 2)))]
  have hsin_lon_sq : Real.sin ((lon₁ - lon₂) / 2) ^ 2 = 0 := by
    have hprod : Real.cos lat₁ * Real.cos lat₂ * Real.sin ((lon₁ - lon₂) / 2) ^ 2 = 0 := by
      linarith
    exact (mul_eq_zero.1 hprod).resolve_left (mul_pos hcos₁ hcos₂).ne'
  have hlat_eq : lat₁ = lat₂ := by
    have h0 := eq_zero_of_sin_eq_zero
      (by linarith [hlat₁.1, hlat₂.2, Real.pi_pos])
      (by linarith [hlat₁.2, hlat₂.1, Real.pi_pos])
      (sq_eq_zero_iff.1 hsin_lat_sq)
    linarith
  have hlon_eq : lon₁ = lon₂ := by
    have h0 := eq_zero_of_sin_eq_zero
      (by linarith [hlon₁.1, hlon₂.2])
      (by linarith [hlon₁.2, hlon₂.1])
      (sq_eq_zero_iff.1 hsin_lon_sq)
    linarith
  exact Prod.ext hlat_eq hlon_eq

/-- Every diagonal entry of `distMatrix R lat lon` vanishes. -/
theorem distMatrix_self {n : ℕ} (R : ℝ) (lat lon : Fin n → ℝ) (i : Fin n) :
    distMatrix R lat lon i i = 0 := by
  simp

/-- The station distance matrix `distMatrix R lat lon` is symmetric. -/
theorem isSymm_distMatrix {n : ℕ} (R : ℝ) (lat lon : Fin n → ℝ) :
    (distMatrix R lat lon).IsSymm := by
  ext i j
  simp [haversineDist_comm]

/-- Entrywise nonnegativity of `distMatrix R lat lon` for `0 ≤ R`. -/
theorem distMatrix_nonneg {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (lat lon : Fin n → ℝ) (i j : Fin n) :
    0 ≤ distMatrix R lat lon i j :=
  haversineDist_nonneg hR (lat i) (lon i) (lat j) (lon j)

/-- Entrywise triangle inequality for `distMatrix R lat lon` for `0 ≤ R`. -/
theorem distMatrix_triangle {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (lat lon : Fin n → ℝ) (i j k : Fin n) :
    distMatrix R lat lon i k ≤ distMatrix R lat lon i j + distMatrix R lat lon j k :=
  haversineDist_triangle hR (lat i) (lon i) (lat j) (lon j) (lat k) (lon k)

/-- Strict positivity of `distMatrix R lat lon i j` for `0 < R` when stations `i` and `j` have
distinct coordinates in `(-π / 2, π / 2) × (-π, π]`. -/
theorem distMatrix_pos_of_ne {n : ℕ} {R : ℝ} (hR : 0 < R) {lat lon : Fin n → ℝ} {i j : Fin n}
    (hlat_i : lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlat_j : lat j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlon_i : lon i ∈ Set.Ioc (-Real.pi) Real.pi)
    (hlon_j : lon j ∈ Set.Ioc (-Real.pi) Real.pi)
    (hne : (lat i, lon i) ≠ (lat j, lon j)) :
    0 < distMatrix R lat lon i j :=
  haversineDist_pos_of_ne hR hlat_i hlat_j hlon_i hlon_j hne

/-! ### Fused Travel Cost Matrix and Identity-Matrix Discrepancy -/

/-- Literal unthresholded fused cost matrix `Ttrain ⊙ Acon + (1 - Acon) ⊙ (s⁻¹ • Adis)` written
with the identity matrix `1 : Matrix (Fin n) (Fin n) ℝ` in Equation (3). -/
noncomputable def fusedCostRawLiteral {n : ℕ}
    (Acon Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Ttrain ⊙ Acon + (1 - Acon) ⊙ (s⁻¹ • Adis)

/-- Definitional formula for `Papers.arxiv_2503_05078.fusedCostRawLiteral`. -/
theorem fusedCostRawLiteral_def {n : ℕ} (Acon Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    fusedCostRawLiteral Acon Ttrain Adis s = Ttrain ⊙ Acon + (1 - Acon) ⊙ (s⁻¹ • Adis) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_05078.fusedCostRawLiteral`. -/
@[simp, grind =]
theorem fusedCostRawLiteral_apply {n : ℕ} (Acon Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (i j : Fin n) :
    fusedCostRawLiteral Acon Ttrain Adis s i j =
      Ttrain i j * Acon i j + ((if i = j then 1 else 0) - Acon i j) * (s⁻¹ * Adis i j) := by
  simp only [fusedCostRawLiteral_def, Matrix.add_apply, Matrix.hadamard_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- Repaired unthresholded fused cost matrix `Ttrain ⊙ Acon + (Matrix.of 1 - Acon) ⊙ (s⁻¹ • Adis)`
using the all-ones matrix `Matrix.of 1`, selecting `Ttrain` on connected station pairs and walking
time `Adis / s` on unconnected pairs. -/
noncomputable def fusedCostRaw {n : ℕ}
    (Acon Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Ttrain ⊙ Acon + (Matrix.of 1 - Acon) ⊙ (s⁻¹ • Adis)

/-- Definitional formula for `Papers.arxiv_2503_05078.fusedCostRaw`. -/
theorem fusedCostRaw_def {n : ℕ} (Acon Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    fusedCostRaw Acon Ttrain Adis s = Ttrain ⊙ Acon + (Matrix.of 1 - Acon) ⊙ (s⁻¹ • Adis) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_05078.fusedCostRaw`. -/
@[simp, grind =]
theorem fusedCostRaw_apply {n : ℕ} (Acon Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (i j : Fin n) :
    fusedCostRaw Acon Ttrain Adis s i j =
      Ttrain i j * Acon i j + (1 - Acon i j) * (s⁻¹ * Adis i j) := by
  simp only [fusedCostRaw_def, Matrix.add_apply, Matrix.hadamard_apply, Matrix.sub_apply,
    Matrix.of_apply, Pi.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- When `Acon` is an adjacency matrix (`Matrix.IsAdjMatrix`) and `Adis` has zero diagonal, the
all-ones complement `Matrix.of 1 - Acon` agrees Hadamard-wise with the graph complement adjacency
matrix `Acon.compl`. -/
theorem fusedCostRaw_eq_add_compl {n : ℕ} {Acon : Matrix (Fin n) (Fin n) ℝ}
    (Ttrain : Matrix (Fin n) (Fin n) ℝ) {Adis : Matrix (Fin n) (Fin n) ℝ} (s : ℝ)
    (hA : Acon.IsAdjMatrix) (hD : ∀ i, Adis i i = 0) :
    fusedCostRaw Acon Ttrain Adis s = Ttrain ⊙ Acon + Acon.compl ⊙ (s⁻¹ • Adis) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.compl, hD i]
  · rcases hA.zero_or_one i j with h0 | h1
    · simp [Matrix.compl, hij, h0]
    · simp [Matrix.compl, hij, h1]

/-- On adjacent stations `G.Adj i j`, `fusedCostRaw (connMatrix G)` evaluates to the train travel
time `Ttrain i j`. -/
theorem fusedCostRaw_connMatrix_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {i j : Fin n} (hadj : G.Adj i j) :
    fusedCostRaw (connMatrix G) Ttrain Adis s i j = Ttrain i j := by
  simp [hadj]

/-- On non-adjacent station pairs `¬ G.Adj i j`, `fusedCostRaw (connMatrix G)` evaluates to the
walking travel time `Adis i j / s`. -/
theorem fusedCostRaw_connMatrix_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {i j : Fin n} (hnadj : ¬ G.Adj i j) :
    fusedCostRaw (connMatrix G) Ttrain Adis s i j = Adis i j / s := by
  simp [hnadj, div_eq_inv_mul]

/-- On the diagonal `i = j`, `fusedCostRaw (connMatrix G)` vanishes whenever `Adis i i = 0`. -/
theorem fusedCostRaw_connMatrix_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ttrain : Matrix (Fin n) (Fin n) ℝ) {Adis : Matrix (Fin n) (Fin n) ℝ} (s : ℝ) {i : Fin n}
    (hD : Adis i i = 0) :
    fusedCostRaw (connMatrix G) Ttrain Adis s i i = 0 := by
  rw [fusedCostRaw_connMatrix_of_not_adj Ttrain Adis s (G.loopless.irrefl i), hD, zero_div]

/-- Entrywise nonnegativity of `fusedCostRaw (connMatrix G)` for positive walking speed `0 < s` and
nonnegative train and distance matrices. -/
theorem fusedCostRaw_connMatrix_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Ttrain Adis : Matrix (Fin n) (Fin n) ℝ} {s : ℝ} (hs : 0 < s)
    (hT : ∀ i j, 0 ≤ Ttrain i j) (hD : ∀ i j, 0 ≤ Adis i j) (i j : Fin n) :
    0 ≤ fusedCostRaw (connMatrix G) Ttrain Adis s i j := by
  by_cases hadj : G.Adj i j
  · rw [fusedCostRaw_connMatrix_of_adj Ttrain Adis s hadj]
    exact hT i j
  · rw [fusedCostRaw_connMatrix_of_not_adj Ttrain Adis s hadj]
    exact div_nonneg (hD i j) hs.le

/-- Literal-formula evaluation on unconnected distinct stations: when `i ≠ j` and
`¬ G.Adj i j`, the literal identity-matrix formula `fusedCostRawLiteral` assigns `0` cost rather
than walking time `Adis i j / s`. -/
theorem fusedCostRawLiteral_connMatrix_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {i j : Fin n}
    (hne : i ≠ j) (hnadj : ¬ G.Adj i j) :
    fusedCostRawLiteral (connMatrix G) Ttrain Adis s i j = 0 := by
  simp [hne, hnadj]

/-- Literal-formula evaluation on connected stations: when `G.Adj i j`, the literal
identity-matrix formula `fusedCostRawLiteral` subtracts walking time `Adis i j / s` from train
time `Ttrain i j`. -/
theorem fusedCostRawLiteral_connMatrix_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (Ttrain Adis : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {i j : Fin n}
    (hadj : G.Adj i j) :
    fusedCostRawLiteral (connMatrix G) Ttrain Adis s i j = Ttrain i j - Adis i j / s := by
  have hne : i ≠ j := G.ne_of_adj hadj
  simp only [fusedCostRawLiteral_apply, connMatrix_apply, hadj, hne, ↓reduceIte, div_eq_inv_mul]
  ring

/-- Concrete `3`-station physical railway witness on `Fin 3` with Earth radius `earthRadiusKm` and
walking speed `defaultWalkSpeedKmPerMin`: there exist distinct geographic coordinates
`lat, lon : Fin 3 → ℝ` in `(-π / 2, π / 2)` and `(-π, π]`, a simple railway graph `G` with
`G.Adj 0 1` and `¬ G.Adj 0 2`, and a symmetric positive train-time matrix `Ttrain` (`Ttrain 0 1 = 2`
minutes, faster than walking) for which `fusedCostRawLiteral` is strictly negative on `(0, 1)` and
`0` on `(0, 2)` despite positive walking time, whereas `fusedCostRaw` recovers `2` on `(0, 1)` and
the positive walking time on `(0, 2)`. -/
theorem fusedCostRawLiteral_discrepancy_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (lat lon : Fin 3 → ℝ) (Ttrain : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ i, lon i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      Function.Injective (fun i ↦ (lat i, lon i)) ∧
      G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧
      Ttrain.IsSymm ∧ (∀ i j, 0 < Ttrain i j) ∧ Ttrain 0 1 = 2 ∧
      2 < distMatrix earthRadiusKm lat lon 0 1 / defaultWalkSpeedKmPerMin ∧
      fusedCostRawLiteral (connMatrix G) Ttrain (distMatrix earthRadiusKm lat lon)
        defaultWalkSpeedKmPerMin 0 1 < 0 ∧
      fusedCostRawLiteral (connMatrix G) Ttrain (distMatrix earthRadiusKm lat lon)
        defaultWalkSpeedKmPerMin 0 2 = 0 ∧
      0 < distMatrix earthRadiusKm lat lon 0 2 / defaultWalkSpeedKmPerMin ∧
      fusedCostRaw (connMatrix G) Ttrain (distMatrix earthRadiusKm lat lon)
        defaultWalkSpeedKmPerMin 0 1 = 2 ∧
      fusedCostRaw (connMatrix G) Ttrain (distMatrix earthRadiusKm lat lon)
        defaultWalkSpeedKmPerMin 0 2 =
        distMatrix earthRadiusKm lat lon 0 2 / defaultWalkSpeedKmPerMin := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨by intro i j h; omega⟩
      loopless := ⟨by intro i h; omega⟩ }
  let lat : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 / 2000 else 1 / 1000
  let lon : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 0 else 1 / 1000
  let Ttrain : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 2
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlat : ∀ i, lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro i; fin_cases i <;> rw [Set.mem_Ioo] <;>
      exact ⟨by norm_num [lat]; linarith, by norm_num [lat]; linarith⟩
  have hlon : ∀ i, lon i ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro i; fin_cases i <;> rw [Set.mem_Ioc] <;>
      exact ⟨by norm_num [lon]; linarith, by norm_num [lon]; linarith⟩
  have hinj : Function.Injective (fun i ↦ (lat i, lon i)) := by
    intro i j hij
    have h1 : lat i = lat j := congrArg Prod.fst hij
    fin_cases i <;> fin_cases j <;> simp [lat] at h1 ⊢
  have hadj01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hnadj02 : ¬ G.Adj 0 2 := by decide
  have hdist01 : distMatrix earthRadiusKm lat lon 0 1 = 6371 / 2000 := by
    have hrad01 : haversineRadicand (lat 0) (lon 0) (lat 1) (lon 1) =
        Real.sin (1 / 4000) ^ 2 := by
      rw [haversineRadicand_def]
      norm_num [lat, lon]
    have hsin_pos : 0 ≤ Real.sin (1 / 4000) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
    rw [distMatrix_apply, haversineDist_def, hrad01, Real.sqrt_sq hsin_pos,
      Real.arcsin_sin (by linarith) (by linarith), earthRadiusKm_def]
    norm_num
  have hwalk01 : 2 < distMatrix earthRadiusKm lat lon 0 1 / defaultWalkSpeedKmPerMin := by
    rw [hdist01, defaultWalkSpeedKmPerMin_def]
    norm_num
  have hwalk02 : 0 < distMatrix earthRadiusKm lat lon 0 2 / defaultWalkSpeedKmPerMin :=
    div_pos (distMatrix_pos_of_ne earthRadiusKm_pos (hlat 0) (hlat 2) (hlon 0) (hlon 2)
      (hinj.ne (by decide))) defaultWalkSpeedKmPerMin_pos
  refine ⟨G, inferInstance, lat, lon, Ttrain, hlat, hlon, hinj, hadj01, hnadj02, ?_, ?_, rfl,
    hwalk01, ?_, ?_, hwalk02, ?_, ?_⟩
  · ext i j; rfl
  · intro _ _; norm_num [Ttrain]
  · rw [fusedCostRawLiteral_connMatrix_of_adj Ttrain _ _ hadj01]
    change (2 : ℝ) - distMatrix earthRadiusKm lat lon 0 1 / defaultWalkSpeedKmPerMin < 0
    linarith
  · exact fusedCostRawLiteral_connMatrix_of_not_adj Ttrain _ _ (by decide) hnadj02
  · exact fusedCostRaw_connMatrix_of_adj Ttrain _ _ hadj01
  · exact fusedCostRaw_connMatrix_of_not_adj Ttrain _ _ hnadj02

/-! ### Duration-Thresholded Dynamic Cost Matrix in `ℝ≥0∞` -/

/-- Extended-real dynamic cost matrix `thresholdedCostMatrix Acost Tlm` in `ℝ≥0∞`, setting entries
with `Acost i j > Tlm` to `⊤` (`∞`) and lifting `Acost i j ≤ Tlm` via `ENNReal.ofReal`. -/
noncomputable def thresholdedCostMatrix {n : ℕ}
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ) : Matrix (Fin n) (Fin n) ℝ≥0∞ :=
  Matrix.of fun i j ↦ if Tlm < Acost i j then ⊤ else ENNReal.ofReal (Acost i j)

/-- Definitional formula for `Papers.arxiv_2503_05078.thresholdedCostMatrix`. -/
theorem thresholdedCostMatrix_def {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ) :
    thresholdedCostMatrix Acost Tlm =
      Matrix.of fun i j ↦ if Tlm < Acost i j then ⊤ else ENNReal.ofReal (Acost i j) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_05078.thresholdedCostMatrix`. -/
@[simp, grind =]
theorem thresholdedCostMatrix_apply {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (i j : Fin n) :
    thresholdedCostMatrix Acost Tlm i j =
      if Tlm < Acost i j then ⊤ else ENNReal.ofReal (Acost i j) := by rfl

/-- An entry of `thresholdedCostMatrix Acost Tlm` equals `⊤` if and only if `Acost i j` strictly
exceeds the disruption duration `Tlm`. -/
@[grind =]
theorem thresholdedCostMatrix_eq_top_iff {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (i j : Fin n) :
    thresholdedCostMatrix Acost Tlm i j = ⊤ ↔ Tlm < Acost i j := by
  by_cases h : Tlm < Acost i j <;> simp [h]

/-- Predicate asserting that an evacuation flow matrix `K` assigns zero passenger flow to every
station pair `(i, j)` whose travel cost `Acost i j` exceeds the disruption duration `Tlm`. -/
def IsWithinDuration {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, Tlm < Acost i j → K i j = 0

/-- Definitional unfolding of `Papers.arxiv_2503_05078.IsWithinDuration`. -/
theorem isWithinDuration_def {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    IsWithinDuration Acost Tlm K ↔ ∀ i j, Tlm < Acost i j → K i j = 0 := Iff.rfl

/-- Characterization of `Papers.arxiv_2503_05078.IsWithinDuration`. -/
@[simp, grind =]
theorem isWithinDuration_iff {n : ℕ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} :
    IsWithinDuration Acost Tlm K ↔ ∀ i j, Tlm < Acost i j → K i j = 0 := Iff.rfl

/-- Entrywise `ℝ≥0∞` lift of a real passenger flow matrix `K` via `ENNReal.ofReal`. -/
noncomputable def ennrealFlowMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ≥0∞ :=
  Matrix.of fun i j ↦ ENNReal.ofReal (K i j)

/-- Definitional formula for `Papers.arxiv_2503_05078.ennrealFlowMatrix`. -/
theorem ennrealFlowMatrix_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    ennrealFlowMatrix K = Matrix.of fun i j ↦ ENNReal.ofReal (K i j) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_05078.ennrealFlowMatrix`. -/
@[simp, grind =]
theorem ennrealFlowMatrix_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ennrealFlowMatrix K i j = ENNReal.ofReal (K i j) := by rfl

/-- Extended-real total evacuation travel cost
`∑ i, ∑ j, (thresholdedCostMatrix Acost Tlm ⊙ ennrealFlowMatrix K) i j` in `ℝ≥0∞`. -/
noncomputable def extendedTotalCost {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ j, (thresholdedCostMatrix Acost Tlm ⊙ ennrealFlowMatrix K) i j

/-- Definitional formula for `Papers.arxiv_2503_05078.extendedTotalCost`. -/
theorem extendedTotalCost_def {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    extendedTotalCost Acost Tlm K =
      ∑ i, ∑ j, (thresholdedCostMatrix Acost Tlm ⊙ ennrealFlowMatrix K) i j := by rfl

/-- For a nonnegative passenger flow matrix `K`, the extended total cost
`extendedTotalCost Acost Tlm K` is finite (`≠ ⊤`) if and only if `IsWithinDuration Acost Tlm K`
holds (`K i j = 0` whenever `Tlm < Acost i j`). -/
theorem extendedTotalCost_ne_top_iff {n : ℕ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : ∀ i j, 0 ≤ K i j) :
    extendedTotalCost Acost Tlm K ≠ ⊤ ↔ IsWithinDuration Acost Tlm K := by
  rw [extendedTotalCost_def, isWithinDuration_iff]
  simp only [ne_eq, ENNReal.sum_eq_top, Finset.mem_univ, true_and, not_exists,
    Matrix.hadamard_apply, thresholdedCostMatrix_apply, ennrealFlowMatrix_apply]
  refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < K i j := (hK i j).lt_of_ne' hne
    have h0 : ENNReal.ofReal (K i j) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
    exact h i j (by simp [hij, h0])
  · by_cases hij : Tlm < Acost i j
    · simp [hij, h i j hij]
    · simp [hij, ENNReal.mul_ne_top]

/-- When both `Acost` and `K` are entrywise nonnegative and `IsWithinDuration Acost Tlm K` holds,
`(extendedTotalCost Acost Tlm K).toReal` equals the finite real bilinear travel cost
`∑ i, ∑ j, Acost i j * K i j`. -/
theorem toReal_extendedTotalCost_eq {n : ℕ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ Acost i j) (hK : ∀ i j, 0 ≤ K i j)
    (hW : IsWithinDuration Acost Tlm K) :
    (extendedTotalCost Acost Tlm K).toReal = ∑ i, ∑ j, Acost i j * K i j := by
  have hentry : ∀ i j : Fin n,
      (thresholdedCostMatrix Acost Tlm ⊙ ennrealFlowMatrix K) i j =
        ENNReal.ofReal (Acost i j * K i j) := fun i j ↦ by
    simp only [Matrix.hadamard_apply, thresholdedCostMatrix_apply, ennrealFlowMatrix_apply]
    by_cases hij : Tlm < Acost i j
    · simp [hij, isWithinDuration_iff.1 hW i j hij]
    · simp [hij, ← ENNReal.ofReal_mul (hA i j)]
  have hsum : extendedTotalCost Acost Tlm K =
      ENNReal.ofReal (∑ i, ∑ j, Acost i j * K i j) := by
    rw [extendedTotalCost_def]
    simp_rw [hentry]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hK i j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hA i j) (hK i j))]
  rw [hsum, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hK i j))]

end Papers.arxiv_2503_05078

end
