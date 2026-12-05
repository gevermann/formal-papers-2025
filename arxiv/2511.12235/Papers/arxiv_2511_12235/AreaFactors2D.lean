module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Josef Simbrunner, Clemens Krenn, Martin Zach,
and Andreas Habring, "Computation of a Consistent System Matrix for Cone-beam Computed Tomography",
arXiv:2511.12235 (v1), https://arxiv.org/abs/2511.12235. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2511_12235/README.md.
-/

public import Papers.arxiv_2511_12235.RayGeometry
public import Papers.arxiv_2511_12235.XRayConsistency

import Mathlib.Data.List.Sort

/-!
# Two-Dimensional Area Factors, Three-Zone Decomposition, and Algorithm 1 Consistency

Formalizes Section III.B (`The Two-dimensional Case`) and Algorithm 1 (`Computation of W in 2D`) of
Simbrunner, Krenn, Zach, and Habring, *Computation of a Consistent System Matrix for Cone-beam
Computed Tomography* (`arXiv:2511.12235v1`), with genuine 2D Lebesgue measure proofs (`volume.real`)
and two verified Section III.B source discrepancies. All results are proven under standard Lean
axioms.

## Main declarations

- **Quarter-turn WLOG**: `rotQuarter2D`, `pointTopAngle_rotQuarter2D`, `vertexAngle_rotQuarter2D`,
  `quarterTurnParams`, `VoxelInSourceHalfPlane`, `exists_quarterTurn_wlog_vertexAngles`,
  `nx_succ_mul_lt_source_cos`.
- **Detector sectors & erratum 1**: `detectorSector2D`, `detectorCone2D`,
  `detectorCorner_strict_range_iff`, `detectorElement_overlap_iff`,
  `errata_relevantDetectors2D_boundary_counterexample`.
- **Triangle `A₃`, trapezoid `A₄`, & erratum 2**: `triInterX`, `triInterY`, `areaRelTriangle2D`,
  `areaRelTriangle2D_eq_edge_formula`, `areaRelTrapezoid2D`, `areaRelTrapezoid2D_eq_segment_avg`,
  `errata_trapezoid_tildeN_counterexample`.
- **3-zone measure, Eq. `eq:2d procedure`, & Algorithm 1** (continued in `AreaFactors2DMeasure`):
  `sortedVertexAngles`, `voxelSectorAreaRel2D`, `analyticCumArea2D`,
  `volume_real_voxel2D_inter_sector_eq_areaRelTriangle2D`,
  `volume_real_voxel2D_inter_trap_eq_areaRelTrapezoid2D`,
  `voxelSectorAreaRel2D_eq_analyticCumArea2D`, `partition_of_unity_2D`,
  `volume_real_voxel2D_inter_detectorSector2D_eq_sub`, `procedure2DMatrix`, `procedure2DWeights`,
  `procedure2DWeights_eq_sector_area`, `systemMatrix2D`, `algoForwardProj2D`,
  `beamVolumeProj_eq_systemMatrix2D_mulVec`, `beamVolumeProj_eq_algoForwardProj2D`.

## Source correspondence

`tmi.tex` lines 396--815: WLOG `\pi/2`-rotation (402--403),
`\label{eq:relevant detectors 2d}` (404--411), `A₃` (641--669), `\label{eq:area trapezoid}` and
`\label{eq:area trapezoid rel}` (670--691), sorted angles `Γ`, `\label{eq:2d procedure}` (700--796),
and Algorithm 1 `\label{algo:forward projection 2d}` (797--815).

## Formalization Notes

1. `arXiv:2511.12235v1`, Section III.B, `\label{eq:relevant detectors 2d}`: lower bound
   `tan(min(γ₁, γ₂)) * (s + d) / dy < m` characterizes detector corners `β_m` and omits the leftmost
   partially intersecting detector element `[β_m, β_{m+1}]`, whose exact range is
   `tan(min(γ₁, γ₂)) * (s + d) / dy - 1 < m < tan(max(γ₃, γ₄)) * (s + d) / dy`
   (`errata_relevantDetectors2D_boundary_counterexample`).
2. `arXiv:2511.12235v1`, Section III.B, `\label{eq:area trapezoid}`: the
   opposite-edge index is printed as `tilde_n = n + (0, 1)`, whereas `x = nx * a` requires
   `tilde_n = n - (1, 0)` to match `\label{eq:area trapezoid rel}`
   (`errata_trapezoid_tildeN_counterexample`).
-/

public noncomputable section

namespace Papers.arxiv_2511_12235

open MeasureTheory Set
open scoped ENNReal Function Real

/-! ### Quarter-turn `π/2`-rotation invariance and WLOG vertex-angle orientation -/

section QuarterTurnWLOG

/-- Clockwise planar `π/2` coordinate rotation `(x, y) ↦ (y, -x)`. -/
def rotQuarter2D (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 1, -p 0]

theorem rotQuarter2D_def (p : EuclideanSpace ℝ (Fin 2)) :
    rotQuarter2D p = WithLp.toLp 2 ![p 1, -p 0] := by rfl

@[simp, grind =] theorem rotQuarter2D_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    rotQuarter2D p 0 = p 1 := by rfl

@[simp, grind =] theorem rotQuarter2D_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    rotQuarter2D p 1 = -p 0 := by rfl

/-- The clockwise quarter-turn `(x, y) ↦ (y, -x)` as a linear isometry equivalence of `ℝ²`. -/
def rotQuarter2DIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rotQuarter2D
  map_add' p q := by ext i; fin_cases i <;> simp [rotQuarter2D_def]; ring
  map_smul' c p := by ext i; fin_cases i <;> simp [rotQuarter2D_def]
  invFun p := WithLp.toLp 2 ![-p 1, p 0]
  left_inv p := by ext i; fin_cases i <;> simp [rotQuarter2D_def]
  right_inv p := by ext i; fin_cases i <;> simp [rotQuarter2D_def]
  norm_map' p := by
    change ‖rotQuarter2D p‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, rotQuarter2D_apply_zero, rotQuarter2D_apply_one,
      Real.norm_eq_abs, sq_abs, neg_sq, add_comm]

/-- Rotating by `rotQuarter2D` and shifting `φ ↦ φ - π / 2` preserves `s - y sin φ - x cos φ`. -/
private lemma sourceHalfPlane_rotQuarter2D (s φ x y : ℝ) :
    s - (-x) * Real.sin (φ - Real.pi / 2) - y * Real.cos (φ - Real.pi / 2) =
      s - y * Real.sin φ - x * Real.cos φ := by
  rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]; ring

/-- Rotating by `rotQuarter2D` and shifting `φ ↦ φ - π / 2` preserves `pointTopAngle`. -/
theorem pointTopAngle_rotQuarter2D (s φ x y : ℝ) :
    pointTopAngle s (φ - Real.pi / 2) y (-x) = pointTopAngle s φ x y := by
  rw [pointTopAngle_def, pointTopAngle_def, sourceHalfPlane_rotQuarter2D,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; congr 2; ring

/-- `rotQuarter2D` maps `voxel2D a b nx ny` bijectively onto `voxel2D b a ny (-nx - 1)`. -/
theorem mem_voxel2D_rotQuarter2D_iff {a b : ℝ} {nx ny : ℤ} {p : EuclideanSpace ℝ (Fin 2)} :
    rotQuarter2D p ∈ voxel2D b a ny (-nx - 1) ↔ p ∈ voxel2D a b nx ny := by
  simp only [mem_voxel2D_iff, mem_Icc, rotQuarter2D_apply_zero, rotQuarter2D_apply_one]
  rw [show (((-nx - 1 : ℤ) : ℝ) * a) = -((nx : ℝ) + 1) * a by push_cast; ring,
    show (((-nx - 1 : ℤ) : ℝ) + 1) * a = -(nx : ℝ) * a by push_cast; ring]
  exact ⟨fun ⟨hy, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hy⟩,
    fun ⟨⟨h1, h2⟩, hy⟩ ↦ ⟨hy, by linarith, by linarith⟩⟩

/-- One quarter-turn cyclically shifts `vertexAngle` by `j ↦ j + 1`. -/
theorem vertexAngle_rotQuarter2D (s a b φ : ℝ) (nx ny : ℤ) (j : Fin 4) :
    vertexAngle s b a (φ - Real.pi / 2) ny (-nx - 1) j =
      vertexAngle s a b φ nx ny (j + 1) := by
  have h1 : (((-nx - 1 : ℤ) : ℝ) * a) = -(((nx : ℝ) + 1) * a) := by push_cast; ring
  have h2 : (((-nx - 1 : ℤ) : ℝ) + 1) * a = -((nx : ℝ) * a) := by push_cast; ring
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
      vertexAngle_zero_eq, vertexAngle_one_eq, vertexAngle_two_eq, vertexAngle_three_eq, h1, h2]
  · exact pointTopAngle_rotQuarter2D s φ ((nx + 1) * a) (ny * b)
  · exact pointTopAngle_rotQuarter2D s φ ((nx + 1) * a) ((ny + 1) * b)
  · exact pointTopAngle_rotQuarter2D s φ (nx * a) ((ny + 1) * b)
  · exact pointTopAngle_rotQuarter2D s φ (nx * a) (ny * b)

/-- Parameters `(a', b', φ', nx', ny')` after `k : Fin 4` quarter-turn coordinate rotations. -/
def quarterTurnParams (a b φ : ℝ) (nx ny : ℤ) : Fin 4 → ℝ × ℝ × ℝ × ℤ × ℤ
  | ⟨0, _⟩ => (a, b, φ, nx, ny)
  | ⟨1, _⟩ => (b, a, φ - Real.pi / 2, ny, -nx - 1)
  | ⟨2, _⟩ => (a, b, φ - Real.pi, -nx - 1, -ny - 1)
  | ⟨3, _⟩ => (b, a, φ - 3 * Real.pi / 2, -ny - 1, nx)

theorem quarterTurnParams_zero (a b φ : ℝ) (nx ny : ℤ) :
    quarterTurnParams a b φ nx ny 0 = (a, b, φ, nx, ny) := by rfl

theorem quarterTurnParams_one (a b φ : ℝ) (nx ny : ℤ) :
    quarterTurnParams a b φ nx ny 1 = (b, a, φ - Real.pi / 2, ny, -nx - 1) := by rfl

theorem quarterTurnParams_two (a b φ : ℝ) (nx ny : ℤ) :
    quarterTurnParams a b φ nx ny 2 = (a, b, φ - Real.pi, -nx - 1, -ny - 1) := by rfl

theorem quarterTurnParams_three (a b φ : ℝ) (nx ny : ℤ) :
    quarterTurnParams a b φ nx ny 3 = (b, a, φ - 3 * Real.pi / 2, -ny - 1, nx) := by rfl

theorem quarterTurnParams_ind {P : ℝ → ℝ → ℝ → ℤ → ℤ → Prop}
    (hstep : ∀ a b φ nx ny, P a b φ nx ny → P b a (φ - Real.pi / 2) ny (-nx - 1))
    {a b φ : ℝ} {nx ny : ℤ} (h0 : P a b φ nx ny) (k : Fin 4) :
    let q := quarterTurnParams a b φ nx ny k
    P q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  fin_cases k
  · exact h0
  · exact hstep a b φ nx ny h0
  · change P a b (φ - Real.pi) (-nx - 1) (-ny - 1)
    rw [show φ - Real.pi = (φ - Real.pi / 2) - Real.pi / 2 by ring]
    exact hstep _ _ _ _ _ (hstep _ _ _ _ _ h0)
  · change P b a (φ - 3 * Real.pi / 2) (-ny - 1) nx
    rw [show φ - 3 * Real.pi / 2 = ((φ - Real.pi / 2) - Real.pi / 2) - Real.pi / 2 by ring]
    conv_rhs => rw [show (nx : ℤ) = -(-nx - 1) - 1 by omega]
    exact hstep _ _ _ _ _ (hstep _ _ _ _ _ (hstep _ _ _ _ _ h0))

/-- Applying `k : Fin 4` quarter-turn rotations cyclically shifts `vertexAngle` by `k`. -/
theorem vertexAngle_quarterTurnParams (s a b φ : ℝ) (nx ny : ℤ) (k j : Fin 4) :
    let q := quarterTurnParams a b φ nx ny k
    vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 j =
      vertexAngle s a b φ nx ny (j + k) := by
  fin_cases k
  · simp [quarterTurnParams]
  · change vertexAngle s b a (φ - Real.pi / 2) ny (-nx - 1) j = vertexAngle s a b φ nx ny (j + 1)
    exact vertexAngle_rotQuarter2D s a b φ nx ny j
  · change vertexAngle s a b (φ - Real.pi) (-nx - 1) (-ny - 1) j =
      vertexAngle s a b φ nx ny (j + 2)
    rw [show φ - Real.pi = (φ - Real.pi / 2) - Real.pi / 2 by ring,
      vertexAngle_rotQuarter2D, vertexAngle_rotQuarter2D]
    congr 1; fin_cases j <;> rfl
  · change vertexAngle s b a (φ - 3 * Real.pi / 2) (-ny - 1) nx j =
      vertexAngle s a b φ nx ny (j + 3)
    rw [show φ - 3 * Real.pi / 2 = ((φ - Real.pi / 2) - Real.pi / 2) - Real.pi / 2 by ring]
    conv_lhs => rw [show (nx : ℤ) = -(-nx - 1) - 1 by omega]
    rw [vertexAngle_rotQuarter2D, vertexAngle_rotQuarter2D, vertexAngle_rotQuarter2D]
    congr 1; fin_cases j <;> rfl

/-- Source-facing half-plane coordinate `s - y sin φ - x cos φ`. -/
def sourceHalfPlane (s φ x y : ℝ) : ℝ := s - y * Real.sin φ - x * Real.cos φ

theorem sourceHalfPlane_def (s φ x y : ℝ) :
    sourceHalfPlane s φ x y = s - y * Real.sin φ - x * Real.cos φ := by rfl

/-- Pixel `(nx, ny)` lies in the open source-facing half-plane if all four vertices satisfy
`0 < sourceHalfPlane`. -/
def VoxelInSourceHalfPlane (s a b φ : ℝ) (nx ny : ℤ) : Prop :=
  ∀ j : Fin 4,
    0 < sourceHalfPlane s φ (voxelVertex2D a b nx ny j 0) (voxelVertex2D a b nx ny j 1)

theorem voxelInSourceHalfPlane_def (s a b φ : ℝ) (nx ny : ℤ) :
    VoxelInSourceHalfPlane s a b φ nx ny =
      ∀ j : Fin 4, 0 < sourceHalfPlane s φ (voxelVertex2D a b nx ny j 0)
        (voxelVertex2D a b nx ny j 1) := by rfl

private lemma affine_pos_on_voxel2D {a b c₀ c₁ c₂ : ℝ} {nx ny : ℤ}
    (h0 : 0 < c₀ + c₁ * (nx * a) + c₂ * (ny * b))
    (h1 : 0 < c₀ + c₁ * (((nx : ℝ) + 1) * a) + c₂ * (ny * b))
    (h2 : 0 < c₀ + c₁ * (((nx : ℝ) + 1) * a) + c₂ * (((ny : ℝ) + 1) * b))
    (h3 : 0 < c₀ + c₁ * (nx * a) + c₂ * (((ny : ℝ) + 1) * b))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ voxel2D a b nx ny) :
    0 < c₀ + c₁ * p 0 + c₂ * p 1 := by
  rw [mem_voxel2D_iff] at hp
  have hy0 : 0 < c₀ + c₁ * (nx * a) + c₂ * p 1 := by
    rcases le_total 0 c₂ with hc | hc <;> nlinarith [hp.2.1, hp.2.2]
  have hy1 : 0 < c₀ + c₁ * (((nx : ℝ) + 1) * a) + c₂ * p 1 := by
    rcases le_total 0 c₂ with hc | hc <;> nlinarith [hp.2.1, hp.2.2]
  rcases le_total 0 c₁ with hc | hc <;> nlinarith [hp.1.1, hp.1.2]

theorem affine_nonneg_on_voxel2D {a b c₀ c₁ c₂ : ℝ} {nx ny : ℤ}
    (h0 : 0 ≤ c₀ + c₁ * (nx * a) + c₂ * (ny * b))
    (h1 : 0 ≤ c₀ + c₁ * (((nx : ℝ) + 1) * a) + c₂ * (ny * b))
    (h2 : 0 ≤ c₀ + c₁ * (((nx : ℝ) + 1) * a) + c₂ * (((ny : ℝ) + 1) * b))
    (h3 : 0 ≤ c₀ + c₁ * (nx * a) + c₂ * (((ny : ℝ) + 1) * b))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ voxel2D a b nx ny) :
    0 ≤ c₀ + c₁ * p 0 + c₂ * p 1 := by
  rw [mem_voxel2D_iff] at hp
  have hy0 : 0 ≤ c₀ + c₁ * (nx * a) + c₂ * p 1 := by
    rcases le_total 0 c₂ with hc | hc <;> nlinarith [hp.2.1, hp.2.2]
  have hy1 : 0 ≤ c₀ + c₁ * (((nx : ℝ) + 1) * a) + c₂ * p 1 := by
    rcases le_total 0 c₂ with hc | hc <;> nlinarith [hp.2.1, hp.2.2]
  rcases le_total 0 c₁ with hc | hc <;> nlinarith [hp.1.1, hp.1.2]

/-- Every point of a pixel in the open source-facing half-plane has positive `sourceHalfPlane`. -/
theorem sourceHalfPlane_pos_of_mem_voxel2D {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ voxel2D a b nx ny) :
    0 < sourceHalfPlane s φ (p 0) (p 1) := by
  have heq : ∀ x y, sourceHalfPlane s φ x y = s + (-Real.cos φ) * x + (-Real.sin φ) * y :=
    fun x y ↦ by rw [sourceHalfPlane_def]; ring
  rw [heq]
  exact affine_pos_on_voxel2D (by simpa [heq] using hpos 0) (by simpa [heq] using hpos 1)
    (by simpa [heq] using hpos 2) (by simpa [heq] using hpos 3) hp

/-- Quarter-turn rotations preserve `VoxelInSourceHalfPlane`. -/
theorem voxelInSourceHalfPlane_quarterTurnParams {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) (k : Fin 4) :
    let q := quarterTurnParams a b φ nx ny k
    VoxelInSourceHalfPlane s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 :=
  quarterTurnParams_ind (P := fun a' b' φ' nx' ny' ↦ VoxelInSourceHalfPlane s a' b' φ' nx' ny')
    (fun a' b' φ' nx' ny' hp j ↦ by
      fin_cases j
      · have h := hp 1
        simp only [sourceHalfPlane_def, Fin.zero_eta, Fin.isValue, voxelVertex2D_zero_apply_zero,
          voxelVertex2D_zero_apply_one, voxelVertex2D_one_apply_zero, voxelVertex2D_one_apply_one,
          Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two] at h ⊢
        push_cast at h ⊢; linarith
      · have h := hp 2
        simp only [sourceHalfPlane_def, Fin.mk_one, Fin.isValue, voxelVertex2D_one_apply_zero,
          voxelVertex2D_one_apply_one, voxelVertex2D_two_apply_zero, voxelVertex2D_two_apply_one,
          Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two] at h ⊢
        push_cast at h ⊢; linarith
      · have h := hp 3
        simp only [sourceHalfPlane_def, Fin.reduceFinMk, Fin.isValue, voxelVertex2D_two_apply_zero,
          voxelVertex2D_two_apply_one, voxelVertex2D_three_apply_zero,
          voxelVertex2D_three_apply_one, Real.sin_sub_pi_div_two,
          Real.cos_sub_pi_div_two] at h ⊢
        push_cast at h ⊢; linarith
      · have h := hp 0
        simp only [sourceHalfPlane_def, Fin.reduceFinMk, Fin.isValue,
          voxelVertex2D_three_apply_zero, voxelVertex2D_three_apply_one,
          voxelVertex2D_zero_apply_zero, voxelVertex2D_zero_apply_one, Real.sin_sub_pi_div_two,
          Real.cos_sub_pi_div_two] at h ⊢
        push_cast at h ⊢; linarith)
    hpos k

private lemma tan_le_tan_iff {α β : ℝ} (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Real.tan α ≤ Real.tan β ↔ α ≤ β :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_lt_of_ge h (Real.strictMonoOn_tan hβ hα hlt),
   fun h ↦ h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (Real.strictMonoOn_tan hα hβ hlt).le⟩

private lemma tan_lt_tan_iff {α β : ℝ} (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Real.tan α < Real.tan β ↔ α < β := by
  rw [← not_le, tan_le_tan_iff hβ hα, not_le]

private lemma not_opposite_vertexAngle_lt {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) :
    ¬ (max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 2) <
        min (vertexAngle s a b φ nx ny 1) (vertexAngle s a b φ nx ny 3)) ∧
    ¬ (max (vertexAngle s a b φ nx ny 1) (vertexAngle s a b φ nx ny 3) <
        min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 2)) := by
  let u : Fin 4 → ℝ := fun j ↦
    sourceHalfPlane s φ (voxelVertex2D a b nx ny j 0) (voxelVertex2D a b nx ny j 1)
  let v : Fin 4 → ℝ := fun j ↦
    voxelVertex2D a b nx ny j 1 * Real.cos φ - voxelVertex2D a b nx ny j 0 * Real.sin φ
  have hsu : u 0 + u 2 = u 1 + u 3 := by simp [u, sourceHalfPlane_def]; ring
  have hsv : v 0 + v 2 = v 1 + v 3 := by simp [v]; ring
  have htan : ∀ j, Real.tan (vertexAngle s a b φ nx ny j) = v j / u j := fun _ ↦
    tan_pointTopAngle _ _ _ _
  have hcontra : ∀ i₁ i₂ j₁ j₂ : Fin 4, u i₁ + u i₂ = u j₁ + u j₂ → v i₁ + v i₂ = v j₁ + v j₂ →
      ¬ (max (vertexAngle s a b φ nx ny i₁) (vertexAngle s a b φ nx ny i₂) <
          min (vertexAngle s a b φ nx ny j₁) (vertexAngle s a b φ nx ny j₂)) := by
    intro i₁ i₂ j₁ j₂ hu hv hlt
    let t := max (v i₁ / u i₁) (v i₂ / u i₂)
    have hi₁ : v i₁ - t * u i₁ ≤ 0 := by
      linarith [(div_le_iff₀ (hpos i₁)).mp (le_max_left (v i₁ / u i₁) (v i₂ / u i₂))]
    have hi₂ : v i₂ - t * u i₂ ≤ 0 := by
      linarith [(div_le_iff₀ (hpos i₂)).mp (le_max_right (v i₁ / u i₁) (v i₂ / u i₂))]
    have hlt_j : ∀ j, max (vertexAngle s a b φ nx ny i₁) (vertexAngle s a b φ nx ny i₂) <
        vertexAngle s a b φ nx ny j → 0 < v j - t * u j := fun j hj ↦ by
      have h1 : v i₁ / u i₁ < v j / u j := by
        rw [← htan, ← htan, tan_lt_tan_iff (vertexAngle_mem_Ioo ..) (vertexAngle_mem_Ioo ..)]
        exact lt_of_le_of_lt (le_max_left _ _) hj
      have h2 : v i₂ / u i₂ < v j / u j := by
        rw [← htan, ← htan, tan_lt_tan_iff (vertexAngle_mem_Ioo ..) (vertexAngle_mem_Ioo ..)]
        exact lt_of_le_of_lt (le_max_right _ _) hj
      linarith [(lt_div_iff₀ (hpos j)).mp (max_lt h1 h2)]
    have hj₁ := hlt_j j₁ (lt_of_lt_of_le hlt (min_le_left _ _))
    have hj₂ := hlt_j j₂ (lt_of_lt_of_le hlt (min_le_right _ _))
    have hlin : (v i₁ - t * u i₁) + (v i₂ - t * u i₂) = (v j₁ - t * u j₁) + (v j₂ - t * u j₂) := by
      linear_combination hv - t * hu
    linarith
  exact ⟨hcontra 0 2 1 3 hsu hsv, hcontra 1 3 0 2 hsu.symm hsv.symm⟩

theorem wlog_quadrant_disjunction {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) :
    let g := vertexAngle s a b φ nx ny
    (max (g 0) (g 1) ≤ min (g 2) (g 3)) ∨ (max (g 1) (g 2) ≤ min (g 3) (g 0)) ∨
    (max (g 2) (g 3) ≤ min (g 0) (g 1)) ∨ (max (g 3) (g 0) ≤ min (g 1) (g 2)) := by
  obtain ⟨h02, h13⟩ := not_opposite_vertexAngle_lt hpos
  set g := vertexAngle s a b φ nx ny
  have h02' : min (g 1) (g 3) ≤ max (g 0) (g 2) := not_lt.mp h02
  have h13' : min (g 0) (g 2) ≤ max (g 1) (g 3) := not_lt.mp h13
  rcases le_total (g 0) (g 2) with h02l | h20l <;> rcases le_total (g 1) (g 3) with h13l | h31l
  · rw [min_eq_left h13l, max_eq_right h02l] at h02'
    rw [min_eq_left h02l, max_eq_right h13l] at h13'
    exact Or.inl (max_le (le_min h02l h13') (le_min h02' h13l))
  · rw [min_eq_right h31l, max_eq_right h02l] at h02'
    rw [min_eq_left h02l, max_eq_left h31l] at h13'
    exact Or.inr (Or.inr (Or.inr (max_le (le_min h31l h02') (le_min h13' h02l))))
  · rw [min_eq_left h13l, max_eq_left h20l] at h02'
    rw [min_eq_right h20l, max_eq_right h13l] at h13'
    exact Or.inr (Or.inl (max_le (le_min h13l h02') (le_min h13' h20l)))
  · rw [min_eq_right h31l, max_eq_left h20l] at h02'
    rw [min_eq_right h20l, max_eq_left h31l] at h13'
    exact Or.inr (Or.inr (Or.inl (max_le (le_min h20l h13') (le_min h02' h31l))))

/-- **WLOG `π/2`-rotation existence (Section III.B)**: some quadrant rotation `k : Fin 4`
achieves `max (γ₀, γ₁) ≤ min (γ₂, γ₃)`. -/
theorem exists_quarterTurn_wlog_vertexAngles {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) :
    ∃ k : Fin 4,
      let q := quarterTurnParams a b φ nx ny k
      max (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0)
          (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 1) ≤
      min (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 2)
          (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 3) := by
  rcases wlog_quadrant_disjunction hpos with hc | hc | hc | hc
  · exact ⟨0, by simpa [vertexAngle_quarterTurnParams] using hc⟩
  · exact ⟨1, by simpa [vertexAngle_quarterTurnParams] using hc⟩
  · exact ⟨2, by simpa [vertexAngle_quarterTurnParams] using hc⟩
  · exact ⟨3, by simpa [vertexAngle_quarterTurnParams] using hc⟩

/-- Difference of tangents of `pointTopAngle` along a vertical line `x = const`. -/
theorem tan_pointTopAngle_sub_vertical {s φ x y₁ y₂ : ℝ}
    (hpos₁ : 0 < sourceHalfPlane s φ x y₁) (hpos₂ : 0 < sourceHalfPlane s φ x y₂) :
    Real.tan (pointTopAngle s φ x y₂) - Real.tan (pointTopAngle s φ x y₁) =
      (y₂ - y₁) * (s * Real.cos φ - x) /
        (sourceHalfPlane s φ x y₁ * sourceHalfPlane s φ x y₂) := by
  rw [tan_pointTopAngle, tan_pointTopAngle]
  change (y₂ * Real.cos φ - x * Real.sin φ) / sourceHalfPlane s φ x y₂ -
      (y₁ * Real.cos φ - x * Real.sin φ) / sourceHalfPlane s φ x y₁ = _
  field_simp [hpos₁.ne', hpos₂.ne']; simp only [sourceHalfPlane_def]
  linear_combination -(y₂ - y₁) * x * Real.cos_sq_add_sin_sq φ

/-- Difference of tangents of `pointTopAngle` along a horizontal line `y = const`. -/
theorem tan_pointTopAngle_sub_horizontal {s φ x₁ x₂ y : ℝ}
    (hpos₁ : 0 < sourceHalfPlane s φ x₁ y) (hpos₂ : 0 < sourceHalfPlane s φ x₂ y) :
    Real.tan (pointTopAngle s φ x₁ y) - Real.tan (pointTopAngle s φ x₂ y) =
      (x₂ - x₁) * (s * Real.sin φ - y) /
        (sourceHalfPlane s φ x₁ y * sourceHalfPlane s φ x₂ y) := by
  rw [tan_pointTopAngle, tan_pointTopAngle]
  change (y * Real.cos φ - x₁ * Real.sin φ) / sourceHalfPlane s φ x₁ y -
      (y * Real.cos φ - x₂ * Real.sin φ) / sourceHalfPlane s φ x₂ y = _
  field_simp [hpos₁.ne', hpos₂.ne']; simp only [sourceHalfPlane_def]
  linear_combination -(x₂ - x₁) * y * Real.cos_sq_add_sin_sq φ

/-- Under WLOG orientation in the open source half-plane (`0 < a, b`), `(nx + 1) * a < s cos φ`. -/
theorem nx_succ_mul_lt_source_cos {s a b φ : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) :
    ((nx : ℝ) + 1) * a < s * Real.cos φ := by
  have hv12 := tan_pointTopAngle_sub_vertical (hpos 1) (hpos 2)
  simp only [voxelVertex2D_one_apply_zero, voxelVertex2D_one_apply_one,
    voxelVertex2D_two_apply_one, ← vertexAngle_one_eq, ← vertexAngle_two_eq,
    show ((ny : ℝ) + 1) * b - ny * b = b by ring] at hv12
  have htan12 : 0 ≤ b * (s * Real.cos φ - ((nx : ℝ) + 1) * a) /
      (sourceHalfPlane s φ ((nx + 1) * a) (ny * b) *
        sourceHalfPlane s φ ((nx + 1) * a) ((ny + 1) * b)) := by
    rw [← hv12, sub_nonneg, tan_le_tan_iff (vertexAngle_mem_Ioo ..) (vertexAngle_mem_Ioo ..)]
    exact (le_max_right _ _).trans (hwlog.trans (min_le_left _ _))
  have hle : ((nx : ℝ) + 1) * a ≤ s * Real.cos φ := by
    have hp1 : 0 < sourceHalfPlane s φ ((nx + 1) * a) (ny * b) := hpos 1
    have hp2 : 0 < sourceHalfPlane s φ ((nx + 1) * a) ((ny + 1) * b) := hpos 2
    have := (div_nonneg_iff.mp htan12).resolve_right (fun h ↦ absurd (mul_pos hp1 hp2)
      (not_lt.mpr h.2)) |>.1
    nlinarith
  refine hle.lt_of_ne fun heq ↦ ?_
  have hg12_eq : vertexAngle s a b φ nx ny 1 = vertexAngle s a b φ nx ny 2 :=
    Real.strictMonoOn_tan.injOn (vertexAngle_mem_Ioo ..) (vertexAngle_mem_Ioo ..)
      (by rw [← sub_eq_zero, ← neg_sub, hv12, ← heq]; simp)
  have hdx : ((nx : ℝ) + 1) * a - nx * a = a := by ring
  by_cases hy : (ny : ℝ) * b < s * Real.sin φ
  · have hh := tan_pointTopAngle_sub_horizontal (hpos 0) (hpos 1)
    simp only [voxelVertex2D_zero_apply_zero, voxelVertex2D_zero_apply_one,
      voxelVertex2D_one_apply_zero, ← vertexAngle_zero_eq, ← vertexAngle_one_eq, hdx] at hh
    have h10 : vertexAngle s a b φ nx ny 1 < vertexAngle s a b φ nx ny 0 := by
      rw [← tan_lt_tan_iff (vertexAngle_mem_Ioo ..) (vertexAngle_mem_Ioo ..), ← sub_pos, hh]
      exact div_pos (mul_pos ha (sub_pos.mpr hy)) (mul_pos (hpos 0) (hpos 1))
    linarith [(le_max_left _ _).trans (hwlog.trans (min_le_left _ _))]
  · have hh := tan_pointTopAngle_sub_horizontal (hpos 3) (hpos 2)
    simp only [voxelVertex2D_three_apply_zero, voxelVertex2D_three_apply_one,
      voxelVertex2D_two_apply_zero, ← vertexAngle_three_eq, ← vertexAngle_two_eq, hdx] at hh
    have h32 : vertexAngle s a b φ nx ny 3 < vertexAngle s a b φ nx ny 2 := by
      rw [← tan_lt_tan_iff (vertexAngle_mem_Ioo ..) (vertexAngle_mem_Ioo ..), ← sub_neg, hh]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by linarith))
        (mul_pos (hpos 3) (hpos 2))
    linarith [(le_max_right _ _).trans (hwlog.trans (min_le_right _ _))]

end QuarterTurnWLOG

/-! ### Detector sectors, relevant detector bounds, and boundary erratum -/

section RelevantDetectors

/-- Half-open 2D fan-beam detector sector `[β_m, β_{m+1})` for detector element `m`. -/
def detectorSector2D (s d dy φ : ℝ) (m : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | pointTopAngle s φ (p 0) (p 1) ∈
    Ico (detectorAngle s d dy m) (detectorAngle s d dy (m + 1))}

theorem detectorSector2D_def (s d dy φ : ℝ) (m : ℤ) :
    detectorSector2D s d dy φ m =
      {p | pointTopAngle s φ (p 0) (p 1) ∈
        Ico (detectorAngle s d dy m) (detectorAngle s d dy (m + 1))} := by rfl

@[simp, grind =] theorem mem_detectorSector2D_iff {s d dy φ : ℝ} {m : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ detectorSector2D s d dy φ m ↔
      pointTopAngle s φ (p 0) (p 1) ∈
        Ico (detectorAngle s d dy m) (detectorAngle s d dy (m + 1)) := by rfl

/-- Open 2D fan-beam detector cone `(β_m, β_{m+1})` for detector element `m`. -/
def detectorCone2D (s d dy φ : ℝ) (m : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | pointTopAngle s φ (p 0) (p 1) ∈
    Ioo (detectorAngle s d dy m) (detectorAngle s d dy (m + 1))}

theorem detectorCone2D_def (s d dy φ : ℝ) (m : ℤ) :
    detectorCone2D s d dy φ m =
      {p | pointTopAngle s φ (p 0) (p 1) ∈
        Ioo (detectorAngle s d dy m) (detectorAngle s d dy (m + 1))} := by rfl

@[simp, grind =] theorem mem_detectorCone2D_iff {s d dy φ : ℝ} {m : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ detectorCone2D s d dy φ m ↔
      pointTopAngle s φ (p 0) (p 1) ∈
        Ioo (detectorAngle s d dy m) (detectorAngle s d dy (m + 1)) := by rfl

/-- `p ↦ pointTopAngle s φ (p 0) (p 1)` is Borel measurable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_pointTopAngle_eval (s φ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ pointTopAngle s φ (p 0) (p 1)) := by
  have hc0 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hc1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  simp_rw [pointTopAngle_def]
  exact Real.continuous_arctan.measurable.comp
    (((hc1.mul_const _).sub (hc0.mul_const _)).div
      ((measurable_const.sub (hc1.mul_const _)).sub (hc0.mul_const _)))

/-- Every 2D fan-beam detector sector is Borel measurable. -/
theorem measurableSet_detectorSector2D (s d dy φ : ℝ) (m : ℤ) :
    MeasurableSet (detectorSector2D s d dy φ m) :=
  measurableSet_Ico.preimage (measurable_pointTopAngle_eval s φ)

/-- Distinct 2D detector sectors are pairwise disjoint when `0 < s + d` and `0 < dy`. -/
theorem pairwise_disjoint_detectorSector2D {s d dy : ℝ} (hsd : 0 < s + d) (hdy : 0 < dy) (φ : ℝ) :
    Pairwise (Disjoint on detectorSector2D s d dy φ) := by
  intro m₁ m₂ hne; rw [Function.onFun, Set.disjoint_left]; intro p hp₁ hp₂
  have hmono := detectorAngle_strictMono_my hsd hdy
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [hp₁.2, hp₂.1, hmono.monotone (Int.add_one_le_of_lt h)]
  · linarith [hp₁.1, hp₂.2, hmono.monotone (Int.add_one_le_of_lt h)]

theorem lt_detectorAngle_iff {s d dy α : ℝ} {m : ℤ}
    (hsd : 0 < s + d) (hdy : 0 < dy) (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    α < detectorAngle s d dy m ↔ Real.tan α * (s + d) / dy < (m : ℝ) := by
  rw [← tan_lt_tan_iff hα (detectorAngle_mem_Ioo ..), tan_detectorAngle, lt_div_iff₀ hsd,
    div_lt_iff₀ hdy]

theorem detectorAngle_lt_iff {s d dy β : ℝ} {m : ℤ}
    (hsd : 0 < s + d) (hdy : 0 < dy) (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    detectorAngle s d dy m < β ↔ (m : ℝ) < Real.tan β * (s + d) / dy := by
  rw [← tan_lt_tan_iff (detectorAngle_mem_Ioo ..) hβ, tan_detectorAngle, div_lt_iff₀ hsd,
    lt_div_iff₀ hdy]

theorem min_max_vertexAngle_mem_Ioo (s a b φ : ℝ) (nx ny : ℤ) :
    min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ∈
        Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3) ∈
        Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨⟨lt_min (vertexAngle_mem_Ioo ..).1 (vertexAngle_mem_Ioo ..).1,
    min_lt_iff.mpr (Or.inl (vertexAngle_mem_Ioo ..).2)⟩,
   ⟨lt_max_iff.mpr (Or.inl (vertexAngle_mem_Ioo ..).1),
    max_lt (vertexAngle_mem_Ioo ..).2 (vertexAngle_mem_Ioo ..).2⟩⟩

/-- **Detector-corner strict range**: detector corner `m`
satisfies `min(γ₀, γ₁) < β_m < max(γ₂, γ₃)` iff
`tan(min(γ₀, γ₁)) * (s + d) / dy < m < tan(max(γ₂, γ₃)) * (s + d) / dy`. -/
theorem detectorCorner_strict_range_iff {s d dy a b φ : ℝ} {nx ny m : ℤ}
    (hsd : 0 < s + d) (hdy : 0 < dy) :
    (min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) < detectorAngle s d dy m ∧
      detectorAngle s d dy m <
        max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) ↔
      (Real.tan (min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1)) * (s + d) / dy <
          (m : ℝ) ∧
        (m : ℝ) < Real.tan (max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) *
          (s + d) / dy) := by
  obtain ⟨hmin, hmax⟩ := min_max_vertexAngle_mem_Ioo s a b φ nx ny
  rw [lt_detectorAngle_iff hsd hdy hmin, detectorAngle_lt_iff hsd hdy hmax]

/-- **Exact detector-element overlap range**: `[β_m, β_{m+1}]` overlaps
`(min(γ₀, γ₁), max(γ₂, γ₃))` iff
`tan(min(γ₀, γ₁)) * (s + d) / dy - 1 < m < tan(max(γ₂, γ₃)) * (s + d) / dy`. -/
theorem detectorElement_overlap_iff {s d dy a b φ : ℝ} {nx ny m : ℤ}
    (hsd : 0 < s + d) (hdy : 0 < dy) :
    (min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) <
        detectorAngle s d dy (m + 1) ∧
      detectorAngle s d dy m <
        max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) ↔
      (Real.tan (min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1)) * (s + d) / dy -
          1 < (m : ℝ) ∧
        (m : ℝ) < Real.tan (max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) *
          (s + d) / dy) := by
  obtain ⟨hmin, hmax⟩ := min_max_vertexAngle_mem_Ioo s a b φ nx ny
  rw [lt_detectorAngle_iff hsd hdy hmin, detectorAngle_lt_iff hsd hdy hmax]
  push_cast; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- **Verified Section III.B erratum counterexample**:
for `s = 4, d = 3, dy = 1, a = 1, b = 1, φ = 0`, pixel `(0, 1)` intersects detector `m = 1` with
positive 2D Lebesgue area yet `m = 1 < 7 / 4 = tan(min(γ₀, γ₁)) * (s + d) / dy`. -/
theorem errata_relevantDetectors2D_boundary_counterexample :
    VoxelInSourceHalfPlane 4 1 1 0 0 1 ∧
    max (vertexAngle 4 1 1 0 0 1 0) (vertexAngle 4 1 1 0 0 1 1) ≤
      min (vertexAngle 4 1 1 0 0 1 2) (vertexAngle 4 1 1 0 0 1 3) ∧
    0 < volume.real (voxel2D 1 1 0 1 ∩ detectorSector2D 4 3 1 0 1) ∧
    ¬ (Real.tan (min (vertexAngle 4 1 1 0 0 1 0) (vertexAngle 4 1 1 0 0 1 1)) * (4 + 3) / 1 <
      ((1 : ℤ) : ℝ)) := by
  have hg0 : vertexAngle 4 1 1 0 0 1 0 = Real.arctan (1 / 4) := by
    simp [vertexAngle_zero_eq, pointTopAngle_def]
  have hg1 : vertexAngle 4 1 1 0 0 1 1 = Real.arctan (1 / 3) := by
    simp [vertexAngle_one_eq, pointTopAngle_def]; norm_num
  have hg2 : vertexAngle 4 1 1 0 0 1 2 = Real.arctan (2 / 3) := by
    simp [vertexAngle_two_eq, pointTopAngle_def]; norm_num
  have hg3 : vertexAngle 4 1 1 0 0 1 3 = Real.arctan (1 / 2) := by
    simp [vertexAngle_three_eq, pointTopAngle_def]; norm_num
  have hbox_sub : voxel2D (1 / 8) (1 / 16) 0 16 ⊆
      voxel2D 1 1 0 1 ∩ detectorSector2D 4 3 1 0 1 := by
    intro p hp; rw [mem_voxel2D_iff] at hp; norm_num at hp
    refine ⟨by rw [mem_voxel2D_iff]; norm_num; exact ⟨⟨hp.1.1, by linarith⟩, ⟨hp.2.1, by linarith⟩⟩,
      ?_⟩
    rw [mem_detectorSector2D_iff, mem_Ico, pointTopAngle_def, detectorAngle_def, detectorAngle_def]
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, Int.cast_one,
      Int.cast_add]
    have hden : 0 < 4 - p 0 := by linarith [hp.1.2]
    exact ⟨(Real.arctan_lt_arctan_iff.mpr
        (by rw [div_lt_div_iff₀ (by norm_num) hden]; linarith)).le,
      Real.arctan_lt_arctan_iff.mpr (by rw [div_lt_div_iff₀ hden (by norm_num)]; linarith)⟩
  have hfin : volume (voxel2D 1 1 0 1 ∩ detectorSector2D 4 3 1 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_voxel2D (by norm_num)]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)
  refine ⟨fun j ↦ by fin_cases j <;> simp [sourceHalfPlane_def], ?_, ?_, ?_⟩
  · rw [hg0, hg1, hg2, hg3]
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;>
      exact (Real.arctan_lt_arctan_iff.mpr (by norm_num)).le
  · have hvol := volume_real_voxel2D (a := 1 / 8) (b := 1 / 16) (by norm_num) (by norm_num) 0 16
    linarith [measureReal_mono hbox_sub hfin]
  · rw [hg0, hg1, min_eq_left (Real.arctan_lt_arctan_iff.mpr (by norm_num)).le, Real.tan_arctan]
    norm_num

end RelevantDetectors

/-! ### Ray equations, triangle intersections, and relative triangle area `A₃` -/

section TriangleArea

/-- Vertical coordinate `y = s sin φ - (s cos φ - x) tan(φ - β)` on ray `β`. -/
def rayY (s φ β x : ℝ) : ℝ := s * Real.sin φ - (s * Real.cos φ - x) * Real.tan (φ - β)

theorem rayY_def (s φ β x : ℝ) :
    rayY s φ β x = s * Real.sin φ - (s * Real.cos φ - x) * Real.tan (φ - β) := by rfl

/-- Horizontal coordinate `x = s cos φ - (s sin φ - y) cot(φ - β)` on ray `β`. -/
def rayX (s φ β y : ℝ) : ℝ := s * Real.cos φ - (s * Real.sin φ - y) * Real.cot (φ - β)

theorem rayX_def (s φ β y : ℝ) :
    rayX s φ β y = s * Real.cos φ - (s * Real.sin φ - y) * Real.cot (φ - β) := by rfl

/-- Intersection point `P_{m, n, φ, x}` of ray `β` with `x = (nx + 1) * a`. -/
def triInterX (s φ a : ℝ) (nx : ℤ) (β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((nx : ℝ) + 1) * a, rayY s φ β (((nx : ℝ) + 1) * a)]

theorem triInterX_def (s φ a : ℝ) (nx : ℤ) (β : ℝ) :
    triInterX s φ a nx β =
      WithLp.toLp 2 ![((nx : ℝ) + 1) * a, rayY s φ β (((nx : ℝ) + 1) * a)] := by rfl

@[simp, grind =] theorem triInterX_apply_zero (s φ a : ℝ) (nx : ℤ) (β : ℝ) :
    triInterX s φ a nx β 0 = ((nx : ℝ) + 1) * a := by rfl

@[simp, grind =] theorem triInterX_apply_one (s φ a : ℝ) (nx : ℤ) (β : ℝ) :
    triInterX s φ a nx β 1 = rayY s φ β (((nx : ℝ) + 1) * a) := by rfl

/-- Intersection point `P_{m, n, φ, y}` of ray `β` with `y = ny * b`. -/
def triInterY (s φ b : ℝ) (ny : ℤ) (β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rayX s φ β ((ny : ℝ) * b), (ny : ℝ) * b]

theorem triInterY_def (s φ b : ℝ) (ny : ℤ) (β : ℝ) :
    triInterY s φ b ny β = WithLp.toLp 2 ![rayX s φ β ((ny : ℝ) * b), (ny : ℝ) * b] := by rfl

@[simp, grind =] theorem triInterY_apply_zero (s φ b : ℝ) (ny : ℤ) (β : ℝ) :
    triInterY s φ b ny β 0 = rayX s φ β ((ny : ℝ) * b) := by rfl

@[simp, grind =] theorem triInterY_apply_one (s φ b : ℝ) (ny : ℤ) (β : ℝ) :
    triInterY s φ b ny β 1 = (ny : ℝ) * b := by rfl

theorem rayY_linear_eq (s φ β x : ℝ) (hcos : Real.cos (φ - β) ≠ 0) :
    rayY s φ β x * Real.cos (φ - β) - x * Real.sin (φ - β) = s * Real.sin β := by
  have htrig : Real.sin φ * Real.cos (φ - β) - Real.cos φ * Real.sin (φ - β) = Real.sin β := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [rayY_def, Real.tan_eq_sin_div_cos]; field_simp [hcos]
  linear_combination s * htrig

private lemma rayX_linear_eq (s φ β y : ℝ) (hsin : Real.sin (φ - β) ≠ 0) :
    y * Real.cos (φ - β) - rayX s φ β y * Real.sin (φ - β) = s * Real.sin β := by
  have htrig : Real.sin φ * Real.cos (φ - β) - Real.cos φ * Real.sin (φ - β) = Real.sin β := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [rayX_def, Real.cot_eq_cos_div_sin]; field_simp [hsin]
  linear_combination s * htrig

private lemma pointTopAngle_eq_of_ray_eq {s φ β x y : ℝ}
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hden : sourceHalfPlane s φ x y ≠ 0)
    (hlin : y * Real.cos (φ - β) - x * Real.sin (φ - β) = s * Real.sin β) :
    pointTopAngle s φ x y = β := by
  rw [pointTopAngle_def]; refine Real.arctan_eq_of_tan_eq ?_ hβ; symm
  change (y * Real.cos φ - x * Real.sin φ) / sourceHalfPlane s φ x y = Real.tan β
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hden (Real.cos_pos_of_mem_Ioo hβ).ne',
    sourceHalfPlane_def]
  rw [Real.cos_sub, Real.sin_sub] at hlin; linear_combination hlin

/-- `(x, rayY s φ β x)` lies on the ray of top-view angle `β`. -/
theorem pointTopAngle_rayY {s φ β x : ℝ} (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hcos : Real.cos (φ - β) ≠ 0) (hden : sourceHalfPlane s φ x (rayY s φ β x) ≠ 0) :
    pointTopAngle s φ x (rayY s φ β x) = β :=
  pointTopAngle_eq_of_ray_eq hβ hden (rayY_linear_eq s φ β x hcos)

/-- `(rayX s φ β y, y)` lies on the ray of top-view angle `β`. -/
theorem pointTopAngle_rayX {s φ β y : ℝ} (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hsin : Real.sin (φ - β) ≠ 0) (hden : sourceHalfPlane s φ (rayX s φ β y) y ≠ 0) :
    pointTopAngle s φ (rayX s φ β y) y = β :=
  pointTopAngle_eq_of_ray_eq hβ hden (rayX_linear_eq s φ β y hsin)

/-- `triInterX s φ a nx β` lies on the ray of top-view angle `β`. -/
theorem pointTopAngle_triInterX {s φ a β : ℝ} {nx : ℤ}
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hcos : Real.cos (φ - β) ≠ 0)
    (hden : sourceHalfPlane s φ (triInterX s φ a nx β 0) (triInterX s φ a nx β 1) ≠ 0) :
    pointTopAngle s φ (triInterX s φ a nx β 0) (triInterX s φ a nx β 1) = β :=
  pointTopAngle_rayY hβ hcos hden

/-- `triInterY s φ b ny β` lies on the ray of top-view angle `β`. -/
theorem pointTopAngle_triInterY {s φ b β : ℝ} {ny : ℤ}
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hsin : Real.sin (φ - β) ≠ 0)
    (hden : sourceHalfPlane s φ (triInterY s φ b ny β 0) (triInterY s φ b ny β 1) ≠ 0) :
    pointTopAngle s φ (triInterY s φ b ny β 0) (triInterY s φ b ny β 1) = β :=
  pointTopAngle_rayX hβ hsin hden

/-- Relative triangle area `A₃(φ, γCorner, γAdj, β)` (Section III.B, Eqs. 666--669) with explicit
zero guards for degenerate edge cases. -/
def areaRelTriangle2D (a b φ γCorner γAdj β : ℝ) : ℝ :=
  if Real.sin (γAdj - γCorner) = 0 ∨ Real.sin (2 * φ - 2 * β) = 0 then 0
  else
    a / (b * |Real.sin (2 * φ - 2 * β)|) *
      (Real.sin (φ - γAdj) * Real.sin (β - γCorner) / Real.sin (γAdj - γCorner)) ^ 2

theorem areaRelTriangle2D_def (a b φ γCorner γAdj β : ℝ) :
    areaRelTriangle2D a b φ γCorner γAdj β =
      if Real.sin (γAdj - γCorner) = 0 ∨ Real.sin (2 * φ - 2 * β) = 0 then 0
      else a / (b * |Real.sin (2 * φ - 2 * β)|) *
        (Real.sin (φ - γAdj) * Real.sin (β - γCorner) / Real.sin (γAdj - γCorner)) ^ 2 := by rfl

theorem areaRelTriangle2D_eq_formula (a b φ γCorner γAdj β : ℝ) :
    areaRelTriangle2D a b φ γCorner γAdj β =
      a / (b * |Real.sin (2 * φ - 2 * β)|) *
        (Real.sin (φ - γAdj) * Real.sin (β - γCorner) / Real.sin (γAdj - γCorner)) ^ 2 := by
  rw [areaRelTriangle2D_def]; split_ifs with h
  · rcases h with h | h <;> simp [h]
  · rfl

@[simp, grind =] theorem areaRelTriangle2D_self_corner (a b φ γ β : ℝ) :
    areaRelTriangle2D a b φ γ γ β = 0 := by simp [areaRelTriangle2D_def]

@[simp, grind =] theorem areaRelTriangle2D_eq_phi (a b φ γCorner γAdj : ℝ) :
    areaRelTriangle2D a b φ γCorner γAdj φ = 0 := by simp [areaRelTriangle2D_def]

@[simp, grind =] theorem areaRelTriangle2D_eq_corner (a b φ γCorner γAdj : ℝ) :
    areaRelTriangle2D a b φ γCorner γAdj γCorner = 0 := by rw [areaRelTriangle2D_eq_formula]; simp

theorem areaRelTriangle2D_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (φ γCorner γAdj β : ℝ) :
    0 ≤ areaRelTriangle2D a b φ γCorner γAdj β := by rw [areaRelTriangle2D_eq_formula]; positivity

/-- Unified corner-leg identity: for corner `(x_c, y_c)` and horizontally adjacent `(x_c + δ, y_c)`
(`|δ| = a`), `|(rayY β x_c - y_c) * (x_c - rayX β y_c)| / (2 * a * b) = A₃(φ, γ_c, γ_a, β)`. -/
theorem areaRelTriangle2D_eq_corner_legs {s a b φ x_c y_c δ β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : |δ| = a)
    (hpos₁ : 0 < sourceHalfPlane s φ x_c y_c)
    (hpos₂ : 0 < sourceHalfPlane s φ (x_c + δ) y_c)
    (hy : s * Real.sin φ - y_c ≠ 0)
    (hcos : Real.cos (φ - β) ≠ 0) (hsin : Real.sin (φ - β) ≠ 0) :
    |(rayY s φ β x_c - y_c) * (x_c - rayX s φ β y_c)| / (2 * a * b) =
      areaRelTriangle2D a b φ (pointTopAngle s φ x_c y_c) (pointTopAngle s φ (x_c + δ) y_c) β := by
  set γc := pointTopAngle s φ x_c y_c; set γa := pointTopAngle s φ (x_c + δ) y_c
  have hδne : δ ≠ 0 := fun h ↦ by rw [h, abs_zero] at hδ; linarith
  have hsin_diff : Real.sin (γc - γa) ≠ 0 :=
    (sin_pointTopAngle_sub_add_ne_zero_iff hpos₁ hpos₂).mpr ⟨hδne, hy⟩
  have hsin_y : s * Real.sin φ - y_c =
      δ * (Real.sin (φ - γa) * Real.sin (φ - γc) / Real.sin (γc - γa)) :=
    sin_mul_sub_eq_of_pointTopAngle_add hpos₁ hpos₂ hδne
  have hcos_x : s * Real.cos φ - x_c =
      δ * (Real.sin (φ - γa) * Real.cos (φ - γc) / Real.sin (γc - γa)) :=
    cos_mul_sub_left_eq_of_pointTopAngle_add hpos₁ hpos₂ hδne hy
  have htrig : Real.sin (β - γc) =
      Real.sin (φ - γc) * Real.cos (φ - β) - Real.cos (φ - γc) * Real.sin (φ - β) := by
    rw [← Real.sin_sub]; congr 1; ring
  have hlegY : rayY s φ β x_c - y_c =
      δ * Real.sin (φ - γa) * Real.sin (β - γc) / (Real.sin (γc - γa) * Real.cos (φ - β)) := by
    rw [rayY_def, Real.tan_eq_sin_div_cos,
      show s * Real.sin φ - (s * Real.cos φ - x_c) * (Real.sin (φ - β) / Real.cos (φ - β)) - y_c =
        (s * Real.sin φ - y_c) - (s * Real.cos φ - x_c) * (Real.sin (φ - β) / Real.cos (φ - β))
        by ring, hsin_y, hcos_x, htrig]
    field_simp [hsin_diff, hcos]
  have hlegX : x_c - rayX s φ β y_c =
      δ * Real.sin (φ - γa) * Real.sin (β - γc) / (Real.sin (γc - γa) * Real.sin (φ - β)) := by
    rw [rayX_def, Real.cot_eq_cos_div_sin,
      show x_c - (s * Real.cos φ - (s * Real.sin φ - y_c) * (Real.cos (φ - β) / Real.sin (φ - β))) =
        (s * Real.sin φ - y_c) * (Real.cos (φ - β) / Real.sin (φ - β)) - (s * Real.cos φ - x_c)
        by ring, hsin_y, hcos_x, htrig]
    field_simp [hsin_diff, hsin]
  have h2sin : Real.sin (2 * φ - 2 * β) = 2 * Real.sin (φ - β) * Real.cos (φ - β) := by
    rw [show 2 * φ - 2 * β = 2 * (φ - β) by ring, Real.sin_two_mul]
  have h2sin_ne : Real.sin (2 * φ - 2 * β) ≠ 0 := by
    rw [h2sin]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
  rw [hlegY, hlegX, areaRelTriangle2D_eq_formula]
  have hprod :
      (δ * Real.sin (φ - γa) * Real.sin (β - γc) / (Real.sin (γc - γa) * Real.cos (φ - β))) *
      (δ * Real.sin (φ - γa) * Real.sin (β - γc) / (Real.sin (γc - γa) * Real.sin (φ - β))) =
      2 * a ^ 2 * (Real.sin (φ - γa) * Real.sin (β - γc) / Real.sin (γa - γc)) ^ 2 /
        Real.sin (2 * φ - 2 * β) := by
    rw [h2sin, div_pow, show Real.sin (γa - γc) ^ 2 = Real.sin (γc - γa) ^ 2 by
      rw [← neg_sub γc γa, Real.sin_neg, neg_sq]]
    field_simp [hsin_diff, hcos, hsin]; rw [show δ ^ 2 = a ^ 2 by rw [← sq_abs, hδ]]; ring
  rw [hprod, abs_div, abs_of_nonneg (by positivity)]
  field_simp [ha.ne', hb.ne', abs_ne_zero.mpr h2sin_ne]

/-- **Triangle edge-length area identity (Section III.B, Eqs. 648--668)**:
`|(P_x 1 - ny * b) * ((nx + 1) * a - P_y 0)| / (2 * a * b) = A₃(φ, γ₁, γ₀, β)`. -/
theorem areaRelTriangle2D_eq_edge_formula {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hpos₁ : 0 < sourceHalfPlane s φ (nx * a) (ny * b))
    (hpos₂ : 0 < sourceHalfPlane s φ ((nx + 1) * a) (ny * b))
    (hy : s * Real.sin φ - ny * b ≠ 0)
    (hcos : Real.cos (φ - β) ≠ 0) (hsin : Real.sin (φ - β) ≠ 0) :
    |(triInterX s φ a nx β 1 - ny * b) * (((nx : ℝ) + 1) * a - triInterY s φ b ny β 0)| /
        (2 * a * b) =
      areaRelTriangle2D a b φ (vertexAngle s a b φ nx ny 1) (vertexAngle s a b φ nx ny 0) β := by
  have hx : ((nx : ℝ) + 1) * a + (-a) = (nx : ℝ) * a := by ring
  have h := areaRelTriangle2D_eq_corner_legs (s := s) (a := a) (b := b) (φ := φ)
    (x_c := ((nx : ℝ) + 1) * a) (y_c := (ny : ℝ) * b) (δ := -a) (β := β)
    ha hb (by rw [abs_neg, abs_of_pos ha]) hpos₂ (by rwa [hx]) hy hcos hsin
  rwa [hx, ← vertexAngle_one_eq, ← vertexAngle_zero_eq] at h

end TriangleArea

/-! ### Trapezoid relative area `A₄` and `tilde_n` erratum -/

section TrapezoidArea

/-- Relative trapezoid area `A₄(φ, nx, β₁, β₂)` (`\label{eq:area trapezoid rel}`, Eq. 688). -/
def areaRelTrapezoid2D (s a b φ : ℝ) (nx : ℤ) (β₁ β₂ : ℝ) : ℝ :=
  |s * Real.cos φ - ((nx : ℝ) + 1 / 2) * a| * |Real.tan (φ - β₁) - Real.tan (φ - β₂)| / b

theorem areaRelTrapezoid2D_def (s a b φ : ℝ) (nx : ℤ) (β₁ β₂ : ℝ) :
    areaRelTrapezoid2D s a b φ nx β₁ β₂ =
      |s * Real.cos φ - ((nx : ℝ) + 1 / 2) * a| *
        |Real.tan (φ - β₁) - Real.tan (φ - β₂)| / b := by rfl

@[simp, grind =] theorem areaRelTrapezoid2D_self (s a b φ : ℝ) (nx : ℤ) (β : ℝ) :
    areaRelTrapezoid2D s a b φ nx β β = 0 := by simp [areaRelTrapezoid2D_def]

theorem areaRelTrapezoid2D_nonneg (s a : ℝ) {b : ℝ} (hb : 0 ≤ b) (φ : ℝ) (nx : ℤ) (β₁ β₂ : ℝ) :
    0 ≤ areaRelTrapezoid2D s a b φ nx β₁ β₂ := by rw [areaRelTrapezoid2D_def]; positivity

private lemma dist_triInterX (s φ a : ℝ) (nx : ℤ) (β₁ β₂ : ℝ) :
    dist (triInterX s φ a nx β₁) (triInterX s φ a nx β₂) =
      |s * Real.cos φ - ((nx : ℝ) + 1) * a| * |Real.tan (φ - β₁) - Real.tan (φ - β₂)| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, triInterX_apply_zero,
    triInterX_apply_one, sub_self, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs, rayY_def]
  rw [show (s * Real.sin φ - (s * Real.cos φ - ((nx : ℝ) + 1) * a) * Real.tan (φ - β₁)) -
      (s * Real.sin φ - (s * Real.cos φ - ((nx : ℝ) + 1) * a) * Real.tan (φ - β₂)) =
      -((s * Real.cos φ - ((nx : ℝ) + 1) * a) * (Real.tan (φ - β₁) - Real.tan (φ - β₂))) by ring,
    abs_neg, abs_mul]

/-- **Trapezoid segment-average identity (`\label{eq:area trapezoid}` with corrected
`tilde_n = n - (1, 0)`)**: averaging vertical lengths on `x = (nx + 1) * a` and `x = nx * a`
reproduces `areaRelTrapezoid2D` whenever `(nx + 1) * a ≤ s * Real.cos φ`. -/
theorem areaRelTrapezoid2D_eq_segment_avg {s a b φ : ℝ} {nx : ℤ} {β₁ β₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : ((nx : ℝ) + 1) * a ≤ s * Real.cos φ) :
    (a / 2 * (dist (triInterX s φ a nx β₁) (triInterX s φ a nx β₂) +
        dist (triInterX s φ a (nx - 1) β₁) (triInterX s φ a (nx - 1) β₂))) / (a * b) =
      areaRelTrapezoid2D s a b φ nx β₁ β₂ := by
  rw [dist_triInterX, dist_triInterX, areaRelTrapezoid2D_def,
    show (((nx - 1 : ℤ) : ℝ) + 1) * a = (nx : ℝ) * a by push_cast; ring,
    abs_of_nonneg (by linarith : 0 ≤ s * Real.cos φ - ((nx : ℝ) + 1) * a),
    abs_of_nonneg (by linarith : 0 ≤ s * Real.cos φ - (nx : ℝ) * a),
    abs_of_nonneg (by linarith : 0 ≤ s * Real.cos φ - ((nx : ℝ) + 1 / 2) * a)]
  field_simp [ha.ne', hb.ne']; ring

/-- **Verified Section III.B erratum counterexample**: for `s = 4, d = 4, dy = 1, a = 1, b = 1,
φ = 0`, pixel `(0, 0)`,
and `β₁ = β_0 = 0`, `β₂ = β_1 = arctan(1 / 8)`, the printed `tilde_n = n + (0, 1)` gives
`3 / 8 ≠ 7 / 16 = areaRelTrapezoid2D`, whereas `tilde_n = n - (1, 0)` gives `7 / 16`. -/
theorem errata_trapezoid_tildeN_counterexample :
    let β₁ := detectorAngle 4 4 1 0
    let β₂ := detectorAngle 4 4 1 1
    (rayY 4 0 β₁ 0 ∈ Icc (0 : ℝ) 1 ∧ rayY 4 0 β₁ 1 ∈ Icc (0 : ℝ) 1 ∧
      rayY 4 0 β₂ 0 ∈ Icc (0 : ℝ) 1 ∧ rayY 4 0 β₂ 1 ∈ Icc (0 : ℝ) 1) ∧
    (1 / 2 * (dist (triInterX 4 0 1 0 β₁) (triInterX 4 0 1 0 β₂) +
        dist (triInterX 4 0 1 0 β₁) (triInterX 4 0 1 0 β₂))) / (1 * 1) ≠
      areaRelTrapezoid2D 4 1 1 0 0 β₁ β₂ ∧
    (1 / 2 * (dist (triInterX 4 0 1 0 β₁) (triInterX 4 0 1 0 β₂) +
        dist (triInterX 4 0 1 (-1) β₁) (triInterX 4 0 1 (-1) β₂))) / (1 * 1) =
      areaRelTrapezoid2D 4 1 1 0 0 β₁ β₂ := by
  dsimp only
  have htan0 : Real.tan (0 - detectorAngle 4 4 1 0) = 0 := by
    rw [zero_sub, Real.tan_neg, tan_detectorAngle]; norm_num
  have htan1 : Real.tan (0 - detectorAngle 4 4 1 1) = -(1 / 8) := by
    rw [zero_sub, Real.tan_neg, tan_detectorAngle]; norm_num
  refine ⟨?_, ?_, areaRelTrapezoid2D_eq_segment_avg (by norm_num) (by norm_num) (by norm_num)⟩
  · simp only [rayY_def, Real.sin_zero, Real.cos_zero, htan0, htan1, mem_Icc]; norm_num
  · rw [dist_triInterX, areaRelTrapezoid2D_def, htan0, htan1]; simp [Real.cos_zero]; norm_num

end TrapezoidArea


end Papers.arxiv_2511_12235
