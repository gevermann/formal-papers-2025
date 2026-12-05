module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa,
"An Efficient Implementation of Edge-Based Discretization without Forming Dual Control Volumes",
arXiv:2502.00778 (v1), https://arxiv.org/abs/2502.00778v1. Original paper copyright (c) 2025
Hiroaki Nishikawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.TetrahedralMesh
public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.TriangularMesh

/-!
# Edge-Loop and Element-Loop Median Dual-Volume Computations and Unit-Domain Mesh Verification

Formalization of Sections 4.1, 4.2, and the unit-square / unit-cube total dual-volume verification
of Section 4.3 of Hiroaki Nishikawa, *An Efficient Implementation of Edge-Based Discretization
without Forming Dual Control Volumes* (`arXiv:2502.00778v1`), together with concrete non-degenerate
conforming triangular and tetrahedral meshes on $[0, 1]^2$ and $[0, 1]^3$.

## Main declarations

* **Edge-loop dual-volume accumulation and node-loop scaling (Section 4.1)**:
  `inner_sub_antisymm_symm`, `edgeLoopDualVolAccum`, `edgeLoopDualVolAccum_eq_sum_all`,
  `edgeLoopDualVolAccum_congr_offDiag`, `edgeLoopDualVol2D_trad_eq_dualVolumeEdge`,
  `edgeLoopDualVol2D_eff_eq_dualVolumeEdge`, `edgeLoopDualVol2D_eff_eq_dualVolumeElm`,
  `edgeLoopDualVol3D_trad_eq_dualVolumeEdge`, `edgeLoopDualVol3D_eff_eq_dualVolumeEdge`,
  `edgeLoopDualVol3D_eff_eq_dualVolumeElm`, `bdryLinearQuadFlux_sub_coord_eq_zero_2D`,
  `bdryLinearQuadFlux_sub_coord_eq_zero_3D`.
* **Local boundary-quadrature derivations and deferred element loops (Section 4.2)**:
  `localDualVolQuadRHS2D`, `localDualVolBdryQuad2D_eq_zero`,
  `half_localDualVolQuadRHS2D_eq_one_third_signedArea2D`, `localDualVolQuadRHS3D`,
  `localDualVolBdryQuad3D_eq_zero`, `third_localDualVolQuadRHS3D_eq_one_fourth_signedVolume3D`,
  `elemLoopDualVolUnscaled2D`, `elemLoopDualVol2D_eq_dualVolumeElm`,
  `elemLoopDualVol2D_eq_dualVolumeEdge`, `elemLoopDualVolUnscaled3D`,
  `elemLoopDualVol3D_eq_dualVolumeElm`, `elemLoopDualVol3D_eq_dualVolumeEdge`.
* **Concrete non-degenerate 2D and 3D meshes and unit-domain verification (Section 4.3)**:
  `conedClosedCurveMesh2D`, `singleUnitTriangleMesh2D`, `elemArea_singleUnitTriangleMesh2D`,
  `unitSquareCenterMesh2D`, `elemArea_unitSquareCenterMesh2D`,
  `isInteriorNode_center_unitSquareCenterMesh2D`, `isInteriorEdge_center_unitSquareCenterMesh2D`,
  `not_isInteriorEdge_bdry_unitSquareCenterMesh2D`, `sum_dualVolumeEdge_unitSquareCenterMesh2D`,
  `dualVolumeEdge_center_unitSquareCenterMesh2D`, `dualVolumeEdge_corner_unitSquareCenterMesh2D`,
  `unitSquareCenterMesh2D_nonvacuity`, `conedClosedSurfaceMesh3D`, `singleUnitTetrahedronMesh3D`,
  `elemVolume_singleUnitTetrahedronMesh3D`, `unitCubeCenterMesh3D`,
  `elemVolume_unitCubeCenterMesh3D`, `isInteriorNode_center_unitCubeCenterMesh3D`,
  `isInteriorEdge_center_unitCubeCenterMesh3D`, `not_isInteriorEdge_bdry_unitCubeCenterMesh3D`,
  `sum_dualVolumeEdge_unitCubeCenterMesh3D`, `dualVolumeEdge_center_unitCubeCenterMesh3D`,
  `unitCubeCenterMesh3D_nonvacuity`.

## Source correspondence

* `arXiv:2502.00778v1` (`eb_njk_vj_3.tex`):
  - Section 4.1 (`\label{eb_vj_edge}`, lines 955–1028):
    `inner_sub_antisymm_symm`, `edgeLoopDualVolAccum`, `edgeLoopDualVol2D_trad_eq_dualVolumeEdge`,
    `edgeLoopDualVol2D_eff_eq_dualVolumeEdge`, `edgeLoopDualVol3D_trad_eq_dualVolumeEdge`,
    `edgeLoopDualVol3D_eff_eq_dualVolumeEdge`, `bdryLinearQuadFlux_sub_coord_eq_zero_2D`,
    `bdryLinearQuadFlux_sub_coord_eq_zero_3D`.
  - Section 4.2 (`\label{eb_vj_elm}`, lines 1030–1189): `localDualVolQuadRHS2D`,
    `localDualVolBdryQuad2D_eq_zero`, `half_localDualVolQuadRHS2D_eq_one_third_signedArea2D`,
    `localDualVolQuadRHS3D`, `localDualVolBdryQuad3D_eq_zero`,
    `third_localDualVolQuadRHS3D_eq_one_fourth_signedVolume3D`,
    `elemLoopDualVolUnscaled2D`, `elemLoopDualVol2D_eq_dualVolumeElm`,
    `elemLoopDualVolUnscaled3D`, `elemLoopDualVol3D_eq_dualVolumeElm`.
  - Section 4.3 (`\label{eb_vj_complexity}`, line 1248 unit-square and unit-cube verification):
    `unitSquareCenterMesh2D`, `sum_dualVolumeEdge_unitSquareCenterMesh2D`,
    `unitCubeCenterMesh3D`, `sum_dualVolumeEdge_unitCubeCenterMesh3D`.

## Formalization Notes

None in Sections 4.1–4.2 or the unit-square / unit-cube total dual-volume identity of Section 4.3.
-/

public section

namespace Papers.arxiv_2502_00778

open scoped RealInnerProductSpace Matrix
open NumericalAnalysis.SimplicialDual

/-! ### 1. Edge-Loop Dual-Volume Accumulation and Node-Loop Scaling -/

section EdgeLoopDualVolumes

/-- For any antisymmetric directed-area kernel (`nVec w u = -nVec u w`), the edge dot product
`⟪coord w - coord u, nVec u w⟫` is symmetric in `(u, w)`: reversing the edge negates both the
coordinate displacement `coord w - coord u` and the directed-area vector `nVec u w`, leaving their
inner product invariant. -/
theorem inner_sub_antisymm_symm {D : ℕ} {V : Type*}
    (coord : V → EuclideanSpace ℝ (Fin D)) (nVec : V → V → EuclideanSpace ℝ (Fin D))
    {u w : V} (hanti : nVec w u = -nVec u w) :
    ⟪coord u - coord w, nVec w u⟫ = ⟪coord w - coord u, nVec u w⟫ := by
  rw [(neg_sub (coord w) (coord u)).symm, hanti, inner_neg_left, inner_neg_right, neg_neg]

/-- Oriented-edge dual-volume accumulator: in a single loop over oriented edges `u < w`, the edge
dot product `⟪coord w - coord u, nVec u w⟫` is added to the accumulators of both endpoints `u` and
`w`. -/
noncomputable def edgeLoopDualVolAccum {D : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (coord : V → EuclideanSpace ℝ (Fin D)) (nVec : V → V → EuclideanSpace ℝ (Fin D)) (j : V) : ℝ :=
  ∑ u : V, ∑ w : V,
    if u < w then
      (if u = j then ⟪coord w - coord u, nVec u w⟫ else 0) +
      (if w = j then ⟪coord w - coord u, nVec u w⟫ else 0)
    else 0

/-- Definitional unfolding of `edgeLoopDualVolAccum`. -/
theorem edgeLoopDualVolAccum_def {D : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (coord : V → EuclideanSpace ℝ (Fin D)) (nVec : V → V → EuclideanSpace ℝ (Fin D)) (j : V) :
    edgeLoopDualVolAccum coord nVec j =
      ∑ u : V, ∑ w : V,
        if u < w then
          (if u = j then ⟪coord w - coord u, nVec u w⟫ else 0) +
          (if w = j then ⟪coord w - coord u, nVec u w⟫ else 0)
        else 0 := by rfl

/-- When `nVec` is antisymmetric off the diagonal (`u ≠ w → nVec w u = -nVec u w`), the single
oriented-edge accumulation `edgeLoopDualVolAccum coord nVec j` over `u < w` equals the full
unrestricted sum `∑ k : V, ⟪coord k - coord j, nVec j k⟫` around node `j`. -/
theorem edgeLoopDualVolAccum_eq_sum_all {D : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (coord : V → EuclideanSpace ℝ (Fin D)) (nVec : V → V → EuclideanSpace ℝ (Fin D))
    (hanti : ∀ u w : V, u ≠ w → nVec w u = -nVec u w) (j : V) :
    edgeLoopDualVolAccum coord nVec j = ∑ k : V, ⟪coord k - coord j, nVec j k⟫ := by
  rw [edgeLoopDualVolAccum_def]; simp_rw [ite_add_zero, Finset.sum_add_distrib]
  have h1 : (∑ u : V, ∑ w : V,
        if u < w then (if u = j then ⟪coord w - coord u, nVec u w⟫ else 0) else 0) =
      ∑ k : V, if j < k then ⟪coord k - coord j, nVec j k⟫ else 0 := by
    rw [Finset.sum_eq_single j]
    · exact Finset.sum_congr rfl fun k _ ↦ by by_cases hjk : j < k <;> simp [hjk]
    · intro u _ huj; exact Finset.sum_eq_zero fun w _ ↦ by simp [huj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have h2 : (∑ u : V, ∑ w : V,
        if u < w then (if w = j then ⟪coord w - coord u, nVec u w⟫ else 0) else 0) =
      ∑ k : V, if k < j then ⟪coord k - coord j, nVec j k⟫ else 0 := by
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte]
        exact (inner_sub_antisymm_symm coord nVec (hanti k j (ne_of_lt hkj))).symm
      · simp [hkj]
    · intro w _ hwj; exact Finset.sum_eq_zero fun u _ ↦ by simp [hwj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy j k with hjk | rfl | hkj <;> simp [*, asymm]

/-- `edgeLoopDualVolAccum` depends only on off-diagonal values (`u ≠ w`) of `nVec`, because
strictly ordered pairs `u < w` are always distinct. -/
theorem edgeLoopDualVolAccum_congr_offDiag {D : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (coord : V → EuclideanSpace ℝ (Fin D)) (nVec₁ nVec₂ : V → V → EuclideanSpace ℝ (Fin D))
    (hoff : ∀ u w : V, u ≠ w → nVec₁ u w = nVec₂ u w) (j : V) :
    edgeLoopDualVolAccum coord nVec₁ j = edgeLoopDualVolAccum coord nVec₂ j := by
  rw [edgeLoopDualVolAccum_def, edgeLoopDualVolAccum_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases huw : u < w
  · simp only [huw, ↓reduceIte, hoff u w (ne_of_lt huw)]
  · simp [huw]

/-- **2D Edge-Loop Dual-Volume Theorem (Traditional Normals)**: scaling `edgeLoopDualVolAccum`
built from `M.lumpedNormalTrad` by `(2 * 2)⁻¹` recovers `M.dualVolumeEdge j`. -/
theorem edgeLoopDualVol2D_trad_eq_dualVolumeEdge {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [LinearOrder V] (M : TriangularMesh2D V E B) (j : V) :
    ((2 * (2 : ℝ))⁻¹) * edgeLoopDualVolAccum M.coord M.lumpedNormalTrad j =
      M.dualVolumeEdge j := by
  rw [edgeLoopDualVolAccum_eq_sum_all M.coord M.lumpedNormalTrad
    (fun u w _ ↦ M.lumpedNormalTrad_rev u w) j, M.dualVolumeEdge_def]; norm_num

/-- **2D Dual-Free Edge-Loop Dual-Volume Theorem**: scaling `edgeLoopDualVolAccum` built from the
dual-free face-only normals `M.lumpedNormalEff` by `(2 * 2)⁻¹` recovers `M.dualVolumeEdge j`
without forming any median-dual control-volume geometry. -/
theorem edgeLoopDualVol2D_eff_eq_dualVolumeEdge {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [LinearOrder V] (M : TriangularMesh2D V E B) (j : V) :
    ((2 * (2 : ℝ))⁻¹) * edgeLoopDualVolAccum M.coord M.lumpedNormalEff j =
      M.dualVolumeEdge j := by
  rw [← edgeLoopDualVolAccum_congr_offDiag M.coord M.lumpedNormalTrad M.lumpedNormalEff
    (fun u w huw ↦ M.lumpedNormalTrad_eq_eff huw) j]
  exact edgeLoopDualVol2D_trad_eq_dualVolumeEdge M j

/-- **2D Dual-Free Edge-Loop vs. Element-Based Area Equivalence**: the dual-free edge-loop formula
using `M.lumpedNormalEff` also equals `M.dualVolumeElm j`. -/
theorem edgeLoopDualVol2D_eff_eq_dualVolumeElm {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [LinearOrder V] (M : TriangularMesh2D V E B) (j : V) :
    ((2 * (2 : ℝ))⁻¹) * edgeLoopDualVolAccum M.coord M.lumpedNormalEff j = M.dualVolumeElm j := by
  rw [edgeLoopDualVol2D_eff_eq_dualVolumeEdge, M.dualVolumeEdge_eq_elm]

/-- **3D Edge-Loop Dual-Volume Theorem (Traditional Normals)**: scaling `edgeLoopDualVolAccum`
built from `M.lumpedNormalTrad` by `(2 * 3)⁻¹` recovers `M.dualVolumeEdge j`. -/
theorem edgeLoopDualVol3D_trad_eq_dualVolumeEdge {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [LinearOrder V] (M : TetrahedralMesh3D V E B) (j : V) :
    ((2 * (3 : ℝ))⁻¹) * edgeLoopDualVolAccum M.coord M.lumpedNormalTrad j =
      M.dualVolumeEdge j := by
  rw [edgeLoopDualVolAccum_eq_sum_all M.coord M.lumpedNormalTrad
    (fun u w _ ↦ M.lumpedNormalTrad_rev u w) j, M.dualVolumeEdge_def]; norm_num

/-- **3D Dual-Free Edge-Loop Dual-Volume Theorem**: scaling `edgeLoopDualVolAccum` built from the
dual-free face-only normals `M.lumpedNormalEff` by `(2 * 3)⁻¹` recovers `M.dualVolumeEdge j`
without forming any median-dual control-volume geometry. -/
theorem edgeLoopDualVol3D_eff_eq_dualVolumeEdge {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [LinearOrder V] (M : TetrahedralMesh3D V E B) (j : V) :
    ((2 * (3 : ℝ))⁻¹) * edgeLoopDualVolAccum M.coord M.lumpedNormalEff j =
      M.dualVolumeEdge j := by
  rw [← edgeLoopDualVolAccum_congr_offDiag M.coord M.lumpedNormalTrad M.lumpedNormalEff
    (fun u w huw ↦ M.lumpedNormalTrad_eq_eff huw) j]
  exact edgeLoopDualVol3D_trad_eq_dualVolumeEdge M j

/-- **3D Dual-Free Edge-Loop vs. Element-Based Volume Equivalence**: the dual-free edge-loop
formula using `M.lumpedNormalEff` also equals `M.dualVolumeElm j`. -/
theorem edgeLoopDualVol3D_eff_eq_dualVolumeElm {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [LinearOrder V] (M : TetrahedralMesh3D V E B) (j : V) :
    ((2 * (3 : ℝ))⁻¹) * edgeLoopDualVolAccum M.coord M.lumpedNormalEff j = M.dualVolumeElm j := by
  rw [edgeLoopDualVol3D_eff_eq_dualVolumeEdge, M.dualVolumeEdge_eq_elm]

/-- **2D Flat-Boundary Orthogonality for Shifted Position Flux**: at every mesh vertex `j`
(interior or boundary), the boundary quadrature `M.bdryLinearQuadFlux (fun x ↦ x - M.coord j) j`
vanishes identically because `x - x_j` is tangent to every straight boundary edge incident to `j`,
explaining why Section 4.1 Eq. (4.3) needs no boundary-closure term at boundary nodes. -/
theorem bdryLinearQuadFlux_sub_coord_eq_zero_2D {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TriangularMesh2D V E B) (j : V) :
    M.bdryLinearQuadFlux (fun x ↦ x - M.coord j) j = 0 := by
  rw [M.bdryLinearQuadFlux_def]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have h0 : (if j = M.bdry b 0 then
      ⟪(5 / 6 : ℝ) • (M.coord (M.bdry b 0) - M.coord j) +
        (1 / 6 : ℝ) • (M.coord (M.bdry b 1) - M.coord j),
        ((2 : ℝ)⁻¹) • M.bdryNormal b⟫ else 0) = 0 := by
    split_ifs with hj
    · subst hj
      simp [M.bdryNormal_def, inner_smul_left, inner_smul_right]
    · rfl
  have h1 : (if j = M.bdry b 1 then
      ⟪(5 / 6 : ℝ) • (M.coord (M.bdry b 1) - M.coord j) +
        (1 / 6 : ℝ) • (M.coord (M.bdry b 0) - M.coord j),
        ((2 : ℝ)⁻¹) • M.bdryNormal b⟫ else 0) = 0 := by
    split_ifs with hj
    · subst hj
      have horth : ⟪M.coord (M.bdry b 0) - M.coord (M.bdry b 1), M.bdryNormal b⟫ = 0 := by
        rw [← neg_sub (M.coord (M.bdry b 1)) (M.coord (M.bdry b 0)), inner_neg_left,
          M.bdryNormal_def, inner_sub_edgeNormal2D, neg_zero]
      simp [inner_smul_left, inner_smul_right, horth]
    · rfl
  rw [h0, h1, add_zero]

private lemma inner_sub_triNormal3D_of_mem {a b c p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c) :
    ⟪q - p, triNormal3D a b c⟫ = 0 := by
  have hsub : q - p = (q - a) - (p - a) := by abel
  have ha : ∀ r, r = a ∨ r = b ∨ r = c → ⟪r - a, triNormal3D a b c⟫ = 0 := by
    rintro r (rfl | rfl | rfl) <;> simp
  rw [hsub, inner_sub_left, ha q hq, ha p hp, sub_zero]

/-- **3D Flat-Boundary Orthogonality for Shifted Position Flux**: at every mesh vertex `j`
(interior or boundary), `M.bdryLinearQuadFlux (fun x ↦ x - M.coord j) j = 0` because `x - x_j`
lies in the plane of every flat boundary triangle incident to `j`. -/
theorem bdryLinearQuadFlux_sub_coord_eq_zero_3D {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TetrahedralMesh3D V E B) (j : V) :
    M.bdryLinearQuadFlux (fun x ↦ x - M.coord j) j = 0 := by
  rw [M.bdryLinearQuadFlux_def]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  split_ifs with hj
  · rw [sub_self, smul_zero, zero_add, inner_smul_left, inner_smul_right,
      sum_inner ((M.bdryVerts b).erase j) _ _]
    have hsum : ∑ v ∈ (M.bdryVerts b).erase j, ⟪M.coord v - M.coord j, M.bdryNormal b⟫ = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [M.bdryNormal_def]
      have hj' := (M.mem_bdryVerts_iff b).mp hj
      have hv' := (M.mem_bdryVerts_iff b).mp (Finset.mem_of_mem_erase hv)
      exact inner_sub_triNormal3D_of_mem
        (Or.imp (congrArg M.coord) (Or.imp (congrArg M.coord) (congrArg M.coord)) hj')
        (Or.imp (congrArg M.coord) (Or.imp (congrArg M.coord) (congrArg M.coord)) hv')
    simp [hsum]
  · rfl

end EdgeLoopDualVolumes

/-! ### 2. Local Boundary-Quadrature Derivations & Deferred Element Loops -/

section ElementLoopDualVolumes

/-- Full local boundary-closed surface-quadrature sum for the shifted position field
`x ↦ x - p j` across the median-dual sub-volume around local vertex `j` of a 2D triangle `p` with
remaining vertices `k, r`. -/
noncomputable def localDualVolQuadRHS2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (j k r : Fin 3) : ℝ :=
  ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p k - p j)), dualFaceNormal2D p j k⟫ +
    ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p r - p j)), dualFaceNormal2D p j r⟫ +
    ⟪(5 / 6 : ℝ) • (p j - p j) + (1 / 6 : ℝ) • (p r - p j), ((2 : ℝ)⁻¹) • faceNormal2D p k⟫ +
    ⟪(5 / 6 : ℝ) • (p j - p j) + (1 / 6 : ℝ) • (p k - p j), ((2 : ℝ)⁻¹) • faceNormal2D p r⟫

/-- Definitional unfolding of `localDualVolQuadRHS2D`. -/
theorem localDualVolQuadRHS2D_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j k r : Fin 3) :
    localDualVolQuadRHS2D p j k r =
      ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p k - p j)), dualFaceNormal2D p j k⟫ +
        ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p r - p j)), dualFaceNormal2D p j r⟫ +
        ⟪(5 / 6 : ℝ) • (p j - p j) + (1 / 6 : ℝ) • (p r - p j), ((2 : ℝ)⁻¹) • faceNormal2D p k⟫ +
        ⟪(5 / 6 : ℝ) • (p j - p j) + (1 / 6 : ℝ) • (p k - p j),
          ((2 : ℝ)⁻¹) • faceNormal2D p r⟫ := by rfl

/-- Each of the two exterior-edge boundary quadrature terms in `localDualVolQuadRHS2D` vanishes
identically by orthogonality of `faceNormal2D` to its own triangle edge
(`inner_sub_faceNormal2D_eq_zero`), leaving only the two interior median-dual segment terms. -/
theorem localDualVolBdryQuad2D_eq_zero (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {j k r : Fin 3} (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    ⟪(5 / 6 : ℝ) • (p j - p j) + (1 / 6 : ℝ) • (p r - p j), ((2 : ℝ)⁻¹) • faceNormal2D p k⟫ = 0 ∧
      ⟪(5 / 6 : ℝ) • (p j - p j) + (1 / 6 : ℝ) • (p k - p j),
        ((2 : ℝ)⁻¹) • faceNormal2D p r⟫ = 0 := by
  constructor
  · simp only [sub_self, smul_zero, zero_add, real_inner_smul_left, inner_smul_right,
      inner_sub_faceNormal2D_eq_zero p hkr.symm hjk, mul_zero]
  · simp only [sub_self, smul_zero, zero_add, real_inner_smul_left, inner_smul_right,
      inner_sub_faceNormal2D_eq_zero p hkr hjr, mul_zero]

/-- **2D Local Median-Dual Sub-Area Derivation**: for pairwise distinct local vertices `j, k, r` of
a triangle `p`, multiplying `localDualVolQuadRHS2D p j k r` by `2⁻¹` yields
`3⁻¹ * signedArea2D p` (`V_1^E = (1 / 3) V_E`). -/
theorem half_localDualVolQuadRHS2D_eq_one_third_signedArea2D
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    ((2 : ℝ)⁻¹) * localDualVolQuadRHS2D p j k r = ((3 : ℝ)⁻¹) * signedArea2D p := by
  obtain ⟨hb1, hb2⟩ := localDualVolBdryQuad2D_eq_zero p hjk hjr hkr
  rw [localDualVolQuadRHS2D_def, hb1, hb2, add_zero, add_zero]
  simp only [sub_self, zero_add, real_inner_smul_left]
  calc ((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹ * ⟪p k - p j, dualFaceNormal2D p j k⟫ +
          (2 : ℝ)⁻¹ * ⟪p r - p j, dualFaceNormal2D p j r⟫)
      = ((4 : ℝ)⁻¹) * (⟪p k - p j, dualFaceNormal2D p j k⟫ +
          ⟪p r - p j, dualFaceNormal2D p j r⟫) := by ring
    _ = ((3 : ℝ)⁻¹) * signedArea2D p := dualVolume2D_eq_one_third_signedArea2D p hjk hjr hkr

/-- Full local boundary-closed surface-quadrature sum for the shifted position field
`x ↦ x - p j` across the median-dual sub-volume around local vertex `j` of a 3D tetrahedron `p` with
remaining vertices `k, ℓ, r`. -/
noncomputable def localDualVolQuadRHS3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (j k ℓ r : Fin 4) : ℝ :=
  ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p k - p j)), dualFaceNormal3D p j k⟫ +
    ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p ℓ - p j)), dualFaceNormal3D p j ℓ⟫ +
    ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p r - p j)), dualFaceNormal3D p j r⟫ +
    ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p ℓ - p j) + (1 / 8 : ℝ) • (p r - p j),
      ((3 : ℝ)⁻¹) • faceNormal3D p k⟫ +
    ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p r - p j) + (1 / 8 : ℝ) • (p k - p j),
      ((3 : ℝ)⁻¹) • faceNormal3D p ℓ⟫ +
    ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p k - p j) + (1 / 8 : ℝ) • (p ℓ - p j),
      ((3 : ℝ)⁻¹) • faceNormal3D p r⟫

/-- Definitional unfolding of `localDualVolQuadRHS3D`. -/
theorem localDualVolQuadRHS3D_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k ℓ r : Fin 4) :
    localDualVolQuadRHS3D p j k ℓ r =
      ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p k - p j)), dualFaceNormal3D p j k⟫ +
        ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p ℓ - p j)), dualFaceNormal3D p j ℓ⟫ +
        ⟪((2 : ℝ)⁻¹) • ((p j - p j) + (p r - p j)), dualFaceNormal3D p j r⟫ +
        ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p ℓ - p j) + (1 / 8 : ℝ) • (p r - p j),
          ((3 : ℝ)⁻¹) • faceNormal3D p k⟫ +
        ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p r - p j) + (1 / 8 : ℝ) • (p k - p j),
          ((3 : ℝ)⁻¹) • faceNormal3D p ℓ⟫ +
        ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p k - p j) + (1 / 8 : ℝ) • (p ℓ - p j),
          ((3 : ℝ)⁻¹) • faceNormal3D p r⟫ := by rfl

/-- Each of the three exterior-face boundary quadrature terms in `localDualVolQuadRHS3D` vanishes
identically by orthogonality of `faceNormal3D` to every edge in its face
(`inner_sub_faceNormal3D_eq_zero`), leaving only the three interior median-dual facet terms. -/
theorem localDualVolBdryQuad3D_eq_zero (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {j k ℓ r : Fin 4} (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p ℓ - p j) + (1 / 8 : ℝ) • (p r - p j),
        ((3 : ℝ)⁻¹) • faceNormal3D p k⟫ = 0 ∧
      ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p r - p j) + (1 / 8 : ℝ) • (p k - p j),
        ((3 : ℝ)⁻¹) • faceNormal3D p ℓ⟫ = 0 ∧
      ⟪(6 / 8 : ℝ) • (p j - p j) + (1 / 8 : ℝ) • (p k - p j) + (1 / 8 : ℝ) • (p ℓ - p j),
        ((3 : ℝ)⁻¹) • faceNormal3D p r⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_self, smul_zero, zero_add, inner_add_left, real_inner_smul_left,
      inner_smul_right, inner_sub_faceNormal3D_eq_zero p hkℓ.symm hjk,
      inner_sub_faceNormal3D_eq_zero p hkr.symm hjk, mul_zero, add_zero]
  · simp only [sub_self, smul_zero, zero_add, inner_add_left, real_inner_smul_left,
      inner_smul_right, inner_sub_faceNormal3D_eq_zero p hℓr.symm hjℓ,
      inner_sub_faceNormal3D_eq_zero p hkℓ hjℓ, mul_zero, add_zero]
  · simp only [sub_self, smul_zero, zero_add, inner_add_left, real_inner_smul_left,
      inner_smul_right, inner_sub_faceNormal3D_eq_zero p hkr hjr,
      inner_sub_faceNormal3D_eq_zero p hℓr hjr, mul_zero, add_zero]

/-- **3D Local Median-Dual Sub-Volume Derivation**: for pairwise distinct local vertices
`j, k, ℓ, r` of a tetrahedron `p`, multiplying `localDualVolQuadRHS3D p j k ℓ r` by `3⁻¹` yields
`4⁻¹ * signedVolume3D p` (`V_1^E = (1 / 4) V_E`). -/
theorem third_localDualVolQuadRHS3D_eq_one_fourth_signedVolume3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k ℓ r : Fin 4}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    ((3 : ℝ)⁻¹) * localDualVolQuadRHS3D p j k ℓ r = ((4 : ℝ)⁻¹) * signedVolume3D p := by
  obtain ⟨hb1, hb2, hb3⟩ := localDualVolBdryQuad3D_eq_zero p hjk hjℓ hjr hkℓ hkr hℓr
  rw [localDualVolQuadRHS3D_def, hb1, hb2, hb3, add_zero, add_zero, add_zero]
  simp only [sub_self, zero_add, real_inner_smul_left]
  calc ((3 : ℝ)⁻¹) * ((2 : ℝ)⁻¹ * ⟪p k - p j, dualFaceNormal3D p j k⟫ +
          (2 : ℝ)⁻¹ * ⟪p ℓ - p j, dualFaceNormal3D p j ℓ⟫ +
          (2 : ℝ)⁻¹ * ⟪p r - p j, dualFaceNormal3D p j r⟫)
      = ((6 : ℝ)⁻¹) * (⟪p k - p j, dualFaceNormal3D p j k⟫ +
          ⟪p ℓ - p j, dualFaceNormal3D p j ℓ⟫ +
          ⟪p r - p j, dualFaceNormal3D p j r⟫) := by ring
    _ = ((4 : ℝ)⁻¹) * signedVolume3D p :=
          dualVolume3D_eq_one_fourth_signedVolume3D p hjk hjℓ hjr hkℓ hkr hℓr

/-- Unscaled 2D element-loop dual-volume accumulator: sums `M.elemArea e` into each vertex of
triangle `e` prior to the single node-loop scaling by `(2 + 1)⁻¹`. -/
noncomputable def elemLoopDualVolUnscaled2D {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TriangularMesh2D V E B) (j : V) : ℝ :=
  ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then M.elemArea e else 0

/-- Definitional unfolding of `elemLoopDualVolUnscaled2D`. -/
theorem elemLoopDualVolUnscaled2D_def {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TriangularMesh2D V E B) (j : V) :
    elemLoopDualVolUnscaled2D M j =
      ∑ e : E, ∑ a : Fin 3, if M.elem e a = j then M.elemArea e else 0 := by rfl

/-- Applying the deferred node-loop factor `(2 + 1)⁻¹` yields `M.dualVolumeElm j`. -/
theorem elemLoopDualVol2D_eq_dualVolumeElm {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TriangularMesh2D V E B) (j : V) :
    ((2 + 1 : ℝ)⁻¹) * elemLoopDualVolUnscaled2D M j = M.dualVolumeElm j := by
  rw [elemLoopDualVolUnscaled2D_def, M.dualVolumeElm_def]; norm_num

/-- Applying `(2 + 1)⁻¹` to `elemLoopDualVolUnscaled2D M j` equals `M.dualVolumeEdge j`. -/
theorem elemLoopDualVol2D_eq_dualVolumeEdge {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TriangularMesh2D V E B) (j : V) :
    ((2 + 1 : ℝ)⁻¹) * elemLoopDualVolUnscaled2D M j = M.dualVolumeEdge j := by
  rw [elemLoopDualVol2D_eq_dualVolumeElm, ← M.dualVolumeEdge_eq_elm]

/-- Unscaled 3D element-loop dual-volume accumulator: sums `M.elemVolume e` into each vertex of
tetrahedron `e` prior to the single node-loop scaling by `(3 + 1)⁻¹`. -/
noncomputable def elemLoopDualVolUnscaled3D {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TetrahedralMesh3D V E B) (j : V) : ℝ :=
  ∑ e : E, ∑ a : Fin 4, if M.elem e a = j then M.elemVolume e else 0

/-- Definitional unfolding of `elemLoopDualVolUnscaled3D`. -/
theorem elemLoopDualVolUnscaled3D_def {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TetrahedralMesh3D V E B) (j : V) :
    elemLoopDualVolUnscaled3D M j =
      ∑ e : E, ∑ a : Fin 4, if M.elem e a = j then M.elemVolume e else 0 := by rfl

/-- Applying the deferred node-loop factor `(3 + 1)⁻¹` yields `M.dualVolumeElm j`. -/
theorem elemLoopDualVol3D_eq_dualVolumeElm {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TetrahedralMesh3D V E B) (j : V) :
    ((3 + 1 : ℝ)⁻¹) * elemLoopDualVolUnscaled3D M j = M.dualVolumeElm j := by
  rw [elemLoopDualVolUnscaled3D_def, M.dualVolumeElm_def]; norm_num

/-- Applying `(3 + 1)⁻¹` to `elemLoopDualVolUnscaled3D M j` equals `M.dualVolumeEdge j`. -/
theorem elemLoopDualVol3D_eq_dualVolumeEdge {V E B : Type*}
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] (M : TetrahedralMesh3D V E B) (j : V) :
    ((3 + 1 : ℝ)⁻¹) * elemLoopDualVolUnscaled3D M j = M.dualVolumeEdge j := by
  rw [elemLoopDualVol3D_eq_dualVolumeElm, ← M.dualVolumeEdge_eq_elm]

end ElementLoopDualVolumes

/-! ### 3. Concrete Non-Degenerate 2D Conforming Meshes & Unit-Square Verification -/

section ConcreteMeshes2D

@[simp] private lemma vec3_at_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
@[simp] private lemma vec4_at_two {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
@[simp] private lemma vec4_at_three {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma trace_id_fin2 :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 +
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 2 := by
  simp [EuclideanSpace.single]; norm_num
private lemma vec3_cone_inj {V : Type*} {c₀ v₀ v₁ : V}
    (h0 : v₀ ≠ c₀) (h1 : v₁ ≠ c₀) (h01 : v₀ ≠ v₁) : Function.Injective ![c₀, v₀, v₁] := by
  intro i j hij; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec3_at_two, Fin.isValue] at hij ⊢
  all_goals first
    | exact absurd hij h0 | exact absurd hij.symm h0
    | exact absurd hij h1 | exact absurd hij.symm h1
    | exact absurd hij h01 | exact absurd hij.symm h01

/-- General coned closed-polygon constructor for 2D triangular meshes: given a closed oriented
polygon `bdry : B → Fin 2 → V` avoiding an interior apex `c₀ : V` whose boundary segments chain
bijectively via `nextBdry : B ≃ B` (`bdry (nextBdry b) 0 = bdry b 1`), coning each segment `b` to
`![c₀, bdry b 0, bdry b 1]` automatically satisfies `TriangularMesh2D.conforming`. -/
noncomputable def conedClosedCurveMesh2D {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V]
    (coord : V → EuclideanSpace ℝ (Fin 2)) (c₀ : V) (bdry : B → Fin 2 → V)
    (hbdry_ne : ∀ b : B, bdry b 0 ≠ bdry b 1) (havoid : ∀ (b : B) (i : Fin 2), bdry b i ≠ c₀)
    (nextBdry : B ≃ B) (hclosed : ∀ b : B, bdry (nextBdry b) 0 = bdry b 1) :
    TriangularMesh2D V B B where
  coord := coord
  elem b := ![c₀, bdry b 0, bdry b 1]
  elem_injective b := by exact vec3_cone_inj (havoid b 0) (havoid b 1) (hbdry_ne b)
  bdry := bdry
  bdry_ne := hbdry_ne
  conforming u w huw := by
    have hterm : ∀ b : B,
        (∑ r : Fin 3,
          if ({![c₀, bdry b 0, bdry b 1] (r + 1),
              ![c₀, bdry b 0, bdry b 1] (r + 2)} : Finset V) = {u, w} then
            faceNormal2D (fun i ↦ coord (![c₀, bdry b 0, bdry b 1] i)) r else 0) =
        (if ({bdry b 0, bdry b 1} : Finset V) = {u, w} then
          edgeNormal2D (coord (bdry b 0)) (coord (bdry b 1)) else 0) +
        (if ({bdry b 1, c₀} : Finset V) = {u, w} then
          edgeNormal2D (coord (bdry b 1)) (coord c₀) else 0) +
        (if ({c₀, bdry b 0} : Finset V) = {u, w} then
          edgeNormal2D (coord c₀) (coord (bdry b 0)) else 0) := fun b ↦ by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
        vec3_at_two, faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two]
    simp_rw [hterm, Finset.sum_add_distrib]
    by_cases hc : c₀ ∈ ({u, w} : Finset V)
    · have hrhs : (∑ b : B, if ({bdry b 0, bdry b 1} : Finset V) = {u, w} then
          edgeNormal2D (coord (bdry b 0)) (coord (bdry b 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun hp ↦ by
          rcases Finset.mem_insert.mp (hp.symm ▸ hc) with h1 | h2
          · exact havoid b 0 h1.symm
          · exact havoid b 1 (Finset.mem_singleton.mp h2).symm
      rw [hrhs, zero_add]
      obtain ⟨v, hvc, hset⟩ : ∃ v : V, v ≠ c₀ ∧ ({u, w} : Finset V) = {c₀, v} := by
        rcases Finset.mem_insert.mp hc with rfl | hw
        · exact ⟨w, huw.symm, rfl⟩
        · rcases Finset.mem_singleton.mp hw with rfl
          exact ⟨u, huw, Finset.pair_comm u c₀⟩
      have hpair : ∀ x : V, (({c₀, x} : Finset V) = {u, w}) ↔ x = v := fun x ↦ by
        rw [hset]; refine ⟨fun hp ↦ ?_, fun hx ↦ hx ▸ rfl⟩
        rcases Finset.mem_insert.mp (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          with h1 | h2
        · exact absurd h1 hvc
        · exact (Finset.mem_singleton.mp h2).symm
      simp_rw [Finset.pair_comm _ c₀, hpair]
      have hreindex : (∑ b : B, if bdry b 0 = v then
            edgeNormal2D (coord c₀) (coord (bdry b 0)) else 0) =
          ∑ b : B, if bdry b 1 = v then
            edgeNormal2D (coord c₀) (coord (bdry b 1)) else 0 := by
        rw [← Equiv.sum_comp nextBdry]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hclosed b]
      rw [hreindex, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : bdry b 1 = v
      · rw [ite_eq_left hb, ite_eq_left hb, hb, edgeNormal2D_swap (coord c₀) (coord v),
          neg_add_cancel]
      · rw [ite_eq_right hb, ite_eq_right hb, add_zero]
    · have h1 : (∑ b : B, if ({bdry b 1, c₀} : Finset V) = {u, w} then
          edgeNormal2D (coord (bdry b 1)) (coord c₀) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          rw [ite_eq_right]; intro hp
          exact hc (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₀))
      have h2 : (∑ b : B, if ({c₀, bdry b 0} : Finset V) = {u, w} then
          edgeNormal2D (coord c₀) (coord (bdry b 0)) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          rw [ite_eq_right]; intro hp; exact hc (hp ▸ Finset.mem_insert_self c₀ _)
      rw [h1, h2, add_zero, add_zero]

/-- Counterclockwise boundary edges `![0, 1], ![1, 2], ![2, 0]` of the single unit right triangle.
-/
def singleUnitTriangleBdry2D : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![1, 2], ![2, 0]]

/-- Conforming `TriangularMesh2D` consisting of the single unit right triangle `(0, 0), (1, 0),
(0, 1)` and its three outward boundary edges `![0, 1], ![1, 2], ![2, 0]`. -/
noncomputable def singleUnitTriangleMesh2D : TriangularMesh2D (Fin 3) Unit (Fin 3) where
  coord := unitTriangle2D
  elem _ := id
  elem_injective _ := Function.injective_id
  bdry := singleUnitTriangleBdry2D
  bdry_ne b := by fin_cases b <;> decide
  conforming u w _ := by
    rw [Fintype.sum_unique, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : singleUnitTriangleBdry2D 0 0 = 0 ∧ singleUnitTriangleBdry2D 0 1 = 1 := ⟨rfl, rfl⟩
    have h1 : singleUnitTriangleBdry2D 1 0 = 1 ∧ singleUnitTriangleBdry2D 1 1 = 2 := ⟨rfl, rfl⟩
    have h2 : singleUnitTriangleBdry2D 2 0 = 2 ∧ singleUnitTriangleBdry2D 2 1 = 0 := ⟨rfl, rfl⟩
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    simp only [id_eq, Fin.isValue, Fin.reduceAdd,
      faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two]
    abel

/-- The single unit right triangle mesh has area `1 / 2 > 0`. -/
theorem elemArea_singleUnitTriangleMesh2D : singleUnitTriangleMesh2D.elemArea () = 1 / 2 := by
  have hec : singleUnitTriangleMesh2D.elemCoords () = unitTriangle2D := by
    ext i; rw [TriangularMesh2D.elemCoords_apply]; rfl
  rw [TriangularMesh2D.elemArea_def, hec]; exact signedArea2D_unitTriangle2D

/-- Coordinates of the 5-node unit-square mesh on `[0, 1]^2`: the four corners
`0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1, 1)`, `3 ↦ (0, 1)` and the interior center `4 ↦ (1/2, 1/2)`. -/
noncomputable def unitSquareCenterCoord2D : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1 / 2, 1 / 2]]

/-- Counterclockwise boundary edges of `[0, 1]^2`: `![0, 1], ![1, 2], ![2, 3], ![3, 0]`. -/
def unitSquareCenterBdry2D : Fin 4 → Fin 2 → Fin 5 := ![![0, 1], ![1, 2], ![2, 3], ![3, 0]]

/-- Conforming 4-triangle mesh covering `[0, 1]^2` by coning the four boundary segments of the
unit square to the interior center vertex `4 = (1/2, 1/2)`. -/
noncomputable def unitSquareCenterMesh2D : TriangularMesh2D (Fin 5) (Fin 4) (Fin 4) :=
  conedClosedCurveMesh2D unitSquareCenterCoord2D 4 unitSquareCenterBdry2D
    (by intro b; fin_cases b <;> decide) (by intro b i; fin_cases b <;> fin_cases i <;> decide)
    (Equiv.addRight 1) (by intro b; fin_cases b <;> rfl)

@[simp] private theorem unitSquareCenterMesh2D_bdry :
    unitSquareCenterMesh2D.bdry = unitSquareCenterBdry2D := by rfl
@[simp] private theorem unitSquareCenterMesh2D_coord :
    unitSquareCenterMesh2D.coord = unitSquareCenterCoord2D := by rfl
@[simp] private theorem unitSquareCenterMesh2D_elem (b : Fin 4) :
    unitSquareCenterMesh2D.elem b =
      ![4, unitSquareCenterBdry2D b 0, unitSquareCenterBdry2D b 1] := by rfl

/-- Every one of the four triangles in `unitSquareCenterMesh2D` has strictly positive area `1 / 4`.
-/
theorem elemArea_unitSquareCenterMesh2D (e : Fin 4) :
    unitSquareCenterMesh2D.elemArea e = 1 / 4 := by
  rw [TriangularMesh2D.elemArea_def, signedArea2D_def]
  fin_cases e <;>
    (simp only [TriangularMesh2D.elemCoords_apply, unitSquareCenterMesh2D_elem,
       unitSquareCenterMesh2D_coord, unitSquareCenterBdry2D, unitSquareCenterCoord2D,
       Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
       Matrix.cons_val_zero, Matrix.cons_val_one, vec3_at_two, vec4_at_two, vec4_at_three]
     norm_num)

/-- Vertex `4 = (1/2, 1/2)` is a genuine interior node of `unitSquareCenterMesh2D`. -/
theorem isInteriorNode_center_unitSquareCenterMesh2D :
    unitSquareCenterMesh2D.IsInteriorNode 4 := by
  rw [TriangularMesh2D.isInteriorNode_iff, unitSquareCenterMesh2D_bdry]
  intro b; fin_cases b <;> decide

/-- Each of the four radial edges `(4, v)` (`v : Fin 4`) is a genuine interior edge of
`unitSquareCenterMesh2D`. -/
theorem isInteriorEdge_center_unitSquareCenterMesh2D (v : Fin 4) :
    unitSquareCenterMesh2D.IsInteriorEdge 4 v.castSucc := by
  rw [TriangularMesh2D.isInteriorEdge_iff, unitSquareCenterMesh2D_bdry]
  intro b; fin_cases v <;> fin_cases b <;> decide

/-- Boundary edge `(0, 1)` is NOT an interior edge of `unitSquareCenterMesh2D`. -/
theorem not_isInteriorEdge_bdry_unitSquareCenterMesh2D :
    ¬ unitSquareCenterMesh2D.IsInteriorEdge 0 1 := by
  rw [TriangularMesh2D.isInteriorEdge_iff, unitSquareCenterMesh2D_bdry]; push Not; exact ⟨0, rfl⟩

/-- **Unit-Square Total Dual-Volume Verification**: the sum of the nodal median-dual areas across
all five vertices of `unitSquareCenterMesh2D` equals `1`, the exact area of `[0, 1]^2`. -/
theorem sum_dualVolumeEdge_unitSquareCenterMesh2D :
    ∑ j : Fin 5, unitSquareCenterMesh2D.dualVolumeEdge j = 1 := by
  rw [unitSquareCenterMesh2D.sum_dualVolumeEdge_eq_totalArea, Fin.sum_univ_four]
  simp only [elemArea_unitSquareCenterMesh2D]; norm_num

/-- At the interior center vertex `4 = (1/2, 1/2)` of `unitSquareCenterMesh2D`, the nodal
median-dual area equals `1 / 3 > 0`. -/
theorem dualVolumeEdge_center_unitSquareCenterMesh2D :
    unitSquareCenterMesh2D.dualVolumeEdge 4 = 1 / 3 := by
  rw [unitSquareCenterMesh2D.dualVolumeEdge_eq_elm, TriangularMesh2D.dualVolumeElm_def]
  have hinner : ∀ b : Fin 4,
      (∑ a : Fin 3,
        if unitSquareCenterMesh2D.elem b a = 4 then unitSquareCenterMesh2D.elemArea b else 0) =
      1 / 4 := fun b ↦ by
    rw [elemArea_unitSquareCenterMesh2D, Fin.sum_univ_three]
    have h0 : unitSquareCenterMesh2D.elem b 0 = 4 := rfl
    have h1 : unitSquareCenterMesh2D.elem b 1 ≠ 4 := by
      change unitSquareCenterBdry2D b 0 ≠ 4; fin_cases b <;> decide
    have h2 : unitSquareCenterMesh2D.elem b 2 ≠ 4 := by
      change unitSquareCenterBdry2D b 1 ≠ 4; fin_cases b <;> decide
    rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2]; norm_num
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- At the corner vertex `0 = (0, 0)` of `unitSquareCenterMesh2D`, the nodal median-dual area
equals `1 / 6 > 0`. -/
theorem dualVolumeEdge_corner_unitSquareCenterMesh2D :
    unitSquareCenterMesh2D.dualVolumeEdge 0 = 1 / 6 := by
  rw [unitSquareCenterMesh2D.dualVolumeEdge_eq_elm, TriangularMesh2D.dualVolumeElm_def]
  simp only [elemArea_unitSquareCenterMesh2D, unitSquareCenterMesh2D_elem]
  have heq : ∀ (e : Fin 4) (a : Fin 3),
      (if ![4, unitSquareCenterBdry2D e 0, unitSquareCenterBdry2D e 1] a = (0 : Fin 5) then
        (1 / 4 : ℝ) else 0) =
        if (e = 0 ∧ a = 1) ∨ (e = 3 ∧ a = 2) then (1 / 4 : ℝ) else 0 := by
    intro e a; congr 1; exact propext (by fin_cases e <;> fin_cases a <;> decide)
  simp only [heq, Fin.sum_univ_four, Fin.sum_univ_three]; norm_num

/-- **Joint Intended-Domain Non-Vacuity on `unitSquareCenterMesh2D`**: witnesses interior-edge
reduction on `(4, 0)`, non-vanishing boundary correction on `(0, 1)`, and exact interior affine
flux balance at node `4` (`div x = 2`, yielding `2 / 3 > 0`). -/
theorem unitSquareCenterMesh2D_nonvacuity :
    unitSquareCenterMesh2D.lumpedNormalTrad 4 0 = unitSquareCenterMesh2D.lumpedNormalInt 4 0 ∧
      (unitSquareCenterMesh2D.lumpedNormalTrad 0 1 = unitSquareCenterMesh2D.lumpedNormalEff 0 1 ∧
        unitSquareCenterMesh2D.lumpedNormalBoundary 0 1 ≠ 0) ∧
      (∑ k : Fin 5,
          ⟪((2 : ℝ)⁻¹) • (unitSquareCenterMesh2D.coord 4 + unitSquareCenterMesh2D.coord k),
            unitSquareCenterMesh2D.lumpedNormalTrad 4 k⟫ = 2 / 3) := by
  refine ⟨unitSquareCenterMesh2D.lumpedNormalTrad_eq_int_of_interior (by decide)
    (isInteriorEdge_center_unitSquareCenterMesh2D 0), ⟨?_, ?_⟩, ?_⟩
  · exact unitSquareCenterMesh2D.lumpedNormalTrad_eq_eff (by decide)
  · intro hzero
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    rw [TriangularMesh2D.lumpedNormalBoundary_def] at hc1
    have hiff : ∀ b : Fin 4,
        (({unitSquareCenterMesh2D.bdry b 0, unitSquareCenterMesh2D.bdry b 1} : Finset (Fin 5)) =
          {0, 1}) ↔ b = 0 := by intro b; rw [unitSquareCenterMesh2D_bdry]; fin_cases b <;> decide
    simp_rw [hiff] at hc1
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 4), ite_eq_left (Finset.mem_univ _),
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, TriangularMesh2D.bdryNormal_def,
      edgeNormal2D_apply_one, unitSquareCenterMesh2D_bdry, unitSquareCenterMesh2D_coord] at hc1
    change (6 : ℝ)⁻¹ * (unitSquareCenterCoord2D 0 0 - unitSquareCenterCoord2D 1 0) = 0 at hc1
    simp only [unitSquareCenterCoord2D, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hc1; norm_num at hc1
  · have hflux := unitSquareCenterMesh2D.midpointFluxBalance_affine_eq_trace_mul_dualVolume
      0 LinearMap.id isInteriorNode_center_unitSquareCenterMesh2D
    simp only [zero_add, LinearMap.id_apply, trace_id_fin2,
      dualVolumeEdge_center_unitSquareCenterMesh2D] at hflux; linarith

end ConcreteMeshes2D

/-! ### 4. Concrete Non-Degenerate 3D Conforming Meshes & Unit-Cube Verification -/

section ConcreteMeshes3D

private lemma trace_id_fin3 :
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 +
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 +
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 3 := by
  simp [EuclideanSpace.single]; norm_num
private lemma vec4_cone_inj {V : Type*} {c₀ : V} {f : Fin 3 → V}
    (hf : Function.Injective f) (havoid : ∀ i : Fin 3, f i ≠ c₀) :
    Function.Injective ![c₀, f 0, f 1, f 2] := by
  intro i j hij
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (hf h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (hf h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (hf h) (by decide)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec4_at_two, vec4_at_three, Fin.isValue] at hij ⊢
  all_goals first
    | exact absurd hij (havoid 0) | exact absurd hij.symm (havoid 0)
    | exact absurd hij (havoid 1) | exact absurd hij.symm (havoid 1)
    | exact absurd hij (havoid 2) | exact absurd hij.symm (havoid 2)
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h12 | exact absurd hij.symm h12

/-- General coned closed-surface constructor for 3D tetrahedral meshes: suppose `bdry : B → Fin 3 →
V` is a closed triangulated boundary surface avoiding an interior apex `c₀ : V` (`bdry b i ≠ c₀`),
each boundary triangle has three distinct vertices (`bdry_injective`), and the directed cyclic
boundary edges `B × Fin 3` admit a bijection `oppEdge : (B × Fin 3) ≃ (B × Fin 3)` reversing
endpoints (`(bdry b' i', bdry b' (i' + 1)) = (bdry b (i + 1), bdry b i)`). Then coning every
boundary triangle `b : B` to `c₀` via `elem b := ![c₀, bdry b 0, bdry b 1, bdry b 2]` automatically
satisfies `TetrahedralMesh3D.conforming`. -/
noncomputable def conedClosedSurfaceMesh3D {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V]
    (coord : V → EuclideanSpace ℝ (Fin 3)) (c₀ : V) (bdry : B → Fin 3 → V)
    (hbdry_inj : ∀ b : B, Function.Injective (bdry b))
    (havoid : ∀ (b : B) (i : Fin 3), bdry b i ≠ c₀) (oppEdge : (B × Fin 3) ≃ (B × Fin 3))
    (hopp_rev : ∀ p : B × Fin 3,
      bdry (oppEdge p).1 (oppEdge p).2 = bdry p.1 (p.2 + 1) ∧
      bdry (oppEdge p).1 ((oppEdge p).2 + 1) = bdry p.1 p.2) :
    TetrahedralMesh3D V B B where
  coord := coord
  elem b := ![c₀, bdry b 0, bdry b 1, bdry b 2]
  elem_injective b := by exact vec4_cone_inj (hbdry_inj b) (havoid b)
  bdry := bdry
  bdry_injective := hbdry_inj
  conforming F _ := by
    have himg : ∀ b : B,
        (oppositeFaceIndices3D 0).image ![c₀, bdry b 0, bdry b 1, bdry b 2] =
          {bdry b 0, bdry b 1, bdry b 2} ∧
        (oppositeFaceIndices3D 1).image ![c₀, bdry b 0, bdry b 1, bdry b 2] =
          {c₀, bdry b 1, bdry b 2} ∧
        (oppositeFaceIndices3D 2).image ![c₀, bdry b 0, bdry b 1, bdry b 2] =
          {c₀, bdry b 0, bdry b 2} ∧
        (oppositeFaceIndices3D 3).image ![c₀, bdry b 0, bdry b 1, bdry b 2] =
          {c₀, bdry b 0, bdry b 1} := fun b ↦
      ⟨by rw [show oppositeFaceIndices3D (0 : Fin 4) = {1, 2, 3} by decide]; simp,
       by rw [show oppositeFaceIndices3D (1 : Fin 4) = {0, 2, 3} by decide]; simp,
       by rw [show oppositeFaceIndices3D (2 : Fin 4) = {0, 1, 3} by decide]; simp,
       by rw [show oppositeFaceIndices3D (3 : Fin 4) = {0, 1, 2} by decide]; simp⟩
    have hterm : ∀ b : B,
        (∑ i : Fin 4,
          if (oppositeFaceIndices3D i).image ![c₀, bdry b 0, bdry b 1, bdry b 2] = F then
            faceNormal3D (fun a ↦ coord (![c₀, bdry b 0, bdry b 1, bdry b 2] a)) i else 0) =
        (if ({bdry b 0, bdry b 1, bdry b 2} : Finset V) = F then
          triNormal3D (coord (bdry b 0)) (coord (bdry b 1)) (coord (bdry b 2)) else 0) +
        (∑ j : Fin 3,
          if ({c₀, bdry b j, bdry b (j + 1)} : Finset V) = F then
            triNormal3D (coord c₀) (coord (bdry b (j + 1))) (coord (bdry b j)) else 0) := fun b ↦ by
      rw [Fin.sum_univ_four, Fin.sum_univ_three, (himg b).1, (himg b).2.1, (himg b).2.2.1,
        (himg b).2.2.2]
      simp only [Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
        vec4_at_two, vec4_at_three, faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two,
        faceNormal3D_three]
      rw [show ({c₀, bdry b 2, bdry b 0} : Finset V) = {c₀, bdry b 0, bdry b 2} by
        ext x; simp [or_comm]]; abel
    simp_rw [hterm, Finset.sum_add_distrib]
    by_cases hc : c₀ ∈ F
    · have hrhs : (∑ b : B, if ({bdry b 0, bdry b 1, bdry b 2} : Finset V) = F then
          triNormal3D (coord (bdry b 0)) (coord (bdry b 1)) (coord (bdry b 2)) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun hp ↦ by
          have hm : c₀ ∈ ({bdry b 0, bdry b 1, bdry b 2} : Finset V) := hp.symm ▸ hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h0 | h1 | h2
          · exact havoid b 0 h0.symm
          · exact havoid b 1 h1.symm
          · exact havoid b 2 h2.symm
      rw [hrhs, zero_add]
      let g : B × Fin 3 → EuclideanSpace ℝ (Fin 3) := fun p ↦
        if ({c₀, bdry p.1 p.2, bdry p.1 (p.2 + 1)} : Finset V) = F then
          triNormal3D (coord c₀) (coord (bdry p.1 (p.2 + 1))) (coord (bdry p.1 p.2)) else 0
      change ∑ b : B, ∑ j : Fin 3, g (b, j) = 0; rw [← Fintype.sum_prod_type']
      have hneg : ∀ p : B × Fin 3, g (oppEdge p) = -g p := fun p ↦ by
        obtain ⟨hr1, hr2⟩ := hopp_rev p
        have hset : ({c₀, bdry (oppEdge p).1 (oppEdge p).2,
            bdry (oppEdge p).1 ((oppEdge p).2 + 1)} : Finset V) =
            {c₀, bdry p.1 p.2, bdry p.1 (p.2 + 1)} := by rw [hr1, hr2]; ext x; simp [or_comm]
        dsimp only [g]
        by_cases hp : ({c₀, bdry p.1 p.2, bdry p.1 (p.2 + 1)} : Finset V) = F
        · rw [ite_eq_left (hset.trans hp), ite_eq_left hp, hr1, hr2, triNormal3D_swap_snd]
        · rw [ite_eq_right (hset.symm ▸ hp), ite_eq_right hp, neg_zero]
      have hsum_eq : ∑ p : B × Fin 3, g p = -∑ p : B × Fin 3, g p :=
        (Equiv.sum_comp oppEdge g).symm.trans
          ((Finset.sum_congr rfl fun p _ ↦ hneg p).trans (Finset.sum_neg_distrib (f := g)))
      ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hsum_eq
      simp only [PiLp.neg_apply, PiLp.zero_apply] at hk ⊢; linarith
    · have hzero : (∑ b : B, ∑ j : Fin 3,
          if ({c₀, bdry b j, bdry b (j + 1)} : Finset V) = F then
            triNormal3D (coord c₀) (coord (bdry b (j + 1))) (coord (bdry b j)) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [ite_eq_right]; intro hp; exact hc (hp ▸ Finset.mem_insert_self c₀ _)
      rw [hzero, add_zero]

/-- Outward-oriented boundary faces of the single unit right tetrahedron
`(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)`:
`![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]`. -/
def singleUnitTetrahedronBdry3D : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]]

/-- Conforming `TetrahedralMesh3D` consisting of the single unit right tetrahedron
`(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)` and its four outward boundary faces. -/
noncomputable def singleUnitTetrahedronMesh3D : TetrahedralMesh3D (Fin 4) Unit (Fin 4) where
  coord := unitTetrahedron3D
  elem _ := id
  elem_injective _ := Function.injective_id
  bdry := singleUnitTetrahedronBdry3D
  bdry_injective b := by intro i j hij; revert b i j hij; decide
  conforming F _ := by
    rw [Fintype.sum_unique, Fin.sum_univ_four, Fin.sum_univ_four,
      show (oppositeFaceIndices3D (0 : Fin 4)).image id = {1, 2, 3} by decide,
      show (oppositeFaceIndices3D (1 : Fin 4)).image id = {0, 2, 3} by decide,
      show (oppositeFaceIndices3D (2 : Fin 4)).image id = {0, 1, 3} by decide,
      show (oppositeFaceIndices3D (3 : Fin 4)).image id = {0, 1, 2} by decide,
      show ({singleUnitTetrahedronBdry3D 0 0, singleUnitTetrahedronBdry3D 0 1,
        singleUnitTetrahedronBdry3D 0 2} : Finset (Fin 4)) = {1, 2, 3} by decide,
      show ({singleUnitTetrahedronBdry3D 1 0, singleUnitTetrahedronBdry3D 1 1,
        singleUnitTetrahedronBdry3D 1 2} : Finset (Fin 4)) = {0, 2, 3} by decide,
      show ({singleUnitTetrahedronBdry3D 2 0, singleUnitTetrahedronBdry3D 2 1,
        singleUnitTetrahedronBdry3D 2 2} : Finset (Fin 4)) = {0, 1, 3} by decide,
      show ({singleUnitTetrahedronBdry3D 3 0, singleUnitTetrahedronBdry3D 3 1,
        singleUnitTetrahedronBdry3D 3 2} : Finset (Fin 4)) = {0, 1, 2} by decide]
    simp only [faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two, faceNormal3D_three]
    rfl

/-- The single unit right tetrahedron mesh has volume `1 / 6 > 0`. -/
theorem elemVolume_singleUnitTetrahedronMesh3D :
    singleUnitTetrahedronMesh3D.elemVolume () = 1 / 6 := by
  have hec : singleUnitTetrahedronMesh3D.elemCoords () = unitTetrahedron3D := by
    ext i; rw [TetrahedralMesh3D.elemCoords_apply]; rfl
  rw [TetrahedralMesh3D.elemVolume_def, hec]; exact signedVolume3D_unitTetrahedron3D

/-- Coordinates of the 9-node unit-cube mesh on `[0, 1]^3`: the eight corners
`0..3` on `z = 0`, `4..7` on `z = 1`, and the interior cube center `8 ↦ (1/2, 1/2, 1/2)`. -/
noncomputable def unitCubeCenterCoord3D : Fin 9 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 1, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 0, 1],
    WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![0, 1, 1], WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]]

/-- Twelve outward-oriented boundary triangles triangulating the six square faces of `[0, 1]^3`
(two triangles per square face, oriented so `triNormal3D` points away from `(1/2, 1/2, 1/2)` and
every undirected boundary edge is traversed once in each direction). -/
def unitCubeCenterBdry3D : Fin 12 → Fin 3 → Fin 9 :=
  ![![0, 3, 2], ![0, 2, 1], ![4, 5, 6], ![4, 6, 7],
    ![0, 1, 5], ![0, 5, 4], ![3, 7, 6], ![3, 6, 2],
    ![0, 4, 7], ![0, 7, 3], ![1, 2, 6], ![1, 6, 5]]

/-- Opposite-half-edge involution on the `12 × 3 = 36` directed boundary edges of
`unitCubeCenterBdry3D`, pairing each directed edge `(u → w)` with the unique boundary half-edge
traversing `(w → u)`. -/
def unitCubeOppEdgeMap (p : Fin 12 × Fin 3) : Fin 12 × Fin 3 :=
  ![![(9, 2), (7, 2), (1, 0)], ![(0, 2), (10, 0), (4, 0)],
    ![(5, 1), (11, 1), (3, 0)], ![(2, 2), (6, 1), (8, 1)],
    ![(1, 2), (11, 2), (5, 0)], ![(4, 2), (2, 0), (8, 0)],
    ![(9, 1), (3, 1), (7, 0)], ![(6, 2), (10, 1), (0, 1)],
    ![(5, 2), (3, 2), (9, 0)], ![(8, 2), (6, 0), (0, 0)],
    ![(1, 1), (7, 1), (11, 0)], ![(10, 2), (2, 1), (4, 1)]] p.1 p.2

/-- `unitCubeOppEdgeMap` is an involution on `Fin 12 × Fin 3`. -/
theorem unitCubeOppEdgeMap_involutive : Function.Involutive unitCubeOppEdgeMap := by
  intro p; rcases p with ⟨b, i⟩; revert b i; decide

/-- Permutation on `Fin 12 × Fin 3` induced by `unitCubeOppEdgeMap`. -/
def unitCubeOppEdgeEquiv : (Fin 12 × Fin 3) ≃ (Fin 12 × Fin 3) :=
  unitCubeOppEdgeMap_involutive.toPerm

/-- Conforming 12-tetrahedron mesh covering `[0, 1]^3` by coning the 12 outward boundary triangles
of the unit cube to the interior center vertex `8 = (1/2, 1/2, 1/2)`. -/
noncomputable def unitCubeCenterMesh3D : TetrahedralMesh3D (Fin 9) (Fin 12) (Fin 12) :=
  conedClosedSurfaceMesh3D unitCubeCenterCoord3D 8 unitCubeCenterBdry3D
    (by intro b i j hij; revert b i j hij; decide) (by intro b i; revert b i; decide)
    unitCubeOppEdgeEquiv
    (by rintro ⟨b, i⟩; change
          unitCubeCenterBdry3D (unitCubeOppEdgeMap (b, i)).1 (unitCubeOppEdgeMap (b, i)).2 =
            unitCubeCenterBdry3D b (i + 1) ∧
          unitCubeCenterBdry3D (unitCubeOppEdgeMap (b, i)).1 ((unitCubeOppEdgeMap (b, i)).2 + 1) =
            unitCubeCenterBdry3D b i
        revert b i; decide)

@[simp] private theorem unitCubeCenterMesh3D_bdry :
    unitCubeCenterMesh3D.bdry = unitCubeCenterBdry3D := by rfl
@[simp] private theorem unitCubeCenterMesh3D_coord :
    unitCubeCenterMesh3D.coord = unitCubeCenterCoord3D := by rfl
@[simp] private theorem unitCubeCenterMesh3D_elem (b : Fin 12) :
    unitCubeCenterMesh3D.elem b =
      ![8, unitCubeCenterBdry3D b 0, unitCubeCenterBdry3D b 1, unitCubeCenterBdry3D b 2] := by rfl
private lemma unitCubeCenterCoord3D_apply (v : Fin 9) (c : Fin 3) :
    unitCubeCenterCoord3D v c =
      (![![(0 : ℝ), 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1],
         ![1, 0, 1], ![1, 1, 1], ![0, 1, 1], ![1 / 2, 1 / 2, 1 / 2]] v c) := by
  fin_cases v <;> rfl

/-- Every one of the twelve tetrahedra in `unitCubeCenterMesh3D` has strictly positive volume
`1 / 12`. -/
theorem elemVolume_unitCubeCenterMesh3D (e : Fin 12) :
    unitCubeCenterMesh3D.elemVolume e = 1 / 12 := by
  rw [TetrahedralMesh3D.elemVolume_def, signedVolume3D_eq_sixth_triple]
  simp only [TetrahedralMesh3D.elemCoords_apply, unitCubeCenterMesh3D_coord,
    unitCubeCenterCoord3D_apply, unitCubeCenterMesh3D_elem, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec4_at_two, vec4_at_three, Fin.isValue]
  fin_cases e <;>
    (simp only [unitCubeCenterBdry3D, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
       Matrix.cons_val_zero, Matrix.cons_val_one, vec3_at_two]
     norm_num)

/-- Vertex `8 = (1/2, 1/2, 1/2)` is a genuine interior node of `unitCubeCenterMesh3D`. -/
theorem isInteriorNode_center_unitCubeCenterMesh3D :
    unitCubeCenterMesh3D.IsInteriorNode 8 := by
  rw [TetrahedralMesh3D.isInteriorNode_iff]
  intro b; rw [TetrahedralMesh3D.mem_bdryVerts_iff, unitCubeCenterMesh3D_bdry]
  revert b; decide

/-- Each of the eight radial edges `(8, v)` (`v : Fin 8`) is a genuine interior edge of
`unitCubeCenterMesh3D`. -/
theorem isInteriorEdge_center_unitCubeCenterMesh3D (v : Fin 8) :
    unitCubeCenterMesh3D.IsInteriorEdge 8 v.castSucc := by
  rw [TetrahedralMesh3D.isInteriorEdge_iff]
  intro b hsub
  exact (TetrahedralMesh3D.isInteriorNode_iff unitCubeCenterMesh3D 8).mp
    isInteriorNode_center_unitCubeCenterMesh3D b (hsub (Finset.mem_insert_self 8 _))

/-- Boundary edge `(0, 1)` is NOT an interior edge of `unitCubeCenterMesh3D` (it lies on boundary
triangles `1` and `4`). -/
theorem not_isInteriorEdge_bdry_unitCubeCenterMesh3D :
    ¬ unitCubeCenterMesh3D.IsInteriorEdge 0 1 := by
  rw [TetrahedralMesh3D.isInteriorEdge_iff]; push Not
  refine ⟨1, ?_⟩; rw [TetrahedralMesh3D.bdryVerts_def, unitCubeCenterMesh3D_bdry]; decide

/-- **Unit-Cube Total Dual-Volume Verification**: the sum of the nodal median-dual volumes across
all nine vertices of `unitCubeCenterMesh3D` equals `1`, the exact volume of `[0, 1]^3`. -/
theorem sum_dualVolumeEdge_unitCubeCenterMesh3D :
    ∑ j : Fin 9, unitCubeCenterMesh3D.dualVolumeEdge j = 1 := by
  rw [unitCubeCenterMesh3D.sum_dualVolumeEdge_eq_totalVolume]
  simp only [elemVolume_unitCubeCenterMesh3D, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; norm_num

/-- At the interior cube center `8 = (1/2, 1/2, 1/2)` of `unitCubeCenterMesh3D`, the nodal
median-dual volume equals `1 / 4 > 0` (`12` incident tetrahedra of volume `1 / 12` scaled by
`1 / 4`). -/
theorem dualVolumeEdge_center_unitCubeCenterMesh3D :
    unitCubeCenterMesh3D.dualVolumeEdge 8 = 1 / 4 := by
  rw [unitCubeCenterMesh3D.dualVolumeEdge_eq_elm, TetrahedralMesh3D.dualVolumeElm_def]
  have hinner : ∀ e : Fin 12,
      (∑ a : Fin 4,
        if unitCubeCenterMesh3D.elem e a = 8 then unitCubeCenterMesh3D.elemVolume e else 0) =
      1 / 12 := fun e ↦ by
    rw [elemVolume_unitCubeCenterMesh3D, Fin.sum_univ_four]
    have h0 : unitCubeCenterMesh3D.elem e 0 = 8 := rfl
    have h1 : unitCubeCenterMesh3D.elem e 1 ≠ 8 := by
      change unitCubeCenterBdry3D e 0 ≠ 8; revert e; decide
    have h2 : unitCubeCenterMesh3D.elem e 2 ≠ 8 := by
      change unitCubeCenterBdry3D e 1 ≠ 8; revert e; decide
    have h3 : unitCubeCenterMesh3D.elem e 3 ≠ 8 := by
      change unitCubeCenterBdry3D e 2 ≠ 8; revert e; decide
    rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; norm_num
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- **Joint Intended-Domain Non-Vacuity on `unitCubeCenterMesh3D`**: witnesses interior-edge
reduction on `(8, 0)`, non-vanishing `1/12` boundary correction on `(0, 1)`, and exact interior
affine flux balance at node `8` (`div x = 3`, yielding `3 / 4 > 0`). -/
theorem unitCubeCenterMesh3D_nonvacuity :
    unitCubeCenterMesh3D.lumpedNormalTrad 8 0 = unitCubeCenterMesh3D.lumpedNormalInt 8 0 ∧
      (unitCubeCenterMesh3D.lumpedNormalTrad 0 1 = unitCubeCenterMesh3D.lumpedNormalEff 0 1 ∧
        unitCubeCenterMesh3D.lumpedNormalBoundary 0 1 ≠ 0) ∧
      (∑ k : Fin 9,
          ⟪((2 : ℝ)⁻¹) • (unitCubeCenterMesh3D.coord 8 + unitCubeCenterMesh3D.coord k),
            unitCubeCenterMesh3D.lumpedNormalTrad 8 k⟫ = 3 / 4) := by
  refine ⟨unitCubeCenterMesh3D.lumpedNormalTrad_eq_int_of_interior (by decide)
    (isInteriorEdge_center_unitCubeCenterMesh3D 0), ⟨?_, ?_⟩, ?_⟩
  · exact unitCubeCenterMesh3D.lumpedNormalTrad_eq_eff (by decide)
  · intro hzero
    have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hzero
    rw [TetrahedralMesh3D.lumpedNormalBoundary_def] at hc2
    have hiff : ∀ b : Fin 12,
        (({(0 : Fin 9), 1} : Finset (Fin 9)) ⊆ unitCubeCenterMesh3D.bdryVerts b) ↔
          (b = 1 ∨ b = 4) := by
      intro b; rw [TetrahedralMesh3D.bdryVerts_def, unitCubeCenterMesh3D_bdry]; revert b; decide
    simp_rw [hiff] at hc2
    have hsum : (∑ b : Fin 12, if b = 1 ∨ b = 4 then unitCubeCenterMesh3D.bdryNormal b else 0) =
        unitCubeCenterMesh3D.bdryNormal 1 + unitCubeCenterMesh3D.bdryNormal 4 := by
      trans ∑ b ∈ ({1, 4} : Finset (Fin 12)), unitCubeCenterMesh3D.bdryNormal b
      · rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; decide
      · simp
    rw [hsum, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul,
      TetrahedralMesh3D.bdryNormal_def, TetrahedralMesh3D.bdryNormal_def, triNormal3D_apply_two,
      triNormal3D_apply_two, unitCubeCenterMesh3D_bdry, unitCubeCenterMesh3D_coord] at hc2
    have hb : unitCubeCenterBdry3D 1 0 = 0 ∧ unitCubeCenterBdry3D 1 1 = 2 ∧
        unitCubeCenterBdry3D 1 2 = 1 ∧ unitCubeCenterBdry3D 4 0 = 0 ∧
        unitCubeCenterBdry3D 4 1 = 1 ∧ unitCubeCenterBdry3D 4 2 = 5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2] at hc2
    simp only [unitCubeCenterCoord3D_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hc2; norm_num at hc2
  · have hflux := unitCubeCenterMesh3D.midpointFluxBalance_affine_eq_trace_mul_dualVolume
      0 LinearMap.id isInteriorNode_center_unitCubeCenterMesh3D
    simp only [zero_add, LinearMap.id_apply, trace_id_fin3,
      dualVolumeEdge_center_unitCubeCenterMesh3D] at hflux; linarith

end ConcreteMeshes3D

end Papers.arxiv_2502_00778
