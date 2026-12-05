module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lehavi, Brian Osserman, "A polynomial
   formula for the perspective four points problem", arXiv:2501.13058v2,
   https://arxiv.org/abs/2501.13058, DOI: https://doi.org/10.1007/s11263-025-02660-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Perspective Four-Point Problem: Coordinates, Invariance, and Incidence Equations

This module formalizes Section 4 (`\S\ref{s:first-equations}`) of David Lehavi and Brian
Osserman, *A polynomial formula for the perspective four points problem* (`arXiv:2501.13058v2`):

* **Cyclic indexing on `Fin 3`** (`cyclicNext`, `cyclicPrev`) and the orientation-free 3D
  squared distance coordinates `(a₀, a₁, a₂, c₀, c₁, c₂)` (`ptsDists`) together with their
  invariance under simultaneous rigid transformations (affine isometries of `ℝ³`).
* **Projective line configuration space** `IsNonOrthogonalLines` on
  `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` (`U₀` in the paper) of quadruples `(L₀, L₁, L₂, L₃)` with
  none of `Lᵢ` orthogonal to `L₃`, and the projective coordinate map `linesDists` computing
  `(b₀, b₁, b₂, d₀, d₁, d₂)` independently of nonzero representatives and invariantly under
  simultaneous orthogonal transformations, together with the canvas-point forms `canvasB` and
  `canvasD`.
* **Normalized rotated-canvas coordinates**: existence of a linear isometry sending `L₃` to
  the optical axis `(0, 0, 1)`, yielding canvas points `pᵢ` on the `z = 1` plane with
  `p₃ = (0, 0, 1)`, `⟪pᵢ, p₃⟫ = 1`, `bᵢ = ⟪pᵢ, pᵢ⟫`, and `dᵢ = ⟪pⱼ, pₖ⟫`, and the invariant
  ray representation (`invariant_rotated_ray_eq`).
* **Tetrahedron rigidity** (`tetrahedron_determined_up_to_rigid`): any (possibly degenerate)
  quadruple of points in `ℝ³` is uniquely determined up to rigid transformation by its pairwise
  distances.
* **Incidence equations** (`SatisfiesIncidence`, `rotated_depths_satisfiesIncidence`,
  `exists_depths_satisfiesIncidence`, `satisfiesIncidence_iff_dist_sq_eq`,
  `satisfiesIncidence_iff_rotated_dist_sq_eq`): characterization of the six quadratic incidence
  equations `\eqref{e:incidence}` relating `(a, c, b, d)` and the rotated-canvas `z`-depths.
* **Original-canvas depth rescaling** (`originalCanvasDepth`, `originalCanvasDepth_spec`,
  `rotated_depth_sign_eq`, `exists_oriented_rotation_opticalAxis`): conversion from
  rotated-canvas `z`-depths to `z`-depths on the original `z = 1` canvas (justifying Steps 4
  and 6 of the algorithm in `\S\ref{s:algorithm}`).
* **Cayley--Menger determinants** (`cayleyMengerMatrix`, `planarCayleyMengerMatrix`,
  `cayleyMengerMatrix_simplex_eq`, `cayleyMengerDet_simplex_eq`, `cayleyMengerDet_nonneg`,
  `cayleyMengerDet_eq_zero_of_isOnCanvas`, `planarCayleyMengerDet_eq_zero`): the `5 × 5`
  Cayley--Menger matrix for four 3D points (bridged to `Affine.Simplex.cayleyMengerMatrix`),
  its nonnegativity for arbitrary possibly degenerate quadruples, and vanishing of the coplanar
  Cayley--Menger determinant for `z = 1` canvas points.

## Main declarations

* `cyclicNext`, `cyclicPrev`, `Euc3`, `opticalAxis`, `IsOnCanvas`, `ptsDists`,
  `ptsDists_map_affineIsometryEquiv`, `IsNonOrthogonalLines`, `linesDists`, `canvasB`,
  `canvasD`, `linesDists_mapLine`, `tetrahedron_determined_up_to_rigid`,
  `SatisfiesIncidence`, `rotated_depths_satisfiesIncidence`, `exists_depths_satisfiesIncidence`,
  `satisfiesIncidence_iff_dist_sq_eq`, `satisfiesIncidence_iff_rotated_dist_sq_eq`,
  `originalCanvasDepth`, `originalCanvasDepth_spec`, `rotated_depth_sign_eq`,
  `exists_oriented_rotation_opticalAxis`, `invariant_rotated_ray_eq`, `cayleyMengerMatrix`,
  `planarCayleyMengerMatrix`, `cayleyMengerMatrix_simplex_eq`, `cayleyMengerDet_simplex_eq`,
  `cayleyMengerDet_nonneg`, `cayleyMengerDet_eq_zero_of_isOnCanvas`,
  `planarCayleyMengerDet_eq_zero`, `mem_range_ptsDists_iff` (all in
  `Papers.arxiv_2501_13058`).

## Source correspondence

* `four_point_correspondence.tex`
  (Section `\label{s:first-equations}`):
  - Proposition `\label{prp:tetrahedron}`: `tetrahedron_determined_up_to_rigid`,
    `tetrahedron_determined_up_to_rigid_of_dist_sq_eq`.
  - Maps `\eqref{eq:pts-dists}` and `\eqref{eq:lines-dists}`: `ptsDists`, `linesDists`.
  - Proposition `\label{prp:equations}` and `\eqref{e:incidence}`: `SatisfiesIncidence`,
    `rotated_depths_satisfiesIncidence`, `exists_depths_satisfiesIncidence`,
    `satisfiesIncidence_iff_dist_sq_eq`, `satisfiesIncidence_iff_rotated_dist_sq_eq`.
  - Proposition `\label{prp:z-transform}`: `originalCanvasDepth`, `originalCanvasDepth_spec`,
    `rotated_depth_sign_eq`, `exists_oriented_rotation_opticalAxis`.
  - Remark `\label{rmr:cayley-menger}` and `\eqref{planarCM}`: `cayleyMengerMatrix`,
    `planarCayleyMengerMatrix`, `cayleyMengerMatrix_simplex_eq`, `cayleyMengerDet_simplex_eq`,
    `cayleyMengerDet_nonneg`, `cayleyMengerDet_eq_zero_of_isOnCanvas`,
    `planarCayleyMengerDet_eq_zero`, `mem_range_ptsDists_iff`.
  - Remark `\label{r:nonalgebraic}`: `invariant_rotated_ray_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### 1. Ambient space, optical axis, and cyclic indexing -/

/-- Three-dimensional Euclidean space `ℝ³` with the standard inner product. -/
abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-- The standard optical axis vector `(0, 0, 1) ∈ ℝ³`. -/
noncomputable def opticalAxis : Euc3 := EuclideanSpace.single 2 1

/-- Definitional unfolding of `opticalAxis`. -/
theorem opticalAxis_def : opticalAxis = EuclideanSpace.single 2 1 := rfl

@[simp, grind =]
theorem opticalAxis_apply (k : Fin 3) : opticalAxis k = if k = 2 then 1 else 0 := by
  fin_cases k <;> simp [opticalAxis]

@[simp, grind =]
theorem norm_opticalAxis : ‖opticalAxis‖ = 1 := by
  rw [opticalAxis_def, EuclideanSpace.norm_eq]
  simp

/-- The optical axis vector has unit inner product with itself. -/
@[grind =]
theorem inner_opticalAxis_self : ⟪opticalAxis, opticalAxis⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_opticalAxis, one_pow]

@[simp]
theorem opticalAxis_ne_zero : opticalAxis ≠ 0 := by
  intro h
  have := norm_opticalAxis
  rw [h, norm_zero] at this
  norm_num at this

@[simp, grind =]
theorem inner_opticalAxis_right (v : Euc3) : ⟪v, opticalAxis⟫ = v 2 := by
  rw [opticalAxis_def, EuclideanSpace.inner_single_right]
  simp

@[simp, grind =]
theorem inner_opticalAxis_left (v : Euc3) : ⟪opticalAxis, v⟫ = v 2 := by
  rw [real_inner_comm, inner_opticalAxis_right]

/-- A point `p ∈ ℝ³` lies on the standard camera canvas `z = 1`. -/
def IsOnCanvas (p : Euc3) : Prop := p 2 = 1

/-- Definitional unfolding of `IsOnCanvas`. -/
theorem isOnCanvas_def (p : Euc3) : IsOnCanvas p ↔ p 2 = 1 := Iff.rfl

@[simp]
theorem isOnCanvas_opticalAxis : IsOnCanvas opticalAxis := by
  simp [isOnCanvas_def]

/-- Every point on the `z = 1` canvas is nonzero. -/
theorem IsOnCanvas.ne_zero {p : Euc3} (hp : IsOnCanvas p) : p ≠ 0 := by
  intro h
  have h2 : p 2 = 1 := hp
  simp [h] at h2

/-- Every point on the `z = 1` canvas has unit inner product with `opticalAxis`. -/
theorem IsOnCanvas.inner_opticalAxis {p : Euc3} (hp : IsOnCanvas p) :
    ⟪p, opticalAxis⟫ = 1 := by
  rw [inner_opticalAxis_right, hp]

/-- Cyclic successor on `Fin 3`: `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0` (`j ≡ i + 1 mod 3`). -/
def cyclicNext (i : Fin 3) : Fin 3 := i + 1

/-- Cyclic predecessor on `Fin 3`: `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1` (`k ≡ i + 2 mod 3`). -/
def cyclicPrev (i : Fin 3) : Fin 3 := i + 2

/-- Definitional unfolding of `cyclicNext`. -/
theorem cyclicNext_def (i : Fin 3) : cyclicNext i = i + 1 := rfl

/-- Definitional unfolding of `cyclicPrev`. -/
theorem cyclicPrev_def (i : Fin 3) : cyclicPrev i = i + 2 := rfl

@[simp, grind =]
theorem cyclicNext_zero : cyclicNext 0 = 1 := rfl

@[simp, grind =]
theorem cyclicNext_one : cyclicNext 1 = 2 := rfl

@[simp, grind =]
theorem cyclicNext_two : cyclicNext 2 = 0 := rfl

@[simp, grind =]
theorem cyclicPrev_zero : cyclicPrev 0 = 2 := rfl

@[simp, grind =]
theorem cyclicPrev_one : cyclicPrev 1 = 0 := rfl

@[simp, grind =]
theorem cyclicPrev_two : cyclicPrev 2 = 1 := rfl

@[simp, grind =]
theorem cyclicNext_cyclicNext (i : Fin 3) : cyclicNext (cyclicNext i) = cyclicPrev i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem cyclicNext_cyclicPrev (i : Fin 3) : cyclicNext (cyclicPrev i) = i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem cyclicPrev_cyclicNext (i : Fin 3) : cyclicPrev (cyclicNext i) = i := by
  fin_cases i <;> rfl

/-! ### 2. Tetrahedron rigidity -/

/-- Any (possibly degenerate) quadruple of points in `ℝ³` is uniquely determined up to a global
affine isometry equivalence of `ℝ³` by the pairwise distances between its vertices. -/
theorem tetrahedron_determined_up_to_rigid (P Q : Fin 4 → Euc3)
    (h : ∀ i j : Fin 4, dist (P i) (P j) = dist (Q i) (Q j)) :
    ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3, ∀ i : Fin 4, T (P i) = Q i :=
  EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq P Q h

/-- Any (possibly degenerate) quadruple of points in `ℝ³` is uniquely determined up to a global
affine isometry equivalence of `ℝ³` by the squared pairwise distances between its vertices. -/
theorem tetrahedron_determined_up_to_rigid_of_dist_sq_eq (P Q : Fin 4 → Euc3)
    (h : ∀ i j : Fin 4, dist (P i) (P j) ^ 2 = dist (Q i) (Q j) ^ 2) :
    ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3, ∀ i : Fin 4, T (P i) = Q i := by
  apply tetrahedron_determined_up_to_rigid
  intro i j
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (h i j)

/-! ### 3. Squared-distance coordinates -/

/-- Opposite-edge squared-distance coordinates of four points in `ℝ³`:
`aᵢ = ‖Pⱼ - Pₖ‖²` with cyclic indices `j = cyclicNext i`, `k = cyclicPrev i`. -/
noncomputable def ptsA (P : Fin 4 → Euc3) (i : Fin 3) : ℝ :=
  ‖P (cyclicNext i).castSucc - P (cyclicPrev i).castSucc‖ ^ 2

/-- Apex squared-distance coordinates of four points in `ℝ³`: `cᵢ = ‖Pᵢ - P₃‖²` for `i : Fin 3`. -/
noncomputable def ptsC (P : Fin 4 → Euc3) (i : Fin 3) : ℝ :=
  ‖P i.castSucc - P 3‖ ^ 2

/-- Definitional unfolding of `ptsA`. -/
theorem ptsA_def (P : Fin 4 → Euc3) (i : Fin 3) :
    ptsA P i = ‖P (cyclicNext i).castSucc - P (cyclicPrev i).castSucc‖ ^ 2 := rfl

/-- Definitional unfolding of `ptsC`. -/
theorem ptsC_def (P : Fin 4 → Euc3) (i : Fin 3) :
    ptsC P i = ‖P i.castSucc - P 3‖ ^ 2 := rfl

/-- Squared-distance coordinate map sending `(P₀, P₁, P₂, P₃) ∈ (ℝ³)⁴` to
`(c₀, c₁, c₂, a₀, a₁, a₂) ∈ ℝ³ × ℝ³`. -/
noncomputable def ptsDists (P : Fin 4 → Euc3) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (ptsC P, ptsA P)

/-- Definitional unfolding of `ptsDists`. -/
theorem ptsDists_def (P : Fin 4 → Euc3) : ptsDists P = (ptsC P, ptsA P) := rfl

@[simp, grind =]
theorem ptsDists_fst (P : Fin 4 → Euc3) : (ptsDists P).1 = ptsC P := rfl

@[simp, grind =]
theorem ptsDists_snd (P : Fin 4 → Euc3) : (ptsDists P).2 = ptsA P := rfl

/-- Every opposite-edge squared-distance coordinate `ptsA P i` is nonnegative. -/
theorem ptsA_nonneg (P : Fin 4 → Euc3) (i : Fin 3) : 0 ≤ ptsA P i := sq_nonneg _

/-- Every apex squared-distance coordinate `ptsC P i` is nonnegative. -/
theorem ptsC_nonneg (P : Fin 4 → Euc3) (i : Fin 3) : 0 ≤ ptsC P i := sq_nonneg _

/-- Expression of `ptsA P i` in terms of `dist`. -/
theorem ptsA_eq_dist_sq (P : Fin 4 → Euc3) (i : Fin 3) :
    ptsA P i = dist (P (cyclicNext i).castSucc) (P (cyclicPrev i).castSucc) ^ 2 := by
  rw [ptsA_def, dist_eq_norm]

/-- Expression of `ptsC P i` in terms of `dist`. -/
theorem ptsC_eq_dist_sq (P : Fin 4 → Euc3) (i : Fin 3) :
    ptsC P i = dist (P i.castSucc) (P 3) ^ 2 := by
  rw [ptsC_def, dist_eq_norm]

/-- Invariance of `ptsA` under simultaneous rigid transformations (affine isometries of `ℝ³`). -/
@[simp, grind =]
theorem ptsA_map_affineIsometryEquiv (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (P : Fin 4 → Euc3) (i : Fin 3) :
    ptsA (T ∘ P) i = ptsA P i := by
  simp [ptsA_eq_dist_sq]

/-- Invariance of `ptsC` under simultaneous rigid transformations (affine isometries of `ℝ³`). -/
@[simp, grind =]
theorem ptsC_map_affineIsometryEquiv (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (P : Fin 4 → Euc3) (i : Fin 3) :
    ptsC (T ∘ P) i = ptsC P i := by
  simp [ptsC_eq_dist_sq]

/-- Invariance of `ptsDists` under simultaneous rigid transformations (affine isometries of
`ℝ³`). -/
@[simp, grind =]
theorem ptsDists_map_affineIsometryEquiv (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (P : Fin 4 → Euc3) :
    ptsDists (T ∘ P) = ptsDists P := by
  ext i <;> simp

/-! ### 4. Projective line coordinates and orthogonal invariance -/

/-- Two lines `L, M ∈ ℝℙ²` are non-orthogonal if their representatives have nonzero inner
product (independent of choice of nonzero representatives). -/
def NonOrthogonalLine (L M : ℙ ℝ Euc3) : Prop :=
  ⟪L.rep, M.rep⟫ ≠ 0

/-- Definitional unfolding of `NonOrthogonalLine`. -/
theorem nonOrthogonalLine_def (L M : ℙ ℝ Euc3) :
    NonOrthogonalLine L M ↔ ⟪L.rep, M.rep⟫ ≠ 0 := Iff.rfl

/-- Characterization of `NonOrthogonalLine` on arbitrary nonzero representatives. -/
theorem nonOrthogonalLine_mk_iff {u v : Euc3} (hu : u ≠ 0) (hv : v ≠ 0) :
    NonOrthogonalLine (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) ↔
      ⟪u, v⟫ ≠ 0 := by
  rw [nonOrthogonalLine_def]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [← ha, ← hb]
  change ⟪(a : ℝ) • u, (b : ℝ) • v⟫ ≠ 0 ↔ ⟪u, v⟫ ≠ 0
  rw [real_inner_smul_left, real_inner_smul_right]
  simp [a.ne_zero, b.ne_zero]

/-- Non-orthogonality of projective lines is symmetric. -/
theorem NonOrthogonalLine.symm {L M : ℙ ℝ Euc3} (h : NonOrthogonalLine L M) :
    NonOrthogonalLine M L := by
  rw [nonOrthogonalLine_def, real_inner_comm]
  exact h

/-- Every projective line is non-orthogonal to itself. -/
@[simp]
theorem nonOrthogonalLine_self (L : ℙ ℝ Euc3) : NonOrthogonalLine L L := by
  rw [nonOrthogonalLine_def, real_inner_self_eq_norm_sq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr L.rep_ne_zero)

/-- Predicate on quadruples of projective lines in `ℙ ℝ Euc3` requiring that none of `L i` is
orthogonal to `L 3`. -/
def IsNonOrthogonalLines (L : Fin 4 → ℙ ℝ Euc3) : Prop :=
  ∀ i : Fin 4, NonOrthogonalLine (L i) (L 3)

/-- Definitional unfolding of `IsNonOrthogonalLines`. -/
theorem isNonOrthogonalLines_def (L : Fin 4 → ℙ ℝ Euc3) :
    IsNonOrthogonalLines L ↔ ∀ i : Fin 4, NonOrthogonalLine (L i) (L 3) := Iff.rfl

/-- Vector-level ratio for `bᵢ`: `(u · u)(v · v) / (u · v)²`. -/
noncomputable def lineRatioB (u v : Euc3) : ℝ :=
  (⟪u, u⟫ * ⟪v, v⟫) / (⟪u, v⟫ ^ 2)

/-- Vector-level ratio for `dᵢ`: `(u · w)(v · v) / ((u · v)(w · v))`. -/
noncomputable def lineRatioD (u w v : Euc3) : ℝ :=
  (⟪u, w⟫ * ⟪v, v⟫) / (⟪u, v⟫ * ⟪w, v⟫)

/-- Definitional unfolding of `lineRatioB`. -/
theorem lineRatioB_def (u v : Euc3) :
    lineRatioB u v = (⟪u, u⟫ * ⟪v, v⟫) / (⟪u, v⟫ ^ 2) := rfl

/-- Definitional unfolding of `lineRatioD`. -/
theorem lineRatioD_def (u w v : Euc3) :
    lineRatioD u w v = (⟪u, w⟫ * ⟪v, v⟫) / (⟪u, v⟫ * ⟪w, v⟫) := rfl

/-- Scaling invariance of `lineRatioB` under nonzero scalars on either vector. -/
theorem lineRatioB_smul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (u v : Euc3) :
    lineRatioB (a • u) (b • v) = lineRatioB u v := by
  simp only [lineRatioB_def, real_inner_smul_left, real_inner_smul_right]
  have h1 : a * (a * ⟪u, u⟫) * (b * (b * ⟪v, v⟫)) = (a * b) ^ 2 * (⟪u, u⟫ * ⟪v, v⟫) := by ring
  have h2 : (b * (a * ⟪u, v⟫)) ^ 2 = (a * b) ^ 2 * ⟪u, v⟫ ^ 2 := by ring
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero ha hb))]

/-- Scaling invariance of `lineRatioD` under nonzero scalars on all three vectors. -/
theorem lineRatioD_smul (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (u w v : Euc3) :
    lineRatioD (a • u) (b • w) (c • v) = lineRatioD u w v := by
  simp only [lineRatioD_def, real_inner_smul_left, real_inner_smul_right]
  have h1 : b * (a * ⟪u, w⟫) * (c * (c * ⟪v, v⟫)) = (a * b * c ^ 2) * (⟪u, w⟫ * ⟪v, v⟫) := by
    ring
  have h2 : c * (a * ⟪u, v⟫) * (c * (b * ⟪w, v⟫)) = (a * b * c ^ 2) * (⟪u, v⟫ * ⟪w, v⟫) := by
    ring
  rw [h1, h2, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hc))]

/-- Orthogonal invariance of `lineRatioB` under linear isometries of `ℝ³`. -/
@[simp, grind =]
theorem lineRatioB_map_linearIsometryEquiv (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (u v : Euc3) :
    lineRatioB (R u) (R v) = lineRatioB u v := by
  simp [lineRatioB_def]

/-- Orthogonal invariance of `lineRatioD` under linear isometries of `ℝ³`. -/
@[simp, grind =]
theorem lineRatioD_map_linearIsometryEquiv (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (u w v : Euc3) :
    lineRatioD (R u) (R w) (R v) = lineRatioD u w v := by
  simp [lineRatioD_def]

/-- Diagonal projective inner-product ratio coordinates of four projective lines in `ℝℙ²`:
`bᵢ = (Lᵢ · Lᵢ)(L₃ · L₃) / (Lᵢ · L₃)²`. -/
noncomputable def linesB (L : Fin 4 → ℙ ℝ Euc3) (i : Fin 3) : ℝ :=
  lineRatioB (L i.castSucc).rep (L 3).rep

/-- Off-diagonal projective inner-product ratio coordinates of four projective lines in `ℝℙ²`:
`dᵢ = (Lⱼ · Lₖ)(L₃ · L₃) / ((Lⱼ · L₃)(Lₖ · L₃))` with cyclic indexing. -/
noncomputable def linesD (L : Fin 4 → ℙ ℝ Euc3) (i : Fin 3) : ℝ :=
  lineRatioD (L (cyclicNext i).castSucc).rep (L (cyclicPrev i).castSucc).rep (L 3).rep

/-- Definitional unfolding of `linesB`. -/
theorem linesB_def (L : Fin 4 → ℙ ℝ Euc3) (i : Fin 3) :
    linesB L i = lineRatioB (L i.castSucc).rep (L 3).rep := rfl

/-- Definitional unfolding of `linesD`. -/
theorem linesD_def (L : Fin 4 → ℙ ℝ Euc3) (i : Fin 3) :
    linesD L i =
      lineRatioD (L (cyclicNext i).castSucc).rep (L (cyclicPrev i).castSucc).rep (L 3).rep :=
  rfl

/-- Projective coordinate map sending `(L₀, L₁, L₂, L₃) ∈ (ℝℙ²)⁴` to
`(b₀, b₁, b₂, d₀, d₁, d₂) ∈ ℝ³ × ℝ³`. -/
noncomputable def linesDists (L : Fin 4 → ℙ ℝ Euc3) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (linesB L, linesD L)

/-- Definitional unfolding of `linesDists`. -/
theorem linesDists_def (L : Fin 4 → ℙ ℝ Euc3) : linesDists L = (linesB L, linesD L) := rfl

@[simp, grind =]
theorem linesDists_fst (L : Fin 4 → ℙ ℝ Euc3) : (linesDists L).1 = linesB L := rfl

@[simp, grind =]
theorem linesDists_snd (L : Fin 4 → ℙ ℝ Euc3) : (linesDists L).2 = linesD L := rfl

/-- Representative-independence of `linesB`: evaluating on any nonzero representatives of the
lines yields the exact same `bᵢ`. -/
theorem linesB_mk (u : Fin 4 → Euc3) (hu : ∀ k, u k ≠ 0) (i : Fin 3) :
    linesB (fun k ↦ Projectivization.mk ℝ (u k) (hu k)) i = lineRatioB (u i.castSucc) (u 3) := by
  rw [linesB_def]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (u i.castSucc) (hu i.castSucc)
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (u 3) (hu 3)
  rw [← ha, ← hb]
  exact lineRatioB_smul a b a.ne_zero b.ne_zero _ _

/-- Representative-independence of `linesD`: evaluating on any nonzero representatives of the
lines yields the exact same `dᵢ`. -/
theorem linesD_mk (u : Fin 4 → Euc3) (hu : ∀ k, u k ≠ 0) (i : Fin 3) :
    linesD (fun k ↦ Projectivization.mk ℝ (u k) (hu k)) i =
      lineRatioD (u (cyclicNext i).castSucc) (u (cyclicPrev i).castSucc) (u 3) := by
  rw [linesD_def]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    (u (cyclicNext i).castSucc) (hu (cyclicNext i).castSucc)
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    (u (cyclicPrev i).castSucc) (hu (cyclicPrev i).castSucc)
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (u 3) (hu 3)
  rw [← ha, ← hb, ← hc]
  exact lineRatioD_smul a b c a.ne_zero b.ne_zero c.ne_zero _ _ _

/-- Action of a linear isometry equivalence `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³` on projective lines `ℙ ℝ Euc3`. -/
noncomputable def mapLine (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : ℙ ℝ Euc3) : ℙ ℝ Euc3 :=
  Projectivization.map R.toLinearEquiv.toLinearMap R.injective L

/-- Definitional unfolding of `mapLine`. -/
theorem mapLine_def (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : ℙ ℝ Euc3) :
    mapLine R L = Projectivization.map R.toLinearEquiv.toLinearMap R.injective L := rfl

@[simp, grind =]
theorem mapLine_mk (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (u : Euc3) (hu : u ≠ 0) :
    mapLine R (Projectivization.mk ℝ u hu) =
      Projectivization.mk ℝ (R u) (R.map_ne_zero_iff.mpr hu) := by
  rw [mapLine_def, Projectivization.map_mk]
  rfl

/-- Orthogonal invariance of `NonOrthogonalLine`. -/
theorem nonOrthogonalLine_mapLine_iff (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L M : ℙ ℝ Euc3) :
    NonOrthogonalLine (mapLine R L) (mapLine R M) ↔ NonOrthogonalLine L M := by
  conv_lhs => rw [← L.mk_rep, ← M.mk_rep, mapLine_mk, mapLine_mk]
  rw [nonOrthogonalLine_mk_iff, R.inner_map_map, nonOrthogonalLine_def]

/-- Orthogonal invariance of `IsNonOrthogonalLines`. -/
theorem isNonOrthogonalLines_mapLine_iff (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : Fin 4 → ℙ ℝ Euc3) :
    IsNonOrthogonalLines (fun k ↦ mapLine R (L k)) ↔ IsNonOrthogonalLines L := by
  simp only [isNonOrthogonalLines_def, nonOrthogonalLine_mapLine_iff]

/-- Orthogonal invariance of `linesB`. -/
theorem linesB_mapLine (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : Fin 4 → ℙ ℝ Euc3) (i : Fin 3) :
    linesB (fun k ↦ mapLine R (L k)) i = linesB L i := by
  have h : (fun k ↦ mapLine R (L k)) =
      fun k ↦ Projectivization.mk ℝ (R (L k).rep) (R.map_ne_zero_iff.mpr (L k).rep_ne_zero) := by
    funext k
    conv_lhs => rw [← (L k).mk_rep]
    exact mapLine_mk R (L k).rep (L k).rep_ne_zero
  rw [h, linesB_mk, lineRatioB_map_linearIsometryEquiv, ← linesB_def]

/-- Orthogonal invariance of `linesD`. -/
theorem linesD_mapLine (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : Fin 4 → ℙ ℝ Euc3) (i : Fin 3) :
    linesD (fun k ↦ mapLine R (L k)) i = linesD L i := by
  have h : (fun k ↦ mapLine R (L k)) =
      fun k ↦ Projectivization.mk ℝ (R (L k).rep) (R.map_ne_zero_iff.mpr (L k).rep_ne_zero) := by
    funext k
    conv_lhs => rw [← (L k).mk_rep]
    exact mapLine_mk R (L k).rep (L k).rep_ne_zero
  rw [h, linesD_mk, lineRatioD_map_linearIsometryEquiv, ← linesD_def]

/-- Orthogonal invariance of `linesDists` under simultaneous linear isometries of `ℝ³`. -/
theorem linesDists_mapLine (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : Fin 4 → ℙ ℝ Euc3) :
    linesDists (fun k ↦ mapLine R (L k)) = linesDists L := by
  ext i <;> simp [linesB_mapLine, linesD_mapLine]

/-- Simplified formulas for `bᵢ` and `dᵢ` when the lines are represented by points `pᵢ` on the
`z = 1` canvas with `p₃ = (0, 0, 1)`. -/
theorem linesB_of_canvas_normalized (p : Fin 4 → Euc3) (hp : ∀ k, IsOnCanvas (p k))
    (hp3 : p 3 = opticalAxis) (i : Fin 3) :
    linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) i =
      ⟪p i.castSucc, p i.castSucc⟫ := by
  rw [linesB_mk, lineRatioB_def, hp3, inner_opticalAxis_self, (hp i.castSucc).inner_opticalAxis]
  simp

/-- Simplified formula for `dᵢ` on normalized canvas representatives (`p₃ = (0, 0, 1)`). -/
theorem linesD_of_canvas_normalized (p : Fin 4 → Euc3) (hp : ∀ k, IsOnCanvas (p k))
    (hp3 : p 3 = opticalAxis) (i : Fin 3) :
    linesD (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) i =
      ⟪p (cyclicNext i).castSucc, p (cyclicPrev i).castSucc⟫ := by
  rw [linesD_mk, lineRatioD_def, hp3, inner_opticalAxis_self,
    (hp (cyclicNext i).castSucc).inner_opticalAxis, (hp (cyclicPrev i).castSucc).inner_opticalAxis]
  simp

/-- Diagonal canvas inner-product ratio coordinates `bᵢ = (pᵢ · pᵢ)(p₃ · p₃) / (pᵢ · p₃)²`
evaluated directly on nonzero canvas vectors `p : Fin 4 → ℝ³`. -/
noncomputable def canvasB (p : Fin 4 → Euc3) (i : Fin 3) : ℝ :=
  lineRatioB (p i.castSucc) (p 3)

/-- Off-diagonal canvas inner-product ratio coordinates
`dᵢ = (pⱼ · pₖ)(p₃ · p₃) / ((pⱼ · p₃)(pₖ · p₃))` evaluated directly on `p : Fin 4 → ℝ³`. -/
noncomputable def canvasD (p : Fin 4 → Euc3) (i : Fin 3) : ℝ :=
  lineRatioD (p (cyclicNext i).castSucc) (p (cyclicPrev i).castSucc) (p 3)

/-- Definitional unfolding of `canvasB`. -/
theorem canvasB_def (p : Fin 4 → Euc3) (i : Fin 3) :
    canvasB p i = lineRatioB (p i.castSucc) (p 3) := rfl

/-- Definitional unfolding of `canvasD`. -/
theorem canvasD_def (p : Fin 4 → Euc3) (i : Fin 3) :
    canvasD p i =
      lineRatioD (p (cyclicNext i).castSucc) (p (cyclicPrev i).castSucc) (p 3) := rfl

/-- Agreement between `canvasB p` and `linesB` of the spanned projective lines. -/
theorem canvasB_eq_linesB (p : Fin 4 → Euc3) (hp : ∀ k, p k ≠ 0) (i : Fin 3) :
    canvasB p i = linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k)) i := by
  rw [canvasB_def, linesB_mk]

/-- Agreement between `canvasD p` and `linesD` of the spanned projective lines. -/
theorem canvasD_eq_linesD (p : Fin 4 → Euc3) (hp : ∀ k, p k ≠ 0) (i : Fin 3) :
    canvasD p i = linesD (fun k ↦ Projectivization.mk ℝ (p k) (hp k)) i := by
  rw [canvasD_def, linesD_mk]

/-- Every unit vector `u ∈ ℝ³` can be mapped to the optical axis `opticalAxis = (0, 0, 1)` by a
linear isometry equivalence `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
theorem exists_linearIsometryEquiv_map_eq_opticalAxis (u : Euc3) (hu : ‖u‖ = 1) :
    ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3, R u = opticalAxis := by
  have hinner : ∀ _ : Unit, ∀ _ : Unit, ⟪u, u⟫ = ⟪opticalAxis, opticalAxis⟫ := by
    intro _ _
    rw [real_inner_self_eq_norm_sq, hu, one_pow, inner_opticalAxis_self]
  obtain ⟨R, hR⟩ := EuclideanGeometry.exists_linearIsometryEquiv_of_inner_eq
    (fun _ : Unit ↦ u) (fun _ : Unit ↦ opticalAxis) hinner
  exact ⟨R, hR ()⟩

/-- Every nonzero vector `p₃ ∈ ℝ³` can be mapped to the positive ray `‖p₃‖ • opticalAxis` by a
linear isometry equivalence `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
theorem exists_oriented_rotation_opticalAxis (p3 : Euc3) (hp3 : p3 ≠ 0) :
    ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3, R p3 = ‖p3‖ • opticalAxis := by
  have hn : ‖p3‖ ≠ 0 := norm_ne_zero_iff.mpr hp3
  let u : Euc3 := ‖p3‖⁻¹ • p3
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq_opticalAxis u hu
  refine ⟨R, ?_⟩
  have hp3_eq : p3 = ‖p3‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hn]
  conv_lhs => rw [hp3_eq, map_smul, hR]

/-- Every projective line `L ∈ ℝℙ²` can be mapped to the optical axis line by a linear isometry
equivalence `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
theorem exists_linearIsometryEquiv_mapLine_eq_opticalAxis (L : ℙ ℝ Euc3) :
    ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3,
      mapLine R L = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero := by
  have hn : ‖L.rep‖ ≠ 0 := norm_ne_zero_iff.mpr L.rep_ne_zero
  let u : Euc3 := ‖L.rep‖⁻¹ • L.rep
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq_opticalAxis u hu
  refine ⟨R, ?_⟩
  have hL : L = Projectivization.mk ℝ u (by intro h0; rw [h0, norm_zero] at hu; norm_num at hu) :=
    by
      rw [← L.mk_rep]
      symm
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨(Units.mk0 ‖L.rep‖ hn)⁻¹, by
        change (‖L.rep‖⁻¹ : ℝ) • L.rep = u
        rfl⟩
  rw [hL, mapLine_mk]
  simp only [hR]

/-- Rescaled representative `(⟪R L.rep, opticalAxis⟫)⁻¹ • R L.rep` of a rotated projective line
`mapLine R L`, normalized to lie on the `z = 1` canvas whenever `R L.rep` is not orthogonal to
`opticalAxis`. -/
noncomputable def rotatedCanvasPoint (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : ℙ ℝ Euc3) : Euc3 :=
  (⟪R L.rep, opticalAxis⟫)⁻¹ • R L.rep

/-- Definitional unfolding of `rotatedCanvasPoint`. -/
theorem rotatedCanvasPoint_def (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (L : ℙ ℝ Euc3) :
    rotatedCanvasPoint R L = (⟪R L.rep, opticalAxis⟫)⁻¹ • R L.rep := rfl

private lemma exists_unit_smul_eq_opticalAxis {R : Euc3 ≃ₗᵢ[ℝ] Euc3} {L₃ : ℙ ℝ Euc3}
    (hR3 : mapLine R L₃ = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero) :
    ∃ a : ℝˣ, (a : ℝ) • opticalAxis = R L₃.rep := by
  rw [← L₃.mk_rep, mapLine_mk, Projectivization.mk_eq_mk_iff] at hR3
  rcases hR3 with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- If `R` maps `L₃` to the optical axis and `L` is not orthogonal to `L₃`, then
`⟪R L.rep, opticalAxis⟫ ≠ 0` and `rotatedCanvasPoint R L` lies on the `z = 1` canvas and spans
`mapLine R L`. -/
theorem rotatedCanvasPoint_spec {R : Euc3 ≃ₗᵢ[ℝ] Euc3} {L L₃ : ℙ ℝ Euc3}
    (hR3 : mapLine R L₃ = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero)
    (hno : NonOrthogonalLine L L₃) :
    IsOnCanvas (rotatedCanvasPoint R L) ∧
      Projectivization.mk ℝ (rotatedCanvasPoint R L)
        (by
          intro h0
          rcases exists_unit_smul_eq_opticalAxis hR3 with ⟨a, ha⟩
          have hnz : ⟪R L.rep, opticalAxis⟫ ≠ 0 := by
            intro hzero
            apply hno
            rw [← R.inner_map_map, ← ha, real_inner_smul_right, hzero, mul_zero]
          have hsm := smul_eq_zero.mp h0
          rcases hsm with h1 | h2
          · exact inv_ne_zero hnz h1
          · exact R.map_ne_zero_iff.mpr L.rep_ne_zero h2) = mapLine R L := by
  rcases exists_unit_smul_eq_opticalAxis hR3 with ⟨a, ha⟩
  have hnz : ⟪R L.rep, opticalAxis⟫ ≠ 0 := by
    intro hzero
    apply hno
    rw [← R.inner_map_map, ← ha, real_inner_smul_right, hzero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [isOnCanvas_def, rotatedCanvasPoint_def, PiLp.smul_apply, smul_eq_mul,
      ← inner_opticalAxis_right (R L.rep)]
    exact inv_mul_cancel₀ hnz
  · conv_rhs => rw [← L.mk_rep, mapLine_mk]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 ⟪R L.rep, opticalAxis⟫ hnz)⁻¹, ?_⟩
    rfl

/-- For `L₃` itself, `rotatedCanvasPoint R L₃ = opticalAxis`. -/
theorem rotatedCanvasPoint_opticalAxis {R : Euc3 ≃ₗᵢ[ℝ] Euc3} {L₃ : ℙ ℝ Euc3}
    (hR3 : mapLine R L₃ = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero) :
    rotatedCanvasPoint R L₃ = opticalAxis := by
  rcases exists_unit_smul_eq_opticalAxis hR3 with ⟨a, ha⟩
  rw [rotatedCanvasPoint_def, ← ha, real_inner_smul_left, inner_opticalAxis_self, mul_one,
    smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]

/-- Invariant ray formula (Remark `\label{r:nonalgebraic}`): if a linear isometry `R` rotates a
nonzero vector `L₃` onto the positive ray `‖L₃‖ • opticalAxis`, `Lᵢ` satisfies `⟪Lᵢ, L₃⟫ ≠ 0`,
and `R P = zᵢ • (⟪R Lᵢ, opticalAxis⟫⁻¹ • R Lᵢ)`, then `P = (zᵢ * ‖L₃‖ / ⟪Lᵢ, L₃⟫) • Lᵢ`. -/
theorem invariant_rotated_ray_eq {P Lᵢ L₃ : Euc3} (hL3 : L₃ ≠ 0) (hdot : ⟪Lᵢ, L₃⟫ ≠ 0)
    {R : Euc3 ≃ₗᵢ[ℝ] Euc3} (hR3 : R L₃ = ‖L₃‖ • opticalAxis) {zᵢ : ℝ}
    (hP : R P = zᵢ • ((⟪R Lᵢ, opticalAxis⟫)⁻¹ • R Lᵢ)) :
    P = (zᵢ * ‖L₃‖ / ⟪Lᵢ, L₃⟫) • Lᵢ := by
  have hn : ‖L₃‖ ≠ 0 := norm_ne_zero_iff.mpr hL3
  have hinner : ⟪R Lᵢ, opticalAxis⟫ * ‖L₃‖ = ⟪Lᵢ, L₃⟫ := by
    calc
      ⟪R Lᵢ, opticalAxis⟫ * ‖L₃‖ = ⟪R Lᵢ, ‖L₃‖ • opticalAxis⟫ := by
        rw [real_inner_smul_right, mul_comm]
      _ = ⟪R Lᵢ, R L₃⟫ := by rw [hR3]
      _ = ⟪Lᵢ, L₃⟫ := R.inner_map_map _ _
  have hinv : (⟪R Lᵢ, opticalAxis⟫)⁻¹ = ‖L₃‖ / ⟪Lᵢ, L₃⟫ := by
    rw [eq_div_iff hdot, ← hinner,
      inv_mul_cancel_left₀ (left_ne_zero_of_mul (by rw [hinner]; exact hdot))]
  rw [hinv, smul_smul, ← map_smul] at hP
  exact R.injective (by simpa [mul_div_assoc'] using hP)

/-- Cleared-denominator form of `invariant_rotated_ray_eq`:
`⟪Lᵢ, L₃⟫ • P = (zᵢ * ‖L₃‖) • Lᵢ`, highlighting the non-algebraic square root `‖L₃‖`. -/
theorem invariant_rotated_ray_cleared {P Lᵢ L₃ : Euc3} (hL3 : L₃ ≠ 0) (hdot : ⟪Lᵢ, L₃⟫ ≠ 0)
    {R : Euc3 ≃ₗᵢ[ℝ] Euc3} (hR3 : R L₃ = ‖L₃‖ • opticalAxis) {zᵢ : ℝ}
    (hP : R P = zᵢ • ((⟪R Lᵢ, opticalAxis⟫)⁻¹ • R Lᵢ)) :
    ⟪Lᵢ, L₃⟫ • P = (zᵢ * ‖L₃‖) • Lᵢ := by
  rw [invariant_rotated_ray_eq hL3 hdot hR3 hP, smul_smul, mul_div_cancel₀ _ hdot]

/-! ### 5. Incidence equations and rotated-canvas characterization -/

/-- Conjunction of the six quadratic incidence equations
`aᵢ = bⱼ zⱼ² + bₖ zₖ² - 2 dᵢ zⱼ zₖ` and `cᵢ = z₃² + bᵢ zᵢ² - 2 zᵢ z₃` for `i : Fin 3`
with cyclic indices `j = cyclicNext i`, `k = cyclicPrev i`. -/
def SatisfiesIncidence (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) : Prop :=
  (∀ i : Fin 3,
    a i = b (cyclicNext i) * z (cyclicNext i).castSucc ^ 2 +
      b (cyclicPrev i) * z (cyclicPrev i).castSucc ^ 2 -
      2 * d i * z (cyclicNext i).castSucc * z (cyclicPrev i).castSucc) ∧
  (∀ i : Fin 3,
    c i = z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3)

/-- Definitional unfolding of `SatisfiesIncidence`. -/
theorem satisfiesIncidence_def (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) :
    SatisfiesIncidence a c b d z ↔
      (∀ i : Fin 3,
        a i = b (cyclicNext i) * z (cyclicNext i).castSucc ^ 2 +
          b (cyclicPrev i) * z (cyclicPrev i).castSucc ^ 2 -
          2 * d i * z (cyclicNext i).castSucc * z (cyclicPrev i).castSucc) ∧
      (∀ i : Fin 3,
        c i = z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3) := Iff.rfl

/-- Characterization of `SatisfiesIncidence` by the six componentwise quadratic equations. -/
theorem satisfiesIncidence_iff (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) :
    SatisfiesIncidence a c b d z ↔
      (∀ i : Fin 3,
        a i = b (cyclicNext i) * z (cyclicNext i).castSucc ^ 2 +
          b (cyclicPrev i) * z (cyclicPrev i).castSucc ^ 2 -
          2 * d i * z (cyclicNext i).castSucc * z (cyclicPrev i).castSucc) ∧
      (∀ i : Fin 3,
        c i = z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3) := Iff.rfl

/-- Simultaneous sign negation of `(z₀, z₁, z₂, z₃)` preserves `SatisfiesIncidence`. -/
theorem satisfiesIncidence_neg {a c b d : Fin 3 → ℝ} {z : Fin 4 → ℝ}
    (h : SatisfiesIncidence a c b d z) : SatisfiesIncidence a c b d (-z) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := h.1 i
    simp only [Pi.neg_apply]
    linarith
  · have hi := h.2 i
    simp only [Pi.neg_apply]
    linarith

/-- Squared norm identity `‖z₁ p₁ - z₂ p₂‖² = z₁² ⟪p₁, p₁⟫ + z₂² ⟪p₂, p₂⟫ - 2 z₁ z₂ ⟪p₁, p₂⟫`. -/
private lemma norm_sub_smul_sq (z₁ z₂ : ℝ) (p₁ p₂ : Euc3) :
    ‖z₁ • p₁ - z₂ • p₂‖ ^ 2 =
      ⟪p₁, p₁⟫ * z₁ ^ 2 + ⟪p₂, p₂⟫ * z₂ ^ 2 - 2 * ⟪p₁, p₂⟫ * z₁ * z₂ := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p₂ p₁]
  ring

/-- For four points `P : Fin 4 → Euc3` and normalized canvas points `p : Fin 4 → Euc3` lying on
`z = 1` with `p 3 = opticalAxis`, a depth tuple `z : Fin 4 → ℝ` satisfies `SatisfiesIncidence`
for the coordinates of `P` and the lines spanned by `p` if and only if
`‖P i - P j‖² = ‖z i • p i - z j • p j‖²` for all `i, j : Fin 4`. -/
theorem satisfiesIncidence_iff_dist_sq_eq (P : Fin 4 → Euc3) (p : Fin 4 → Euc3)
    (hp : ∀ k, IsOnCanvas (p k)) (hp3 : p 3 = opticalAxis) (z : Fin 4 → ℝ) :
    SatisfiesIncidence (ptsA P) (ptsC P)
        (linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero))
        (linesD (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero)) z ↔
      ∀ i j : Fin 4, ‖P i - P j‖ ^ 2 = ‖z i • p i - z j • p j‖ ^ 2 := by
  have hb : ∀ i : Fin 3,
      linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) i =
        ⟪p i.castSucc, p i.castSucc⟫ :=
    linesB_of_canvas_normalized p hp hp3
  have hd : ∀ i : Fin 3,
      linesD (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) i =
        ⟪p (cyclicNext i).castSucc, p (cyclicPrev i).castSucc⟫ :=
    linesD_of_canvas_normalized p hp hp3
  have hA : ∀ i : Fin 3,
      linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) (cyclicNext i) *
          z (cyclicNext i).castSucc ^ 2 +
        linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) (cyclicPrev i) *
          z (cyclicPrev i).castSucc ^ 2 -
        2 * linesD (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) i *
          z (cyclicNext i).castSucc * z (cyclicPrev i).castSucc =
      ‖z (cyclicNext i).castSucc • p (cyclicNext i).castSucc -
        z (cyclicPrev i).castSucc • p (cyclicPrev i).castSucc‖ ^ 2 := by
    intro i
    rw [hb, hb, hd, norm_sub_smul_sq]
  have hC : ∀ i : Fin 3,
      z 3 ^ 2 +
        linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) i * z i.castSucc ^ 2 -
        2 * z i.castSucc * z 3 =
      ‖z i.castSucc • p i.castSucc - z 3 • p 3‖ ^ 2 := by
    intro i
    rw [hb, norm_sub_smul_sq, hp3, inner_opticalAxis_self, (hp i.castSucc).inner_opticalAxis]
    ring
  constructor
  · rintro ⟨h1, h2⟩ i j
    have heq : ∀ u v : Fin 4, u < v → ‖P u - P v‖ ^ 2 = ‖z u • p u - z v • p v‖ ^ 2 := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> try exact absurd huv (by decide)
      · simpa [ptsA_def, norm_sub_rev] using (h1 2).trans (hA 2)
      · simpa [ptsA_def, norm_sub_rev] using (h1 1).trans (hA 1)
      · simpa [ptsC_def] using (h2 0).trans (hC 0)
      · simpa [ptsA_def] using (h1 0).trans (hA 0)
      · simpa [ptsC_def] using (h2 1).trans (hC 1)
      · simpa [ptsC_def] using (h2 2).trans (hC 2)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact heq i j hij
    · simp
    · simpa [norm_sub_rev] using heq j i hij
  · intro hdist
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hA, ptsA_def]
      exact hdist (cyclicNext i).castSucc (cyclicPrev i).castSucc
    · rw [hC, ptsC_def]
      exact hdist i.castSucc 3

/-- Helper: a nonzero vector `v` lies in the submodule of a projective line `L` iff
`Projectivization.mk ℝ v hv = L`. -/
private lemma mk_eq_of_mem_submodule {v : Euc3} (hv : v ≠ 0) {L : ℙ ℝ Euc3}
    (hmem : v ∈ L.submodule) : Projectivization.mk ℝ v hv = L := by
  rw [← L.mk_rep, Projectivization.mk_eq_mk_iff]
  rw [L.submodule_eq, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨a, ha⟩
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ha
    exact hv ha.symm
  exact ⟨Units.mk0 a ha0, ha⟩

private lemma linesBD_rotated {L : Fin 4 → ℙ ℝ Euc3} (hno : IsNonOrthogonalLines L)
    {R : Euc3 ≃ₗᵢ[ℝ] Euc3}
    (hR3 : mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero) :
    let p : Fin 4 → Euc3 := fun k ↦ rotatedCanvasPoint R (L k)
    let hp : ∀ k, IsOnCanvas (p k) := fun k ↦ (rotatedCanvasPoint_spec hR3 (hno k)).1
    linesB L = linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) ∧
      linesD L = linesD (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) := by
  intro p hp
  have hp_mk : (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero) =
      fun k ↦ mapLine R (L k) := funext fun k ↦ (rotatedCanvasPoint_spec hR3 (hno k)).2
  rw [hp_mk]
  exact ⟨funext fun i ↦ (linesB_mapLine R L i).symm, funext fun i ↦ (linesD_mapLine R L i).symm⟩

/-- Suppose `(P, L) ∈ (ℝ³)⁴ × (ℝℙ²)⁴` satisfies `IsNonOrthogonalLines L` and there exists an
affine isometry `T : ℝ³ ≃ᵃⁱ[ℝ] ℝ³` such that `T (P i) ≠ 0` and `T (P i) ∈ (L i).submodule` for
all `i`. For any linear isometry `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³` mapping `L 3` to the optical axis, with
rotated canvas points `p i = rotatedCanvasPoint R (L i)`, the `z`-depths `z i = (R (T (P i))) 2`
are all nonzero, satisfy `R (T (P i)) = z i • p i`, and satisfy `SatisfiesIncidence` for
`(ptsA P, ptsC P, linesB L, linesD L)`. -/
theorem rotated_depths_satisfiesIncidence (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3)
    (hno : IsNonOrthogonalLines L) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTne : ∀ i : Fin 4, T (P i) ≠ 0) (hTmem : ∀ i : Fin 4, T (P i) ∈ (L i).submodule)
    (R : Euc3 ≃ₗᵢ[ℝ] Euc3)
    (hR3 : mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero) :
    let p : Fin 4 → Euc3 := fun i ↦ rotatedCanvasPoint R (L i)
    let z : Fin 4 → ℝ := fun i ↦ (R (T (P i))) 2
    (∀ i, z i ≠ 0) ∧
    (∀ i, R (T (P i)) = z i • p i) ∧
    SatisfiesIncidence (ptsA P) (ptsC P) (linesB L) (linesD L) z := by
  intro p z
  have hp_on : ∀ i, IsOnCanvas (p i) := fun i ↦ (rotatedCanvasPoint_spec hR3 (hno i)).1
  have hp_mk : ∀ i, Projectivization.mk ℝ (p i) (hp_on i).ne_zero = mapLine R (L i) := fun i ↦
    (rotatedCanvasPoint_spec hR3 (hno i)).2
  have hp3 : p 3 = opticalAxis := rotatedCanvasPoint_opticalAxis hR3
  have hRT : ∀ i, R (T (P i)) = z i • p i := by
    intro i
    have hmk1 : Projectivization.mk ℝ (R (T (P i))) (R.map_ne_zero_iff.mpr (hTne i)) =
        mapLine R (L i) := by
      rw [← mk_eq_of_mem_submodule (hTne i) (hTmem i), mapLine_mk]
    have hmk2 : Projectivization.mk ℝ (R (T (P i))) (R.map_ne_zero_iff.mpr (hTne i)) =
        Projectivization.mk ℝ (p i) (hp_on i).ne_zero := by rw [hmk1, hp_mk i]
    rw [Projectivization.mk_eq_mk_iff] at hmk2
    rcases hmk2 with ⟨a, ha⟩
    have hcoord : (a : ℝ) = z i := by
      have h2 := congrArg (fun v : Euc3 ↦ v 2) ha
      change (a : ℝ) * p i 2 = z i at h2
      rw [(hp_on i : p i 2 = 1), mul_one] at h2
      exact h2
    rw [← hcoord]; exact ha.symm
  have hzne : ∀ i, z i ≠ 0 := fun i hz0 ↦
    R.map_ne_zero_iff.mpr (hTne i) (by have h0 := hRT i; rwa [hz0, zero_smul] at h0)
  refine ⟨hzne, hRT, ?_⟩
  rcases linesBD_rotated hno hR3 with ⟨hb_eq, hd_eq⟩
  rw [hb_eq, hd_eq, satisfiesIncidence_iff_dist_sq_eq P p hp_on hp3 z]
  intro i j
  rw [← hRT i, ← hRT j, ← map_sub, R.norm_map, ← dist_eq_norm,
    ← T.dist_map (P i) (P j), dist_eq_norm]

/-- If `(P, L) ∈ (ℝ³)⁴ × (ℝℙ²)⁴` satisfies `IsNonOrthogonalLines L` and an affine isometry `T`
maps each `P i` to a nonzero vector in `(L i).submodule`, then there exist nonzero depths
`z₀, z₁, z₂, z₃` satisfying `SatisfiesIncidence (ptsA P) (ptsC P) (linesB L) (linesD L) z`. -/
theorem exists_depths_satisfiesIncidence (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3)
    (hno : IsNonOrthogonalLines L) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTne : ∀ i : Fin 4, T (P i) ≠ 0) (hTmem : ∀ i : Fin 4, T (P i) ∈ (L i).submodule) :
    ∃ z : Fin 4 → ℝ, (∀ i, z i ≠ 0) ∧
      SatisfiesIncidence (ptsA P) (ptsC P) (linesB L) (linesD L) z := by
  obtain ⟨R, hR3⟩ := exists_linearIsometryEquiv_mapLine_eq_opticalAxis (L 3)
  have h := rotated_depths_satisfiesIncidence P L hno T hTne hTmem R hR3
  exact ⟨fun i ↦ (R (T (P i))) 2, h.1, h.2.2⟩

/-- Part (2) of Proposition `\label{prp:equations}`: given `IsNonOrthogonalLines L` and any
linear isometry `R` sending `L 3` to the optical axis, a tuple `z : Fin 4 → ℝ` satisfies the six
incidence equations `SatisfiesIncidence (ptsA P) (ptsC P) (linesB L) (linesD L) z` if and only
if `‖P i - P j‖² = ‖z i • rotatedCanvasPoint R (L i) - z j • rotatedCanvasPoint R (L j)‖²` for
all `i, j : Fin 4`. -/
theorem satisfiesIncidence_iff_rotated_dist_sq_eq (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3)
    (hno : IsNonOrthogonalLines L) (R : Euc3 ≃ₗᵢ[ℝ] Euc3)
    (hR3 : mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero)
    (z : Fin 4 → ℝ) :
    SatisfiesIncidence (ptsA P) (ptsC P) (linesB L) (linesD L) z ↔
      ∀ i j : Fin 4,
        ‖P i - P j‖ ^ 2 =
          ‖z i • rotatedCanvasPoint R (L i) - z j • rotatedCanvasPoint R (L j)‖ ^ 2 := by
  let p : Fin 4 → Euc3 := fun k ↦ rotatedCanvasPoint R (L k)
  have hp : ∀ k, IsOnCanvas (p k) := fun k ↦ (rotatedCanvasPoint_spec hR3 (hno k)).1
  rcases linesBD_rotated hno hR3 with ⟨hb, hd⟩
  rw [hb, hd]
  exact satisfiesIncidence_iff_dist_sq_eq P p hp (rotatedCanvasPoint_opticalAxis hR3) z

/-! ### 6. Depth transformation to the original canvas -/

/-- Rescaling formula `(‖pOrig 3‖ / ⟪pOrig i, pOrig 3⟫) * z i` converting rotated-canvas depths
`z : Fin 4 → ℝ` to depths relative to original canvas representatives `pOrig : Fin 4 → Euc3`. -/
noncomputable def originalCanvasDepth (pOrig : Fin 4 → Euc3) (z : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (‖pOrig 3‖ / ⟪pOrig i, pOrig 3⟫) * z i

/-- Definitional unfolding of `originalCanvasDepth`. -/
theorem originalCanvasDepth_def (pOrig : Fin 4 → Euc3) (z : Fin 4 → ℝ) (i : Fin 4) :
    originalCanvasDepth pOrig z i = (‖pOrig 3‖ / ⟪pOrig i, pOrig 3⟫) * z i := rfl

/-- Let `pOrig : Fin 4 → Euc3` lie on the `z = 1` canvas with `⟪pOrig i, pOrig 3⟫ ≠ 0` for all
`i`. Suppose `T` is an affine isometry placing each `T (P i)` along `pOrig i` with
`0 < (T (P 3)) 2`, and `R` is a linear isometry sending the line through `pOrig 3` to
`opticalAxis` oriented so that `0 < (R (T (P 3))) 2`. Then for `z i = (R (T (P i))) 2` and every
`i : Fin 4`, `T (P i) = originalCanvasDepth pOrig z i • pOrig i` and
`(T (P i)) 2 = originalCanvasDepth pOrig z i`. -/
theorem originalCanvasDepth_spec (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i, IsOnCanvas (pOrig i))
    (hno : ∀ i, ⟪pOrig i, pOrig 3⟫ ≠ 0)
    (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTmem : ∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i)
    (hfront3 : 0 < (T (P 3)) 2)
    (R : Euc3 ≃ₗᵢ[ℝ] Euc3)
    (hR3 : mapLine R (Projectivization.mk ℝ (pOrig 3) (hpOrig 3).ne_zero) =
      Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero)
    (hz3_pos : 0 < (R (T (P 3))) 2) :
    let z : Fin 4 → ℝ := fun i ↦ (R (T (P i))) 2
    (∀ i : Fin 4, T (P i) = originalCanvasDepth pOrig z i • pOrig i) ∧
    (∀ i : Fin 4, (T (P i)) 2 = originalCanvasDepth pOrig z i) := by
  intro z
  rw [mapLine_mk, Projectivization.mk_eq_mk_iff] at hR3
  rcases hR3 with ⟨a, ha⟩
  have hunit : R (pOrig 3) = (a : ℝ) • opticalAxis := ha.symm
  have habs : |(a : ℝ)| = ‖pOrig 3‖ := by
    have h1 := congrArg (fun v : Euc3 ↦ ‖v‖) hunit
    rw [R.norm_map, norm_smul, Real.norm_eq_abs, norm_opticalAxis, mul_one] at h1
    exact h1.symm
  rcases hTmem 3 with ⟨lam3, hlam3⟩
  have hlam3_pos : 0 < lam3 := by
    have h2 := congrArg (fun v : Euc3 ↦ v 2) hlam3
    change (T (P 3)) 2 = lam3 * pOrig 3 2 at h2
    rw [(hpOrig 3 : pOrig 3 2 = 1), mul_one] at h2
    linarith
  have ha_pos : 0 < (a : ℝ) := by
    have h3 : z 3 = lam3 * (a : ℝ) := by
      change (R (T (P 3))) 2 = lam3 * (a : ℝ)
      rw [hlam3, map_smul, hunit]
      change lam3 * ((a : ℝ) * opticalAxis 2) = lam3 * (a : ℝ)
      rw [opticalAxis_apply]
      simp
    nlinarith
  have ha_eq : (a : ℝ) = ‖pOrig 3‖ := by
    rw [← abs_of_pos ha_pos, habs]
  have hR_p3 : R (pOrig 3) = ‖pOrig 3‖ • opticalAxis := by
    rw [hunit, ha_eq]
  have hz_inner : ∀ i : Fin 4, ⟪T (P i), pOrig 3⟫ = ‖pOrig 3‖ * z i := by
    intro i
    calc
      ⟪T (P i), pOrig 3⟫ = ⟪R (T (P i)), R (pOrig 3)⟫ := (R.inner_map_map _ _).symm
      _ = ⟪R (T (P i)), ‖pOrig 3‖ • opticalAxis⟫ := by rw [hR_p3]
      _ = ‖pOrig 3‖ * ⟪R (T (P i)), opticalAxis⟫ := real_inner_smul_right _ _ _
      _ = ‖pOrig 3‖ * z i := by rw [inner_opticalAxis_right]
  have hT_eq : ∀ i : Fin 4, T (P i) = originalCanvasDepth pOrig z i • pOrig i := by
    intro i
    rcases hTmem i with ⟨lami, hlami⟩
    have hdot : lami * ⟪pOrig i, pOrig 3⟫ = ‖pOrig 3‖ * z i := by
      rw [← hz_inner i, hlami, real_inner_smul_left]
    have hlami_eq : lami = originalCanvasDepth pOrig z i := by
      rw [originalCanvasDepth_def, div_mul_eq_mul_div, eq_div_iff (hno i)]
      exact hdot
    rw [hlami, hlami_eq]
  refine ⟨hT_eq, fun i ↦ ?_⟩
  have h2 := congrArg (fun v : Euc3 ↦ v 2) (hT_eq i)
  change (T (P i)) 2 = originalCanvasDepth pOrig z i * pOrig i 2 at h2
  rw [(hpOrig i : pOrig i 2 = 1), mul_one] at h2
  exact h2

/-- If `pOrig : Fin 4 → Euc3` lies on the `z = 1` canvas with `⟪pOrig i, pOrig 3⟫ ≠ 0`, an
affine isometry `T` places each `T (P i)` along `pOrig i` in front of the camera
(`0 < (T (P i)) 2`), and a linear isometry `R` sends the line through `pOrig 3` to `opticalAxis`
with `0 < (R (T (P 3))) 2`, then the rotated-canvas depth `(R (T (P i))) 2` has the same strict
sign as `⟪pOrig i, pOrig 3⟫` for every `i : Fin 4`. -/
theorem rotated_depth_sign_eq (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i, IsOnCanvas (pOrig i))
    (hno : ∀ i, ⟪pOrig i, pOrig 3⟫ ≠ 0)
    (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTmem : ∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i)
    (hfront : ∀ i : Fin 4, 0 < (T (P i)) 2)
    (R : Euc3 ≃ₗᵢ[ℝ] Euc3)
    (hR3 : mapLine R (Projectivization.mk ℝ (pOrig 3) (hpOrig 3).ne_zero) =
      Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero)
    (hz3_pos : 0 < (R (T (P 3))) 2) (i : Fin 4) :
    0 < ⟪pOrig i, pOrig 3⟫ * (R (T (P i))) 2 := by
  have hspec := (originalCanvasDepth_spec P pOrig hpOrig hno T hTmem (hfront 3) R hR3 hz3_pos).2 i
  have hpos : 0 < originalCanvasDepth pOrig (fun k ↦ (R (T (P k))) 2) i := by
    rw [← hspec]
    exact hfront i
  rw [originalCanvasDepth_def] at hpos
  have hnorm3 : 0 < ‖pOrig 3‖ := norm_pos_iff.mpr (hpOrig 3).ne_zero
  have hsq : 0 < ⟪pOrig i, pOrig 3⟫ ^ 2 := sq_pos_of_ne_zero (hno i)
  have hmul : 0 < (‖pOrig 3‖ / ⟪pOrig i, pOrig 3⟫ * (R (T (P i))) 2) *
      (⟪pOrig i, pOrig 3⟫ ^ 2 / ‖pOrig 3‖) :=
    mul_pos hpos (div_pos hsq hnorm3)
  have hsimp : (‖pOrig 3‖ / ⟪pOrig i, pOrig 3⟫ * (R (T (P i))) 2) *
      (⟪pOrig i, pOrig 3⟫ ^ 2 / ‖pOrig 3‖) = ⟪pOrig i, pOrig 3⟫ * (R (T (P i))) 2 := by
    field_simp [hno i, hnorm3.ne']
  linarith

/-- If `pOrig 3` lies on the `z = 1` canvas, `T (P 3) = lam3 • pOrig 3` lies in front of the
camera (`0 < (T (P 3)) 2`), and `R` maps `pOrig 3` to `‖pOrig 3‖ • opticalAxis`, then
`mapLine R` sends the projective line of `pOrig 3` to the optical axis line and
`0 < (R (T (P 3))) 2`. -/
theorem rotated_depth_three_pos_of_front {P pOrig : Fin 4 → Euc3}
    (hpOrig3 : IsOnCanvas (pOrig 3)) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    {lam3 : ℝ} (hT3 : T (P 3) = lam3 • pOrig 3) (hfront3 : 0 < (T (P 3)) 2)
    (R : Euc3 ≃ₗᵢ[ℝ] Euc3) (hR3 : R (pOrig 3) = ‖pOrig 3‖ • opticalAxis) :
    mapLine R (Projectivization.mk ℝ (pOrig 3) hpOrig3.ne_zero) =
        Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero ∧
      0 < (R (T (P 3))) 2 := by
  have hnorm : 0 < ‖pOrig 3‖ := norm_pos_iff.mpr hpOrig3.ne_zero
  refine ⟨?_, ?_⟩
  · rw [mapLine_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ‖pOrig 3‖ hnorm.ne', hR3.symm⟩
  · have hlam3_pos : 0 < lam3 := by
      have h2 := congrArg (fun v : Euc3 ↦ v 2) hT3
      change (T (P 3)) 2 = lam3 * pOrig 3 2 at h2
      rw [(hpOrig3 : pOrig 3 2 = 1), mul_one] at h2
      linarith
    have hval : (R (T (P 3))) 2 = lam3 * ‖pOrig 3‖ := by
      rw [hT3, map_smul, hR3, smul_smul]
      change (lam3 * ‖pOrig 3‖) * opticalAxis 2 = lam3 * ‖pOrig 3‖
      rw [opticalAxis_apply]
      simp
    rw [hval]
    exact mul_pos hlam3_pos hnorm

/-! ### 7. Cayley--Menger matrices and planar vanishing -/

/-- The `5 × 5` Cayley--Menger matrix of any four points `P : Fin 4 → Euc3` (possibly degenerate,
without requiring affine independence). -/
noncomputable def cayleyMengerMatrix (P : Fin 4 → Euc3) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 4, 4 => 0
    | 4, _ | _, 4 => 1
    | a, b =>
      if h : a < 4 ∧ b < 4 then ‖P ⟨a, h.1⟩ - P ⟨b, h.2⟩‖ ^ 2 else 0

/-- Definitional unfolding of `cayleyMengerMatrix`. -/
theorem cayleyMengerMatrix_def (P : Fin 4 → Euc3) :
    cayleyMengerMatrix P =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 4, 4 => 0
        | 4, _ | _, 4 => 1
        | a, b =>
          if h : a < 4 ∧ b < 4 then ‖P ⟨a, h.1⟩ - P ⟨b, h.2⟩‖ ^ 2 else 0 := rfl

/-- Symmetric `5 × 5` planar Cayley--Menger matrix in `(b₀, b₁, b₂, d₀, d₁, d₂)` coordinates,
with entries `bᵢ + bⱼ - 2 dₖ` between the first three vertices and `bᵢ - 1` to the fourth
vertex. -/
def planarCayleyMengerMatrix (b d : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 | 1, 0 => b 0 + b 1 - 2 * d 2
    | 0, 2 | 2, 0 => b 0 + b 2 - 2 * d 1
    | 1, 2 | 2, 1 => b 1 + b 2 - 2 * d 0
    | 0, 3 | 3, 0 => b 0 - 1
    | 1, 3 | 3, 1 => b 1 - 1
    | 2, 3 | 3, 2 => b 2 - 1
    | 4, 4 => 0
    | 4, _ | _, 4 => 1
    | _, _ => 0

/-- Definitional unfolding of `planarCayleyMengerMatrix`. -/
theorem planarCayleyMengerMatrix_def (b d : Fin 3 → ℝ) :
    planarCayleyMengerMatrix b d =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 1 | 1, 0 => b 0 + b 1 - 2 * d 2
        | 0, 2 | 2, 0 => b 0 + b 2 - 2 * d 1
        | 1, 2 | 2, 1 => b 1 + b 2 - 2 * d 0
        | 0, 3 | 3, 0 => b 0 - 1
        | 1, 3 | 3, 1 => b 1 - 1
        | 2, 3 | 3, 2 => b 2 - 1
        | 4, 4 => 0
        | 4, _ | _, 4 => 1
        | _, _ => 0 := rfl

/-- For normalized canvas points `p` (`p k 2 = 1` and `p 3 = (0, 0, 1)`), the Cayley--Menger
matrix `cayleyMengerMatrix p` agrees entrywise with
`planarCayleyMengerMatrix (linesB L) (linesD L)`. -/
theorem cayleyMengerMatrix_eq_planarCayleyMengerMatrix (p : Fin 4 → Euc3)
    (hp : ∀ k, IsOnCanvas (p k)) (hp3 : p 3 = opticalAxis) :
    cayleyMengerMatrix p =
      planarCayleyMengerMatrix
        (linesB (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero))
        (linesD (fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero)) := by
  have hb := linesB_of_canvas_normalized p hp hp3
  have hd := linesD_of_canvas_normalized p hp hp3
  have hnorm_sub : ∀ u v : Euc3, ‖u - v‖ ^ 2 = ⟪u, u⟫ + ⟪v, v⟫ - 2 * ⟪u, v⟫ := by
    intro u v
    have h := norm_sub_smul_sq 1 1 u v
    simpa using h
  have hp2 : ∀ k : Fin 4, p k 2 = 1 := hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cayleyMengerMatrix_def, planarCayleyMengerMatrix_def, Matrix.of_apply] <;>
    simp [hb, hd, hnorm_sub, hp3, hp2, real_inner_comm] <;>
    ring

/-- For any quadruple of coplanar points `p : Fin 4 → Euc3` on the `z = 1` canvas, the `5 × 5`
Cayley--Menger determinant `(cayleyMengerMatrix p).det` vanishes. -/
theorem cayleyMengerDet_eq_zero_of_isOnCanvas (p : Fin 4 → Euc3) (hp : ∀ k, IsOnCanvas (p k)) :
    (cayleyMengerMatrix p).det = 0 := by
  let r : Fin 4 → ℝ := fun k ↦ p k 0 ^ 2 + p k 1 ^ 2
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i c ↦
    match i.val, c.val with
    | 4, 1 => 1
    | 4, _ => 0
    | a, 0 => if a < 4 then 1 else 0
    | a, 1 => if h : a < 4 then r ⟨a, h⟩ else 0
    | a, 2 => if h : a < 4 then -2 * p ⟨a, h⟩ 0 else 0
    | a, 3 => if h : a < 4 then -2 * p ⟨a, h⟩ 1 else 0
    | _, _ => 0
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun c j ↦
    match c.val, j.val with
    | 0, 4 => 1
    | _, 4 => 0
    | 0, b => if h : b < 4 then r ⟨b, h⟩ else 0
    | 1, b => if b < 4 then 1 else 0
    | 2, b => if h : b < 4 then p ⟨b, h⟩ 0 else 0
    | 3, b => if h : b < 4 then p ⟨b, h⟩ 1 else 0
    | _, _ => 0
  have hsq : ∀ i j : Fin 4, ‖p i - p j‖ ^ 2 =
      (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 := by
    intro i j
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply]
    have hi : p i 2 = 1 := hp i
    have hj : p j 2 = 1 := hp j
    rw [hi, hj]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hprod : cayleyMengerMatrix p = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      simp [cayleyMengerMatrix_def, A, B, r, hsq] <;> ring
  rw [hprod, Matrix.det_mul]
  have hdetA : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (4 : Fin 5)
    intro i
    fin_cases i <;> rfl
  rw [hdetA, zero_mul]

/-- For any quadruple of projective lines `L : Fin 4 → ℙ ℝ Euc3` satisfying
`IsNonOrthogonalLines L`, the planar Cayley--Menger determinant in `(linesB L, linesD L)`
coordinates vanishes. -/
theorem planarCayleyMengerDet_eq_zero (L : Fin 4 → ℙ ℝ Euc3) (hno : IsNonOrthogonalLines L) :
    (planarCayleyMengerMatrix (linesB L) (linesD L)).det = 0 := by
  obtain ⟨R, hR3⟩ := exists_linearIsometryEquiv_mapLine_eq_opticalAxis (L 3)
  let p : Fin 4 → Euc3 := fun k ↦ rotatedCanvasPoint R (L k)
  have hp : ∀ k, IsOnCanvas (p k) := fun k ↦ (rotatedCanvasPoint_spec hR3 (hno k)).1
  rcases linesBD_rotated hno hR3 with ⟨hb, hd⟩
  rw [hb, hd, ← cayleyMengerMatrix_eq_planarCayleyMengerMatrix p hp
    (rotatedCanvasPoint_opticalAxis hR3)]
  exact cayleyMengerDet_eq_zero_of_isOnCanvas p hp

/-- For an affinely independent `3`-simplex `s` in `ℝ³`, `cayleyMengerMatrix s.points` coincides
with `PaperLib`'s `s.cayleyMengerMatrix`. -/
theorem cayleyMengerMatrix_simplex_eq (s : Affine.Simplex ℝ Euc3 3) :
    cayleyMengerMatrix s.points = s.cayleyMengerMatrix := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [Affine.Simplex.cayleyMengerMatrix_last_last]; rfl
  · rw [Affine.Simplex.cayleyMengerMatrix_last_castSucc]
    fin_cases j' <;> simp [cayleyMengerMatrix_def]
  · rw [Affine.Simplex.cayleyMengerMatrix_castSucc_last]
    fin_cases i' <;> simp [cayleyMengerMatrix_def]
  · rw [Affine.Simplex.cayleyMengerMatrix_castSucc_castSucc]
    fin_cases i' <;> fin_cases j' <;> simp [cayleyMengerMatrix_def, dist_eq_norm]

/-- For an affinely independent `3`-simplex `s` in `ℝ³`, `(cayleyMengerMatrix s.points).det`
coincides with `s.cayleyMengerDet`. -/
theorem cayleyMengerDet_simplex_eq (s : Affine.Simplex ℝ Euc3 3) :
    (cayleyMengerMatrix s.points).det = s.cayleyMengerDet := by
  rw [cayleyMengerMatrix_simplex_eq, Affine.Simplex.cayleyMengerDet_def]

/-- The `5 × 5` Cayley--Menger matrix expressed directly in `(c₀, c₁, c₂, a₀, a₁, a₂)`. -/
def cayleyMengerMatrixOfDists (c a : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 | 1, 0 => a 2 | 0, 2 | 2, 0 => a 1 | 1, 2 | 2, 1 => a 0
    | 0, 3 | 3, 0 => c 0 | 1, 3 | 3, 1 => c 1 | 2, 3 | 3, 2 => c 2
    | 4, 4 => 0 | 4, _ | _, 4 => 1 | _, _ => 0

/-- For any four points `P : Fin 4 → ℝ³` (possibly degenerate), `cayleyMengerMatrix P` coincides
with `cayleyMengerMatrixOfDists (ptsC P) (ptsA P)`. -/
theorem cayleyMengerMatrix_eq_ofDists (P : Fin 4 → Euc3) :
    cayleyMengerMatrix P = cayleyMengerMatrixOfDists (ptsC P) (ptsA P) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayleyMengerMatrix_def, cayleyMengerMatrixOfDists, ptsA_def, ptsC_def, norm_sub_rev]

/-- Symmetric `3 × 3` Gram matrix associated to squared distances `(c₀, c₁, c₂, a₀, a₁, a₂)`
relative to vertex `3`. -/
noncomputable def gramMatrixOfDists (c a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => c 0 | 1, 1 => c 1 | 2, 2 => c 2
    | 0, 1 | 1, 0 => (c 0 + c 1 - a 2) / 2
    | 0, 2 | 2, 0 => (c 0 + c 2 - a 1) / 2
    | _, _ => (c 1 + c 2 - a 0) / 2

private def cmSplitEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun | Sum.inl 0 => 3 | Sum.inl 1 => 4 | Sum.inr i => i.castAdd 2
  invFun i := match i.val with
    | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inr 2 | 3 => Sum.inl 0 | _ => Sum.inl 1
  left_inv x := by
    rcases x with a | i
    · fin_cases a <;> rfl
    · fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Exact determinant identity
`(cayleyMengerMatrixOfDists c a).det = 8 * (gramMatrixOfDists c a).det` for arbitrary
`(c, a) : (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
theorem cayleyMengerMatrixOfDists_det_eq (c a : Fin 3 → ℝ) :
    (cayleyMengerMatrixOfDists c a).det = 8 * (gramMatrixOfDists c a).det := by
  let A := cayleyMengerMatrixOfDists c a
  let L : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![1, 0, 0, -1, -c 0], ![0, 1, 0, -1, -c 1], ![0, 0, 1, -1, -c 2],
      ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
  have hL_tri : L.IsUpperTriangular := by
    intro i j hij; have hlt : j < i := hij; fin_cases i <;> fin_cases j <;> simp_all [L]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri, Fin.prod_univ_five]; simp [L]
  let LA : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![-2 * c 0, a 2 - c 0 - c 1, a 1 - c 0 - c 2, 0, 0],
      ![a 2 - c 0 - c 1, -2 * c 1, a 0 - c 1 - c 2, 0, 0],
      ![a 1 - c 0 - c 2, a 0 - c 1 - c 2, -2 * c 2, 0, 0],
      ![c 0, c 1, c 2, 0, 1], ![1, 1, 1, 1, 0]]
  have hLA : L * A = LA := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [L, A, LA, cayleyMengerMatrixOfDists] <;> ring
  let M : Matrix (Fin 5) (Fin 5) ℝ := L * A * Lᵀ
  let B : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks (Matrix.of ![![0, 1], ![1, 0]]) 0 0 ((-2 : ℝ) • gramMatrixOfDists c a)
  have hsub : M.submatrix cmSplitEquiv cmSplitEquiv = B := by
    ext x y
    rw [Matrix.submatrix_apply]; dsimp only [M]; rw [hLA]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
    rcases x with a0 | i <;> rcases y with b0 | j
    · fin_cases a0 <;> fin_cases b0 <;> simp [B, L, LA, cmSplitEquiv]
    · fin_cases a0 <;> fin_cases j <;> simp [B, L, LA, cmSplitEquiv]
    · fin_cases i <;> fin_cases b0 <;> simp [B, L, LA, cmSplitEquiv]
    · fin_cases i <;> fin_cases j <;> simp [B, L, LA, cmSplitEquiv, gramMatrixOfDists] <;> ring
  have hM_det : M.det = A.det := by simp [M, Matrix.det_mul, Matrix.det_transpose, hL_det]
  rw [← hM_det, ← Matrix.det_submatrix_equiv_self cmSplitEquiv M, hsub,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_smul, Fintype.card_fin]
  simp; ring

/-- For any possibly degenerate quadruple `P : Fin 4 → ℝ³`, the `5 × 5` Cayley--Menger determinant
equals `8` times the Gram determinant of the edge vectors `P i.castSucc - P 3`. -/
theorem cayleyMengerDet_eq_gram (P : Fin 4 → Euc3) :
    (cayleyMengerMatrix P).det =
      8 * (Matrix.gram ℝ (fun i : Fin 3 ↦ P i.castSucc - P 3)).det := by
  have hgram : gramMatrixOfDists (ptsC P) (ptsA P) =
      Matrix.gram ℝ (fun i : Fin 3 ↦ P i.castSucc - P 3) := by
    ext i j
    have hid : ∀ u v : Euc3, ⟪u, v⟫ = (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 := by
      intro u v
      have hn : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm v u]; ring
      linarith
    fin_cases i <;> fin_cases j <;>
      simp [gramMatrixOfDists, ptsC_def, ptsA_def, Matrix.gram_apply, hid,
        sub_sub_sub_cancel_right, norm_sub_rev] <;> ring
  rw [cayleyMengerMatrix_eq_ofDists, cayleyMengerMatrixOfDists_det_eq, hgram]

/-- For any (possibly degenerate) quadruple `P : Fin 4 → ℝ³`, the `5 × 5` Cayley--Menger
determinant is nonnegative. -/
theorem cayleyMengerDet_nonneg (P : Fin 4 → Euc3) : 0 ≤ (cayleyMengerMatrix P).det := by
  rw [cayleyMengerDet_eq_gram]
  exact mul_nonneg (by norm_num) (Matrix.posSemidef_gram ℝ _).det_nonneg

/-- Symmetric `4 × 4` two-dimensional Cayley--Menger matrix for squared distances
`d₀₁, d₀₂, d₁₂`. -/
def cayleyMenger3Matrix (d01 d02 d12 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, d01, d02, 1], ![d01, 0, d12, 1], ![d02, d12, 0, 1], ![1, 1, 1, 0]]

/-- Exact factored form of the `2`-dimensional Cayley--Menger determinant:
`(cayleyMenger3Matrix d01 d02 d12).det = (d01 + d02 - d12)² - 4 d01 d02`. -/
theorem cayleyMenger3Matrix_det (d01 d02 d12 : ℝ) :
    (cayleyMenger3Matrix d01 d02 d12).det = (d01 + d02 - d12) ^ 2 - 4 * d01 * d02 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  simp_rw [Matrix.submatrix_apply]
  simp [cayleyMenger3Matrix, Fin.succAbove]; ring

/-- For `x, y, z ≥ 0`, `(cayleyMenger3Matrix (x²) (y²) (z²)).det ≤ 0` iff `(x, y, z)` satisfy
all three triangle inequalities. -/
theorem cayleyMenger3Det_le_zero_iff_triangle {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (cayleyMenger3Matrix (x ^ 2) (y ^ 2) (z ^ 2)).det ≤ 0 ↔
      x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y := by
  rw [cayleyMenger3Matrix_det]
  have hfac : (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2 =
      -((x + y + z) * (y + z - x) * (x + z - y) * (x + y - z)) := by ring
  rw [hfac, neg_nonpos]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (by linarith)) (by linarith)) (by linarith)⟩
  by_contra hnot; simp only [not_and_or, not_le] at hnot
  rcases hnot with h1 | h2 | h3
  · have : 0 < (x + y + z) * (x + z - y) * (x + y - z) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  · have : 0 < (x + y + z) * (y + z - x) * (x + y - z) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  · have : 0 < (x + y + z) * (y + z - x) * (x + z - y) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith

private lemma quad2_nonneg_of_minors {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdet : 0 ≤ A * C - B ^ 2) (u v : ℝ) :
    0 ≤ A * u ^ 2 + 2 * B * u * v + C * v ^ 2 := by
  rcases eq_or_lt_of_le hA with rfl | hAp
  · have hB : B = 0 := by nlinarith
    rw [hB]; nlinarith [sq_nonneg v]
  · have hid : A * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) =
        (A * u + B * v) ^ 2 + (A * C - B ^ 2) * v ^ 2 := by ring
    have hrhs : 0 ≤ (A * u + B * v) ^ 2 + (A * C - B ^ 2) * v ^ 2 := by positivity
    nlinarith

private lemma gramMatrixOfDists_posSemidef {c a : Fin 3 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hm01 : 0 ≤ c 0 * c 1 - ((c 0 + c 1 - a 2) / 2) ^ 2)
    (hm02 : 0 ≤ c 0 * c 2 - ((c 0 + c 2 - a 1) / 2) ^ 2)
    (hm12 : 0 ≤ c 1 * c 2 - ((c 1 + c 2 - a 0) / 2) ^ 2)
    (hdet : 0 ≤ (gramMatrixOfDists c a).det) :
    (gramMatrixOfDists c a).PosSemidef := by
  let G := gramMatrixOfDists c a
  have hsym : G.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  have hval : star x ⬝ᵥ (G *ᵥ x) =
      G 0 0 * x 0 ^ 2 + G 1 1 * x 1 ^ 2 + G 2 2 * x 2 ^ 2 +
        2 * G 0 1 * x 0 * x 1 + 2 * G 0 2 * x 0 * x 2 + 2 * G 1 2 * x 1 * x 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial]
    rw [show G 1 0 = G 0 1 from rfl, show G 2 0 = G 0 2 from rfl,
      show G 2 1 = G 1 2 from rfl]; ring
  change 0 ≤ star x ⬝ᵥ (G *ᵥ x); rw [hval]
  rcases eq_or_lt_of_le (hc 0) with h0 | h0p
  · have hg01 : G 0 1 = 0 := by
      rw [show (c 0 + c 1 - a 2) / 2 = G 0 1 from rfl, ← h0] at hm01; nlinarith
    have hg02 : G 0 2 = 0 := by
      rw [show (c 0 + c 2 - a 1) / 2 = G 0 2 from rfl, ← h0] at hm02; nlinarith
    have hq12 := quad2_nonneg_of_minors (hc 1) (hc 2) hm12 (x 1) (x 2)
    rw [show G 0 0 = 0 from h0.symm, hg01, hg02, show G 1 1 = c 1 from rfl,
      show G 2 2 = c 2 from rfl, show G 1 2 = (c 1 + c 2 - a 0) / 2 from rfl]
    linarith
  · have hminor_det :
        (G 0 0 * G 1 1 - G 0 1 ^ 2) * (G 0 0 * G 2 2 - G 0 2 ^ 2) -
          (G 0 0 * G 1 2 - G 0 1 * G 0 2) ^ 2 = G 0 0 * G.det := by
      have hGdet : G.det = G 0 0 * (G 1 1 * G 2 2 - G 1 2 * G 2 1) -
          G 0 1 * (G 1 0 * G 2 2 - G 1 2 * G 2 0) + G 0 2 * (G 1 0 * G 2 1 - G 1 1 * G 2 0) := by
        rw [Matrix.det_fin_three]; ring
      rw [hGdet, show G 1 0 = G 0 1 from rfl, show G 2 0 = G 0 2 from rfl,
        show G 2 1 = G 1 2 from rfl]; ring
    have hq2 := quad2_nonneg_of_minors
      (A := G 0 0 * G 1 1 - G 0 1 ^ 2) (B := G 0 0 * G 1 2 - G 0 1 * G 0 2)
      (C := G 0 0 * G 2 2 - G 0 2 ^ 2) hm01 hm02
      (by rw [hminor_det]; exact mul_nonneg (hc 0) hdet) (x 1) (x 2)
    have hid : G 0 0 * (G 0 0 * x 0 ^ 2 + G 1 1 * x 1 ^ 2 + G 2 2 * x 2 ^ 2 +
          2 * G 0 1 * x 0 * x 1 + 2 * G 0 2 * x 0 * x 2 + 2 * G 1 2 * x 1 * x 2) =
        (G 0 0 * x 0 + G 0 1 * x 1 + G 0 2 * x 2) ^ 2 +
          ((G 0 0 * G 1 1 - G 0 1 ^ 2) * x 1 ^ 2 +
            2 * (G 0 0 * G 1 2 - G 0 1 * G 0 2) * x 1 * x 2 +
            (G 0 0 * G 2 2 - G 0 2 ^ 2) * x 2 ^ 2) := by ring
    have hc0_pos : 0 < G 0 0 := h0p
    exact nonneg_of_mul_nonneg_right
      (by rw [hid]; linarith [sq_nonneg (G 0 0 * x 0 + G 0 1 * x 1 + G 0 2 * x 2)]) hc0_pos

/-- Pairwise squared distance function extracted from `(c, a) : (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def pairSqDistOfDists (c a : Fin 3 → ℝ) (i j : Fin 4) : ℝ :=
  cayleyMengerMatrixOfDists c a i.castSucc j.castSucc

/-- Triangle inequalities for `P : Fin 4 → ℝ³` expressed in `(ptsC P, ptsA P)`. -/
theorem ptsDists_triangle_ineq (P : Fin 4 → Euc3) (i j k : Fin 4) :
    Real.sqrt (pairSqDistOfDists (ptsC P) (ptsA P) i k) ≤
      Real.sqrt (pairSqDistOfDists (ptsC P) (ptsA P) i j) +
        Real.sqrt (pairSqDistOfDists (ptsC P) (ptsA P) j k) := by
  have heq : ∀ u v : Fin 4, pairSqDistOfDists (ptsC P) (ptsA P) u v = dist (P u) (P v) ^ 2 := by
    intro u v; rw [pairSqDistOfDists, ← cayleyMengerMatrix_eq_ofDists]
    fin_cases u <;> fin_cases v <;> simp [cayleyMengerMatrix_def, dist_eq_norm]
  rw [heq, heq, heq, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg]
  exact dist_triangle (P i) (P j) (P k)

/-- Exact characterization of the image of `ptsDists` (Remark `\label{rmr:cayley-menger}`):
a tuple `(c, a)` lies in `Set.range ptsDists` iff all `c_i, a_i` are nonnegative, their square
roots satisfy all triangle inequalities, and the `5 × 5` Cayley--Menger determinant is
nonnegative. -/
theorem mem_range_ptsDists_iff (c a : Fin 3 → ℝ) :
    (c, a) ∈ Set.range ptsDists ↔
      (∀ i, 0 ≤ c i ∧ 0 ≤ a i) ∧
        (∀ i j k : Fin 4,
          Real.sqrt (pairSqDistOfDists c a i k) ≤
            Real.sqrt (pairSqDistOfDists c a i j) + Real.sqrt (pairSqDistOfDists c a j k)) ∧
        0 ≤ (cayleyMengerMatrixOfDists c a).det := by
  constructor
  · rintro ⟨P, hP⟩
    rw [ptsDists_def, Prod.mk.injEq] at hP; rcases hP with ⟨rfl, rfl⟩
    refine ⟨fun i ↦ ⟨ptsC_nonneg P i, ptsA_nonneg P i⟩, ptsDists_triangle_ineq P, ?_⟩
    rw [← cayleyMengerMatrix_eq_ofDists]; exact cayleyMengerDet_nonneg P
  · rintro ⟨hnn, htri, hcm⟩
    have hcm3_le : ∀ {d1 d2 d3 : ℝ}, 0 ≤ d1 → 0 ≤ d2 → 0 ≤ d3 →
        Real.sqrt d1 ≤ Real.sqrt d2 + Real.sqrt d3 →
        Real.sqrt d2 ≤ Real.sqrt d1 + Real.sqrt d3 →
        Real.sqrt d3 ≤ Real.sqrt d1 + Real.sqrt d2 → 0 ≤ d1 * d2 - ((d1 + d2 - d3) / 2) ^ 2 := by
      intro d1 d2 d3 hd1 hd2 hd3 h123 h213 h312
      have hdet := (cayleyMenger3Det_le_zero_iff_triangle (Real.sqrt_nonneg d1)
        (Real.sqrt_nonneg d2) (Real.sqrt_nonneg d3)).mpr ⟨h123, h213, h312⟩
      rw [cayleyMenger3Matrix_det, Real.sq_sqrt hd1, Real.sq_sqrt hd2, Real.sq_sqrt hd3] at hdet
      linarith
    have hm01 := hcm3_le (hnn 0).1 (hnn 1).1 (hnn 2).2
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 0 1 3)
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 1 0 3)
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 0 3 1)
    have hm02 := hcm3_le (hnn 0).1 (hnn 2).1 (hnn 1).2
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 0 2 3)
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 2 0 3)
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 0 3 2)
    have hm12 := hcm3_le (hnn 1).1 (hnn 2).1 (hnn 0).2
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 1 2 3)
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 2 1 3)
      (by simpa [pairSqDistOfDists, cayleyMengerMatrixOfDists, add_comm] using htri 1 3 2)
    have hdetG : 0 ≤ (gramMatrixOfDists c a).det := by
      rw [cayleyMengerMatrixOfDists_det_eq] at hcm; linarith
    have hpsd := gramMatrixOfDists_posSemidef (fun i ↦ (hnn i).1) hm01 hm02 hm12 hdetG
    let G := gramMatrixOfDists c a
    let hG : G.IsHermitian := hpsd.isHermitian
    let U : Matrix (Fin 3) (Fin 3) ℝ := (hG.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    let v : Fin 3 → Euc3 := fun j ↦ WithLp.toLp 2 (fun k ↦ Real.sqrt (hG.eigenvalues k) * U j k)
    have hv_inner : ∀ i j : Fin 3, ⟪v i, v j⟫ = G i j := by
      intro i j
      have hspec := congrFun (congrFun hG.spectral_theorem i) j
      rw [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.mul_apply] at hspec
      simp only [Matrix.diagonal_mul, Matrix.star_apply, star_trivial,
        RCLike.ofReal_real_eq_id, id_eq, Function.comp_apply] at hspec
      rw [PiLp.inner_apply, hspec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq := Real.mul_self_sqrt (hpsd.eigenvalues_nonneg k)
      simp only [v, RCLike.inner_apply, conj_trivial]; linear_combination U i k * U j k * hsq
    let P : Fin 4 → Euc3 := Fin.snoc v 0
    have hP3 : P 3 = 0 := Fin.snoc_last (α := fun _ ↦ Euc3) 0 v
    have hP_cast (i : Fin 3) : P i.castSucc = v i := Fin.snoc_castSucc (α := fun _ ↦ Euc3) 0 v i
    have hsub_norm : ∀ i j : Fin 3, ‖v i - v j‖ ^ 2 = G i i + G j j - 2 * G i j := by
      intro i j
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hv_inner, hv_inner, hv_inner, hv_inner, show G j i = G i j by
          fin_cases i <;> fin_cases j <;> rfl]; ring
    refine ⟨P, ?_⟩
    rw [ptsDists_def, Prod.mk.injEq]
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · rw [ptsC_def, hP3, sub_zero, hP_cast, ← real_inner_self_eq_norm_sq, hv_inner]
      fin_cases i <;> rfl
    · rw [ptsA_def, hP_cast, hP_cast, hsub_norm]
      fin_cases i <;> simp [G, gramMatrixOfDists] <;> ring

end Papers.arxiv_2501_13058
