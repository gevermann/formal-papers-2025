module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M Hernandez-Suarez, "Fast and
   Accurate Reconstruction of Voronoi Generators in Large Tessellations", arXiv:2506.19076,
   https://arxiv.org/abs/2506.19076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19076.BisectorGeometry

/-!
# Ridge Reflector Matrices, Mirror Equalities, and Endpoint Reflection

This module formalizes the $2 \times 2$ ridge reflector matrix algebra, mirror equations,
and closed-form endpoint reflection from Carlos M Hernandez-Suarez, *Fast and Accurate
Reconstruction of Voronoi Generators in Large Tessellations* (`arXiv:2506.19076`,
`VoronoiFast.tex`):

- **Ridge unit direction, midpoint, and $2 \times 2$ Householder-type reflector**:
  `ridgeUnitDir`, `ridgeMidpoint`, and `ridgeReflector`
  ($\mathbf{R} = 2\mathbf{u}\mathbf{u}^\top - \mathbf{I}$), together with symmetry,
  orthogonality, involutivity ($\mathbf{R}^2 = \mathbf{I}$), determinant ($\det \mathbf{R} = -1$),
  eigenspace characterizations, and affine line-reflection coordinates.
- **Mirror equalities and the ridge-vertex vs site-variable notation note**: the linear constraint
  $\mathbf{g}_2 - \mathbf{R}\mathbf{g}_1 = (\mathbf{I} - \mathbf{R})\mathbf{c}$ holds when
  $\mathbf{u}$ and $\mathbf{c}$ are formed from two distinct ridge vertices on the perpendicular
  bisector, whereas substituting the site pair $(\mathbf{g}_1, \mathbf{g}_2)$ literally leaves the
  nonzero residual $\mathbf{g}_2 - \mathbf{g}_1$.
- **Closed-form endpoint reflection and isometric stability**: `endpointReflect` computes the exact
  mirror reflection across `line[ℝ, p₀, pᵢ]` directly from two distinct ridge endpoints, is
  involutive and distance-preserving (so single-step perturbations are propagated isometrically
  without amplification), and recovers the adjacent Voronoi generator.

## Main declarations

- `Papers.arxiv_2506_19076.ridgeUnitDir`,
  `Papers.arxiv_2506_19076.ridgeMidpoint`,
  `Papers.arxiv_2506_19076.ridgeReflector`,
  `Papers.arxiv_2506_19076.transpose_ridgeReflector`,
  `Papers.arxiv_2506_19076.ridgeReflector_mul_self`,
  `Papers.arxiv_2506_19076.det_ridgeReflector`,
  `Papers.arxiv_2506_19076.isUnit_ridgeReflector`,
  `Papers.arxiv_2506_19076.inv_ridgeReflector`,
  `Papers.arxiv_2506_19076.ridgeReflector_mulVec_ofLp_self`,
  `Papers.arxiv_2506_19076.ridgeReflector_mulVec_ofLp_of_inner_eq_zero`,
  `Papers.arxiv_2506_19076.one_sub_ridgeReflector_mulVec_ofLp_eq_zero_iff`,
  `Papers.arxiv_2506_19076.ofLp_reflection_line_eq`:
  algebraic and spectral API of the $2 \times 2$ ridge reflector matrix.
- `Papers.arxiv_2506_19076.mirror_eq_of_mem_perpBisector`,
  `Papers.arxiv_2506_19076.mirror_eq_of_voronoi_ridge`,
  `Papers.arxiv_2506_19076.literal_site_reflector_residual_eq_sub`,
  `Papers.arxiv_2506_19076.literal_site_reflector_mirror_ne`:
  mirror equalities for ridge vertices and residual identity for literal site substitution.
- `Papers.arxiv_2506_19076.endpointReflect`,
  `Papers.arxiv_2506_19076.endpointReflect_eq_reflection_line`,
  `Papers.arxiv_2506_19076.ofLp_endpointReflect_eq_ridgeReflector`,
  `Papers.arxiv_2506_19076.endpointReflect_involutive`,
  `Papers.arxiv_2506_19076.dist_endpointReflect_eq`,
  `Papers.arxiv_2506_19076.endpointReflect_eq_neighbor_of_voronoi_ridge`,
  `Papers.arxiv_2506_19076.planar_two_site_voronoi_ridge_witness`:
  closed-form endpoint reflection, isometric stability, neighbor recovery, and planar Voronoi
  witness.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 2.1.1 (line 283, ridge unit direction $\mathbf{u}_{ij}$, midpoint $\mathbf{c}_{ij}$, and
  reflector $\mathbf{R}_{ij} = 2\mathbf{u}_{ij}\mathbf{u}_{ij}^\top - \mathbf{I}$):
  `Papers.arxiv_2506_19076.ridgeUnitDir`,
  `Papers.arxiv_2506_19076.ridgeUnitDir_def`,
  `Papers.arxiv_2506_19076.ridgeUnitDir_self`,
  `Papers.arxiv_2506_19076.ridgeUnitDir_swap`,
  `Papers.arxiv_2506_19076.norm_ridgeUnitDir`,
  `Papers.arxiv_2506_19076.ridgeUnitDir_ne_zero`,
  `Papers.arxiv_2506_19076.inner_ridgeUnitDir_sub_eq_zero`,
  `Papers.arxiv_2506_19076.direction_affineSpan_pair_eq_span_ridgeUnitDir`,
  `Papers.arxiv_2506_19076.ridgeMidpoint`,
  `Papers.arxiv_2506_19076.ridgeMidpoint_def`,
  `Papers.arxiv_2506_19076.ridgeMidpoint_eq_smul_add`,
  `Papers.arxiv_2506_19076.ridgeMidpoint_self`,
  `Papers.arxiv_2506_19076.ridgeMidpoint_comm`,
  `Papers.arxiv_2506_19076.ridgeMidpoint_mem_affineSpan_pair`,
  `Papers.arxiv_2506_19076.ridgeMidpoint_mem_perpBisector`,
  `Papers.arxiv_2506_19076.ridgeReflector`,
  `Papers.arxiv_2506_19076.ridgeReflector_def`,
  `Papers.arxiv_2506_19076.ridgeReflector_apply`,
  `Papers.arxiv_2506_19076.ridgeReflector_neg`,
  `Papers.arxiv_2506_19076.transpose_ridgeReflector`,
  `Papers.arxiv_2506_19076.ridgeReflector_mul_self`,
  `Papers.arxiv_2506_19076.det_ridgeReflector`,
  `Papers.arxiv_2506_19076.isUnit_ridgeReflector`,
  `Papers.arxiv_2506_19076.inv_ridgeReflector`,
  `Papers.arxiv_2506_19076.ridgeReflector_mulVec_ofLp`,
  `Papers.arxiv_2506_19076.ridgeReflector_mulVec_ofLp_eq_ofLp_reflection`,
  `Papers.arxiv_2506_19076.ridgeReflector_mulVec_ofLp_self`,
  `Papers.arxiv_2506_19076.ridgeReflector_mulVec_ofLp_of_inner_eq_zero`,
  `Papers.arxiv_2506_19076.one_sub_ridgeReflector_mulVec_ofLp_eq_zero_iff`,
  `Papers.arxiv_2506_19076.ofLp_reflection_line_eq`.
- Section 2.1.2 (line 285, mirror equalities
  $\mathbf{g}_j - \mathbf{R}_{0j}\mathbf{g}_0 = (\mathbf{I} - \mathbf{R}_{0j})\mathbf{c}_{0j}$ and
  $\mathbf{g}_x - \mathbf{R}_{xy}\mathbf{g}_y = (\mathbf{I} - \mathbf{R}_{xy})\mathbf{c}_{xy}$):
  `Papers.arxiv_2506_19076.mirror_eq_of_mem_perpBisector`,
  `Papers.arxiv_2506_19076.mirror_eq_of_voronoi_ridge`,
  `Papers.arxiv_2506_19076.literal_site_reflector_residual_eq_sub`,
  `Papers.arxiv_2506_19076.literal_site_reflector_mirror_ne`.
- Section 2.2 (lines 296–298, closed-form recursive reflection from ridge endpoints and isometric
  non-amplification of error):
  `Papers.arxiv_2506_19076.endpointReflect`,
  `Papers.arxiv_2506_19076.endpointReflect_def`,
  `Papers.arxiv_2506_19076.endpointReflect_eq_reflection_line`,
  `Papers.arxiv_2506_19076.ofLp_endpointReflect_eq_ridgeReflector`,
  `Papers.arxiv_2506_19076.endpointReflect_involutive`,
  `Papers.arxiv_2506_19076.dist_endpointReflect_eq`,
  `Papers.arxiv_2506_19076.endpointReflect_eq_neighbor_of_voronoi_ridge`,
  `Papers.arxiv_2506_19076.planar_two_site_voronoi_ridge_witness`.

## Formalization Notes

- **Section 2.1.1 (`VoronoiFast.tex`, line 283) — ridge-vertex vs generator-variable notation in
  $\mathbf{u}_{ij}$ and $\mathbf{c}_{ij}$**: Section 2.1.1 introduces the two known vertices
  $\mathbf{p}_i, \mathbf{p}_j \in \mathbb{R}^2$ of a finite ridge $T_{ij}$, but writes
  $\mathbf{u}_{ij} = (\mathbf{g}_j - \mathbf{g}_i)/\lVert \mathbf{g}_j - \mathbf{g}_i\rVert$ and
  $\mathbf{c}_{ij} = (\mathbf{g}_i + \mathbf{g}_j)/2$ in terms of $\mathbf{g}_i, \mathbf{g}_j$
  rather than $(\mathbf{p}_j - \mathbf{p}_i)/\lVert \mathbf{p}_j - \mathbf{p}_i\rVert$ and
  $(\mathbf{p}_i + \mathbf{p}_j)/2$. `literal_site_reflector_residual_eq_sub` and
  `literal_site_reflector_mirror_ne` prove the resulting residual
  $\mathbf{g}_2 - \mathbf{g}_1 \ne 0$, while `mirror_eq_of_voronoi_ridge` holds using the ridge
  vertices.
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2506_19076

/-! ### Ridge Unit Direction, Midpoint, and $2 \times 2$ Reflector Matrix -/

/-- The normalized direction vector $\lVert q - p \rVert^{-1} (q - p)$ of a planar ridge with
endpoints $p, q \in \mathbb{R}^2$. -/
noncomputable def ridgeUnitDir (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖q - p‖⁻¹ • (q - p)

/-- Definitional equality for `ridgeUnitDir`. -/
lemma ridgeUnitDir_def (p q : EuclideanSpace ℝ (Fin 2)) :
    ridgeUnitDir p q = ‖q - p‖⁻¹ • (q - p) := by
  rfl

@[simp, grind =]
lemma ridgeUnitDir_self (p : EuclideanSpace ℝ (Fin 2)) : ridgeUnitDir p p = 0 := by
  simp [ridgeUnitDir]

/-- Reversing the order of the ridge endpoints negates `ridgeUnitDir`. -/
lemma ridgeUnitDir_swap (p q : EuclideanSpace ℝ (Fin 2)) :
    ridgeUnitDir q p = -ridgeUnitDir p q := by
  rw [ridgeUnitDir, ridgeUnitDir, norm_sub_rev, ← neg_sub q p, smul_neg]

/-- For distinct endpoints $p \ne q$, `ridgeUnitDir p q` has unit Euclidean norm. -/
theorem norm_ridgeUnitDir {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    ‖ridgeUnitDir p q‖ = 1 := by
  rw [ridgeUnitDir, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))

/-- For distinct endpoints $p \ne q$, `ridgeUnitDir p q` is nonzero. -/
theorem ridgeUnitDir_ne_zero {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    ridgeUnitDir p q ≠ 0 := by
  intro h
  have hnorm := norm_ridgeUnitDir hpq
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- If $p$ and $q$ lie on the perpendicular bisector of $g_1$ and $g_2$, then `ridgeUnitDir p q` is
orthogonal to the site difference $g_2 - g_1$. -/
theorem inner_ridgeUnitDir_sub_eq_zero {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ AffineSubspace.perpBisector g₁ g₂)
    (hq : q ∈ AffineSubspace.perpBisector g₁ g₂) :
    ⟪ridgeUnitDir p q, g₂ - g₁⟫ = 0 := by
  have horth : ⟪q - p, g₂ - g₁⟫ = 0 :=
    inner_vsub_vsub_of_dist_eq_of_dist_eq
      (AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hp)
      (AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hq)
  rw [ridgeUnitDir, real_inner_smul_left, horth, mul_zero]

/-- For distinct points $p \ne q$ in `EuclideanSpace ℝ (Fin 2)`, the direction submodule of
`line[ℝ, p, q]` is generated by `ridgeUnitDir p q`. -/
theorem direction_affineSpan_pair_eq_span_ridgeUnitDir {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) :
    line[ℝ, p, q].direction = ℝ ∙ ridgeUnitDir p q := by
  rw [direction_affineSpan, Set.pair_comm p q, vectorSpan_pair, vsub_eq_sub, ridgeUnitDir]
  have hne : ‖q - p‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
  exact (Submodule.span_singleton_smul_eq hne.isUnit (q - p)).symm

/-- The midpoint of a planar ridge with endpoints $p, q \in \mathbb{R}^2$. -/
noncomputable def ridgeMidpoint (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ p q

/-- Definitional equality for `ridgeMidpoint`. -/
lemma ridgeMidpoint_def (p q : EuclideanSpace ℝ (Fin 2)) :
    ridgeMidpoint p q = midpoint ℝ p q := by
  rfl

/-- Coordinate-vector formula $(1/2)(p + q)$ for `ridgeMidpoint`. -/
theorem ridgeMidpoint_eq_smul_add (p q : EuclideanSpace ℝ (Fin 2)) :
    ridgeMidpoint p q = (2 : ℝ)⁻¹ • (p + q) := by
  rw [ridgeMidpoint, midpoint_eq_smul_add, invOf_eq_inv]

@[simp, grind =]
lemma ridgeMidpoint_self (p : EuclideanSpace ℝ (Fin 2)) : ridgeMidpoint p p = p :=
  midpoint_self ℝ p

/-- Symmetry of `ridgeMidpoint` in its two endpoints. -/
theorem ridgeMidpoint_comm (p q : EuclideanSpace ℝ (Fin 2)) :
    ridgeMidpoint p q = ridgeMidpoint q p :=
  midpoint_comm p q

/-- The midpoint `ridgeMidpoint p q` lies on the affine line `line[ℝ, p, q]`. -/
theorem ridgeMidpoint_mem_affineSpan_pair (p q : EuclideanSpace ℝ (Fin 2)) :
    ridgeMidpoint p q ∈ line[ℝ, p, q] := by
  rw [ridgeMidpoint]
  exact AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) p q

/-- If $p$ and $q$ lie on the perpendicular bisector of $g_1$ and $g_2$, then their midpoint
`ridgeMidpoint p q` also lies on `AffineSubspace.perpBisector g₁ g₂`. -/
theorem ridgeMidpoint_mem_perpBisector {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ AffineSubspace.perpBisector g₁ g₂)
    (hq : q ∈ AffineSubspace.perpBisector g₁ g₂) :
    ridgeMidpoint p q ∈ AffineSubspace.perpBisector g₁ g₂ :=
  affineSpan_pair_le_of_mem_of_mem hp hq (ridgeMidpoint_mem_affineSpan_pair p q)

/-- The $2 \times 2$ reflector matrix $\mathbf{R}(u) = 2 u u^\top - \mathbf{I}$ associated with a
direction vector $u \in \mathbb{R}^2$. -/
noncomputable def ridgeReflector (u : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • Matrix.of (fun i j ↦ u.ofLp i * u.ofLp j) - 1

/-- Definitional equality for `ridgeReflector`. -/
lemma ridgeReflector_def (u : EuclideanSpace ℝ (Fin 2)) :
    ridgeReflector u = (2 : ℝ) • Matrix.of (fun i j ↦ u.ofLp i * u.ofLp j) - 1 := by
  rfl

@[simp, grind =]
lemma ridgeReflector_apply (u : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ridgeReflector u i j = 2 * (u.ofLp i * u.ofLp j) - if i = j then 1 else 0 := by
  simp [ridgeReflector, Matrix.one_apply]

@[simp]
lemma ridgeReflector_neg (u : EuclideanSpace ℝ (Fin 2)) :
    ridgeReflector (-u) = ridgeReflector u := by
  ext i j
  simp

/-- Every reflector matrix `ridgeReflector u` is symmetric. -/
@[simp]
theorem transpose_ridgeReflector (u : EuclideanSpace ℝ (Fin 2)) :
    (ridgeReflector u).transpose = ridgeReflector u := by
  ext i j
  simp [mul_comm, eq_comm]

private lemma inner_fin_two_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma ofLp_sq_sum_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    u.ofLp 0 * u.ofLp 0 + u.ofLp 1 * u.ofLp 1 = 1 := by
  have h : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rwa [inner_fin_two_eq] at h

/-- When $\lVert u \rVert = 1$, the reflector matrix `ridgeReflector u` is involutive
($\mathbf{R}^2 = \mathbf{I}$). -/
theorem ridgeReflector_mul_self {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ridgeReflector u * ridgeReflector u = 1 := by
  have hsq := ofLp_sq_sum_eq_one hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ridgeReflector_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
  · linear_combination 4 * u.ofLp 0 * u.ofLp 0 * hsq
  · linear_combination 4 * u.ofLp 0 * u.ofLp 1 * hsq
  · linear_combination 4 * u.ofLp 1 * u.ofLp 0 * hsq
  · linear_combination 4 * u.ofLp 1 * u.ofLp 1 * hsq

/-- When $\lVert u \rVert = 1$, `ridgeReflector u` is an improper orthogonal transformation with
determinant $-1$. -/
theorem det_ridgeReflector {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (ridgeReflector u).det = -1 := by
  have hsq := ofLp_sq_sum_eq_one hu
  rw [Matrix.det_fin_two]
  simp only [ridgeReflector_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, sub_zero]
  linear_combination -2 * hsq

/-- When $\lVert u \rVert = 1$, `ridgeReflector u` is a unit in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_ridgeReflector {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    IsUnit (ridgeReflector u) :=
  ⟨⟨ridgeReflector u, ridgeReflector u, ridgeReflector_mul_self hu, ridgeReflector_mul_self hu⟩,
    rfl⟩

/-- When $\lVert u \rVert = 1$, the nonsingular inverse of `ridgeReflector u` equals itself. -/
theorem inv_ridgeReflector {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (ridgeReflector u)⁻¹ = ridgeReflector u :=
  Matrix.inv_eq_right_inv (ridgeReflector_mul_self hu)

/-- Action of `ridgeReflector u` on coordinate vectors in terms of the Euclidean inner product:
$(2 u u^\top - \mathbf{I}) v = 2 \langle u, v \rangle u - v$. -/
theorem ridgeReflector_mulVec_ofLp (u v : EuclideanSpace ℝ (Fin 2)) :
    ridgeReflector u *ᵥ v.ofLp = ((2 * ⟪u, v⟫) • u - v).ofLp := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inner_fin_two_eq]
  fin_cases i <;>
    simp only [ridgeReflector_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      zero_ne_one, one_ne_zero, sub_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

/-- When $\lVert u \rVert = 1$, multiplying `v.ofLp` by `ridgeReflector u` computes the orthogonal
reflection of $v$ across the line submodule $\mathbb{R} \cdot u$. -/
theorem ridgeReflector_mulVec_ofLp_eq_ofLp_reflection {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    ridgeReflector u *ᵥ v.ofLp = ((ℝ ∙ u).reflection v).ofLp := by
  rw [ridgeReflector_mulVec_ofLp, Submodule.reflection_singleton_apply, hu]
  simp [two_smul, two_mul, ← add_smul]

/-- Every unit vector $u$ lies in the $+1$-eigenspace of `ridgeReflector u`. -/
theorem ridgeReflector_mulVec_ofLp_self {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ridgeReflector u *ᵥ u.ofLp = u.ofLp := by
  rw [ridgeReflector_mulVec_ofLp_eq_ofLp_reflection hu,
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)]

/-- Any vector $v$ orthogonal to a unit vector $u$ lies in the $-1$-eigenspace of
`ridgeReflector u`. -/
theorem ridgeReflector_mulVec_ofLp_of_inner_eq_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ridgeReflector u *ᵥ v.ofLp = -v.ofLp := by
  rw [ridgeReflector_mulVec_ofLp_eq_ofLp_reflection hu,
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huv)]
  rfl

/-- For a unit vector $u$, the kernel of $\mathbf{I} - \mathbf{R}(u)$ consists precisely of the
line $\mathbb{R} \cdot u$. -/
theorem one_sub_ridgeReflector_mulVec_ofLp_eq_zero_iff {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) :
    (1 - ridgeReflector u) *ᵥ v.ofLp = 0 ↔ v ∈ ℝ ∙ u := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm,
    ridgeReflector_mulVec_ofLp_eq_ofLp_reflection hu, (WithLp.ofLp_injective 2).eq_iff,
    Submodule.reflection_eq_self_iff]

private lemma submodule_reflection_congr {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂)
    (v : EuclideanSpace ℝ (Fin 2)) :
    K₁.reflection v = K₂.reflection v := by
  subst h
  rfl

/-- Coordinate representation of Euclidean reflection across a planar line `line[ℝ, p, q]` with
$p \ne q$ in terms of `ridgeReflector (ridgeUnitDir p q)` and `ridgeMidpoint p q`:
$\mathrm{refl}_{pq}(x) = \mathbf{R}_{pq} x + (\mathbf{I} - \mathbf{R}_{pq}) c_{pq}$. -/
theorem ofLp_reflection_line_eq {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (reflection line[ℝ, p, q] x).ofLp =
      ridgeReflector (ridgeUnitDir p q) *ᵥ x.ofLp +
        (1 - ridgeReflector (ridgeUnitDir p q)) *ᵥ (ridgeMidpoint p q).ofLp := by
  rw [reflection_apply_of_mem line[ℝ, p, q] x (ridgeMidpoint_mem_affineSpan_pair p q),
    vsub_eq_sub, vadd_eq_add,
    submodule_reflection_congr (direction_affineSpan_pair_eq_span_ridgeUnitDir hpq),
    WithLp.ofLp_add, ← ridgeReflector_mulVec_ofLp_eq_ofLp_reflection (norm_ridgeUnitDir hpq),
    WithLp.ofLp_sub, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-! ### Mirror Equalities and Literal Site-Variable Residual Identity -/

/-- Mirror equality for any two distinct sites $g_1 \ne g_2$ and any two distinct points $p \ne q$
on their perpendicular bisector:
$g_2 - \mathbf{R}_{pq} g_1 = (\mathbf{I} - \mathbf{R}_{pq}) c_{pq}$. -/
theorem mirror_eq_of_mem_perpBisector {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)}
    (hg : g₁ ≠ g₂) (hpq : p ≠ q)
    (hp : p ∈ AffineSubspace.perpBisector g₁ g₂)
    (hq : q ∈ AffineSubspace.perpBisector g₁ g₂) :
    g₂.ofLp - ridgeReflector (ridgeUnitDir p q) *ᵥ g₁.ofLp =
      (1 - ridgeReflector (ridgeUnitDir p q)) *ᵥ (ridgeMidpoint p q).ofLp := by
  have hrefl : reflection line[ℝ, p, q] g₁ = g₂ := by
    rw [eq_reflection_of_eq_subspace
      (affineSpan_pair_eq_perpBisector_of_mem_perpBisector hg hpq hp hq)]
    exact reflection_perpBisector_left g₁ g₂
  have hcoord := ofLp_reflection_line_eq hpq g₁
  rw [hrefl] at hcoord
  exact sub_eq_of_eq_add' hcoord

/-- Mirror equality for adjacent planar Voronoi generators $g_1, g_2 \in S$ ($g_1 \ne g_2$) across
a shared Voronoi ridge with distinct vertices $p \ne q$:
$g_2 - \mathbf{R}_{pq} g_1 = (\mathbf{I} - \mathbf{R}_{pq}) c_{pq}$. -/
theorem mirror_eq_of_voronoi_ridge {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₁ g₂ p q : EuclideanSpace ℝ (Fin 2)}
    (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S) (hg : g₁ ≠ g₂) (hpq : p ≠ q)
    (hp : p ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂)
    (hq : q ∈ Metric.voronoiCell S g₁ ∩ Metric.voronoiCell S g₂) :
    g₂.ofLp - ridgeReflector (ridgeUnitDir p q) *ᵥ g₁.ofLp =
      (1 - ridgeReflector (ridgeUnitDir p q)) *ᵥ (ridgeMidpoint p q).ofLp :=
  mirror_eq_of_mem_perpBisector hg hpq
    (voronoiCell_inter_subset_perpBisector hg₁ hg₂ hp)
    (voronoiCell_inter_subset_perpBisector hg₁ hg₂ hq)

/-- Exact residual when two distinct site vectors $g_1 \ne g_2$ are substituted directly into
`ridgeUnitDir` and `ridgeMidpoint` in place of ridge vertices: because $g_2 - g_1$ spans the
$+1$-eigenspace of `ridgeReflector (ridgeUnitDir g₁ g₂)`, the mirror-system residual equals
$g_2 - g_1$ rather than $0$. -/
theorem literal_site_reflector_residual_eq_sub {g₁ g₂ : EuclideanSpace ℝ (Fin 2)}
    (hg : g₁ ≠ g₂) :
    g₂.ofLp - ridgeReflector (ridgeUnitDir g₁ g₂) *ᵥ g₁.ofLp -
      (1 - ridgeReflector (ridgeUnitDir g₁ g₂)) *ᵥ (ridgeMidpoint g₁ g₂).ofLp =
      (g₂ - g₁).ofLp := by
  have hmem : g₂ - g₁ ∈ ℝ ∙ ridgeUnitDir g₁ g₂ := by
    rw [← direction_affineSpan_pair_eq_span_ridgeUnitDir hg, direction_affineSpan,
      Set.pair_comm g₁ g₂, vectorSpan_pair, vsub_eq_sub]
    exact Submodule.mem_span_singleton_self (g₂ - g₁)
  have hker :
      (1 - ridgeReflector (ridgeUnitDir g₁ g₂)) *ᵥ (g₂ - g₁).ofLp = 0 :=
    (one_sub_ridgeReflector_mulVec_ofLp_eq_zero_iff (norm_ridgeUnitDir hg)).mpr hmem
  have hR_diff :
      ridgeReflector (ridgeUnitDir g₁ g₂) *ᵥ (g₂ - g₁).ofLp = (g₂ - g₁).ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact hker.symm
  have hmid : (ridgeMidpoint g₁ g₂).ofLp = (2 : ℝ)⁻¹ • (g₁.ofLp + g₂.ofLp) := by
    rw [ridgeMidpoint_eq_smul_add]
    rfl
  have hlin :
      g₂.ofLp - ridgeReflector (ridgeUnitDir g₁ g₂) *ᵥ g₁.ofLp -
        (1 - ridgeReflector (ridgeUnitDir g₁ g₂)) *ᵥ (ridgeMidpoint g₁ g₂).ofLp =
        (2 : ℝ)⁻¹ • (g₂ - g₁).ofLp +
          (2 : ℝ)⁻¹ • (ridgeReflector (ridgeUnitDir g₁ g₂) *ᵥ (g₂ - g₁).ofLp) := by
    rw [hmid, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      WithLp.ofLp_sub, Matrix.mulVec_sub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin, hR_diff, ← add_smul]
  norm_num

/-- For every pair of distinct sites $g_1 \ne g_2$ in `EuclideanSpace ℝ (Fin 2)`, the mirror
equality fails if `ridgeUnitDir` and `ridgeMidpoint` are evaluated at $(g_1, g_2)$ instead of
ridge vertices. -/
theorem literal_site_reflector_mirror_ne {g₁ g₂ : EuclideanSpace ℝ (Fin 2)}
    (hg : g₁ ≠ g₂) :
    g₂.ofLp - ridgeReflector (ridgeUnitDir g₁ g₂) *ᵥ g₁.ofLp ≠
      (1 - ridgeReflector (ridgeUnitDir g₁ g₂)) *ᵥ (ridgeMidpoint g₁ g₂).ofLp := by
  intro heq
  have hres := literal_site_reflector_residual_eq_sub hg
  rw [heq, sub_self] at hres
  exact sub_ne_zero.mpr hg.symm (WithLp.ofLp_injective 2 hres.symm)

/-! ### Closed-Form Endpoint Reflection Formula and Isometric Error Stability -/

/-- Closed-form reflection of a generator $g_0 \in \mathbb{R}^2$ across the line through ridge
endpoints $p_0, p_i \in \mathbb{R}^2$:
$2 p_0 + \frac{2 \langle p_i - p_0, g_0 - p_0 \rangle}{\langle p_i - p_0, p_i - p_0 \rangle}
(p_i - p_0) - g_0$. -/
noncomputable def endpointReflect (p₀ pᵢ g₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • p₀ + (2 * ⟪pᵢ - p₀, g₀ - p₀⟫ / ⟪pᵢ - p₀, pᵢ - p₀⟫) • (pᵢ - p₀) - g₀

/-- Definitional equality for `endpointReflect`. -/
lemma endpointReflect_def (p₀ pᵢ g₀ : EuclideanSpace ℝ (Fin 2)) :
    endpointReflect p₀ pᵢ g₀ =
      (2 : ℝ) • p₀ + (2 * ⟪pᵢ - p₀, g₀ - p₀⟫ / ⟪pᵢ - p₀, pᵢ - p₀⟫) • (pᵢ - p₀) - g₀ := by
  rfl

/-- For distinct ridge endpoints $p_0 \ne p_i$, `endpointReflect p₀ pᵢ g₀` agrees with the
Euclidean orthogonal reflection `reflection line[ℝ, p₀, pᵢ] g₀`. -/
theorem endpointReflect_eq_reflection_line {p₀ pᵢ : EuclideanSpace ℝ (Fin 2)}
    (hp : p₀ ≠ pᵢ) (g₀ : EuclideanSpace ℝ (Fin 2)) :
    endpointReflect p₀ pᵢ g₀ = reflection line[ℝ, p₀, pᵢ] g₀ := by
  have hv_ne : pᵢ - p₀ ≠ 0 := sub_ne_zero.mpr hp.symm
  have hnorm_sq_ne : ‖pᵢ - p₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
  have hdir : line[ℝ, p₀, pᵢ].direction = ℝ ∙ (pᵢ - p₀) := by
    rw [direction_affineSpan, Set.pair_comm p₀ pᵢ, vectorSpan_pair, vsub_eq_sub]
  rw [reflection_apply_of_mem line[ℝ, p₀, pᵢ] g₀ (left_mem_affineSpan_pair ℝ p₀ pᵢ),
    vsub_eq_sub, vadd_eq_add, submodule_reflection_congr hdir,
    Submodule.reflection_singleton_apply, endpointReflect, real_inner_self_eq_norm_sq]
  have hscal :
      (2 : ℝ) * ⟪pᵢ - p₀, g₀ - p₀⟫ / ‖pᵢ - p₀‖ ^ 2 =
        (2 : ℝ) * (⟪pᵢ - p₀, g₀ - p₀⟫ / ‖pᵢ - p₀‖ ^ 2) := by
    field_simp [hnorm_sq_ne]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hscal, mul_smul, two_smul ℝ, two_smul ℝ, two_smul ℕ]
  abel

/-- Coordinate equivalence between `endpointReflect` and the $2 \times 2$ reflector-midpoint
representation for any distinct endpoints $p_0 \ne p_i$. -/
theorem ofLp_endpointReflect_eq_ridgeReflector {p₀ pᵢ : EuclideanSpace ℝ (Fin 2)}
    (hp : p₀ ≠ pᵢ) (g₀ : EuclideanSpace ℝ (Fin 2)) :
    (endpointReflect p₀ pᵢ g₀).ofLp =
      ridgeReflector (ridgeUnitDir p₀ pᵢ) *ᵥ g₀.ofLp +
        (1 - ridgeReflector (ridgeUnitDir p₀ pᵢ)) *ᵥ (ridgeMidpoint p₀ pᵢ).ofLp := by
  rw [endpointReflect_eq_reflection_line hp, ofLp_reflection_line_eq hp]

/-- Reflecting twice across distinct endpoints $p_0 \ne p_i$ via `endpointReflect` recovers the
original point. -/
theorem endpointReflect_involutive {p₀ pᵢ : EuclideanSpace ℝ (Fin 2)} (hp : p₀ ≠ pᵢ) :
    Function.Involutive (endpointReflect p₀ pᵢ) := by
  intro x
  rw [endpointReflect_eq_reflection_line hp, endpointReflect_eq_reflection_line hp]
  exact reflection_reflection line[ℝ, p₀, pᵢ] x

/-- `endpointReflect p₀ pᵢ` is a Euclidean isometry when $p_0 \ne p_i$: any perturbation between an
exact generator $x$ and a perturbed estimate $y$ is preserved without amplification. -/
theorem dist_endpointReflect_eq {p₀ pᵢ : EuclideanSpace ℝ (Fin 2)} (hp : p₀ ≠ pᵢ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (endpointReflect p₀ pᵢ x) (endpointReflect p₀ pᵢ y) = dist x y := by
  rw [endpointReflect_eq_reflection_line hp, endpointReflect_eq_reflection_line hp]
  exact (reflection line[ℝ, p₀, pᵢ]).dist_map x y

/-- Given two distinct sites $g_0, g_i \in S$ sharing two distinct Voronoi ridge points
$p_0 \ne p_i$, applying the closed-form formula `endpointReflect p₀ pᵢ` to $g_0$ recovers the
adjacent generator $g_i$. -/
theorem endpointReflect_eq_neighbor_of_voronoi_ridge
    {S : Set (EuclideanSpace ℝ (Fin 2))} {g₀ gᵢ p₀ pᵢ : EuclideanSpace ℝ (Fin 2)}
    (hg₀ : g₀ ∈ S) (hgᵢ : gᵢ ∈ S) (hg : g₀ ≠ gᵢ) (hp : p₀ ≠ pᵢ)
    (hp₀ : p₀ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S gᵢ)
    (hpᵢ : pᵢ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S gᵢ) :
    endpointReflect p₀ pᵢ g₀ = gᵢ := by
  rw [endpointReflect_eq_reflection_line hp]
  exact reflection_ridgeLine_eq_right hg₀ hgᵢ hg hp hp₀ hpᵢ

/-! ### Concrete Planar Two-Site Voronoi Benchmark and Errata Witness -/

/-- Concrete planar benchmark on $S = \{(-1, 0), (1, 0)\} \subseteq \mathbb{R}^2$ with vertical
Voronoi ridge vertices $p_0 = (0, -1)$ and $p_1 = (0, 1)$, witnessing joint inhabitation of the
Voronoi ridge hypotheses, exact generator recovery by `endpointReflect`, the ridge-vertex mirror
equality, and failure of the literal site-coordinate mirror equality. -/
theorem planar_two_site_voronoi_ridge_witness :
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {g₀, g₁}
    g₀ ∈ S ∧ g₁ ∈ S ∧ g₀ ≠ g₁ ∧ p₀ ≠ p₁ ∧
      p₀ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S g₁ ∧
      p₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S g₁ ∧
      endpointReflect p₀ p₁ g₀ = g₁ ∧
      g₁.ofLp - ridgeReflector (ridgeUnitDir p₀ p₁) *ᵥ g₀.ofLp =
        (1 - ridgeReflector (ridgeUnitDir p₀ p₁)) *ᵥ (ridgeMidpoint p₀ p₁).ofLp ∧
      g₁.ofLp - ridgeReflector (ridgeUnitDir g₀ g₁) *ᵥ g₀.ofLp ≠
        (1 - ridgeReflector (ridgeUnitDir g₀ g₁)) *ᵥ (ridgeMidpoint g₀ g₁).ofLp := by
  dsimp only
  set g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  set g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  set p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {g₀, g₁}
  have hg₀ : g₀ ∈ S := Set.mem_insert g₀ {g₁}
  have hg₁ : g₁ ∈ S := Set.mem_insert_of_mem g₀ rfl
  have hg : g₀ ≠ g₁ := by
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    norm_num [g₀, g₁] at h0
  have hp : p₀ ≠ p₁ := by
    intro h
    have h1 := congr_fun (congrArg WithLp.ofLp h) 1
    norm_num [p₀, p₁] at h1
  have hp₀_eq : dist p₀ g₀ = dist p₀ g₁ := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [p₀, g₀, g₁, Real.dist_eq]
  have hp₁_eq : dist p₁ g₀ = dist p₁ g₁ := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [p₁, g₀, g₁, Real.dist_eq]
  have hp₀ : p₀ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S g₁ := by
    refine ⟨Metric.mem_voronoiCell_iff.mpr ?_, Metric.mem_voronoiCell_iff.mpr ?_⟩
    · rintro z (rfl | rfl)
      · exact le_rfl
      · exact hp₀_eq.le
    · rintro z (rfl | rfl)
      · exact hp₀_eq.ge
      · exact le_rfl
  have hp₁ : p₁ ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S g₁ := by
    refine ⟨Metric.mem_voronoiCell_iff.mpr ?_, Metric.mem_voronoiCell_iff.mpr ?_⟩
    · rintro z (rfl | rfl)
      · exact le_rfl
      · exact hp₁_eq.le
    · rintro z (rfl | rfl)
      · exact hp₁_eq.ge
      · exact le_rfl
  exact ⟨hg₀, hg₁, hg, hp, hp₀, hp₁,
    endpointReflect_eq_neighbor_of_voronoi_ridge hg₀ hg₁ hg hp hp₀ hp₁,
    mirror_eq_of_voronoi_ridge hg₀ hg₁ hg hp hp₀ hp₁,
    literal_site_reflector_mirror_ne hg⟩

end Papers.arxiv_2506_19076

end
