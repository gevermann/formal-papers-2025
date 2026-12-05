module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Thuillier, "Meshing method to build a
   centrosymmetric matrix to solve partial differential equations on an irreducible domain
   including a planar symmetry", arXiv:2503.08227 (v1), https://arxiv.org/abs/2503.08227v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08227.SymmetryMeshing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3D Poisson Finite-Difference Example and Source Note Witnesses

This module formalizes Section 3 of T. Thuillier (`arXiv:2503.08227v1`), constructing the
36-node `3 × 3 × 4` finite-difference discretization of `Δf = ρ` on a rectangular box with
grid spacings `h_x = 1/2`, `h_y = 1/3`, `h_z = 1/4`, symmetry plane `Π : z = (3/2) h_z`,
Neumann BCs on `(yOz)` (`i = 0`) and `(xOz)` (`j = 0`) excluding Dirichlet faces, Dirichlet BCs on
the remaining boundary faces (`i = 2 ∨ j = 2 ∨ k = 0 ∨ k = 3`), and interior PDE nodes at
`(1, 1, 1)` and `(1, 1, 2)`.

## Main declarations

* `Papers.arxiv_2503_08227.GridIdx`, `Papers.arxiv_2503_08227.gridPoint`,
  `Papers.arxiv_2503_08227.boxSymmetryNormal`,
  `Papers.arxiv_2503_08227.boxSymmetryOrigin`,
  `Papers.arxiv_2503_08227.planeReflection_box_apply`,
  `Papers.arxiv_2503_08227.planeReflection_box_linear_apply`,
  `Papers.arxiv_2503_08227.planeReflection_gridPoint`:
  physical box grid coordinates in `EuclideanSpace ℝ (Fin 3)` and proof that `Π : z = 3/8`
  reflects `(i, j, k)` to `(i, j, k.rev)` while separating `k < 2` strictly on one side.
* `Papers.arxiv_2503_08227.classicalGridEquiv`,
  `Papers.arxiv_2503_08227.centrosymGridEquiv`,
  `Papers.arxiv_2503_08227.boxBCType`,
  `Papers.arxiv_2503_08227.boxBCType_interior_iff`,
  `Papers.arxiv_2503_08227.boxBCType_interior_neumann_witness`,
  `Papers.arxiv_2503_08227.poissonStencilCoeff`,
  `Papers.arxiv_2503_08227.poissonBoxMatrix`:
  7-point Poisson FDM stencil with ghost-node Neumann elimination, integer-entry verification
  at `(h_x, h_y, h_z) = (1/2, 1/3, 1/4)`, node classification into interior/Dirichlet/Neumann,
  and classical vs. centrosymmetric node orderings.
* `Papers.arxiv_2503_08227.poissonBoxCentrosymMatrix_isCentrosymmetric`,
  `Papers.arxiv_2503_08227.not_poissonBoxClassicalMatrix_isCentrosymmetric`,
  `Papers.arxiv_2503_08227.poissonBoxRHS`,
  `Papers.arxiv_2503_08227.poissonBox_mulVec_dirichlet`,
  `Papers.arxiv_2503_08227.poissonBox_mulVec_nonDirichlet`,
  `Papers.arxiv_2503_08227.poissonBox_mulVec_eq_rhs_of_discretePDE`:
  proof that the centrosymmetric numbering produces an integral centrosymmetric `36 × 36`
  matrix, whereas classical lexicographic numbering fails centrosymmetry; exact linear system
  equation `A X = b` independent of `ρ, c, q, q'`.
* `Papers.arxiv_2503_08227.boxNeighbors`, `Papers.arxiv_2503_08227.boxOutwardNormal`,
  `Papers.arxiv_2503_08227.boxStencilWeight`,
  `Papers.arxiv_2503_08227.boxNeighbors_rev`,
  `Papers.arxiv_2503_08227.boxOutwardNormal_equivariant`,
  `Papers.arxiv_2503_08227.poissonBoxMatrix_centrosym_eq_neighborStarStencilMatrix`,
  `Papers.arxiv_2503_08227.poissonBoxCentrosymMatrix_isCentrosymmetric_of_neighborStar`:
  bridge identifying the Section 3 `36 × 36` Poisson matrix with Section 2's
  `neighborStarStencilMatrix` and deducing centrosymmetry via
  `neighborStarStencilMatrix_isCentrosymmetric`.
* `Papers.arxiv_2503_08227.eq_laplacian_printed_constant_counterexample`,
  `Papers.arxiv_2503_08227.sec3_printed_bc_planes_not_centrosymmetric`,
  `Papers.arxiv_2503_08227.box_neumann_face_zero_index`,
  `Papers.arxiv_2503_08227.poissonBoxIntMatrix_centrosym_witness`:
  compiling counterexamples, index-convention checks, and integer witness for Section 3.

## Source correspondence

* `elsarticle-num-names.tex`, Section 3, Eqs. `\eqref{eq:poisson}`–`\eqref{eq:neumann}`:
  3D Poisson FDM discretization on `i ∈ [0,2]`, `j ∈ [0,2]`, `k ∈ [0,3]` (`N' = 36`, `N = 18`)
  with `h_x = 1/2`, `h_y = 1/3`, `h_z = 1/4`, symmetry plane `z = (3/2) h_z`, classical vs.
  centrosymmetric matrix filling.

## Source notes

* `\label{eq:laplacian}` (line 225) prints `-2 (h_x⁻² + h_y⁻² + h_y⁻²) f_{i,j,k}` instead of
  `-2 (h_x⁻² + h_y⁻² + h_z⁻²) f_{i,j,k}`, failing constant-mode annihilation `Δ1 = 0` when
  `h_y ≠ h_z` (`eq_laplacian_printed_constant_counterexample`).
* Section 3 (lines 217, 238, and 242) prints `(xOy)` and `(xOz)` for the Neumann planes,
  mislabelling `(yOz)` as Dirichlet while writing its Neumann ghost-point equation, and writes
  `j = 1` and `i = 1` instead of `j = 0` and `i = 0`; placing Neumann BCs on `(xOy)` (`k = 0`)
  and Dirichlet on `k = 3` breaks `Π`-symmetry and destroys centrosymmetry
  (`sec3_printed_bc_planes_not_centrosymmetric`, `box_neumann_face_zero_index`).
-/

public section

namespace Papers.arxiv_2503_08227

open scoped Matrix RealInnerProductSpace

/-! ### 1. 3D Box Grid, Physical Coordinates, and Reflection Geometry -/

section BoxGrid

/-- 3D grid index `(i, j, k) ∈ {0,1,2} × {0,1,2} × {0,1,2,3}` (`N' = 36` nodes). -/
abbrev GridIdx : Type := Fin 3 × Fin 3 × Fin 4

/-- Half-grid index `(i, j, k) ∈ {0,1,2} × {0,1,2} × {0,1}` (`N = 18` nodes on `k < 2`). -/
abbrev HalfGridIdx : Type := Fin 3 × Fin 3 × Fin 2

/-- Mesh spacings `(h_x, h_y, h_z) = (1/2, 1/3, 1/4)` from Section 3. -/
@[expose] noncomputable def hxBox : ℝ := 1 / 2
/-- Mesh spacing `h_y = 1/3` from Section 3. -/
@[expose] noncomputable def hyBox : ℝ := 1 / 3
/-- Mesh spacing `h_z = 1/4` from Section 3. -/
@[expose] noncomputable def hzBox : ℝ := 1 / 4

/-- `hxBox⁻¹ ^ 2 = 4`. -/
theorem hxBox_inv_sq : hxBox⁻¹ ^ 2 = (4 : ℝ) := by norm_num [hxBox]
/-- `hyBox⁻¹ ^ 2 = 9`. -/
theorem hyBox_inv_sq : hyBox⁻¹ ^ 2 = (9 : ℝ) := by norm_num [hyBox]
/-- `hzBox⁻¹ ^ 2 = 16`. -/
theorem hzBox_inv_sq : hzBox⁻¹ ^ 2 = (16 : ℝ) := by norm_num [hzBox]

/-- Physical Euclidean point `OM_n = i h_x e_x + j h_y e_y + k h_z e_z` in
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def gridPoint (hx hy hz : ℝ) (p : GridIdx) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(p.1 : ℝ) * hx, (p.2.1 : ℝ) * hy, (p.2.2 : ℝ) * hz]

/-- Origin on the symmetry plane `Π : z = (3/2) h_z`. -/
@[expose] noncomputable def boxSymmetryOrigin (hz : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, (3 / 2 : ℝ) * hz]

/-- Unit normal vector `e_z` perpendicular to the symmetry plane `Π`. -/
@[expose] noncomputable def boxSymmetryNormal : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- Signed normal distance from `gridPoint hx hy hz (i, j, k)` to `Π : z = (3/2) h_z`. -/
theorem inner_gridPoint_boxSymmetryNormal (hx hy hz : ℝ) (p : GridIdx) :
    ⟪gridPoint hx hy hz p -ᵥ boxSymmetryOrigin hz, boxSymmetryNormal⟫ =
      ((p.2.2 : ℝ) - 3 / 2) * hz := by
  simp [gridPoint, boxSymmetryOrigin, boxSymmetryNormal, vsub_eq_sub,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- Every grid node with `k < 2` lies strictly on one open half-space of `Π` (for `0 < hz`),
namely `⟪gridPoint -ᵥ p₀, -e_z⟫ > 0`. -/
theorem halfGrid_strict_side {hx hy hz : ℝ} (hhz : 0 < hz) (p : HalfGridIdx) :
    0 < ⟪gridPoint hx hy hz (p.1, p.2.1, Fin.castAdd 2 p.2.2) -ᵥ boxSymmetryOrigin hz,
      -boxSymmetryNormal⟫ := by
  rw [inner_neg_right, inner_gridPoint_boxSymmetryNormal]
  have hk : (p.2.2 : ℝ) ≤ 1 := by
    have : (p.2.2 : ℕ) ≤ 1 := Nat.le_of_lt_succ p.2.2.isLt
    exact_mod_cast this
  simp only [Fin.val_castAdd]
  nlinarith

private lemma boxSymmetryPlane_starProjection (hz : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (symmetryPlane (boxSymmetryOrigin hz) boxSymmetryNormal).direction.starProjection w =
      WithLp.toLp 2 ![w 0, w 1, 0] := by
  have hdir :
      (symmetryPlane (boxSymmetryOrigin hz) boxSymmetryNormal).direction =
        (Submodule.span ℝ {boxSymmetryNormal})ᗮ := by
    rw [symmetryPlane_def, AffineSubspace.direction_mk']
  set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![w 0, w 1, 0]
  have hu_mem : u ∈ (symmetryPlane (boxSymmetryOrigin hz) boxSymmetryNormal).direction := by
    rw [hdir, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [u, boxSymmetryNormal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
  have hwu_orth : w - u ∈
      (symmetryPlane (boxSymmetryOrigin hz) boxSymmetryNormal).directionᗮ := by
    rw [hdir, Submodule.orthogonal_orthogonal]
    have hwu : w - u = (w 2) • boxSymmetryNormal := by
      ext c
      fin_cases c <;> simp [u, boxSymmetryNormal]
    rw [hwu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hadd : u + (w - u) = w := add_sub_cancel u w
  let K := (symmetryPlane (boxSymmetryOrigin hz) boxSymmetryNormal).direction
  change K.starProjection w = u
  calc K.starProjection w
      = K.starProjection (u + (w - u)) := by rw [hadd]
    _ = K.starProjection u + K.starProjection (w - u) := map_add _ _ _
    _ = u + 0 := by
        rw [K.starProjection_eq_self_iff.mpr hu_mem,
          K.starProjection_apply_eq_zero_iff.mpr hwu_orth]
    _ = u := add_zero u

/-- Explicit coordinate formula for reflection across `Π : z = (3/2) h_z`. -/
theorem planeReflection_box_apply (hz : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal x =
      WithLp.toLp 2 ![x 0, x 1, 3 * hz - x 2] := by
  let _ : Nonempty (symmetryPlane (boxSymmetryOrigin hz) boxSymmetryNormal) :=
    nonempty_symmetryPlane _ _
  rw [planeReflection_def, EuclideanGeometry.reflection_apply_of_mem _ _
    (self_mem_symmetryPlane _ _), Submodule.reflection_apply, boxSymmetryPlane_starProjection]
  ext c
  fin_cases c <;>
    simp [boxSymmetryOrigin, vsub_eq_sub, vadd_eq_add] <;> ring

/-- Explicit coordinate formula for the linear part of reflection across `Π : z = (3/2) h_z`. -/
theorem planeReflection_box_linear_apply (hz : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal).linearIsometryEquiv v =
      WithLp.toLp 2 ![v 0, v 1, -v 2] := by
  have h := (planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal).map_vadd 0 v
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  have hlin : (planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal).linearIsometryEquiv v =
      planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal v -
        planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal 0 :=
    eq_sub_of_add_eq h.symm
  rw [hlin, planeReflection_box_apply, planeReflection_box_apply]
  ext c
  fin_cases c <;> simp

/-- Reflection across `Π : z = (3/2) h_z` sends `gridPoint hx hy hz (i, j, k)` exactly to
`gridPoint hx hy hz (i, j, k.rev)`. -/
theorem planeReflection_gridPoint (hx hy hz : ℝ) (p : GridIdx) :
    planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal (gridPoint hx hy hz p) =
      gridPoint hx hy hz (p.1, p.2.1, p.2.2.rev) := by
  rw [planeReflection_box_apply]
  rcases p with ⟨i, j, k⟩
  fin_cases k <;> ext c <;> fin_cases c <;>
    simp [gridPoint, Fin.rev] <;> ring

end BoxGrid

/-! ### 2. Classical vs. Centrosymmetric Numberings on `Fin 36` -/

section Numberings

/-- Equivalence `Fin 3 × Fin 3 × Fin 2 ≃ Fin 18`. -/
@[expose] def halfGridEquiv : HalfGridIdx ≃ Fin 18 :=
  (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 2)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv)

/-- Classical lexicographic numbering `GridIdx ≃ Fin 36`: `(i, j, k) ↦ 12 i + 4 j + k`. -/
@[expose] def classicalGridEquiv : GridIdx ≃ Fin 36 :=
  (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 4)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv)

/-- Half-domain decomposition `GridIdx ≃ HalfGridIdx ⊕ HalfGridIdx`: `k ∈ {0,1}` goes to `inl`,
while `k ∈ {2,3}` goes to `inr` via `k' = 3 - k` (so `inl (i, j, m)` pairs with
`inr (i, j, m)` corresponding to `(i, j, k.rev)` under `evenBlockEquiv 18` reversal). -/
@[expose] def gridHalfSplitEquiv : GridIdx ≃ HalfGridIdx ⊕ HalfGridIdx where
  toFun p :=
    if hk : (p.2.2 : ℕ) < 2 then
      Sum.inl (p.1, p.2.1, ⟨p.2.2, hk⟩)
    else
      Sum.inr (p.1, p.2.1, ⟨3 - p.2.2, by omega⟩)
  invFun s :=
    match s with
    | Sum.inl q => (q.1, q.2.1, ⟨q.2.2, by omega⟩)
    | Sum.inr q => (q.1, q.2.1, ⟨3 - q.2.2, by omega⟩)
  left_inv p := by
    rcases p with ⟨i, j, k⟩
    by_cases hk : (k : ℕ) < 2
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      ext <;> simp; omega
  right_inv s := by
    rcases s with q | q
    · rcases q with ⟨i, j, k⟩
      simp [k.isLt]
    · rcases q with ⟨i, j, k⟩
      have hk : ¬ (3 - (k : ℕ) < 2) := by omega
      simp only [hk, ↓reduceDIte]
      refine congrArg Sum.inr ?_
      ext <;> simp; omega

/-- Centrosymmetric mesh numbering `GridIdx ≃ Fin 36`: maps `k < 2` to `0..17` and
`(i, j, k.rev)` to `(idx(i, j, k)).rev` (`18..35`), matching `\eqref{eq:centrosym}`. -/
@[expose] def centrosymGridEquiv : GridIdx ≃ Fin 36 :=
  gridHalfSplitEquiv.trans
    ((halfGridEquiv.sumCongr (halfGridEquiv.trans Fin.revPerm)).trans
      (Matrix.evenBlockEquiv 18))

/-- `centrosymGridEquiv` maps `z`-reflection `(i, j, k.rev)` strictly to index reversal
`Fin.rev` on `Fin 36`. -/
@[simp]
theorem centrosymGridEquiv_rev (p : GridIdx) :
    centrosymGridEquiv (p.1, p.2.1, p.2.2.rev) = (centrosymGridEquiv p).rev := by
  rcases p with ⟨i, j, k⟩
  by_cases hk : (k : ℕ) < 2
  · have hkr : ¬ ((k.rev : ℕ) < 2) := by simp [Fin.val_rev]; omega
    simp only [centrosymGridEquiv, Equiv.trans_apply, gridHalfSplitEquiv, Equiv.coe_fn_mk,
      hk, hkr, ↓reduceDIte]
    change (Matrix.evenBlockEquiv 18)
        (Sum.inr (Fin.revPerm (halfGridEquiv (i, j, ⟨3 - ↑k.rev, _⟩)))) =
      ((Matrix.evenBlockEquiv 18) (Sum.inl (halfGridEquiv (i, j, ⟨↑k, hk⟩)))).rev
    rw [Matrix.rev_evenBlockEquiv_inl]
    have hfin : (⟨3 - (k.rev : ℕ), by omega⟩ : Fin 2) = ⟨k, hk⟩ := by
      ext
      simp [Fin.val_rev]
      omega
    rw [hfin]
    rfl
  · have hkr : (k.rev : ℕ) < 2 := by simp [Fin.val_rev]; omega
    simp only [centrosymGridEquiv, Equiv.trans_apply, gridHalfSplitEquiv, Equiv.coe_fn_mk,
      hk, hkr, ↓reduceDIte]
    change (Matrix.evenBlockEquiv 18) (Sum.inl (halfGridEquiv (i, j, ⟨↑k.rev, hkr⟩))) =
      ((Matrix.evenBlockEquiv 18)
        (Sum.inr (Fin.revPerm (halfGridEquiv (i, j, ⟨3 - ↑k, _⟩))))).rev
    rw [Matrix.rev_evenBlockEquiv_inr]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    have hfin : (⟨k.rev, hkr⟩ : Fin 2) = ⟨3 - k, by omega⟩ := by
      ext
      simp [Fin.val_rev]
    rw [hfin]

/-- Under `centrosymGridEquiv`, the 36 box nodes match `centrosymMesh` across `Π : z = 3/2 h_z`. -/
theorem gridPoint_centrosymGridEquiv_rev (hx hy hz : ℝ) (idx : Fin 36) :
    gridPoint hx hy hz (centrosymGridEquiv.symm idx.rev) =
      planeReflection (boxSymmetryOrigin hz) boxSymmetryNormal
        (gridPoint hx hy hz (centrosymGridEquiv.symm idx)) := by
  obtain ⟨p, rfl⟩ := centrosymGridEquiv.surjective idx
  rw [← centrosymGridEquiv_rev, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    planeReflection_gridPoint]

end Numberings

/-! ### 3. 3D Poisson Finite-Difference Stencil, Centrosymmetry, and RHS Independence -/

section PoissonStencil

/-- Repaired `Π`-symmetric Dirichlet condition on the `3 × 3 × 4` box: Dirichlet on
`i = 2`, `j = 2`, `k = 0`, `k = 3`; Neumann on `(yOz)` (`i = 0`) and `(xOz)` (`j = 0`). -/
@[expose] def isDirichletBox (p : GridIdx) : Bool :=
  p.1.1 = 2 ∨ p.2.1.1 = 2 ∨ p.2.2.1 = 0 ∨ p.2.2.1 = 3

/-- Every node on the face `k = 0` is a Dirichlet node. -/
@[simp]
theorem isDirichletBox_z_zero (i j : Fin 3) : isDirichletBox (i, j, 0) = true := by
  simp [isDirichletBox]

/-- Every node on the face `k = 3` is a Dirichlet node. -/
@[simp]
theorem isDirichletBox_z_three (i j : Fin 3) : isDirichletBox (i, j, 3) = true := by
  simp [isDirichletBox]

/-- `isDirichletBox` is invariant under the `z`-reflection `(i, j, k) ↦ (i, j, k.rev)`. -/
@[simp]
theorem isDirichletBox_rev (p : GridIdx) :
    isDirichletBox (p.1, p.2.1, p.2.2.rev) = isDirichletBox p := by
  rcases p with ⟨i, j, k⟩
  fin_cases k <;> simp [isDirichletBox, Fin.rev]

/-- Boundary condition type assignment on the `3 × 3 × 4` box: Dirichlet on faces
`i = 2 ∨ j = 2 ∨ k = 0 ∨ k = 3`, Neumann on faces `i = 0 ∨ j = 0` (excluding Dirichlet faces),
and interior on `(1, 1, 1)` and `(1, 1, 2)`. -/
@[expose] def boxBCType (p : GridIdx) : BoundaryCondType :=
  if isDirichletBox p then BoundaryCondType.dirichlet
  else if p.1.1 = 0 ∨ p.2.1.1 = 0 then BoundaryCondType.neumann
  else BoundaryCondType.interior

/-- `boxBCType` is invariant under `z`-reflection `(i, j, k) ↦ (i, j, k.rev)`. -/
@[simp]
theorem boxBCType_rev (p : GridIdx) :
    boxBCType (p.1, p.2.1, p.2.2.rev) = boxBCType p := by
  simp [boxBCType]

/-- `boxBCType p = BoundaryCondType.dirichlet` holds iff `isDirichletBox p = true`. -/
@[simp]
theorem boxBCType_eq_dirichlet_iff (p : GridIdx) :
    boxBCType p = BoundaryCondType.dirichlet ↔ isDirichletBox p = true := by
  simp only [boxBCType]
  split_ifs with h1 h2 <;> simp [h1]

/-- Exact characterization of interior nodes on the `3 × 3 × 4` box: only `(1, 1, 1)` and
`(1, 1, 2)` carry `BoundaryCondType.interior`. -/
theorem boxBCType_interior_iff (p : GridIdx) :
    boxBCType p = BoundaryCondType.interior ↔ p = (1, 1, 1) ∨ p = (1, 1, 2) := by
  rcases p with ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [boxBCType, isDirichletBox]

/-- Concrete witness showing `(1, 1, 1)` and `(1, 1, 2)` are `interior` nodes while `(0, 1, 1)`
is a `neumann` boundary node. -/
theorem boxBCType_interior_neumann_witness :
    boxBCType (1, 1, 1) = BoundaryCondType.interior ∧
      boxBCType (1, 1, 2) = BoundaryCondType.interior ∧
      boxBCType (0, 1, 1) = BoundaryCondType.neumann := by
  simp [boxBCType, isDirichletBox]

/-- Under `centrosymGridEquiv`, the Section 3 BC assignment `boxBCType` satisfies
`IsSymmetricBCType`. -/
theorem boxBCType_centrosym_isSymmetric :
    IsSymmetricBCType (N := 18) (fun r ↦ boxBCType (centrosymGridEquiv.symm r)) := by
  rw [isSymmetricBCType_def]
  intro r
  obtain ⟨p, rfl⟩ := centrosymGridEquiv.surjective r
  simp only [← centrosymGridEquiv_rev, Equiv.symm_apply_apply, boxBCType_rev]

/-- Exact 7-point 3D finite-difference Poisson stencil entry `(p, q)` over any commutative ring,
parameterized by inverse-squared mesh spacings `ax = h_x⁻²`, `ay = h_y⁻²`, `az = h_z⁻²` (with
ghost-node Neumann elimination doubling weights from `i = 0` to `i = 1` and `j = 0` to
`j = 1`). -/
@[expose] def poissonStencilCoeff {R : Type*} [Ring R] (ax ay az : R) (p q : GridIdx) : R :=
  if isDirichletBox p then
    if p = q then 1 else 0
  else if p = q then
    -(2 : R) * (ax + ay + az)
  else if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧
      ((p.1.1 = 0 ∧ q.1.1 = 1) ∨ (p.1.1 = 1 ∧ (q.1.1 = 0 ∨ q.1.1 = 2))) then
    if p.1.1 = 0 then (2 : R) * ax else ax
  else if p.1 = q.1 ∧ p.2.2 = q.2.2 ∧
      ((p.2.1.1 = 0 ∧ q.2.1.1 = 1) ∨ (p.2.1.1 = 1 ∧ (q.2.1.1 = 0 ∨ q.2.1.1 = 2))) then
    if p.2.1.1 = 0 then (2 : R) * ay else ay
  else if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
      ((p.2.2.1 + 1 = q.2.2.1) ∨ (q.2.2.1 + 1 = p.2.2.1)) then
    az
  else 0

/-- `poissonStencilCoeff` is invariant under simultaneous `z`-reflection of `p` and `q`. -/
theorem poissonStencilCoeff_rev {R : Type*} [Ring R] (ax ay az : R) (p q : GridIdx) :
    poissonStencilCoeff ax ay az (p.1, p.2.1, p.2.2.rev) (q.1, q.2.1, q.2.2.rev) =
      poissonStencilCoeff ax ay az p q := by
  rcases p with ⟨pi, pj, pk⟩
  rcases q with ⟨qi, qj, qk⟩
  have hdir : isDirichletBox (pi, pj, pk.rev) = isDirichletBox (pi, pj, pk) :=
    isDirichletBox_rev (pi, pj, pk)
  have hrev_eq : ((pi, pj, pk.rev) : GridIdx) = (qi, qj, qk.rev) ↔ (pi, pj, pk) = (qi, qj, qk) := by
    simp [Prod.ext_iff]
  have hrev_adj : (pk.rev.1 + 1 = qk.rev.1 ∨ qk.rev.1 + 1 = pk.rev.1) ↔
      (pk.1 + 1 = qk.1 ∨ qk.1 + 1 = pk.1) := by
    fin_cases pk <;> fin_cases qk <;> decide
  simp only [poissonStencilCoeff, hdir, hrev_eq, Fin.rev_inj, hrev_adj]

/-- The `36 × 36` finite-difference matrix induced by a node ordering `e : GridIdx ≃ Fin 36`. -/
@[expose] def poissonBoxMatrix {R : Type*} [Ring R] (ax ay az : R) (e : GridIdx ≃ Fin 36) :
    Matrix (Fin 36) (Fin 36) R :=
  Matrix.of fun r s ↦ poissonStencilCoeff ax ay az (e.symm r) (e.symm s)

/-- Concrete integer-valued matrix for `(h_x, h_y, h_z) = (1/2, 1/3, 1/4)`, i.e.
`(ax, ay, az) = (4, 9, 16)`. -/
@[expose] def poissonBoxIntMatrix (e : GridIdx ≃ Fin 36) : Matrix (Fin 36) (Fin 36) ℤ :=
  poissonBoxMatrix (4 : ℤ) 9 16 e

/-- The real matrix with `h_x = 1/2`, `h_y = 1/3`, `h_z = 1/4` equals the cast of
`poissonBoxIntMatrix` (integer matrix entries as noted in Section 3). -/
theorem poissonBoxMatrix_eq_map_intCast (e : GridIdx ≃ Fin 36) :
    poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) e =
      (poissonBoxIntMatrix e).map Int.cast := by
  have hax : hxBox⁻¹ ^ 2 = ((4 : ℤ) : ℝ) := by norm_num [hxBox]
  have hay : hyBox⁻¹ ^ 2 = ((9 : ℤ) : ℝ) := by norm_num [hyBox]
  have haz : hzBox⁻¹ ^ 2 = ((16 : ℤ) : ℝ) := by norm_num [hzBox]
  ext r s
  simp only [poissonBoxMatrix, poissonBoxIntMatrix, Matrix.map_apply, Matrix.of_apply,
    poissonStencilCoeff, hax, hay, haz]
  split_ifs <;> norm_num

/-- **Section 3 Theorem (Centrosymmetric numbering yields a centrosymmetric matrix)**:
Under `centrosymGridEquiv`, `poissonBoxMatrix ax ay az centrosymGridEquiv` is centrosymmetric for
arbitrary spacings `ax, ay, az` (including `(hxBox⁻², hyBox⁻², hzBox⁻²) = (4, 9, 16)`). -/
theorem poissonBoxCentrosymMatrix_isCentrosymmetric {R : Type*} [Ring R] (ax ay az : R) :
    (poissonBoxMatrix ax ay az centrosymGridEquiv).IsCentrosymmetric := by
  intro r s
  obtain ⟨p, rfl⟩ := centrosymGridEquiv.surjective r
  obtain ⟨q, rfl⟩ := centrosymGridEquiv.surjective s
  simp only [poissonBoxMatrix, Matrix.of_apply, ← centrosymGridEquiv_rev,
    Equiv.symm_apply_apply]
  exact (poissonStencilCoeff_rev ax ay az p q).symm

/-- **Section 3 Theorem (Classical numbering is not centrosymmetric)**:
With `(hxBox⁻², hyBox⁻², hzBox⁻²) = (4, 9, 16)`, the classically numbered matrix
`poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) classicalGridEquiv` is not
centrosymmetric. -/
theorem not_poissonBoxClassicalMatrix_isCentrosymmetric :
    ¬ (poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
        classicalGridEquiv).IsCentrosymmetric := by
  intro h
  have h5 := h.apply ⟨5, by decide⟩ ⟨5, by decide⟩
  have hrev : (⟨5, by decide⟩ : Fin 36).rev = ⟨30, by decide⟩ := by decide
  rw [hrev] at h5
  have hs5 : classicalGridEquiv.symm ⟨5, by decide⟩ = (0, 1, 1) := by decide
  have hs30 : classicalGridEquiv.symm ⟨30, by decide⟩ = (2, 1, 2) := by decide
  simp only [poissonBoxMatrix, Matrix.of_apply, hs5, hs30, poissonStencilCoeff] at h5
  norm_num [isDirichletBox, hxBox, hyBox, hzBox] at h5

/-- Right-hand side vector `b` for the Section 3 `3 × 3 × 4` Poisson system incorporating arbitrary
RHS `ρ`, Dirichlet values `c`, and Neumann fluxes `q'` on `(yOz)` (`i = 0`) and `q` on `(xOz)`
(`j = 0`). -/
@[expose] noncomputable def poissonBoxRHS (hx hy : ℝ) (e : GridIdx ≃ Fin 36)
    (ρ c q q' : GridIdx → ℝ) : Fin 36 → ℝ :=
  fun r ↦
    let p := e.symm r
    if isDirichletBox p then c p
    else ρ p + (if p.1.1 = 0 then (2 / hx) * q' p else 0) +
      (if p.2.1.1 = 0 then (2 / hy) * q p else 0)

/-- The Section 3 discrete linear system `(A *ᵥ fVec) r = b r` matches Eqs.
`\eqref{eq:laplacian}`–`\eqref{eq:neumann}` at Dirichlet boundary nodes. -/
theorem poissonBox_mulVec_dirichlet {R : Type*} [Ring R] (ax ay az : R)
    (e : GridIdx ≃ Fin 36) (f : GridIdx → R) {p : GridIdx} (hp : isDirichletBox p = true) :
    (poissonBoxMatrix ax ay az e *ᵥ (fun s ↦ f (e.symm s))) (e p) = f p := by
  simp only [Matrix.mulVec, dotProduct, poissonBoxMatrix, Matrix.of_apply]
  rw [← Equiv.sum_comp e]
  have hterm : ∀ q : GridIdx,
      poissonStencilCoeff ax ay az (e.symm (e p)) (e.symm (e q)) * f (e.symm (e q)) =
        if q = p then f p else 0 := fun q ↦ by
    simp only [Equiv.symm_apply_apply, poissonStencilCoeff, hp, ↓reduceIte]
    by_cases hpq : q = p
    · subst hpq; simp
    · have hqp : p ≠ q := fun h ↦ hpq h.symm
      simp [hpq, hqp]
  simp_rw [hterm]
  simp

private lemma sum_gridIdx_eq {R : Type*} [AddCommMonoid R] (g : GridIdx → R) :
    (∑ q : GridIdx, g q) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 4, g (i, j, k) := by
  simp [Fintype.sum_prod_type]

/-- Explicit stencil evaluation of `(poissonBoxMatrix ax ay az e *ᵥ fVec) (e p)` at every
non-Dirichlet node (`i < 2, j < 2, k ∈ {1, 2}`), expanding Eqs.
`\eqref{eq:laplacian}`–`\eqref{eq:neumann}` with ghost-node Neumann elimination on `i = 0` and
`j = 0`. -/
theorem poissonBox_mulVec_nonDirichlet {R : Type*} [CommRing R] (ax ay az : R)
    (e : GridIdx ≃ Fin 36) (f : GridIdx → R) {p : GridIdx} (hp : isDirichletBox p = false) :
    (poissonBoxMatrix ax ay az e *ᵥ (fun s ↦ f (e.symm s))) (e p) =
      ax * ((if p.1.1 = 0 then f (1, p.2.1, p.2.2) else f (0, p.2.1, p.2.2)) +
            (if p.1.1 = 0 then f (1, p.2.1, p.2.2) else f (2, p.2.1, p.2.2))) +
        ay * ((if p.2.1.1 = 0 then f (p.1, 1, p.2.2) else f (p.1, 0, p.2.2)) +
              (if p.2.1.1 = 0 then f (p.1, 1, p.2.2) else f (p.1, 2, p.2.2))) +
        az * ((if p.2.2.1 = 1 then f (p.1, p.2.1, 0) else f (p.1, p.2.1, 1)) +
              (if p.2.2.1 = 1 then f (p.1, p.2.1, 2) else f (p.1, p.2.1, 3))) -
        2 * (ax + ay + az) * f p := by
  simp only [Matrix.mulVec, dotProduct, poissonBoxMatrix, Matrix.of_apply]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [sum_gridIdx_eq, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  rcases p with ⟨pi, pj, pk⟩
  fin_cases pi <;> fin_cases pj <;> fin_cases pk <;>
    simp [isDirichletBox] at hp <;>
    simp [poissonStencilCoeff, isDirichletBox] <;>
    ring

/-- **Section 3 Theorem (Full `36`-node discrete Poisson system `A X = b`)**:
If `f` satisfies Dirichlet values `c` on the Dirichlet faces and the 7-point Poisson equation
`\eqref{eq:laplacian}` with ghost-eliminated Neumann fluxes `q'` on `(yOz)` (`i = 0`) and `q` on
`(xOz)` (`j = 0`) at all non-Dirichlet nodes, then `A *ᵥ (fun s ↦ f (e.symm s)) = poissonBoxRHS`
holds identically across all 36 nodes for any node ordering `e`. -/
theorem poissonBox_mulVec_eq_rhs_of_discretePDE (e : GridIdx ≃ Fin 36)
    (ρ c q q' f : GridIdx → ℝ)
    (hD : ∀ p : GridIdx, isDirichletBox p = true → f p = c p)
    (hN : ∀ p : GridIdx, isDirichletBox p = false →
      hxBox⁻¹ ^ 2 *
          ((if p.1.1 = 0 then f (1, p.2.1, p.2.2) - 2 * hxBox * q' p else f (0, p.2.1, p.2.2)) +
           (if p.1.1 = 0 then f (1, p.2.1, p.2.2) else f (2, p.2.1, p.2.2))) +
        hyBox⁻¹ ^ 2 *
          ((if p.2.1.1 = 0 then f (p.1, 1, p.2.2) - 2 * hyBox * q p else f (p.1, 0, p.2.2)) +
           (if p.2.1.1 = 0 then f (p.1, 1, p.2.2) else f (p.1, 2, p.2.2))) +
        hzBox⁻¹ ^ 2 *
          ((if p.2.2.1 = 1 then f (p.1, p.2.1, 0) else f (p.1, p.2.1, 1)) +
           (if p.2.2.1 = 1 then f (p.1, p.2.1, 2) else f (p.1, p.2.1, 3))) -
        2 * (hxBox⁻¹ ^ 2 + hyBox⁻¹ ^ 2 + hzBox⁻¹ ^ 2) * f p = ρ p) :
    poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) e *ᵥ
        (fun s ↦ f (e.symm s)) =
      poissonBoxRHS hxBox hyBox e ρ c q q' := by
  ext r
  obtain ⟨p, rfl⟩ := e.surjective r
  simp only [poissonBoxRHS, Equiv.symm_apply_apply]
  cases hp : isDirichletBox p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [poissonBox_mulVec_nonDirichlet (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) e f hp]
    have hpde := hN p hp
    have hxh : hxBox ≠ 0 := by norm_num [hxBox]
    have hyh : hyBox ≠ 0 := by norm_num [hyBox]
    by_cases hix : p.1.1 = 0 <;> by_cases hjy : p.2.1.1 = 0 <;>
      simp only [hix, hjy, ↓reduceIte] at hpde ⊢ <;>
      linarith [show hxBox⁻¹ ^ 2 * (2 * hxBox * q' p) = (2 / hxBox) * q' p by
        field_simp [hxh], show hyBox⁻¹ ^ 2 * (2 * hyBox * q p) = (2 / hyBox) * q p by
        field_simp [hyh]]
  · simp only [↓reduceIte]
    rw [poissonBox_mulVec_dirichlet (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) e f hp, hD p hp]

end PoissonStencil

/-! ### 4. Bridge to Section 2: `neighborStarStencilMatrix` Representation -/

section NeighborStarBridge

/-- 6-neighbor lattice adjacency predicate on `GridIdx`. -/
@[expose] def isBoxNeighbor (p q : GridIdx) : Bool :=
  (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
  (p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ (p.2.1.1 + 1 = q.2.1.1 ∨ q.2.1.1 + 1 = p.2.1.1)) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (p.2.2.1 + 1 = q.2.2.1 ∨ q.2.2.1 + 1 = p.2.2.1))

/-- No grid node is its own 6-neighbor. -/
@[simp]
theorem isBoxNeighbor_self (p : GridIdx) : isBoxNeighbor p p = false := by
  simp [isBoxNeighbor]

/-- `isBoxNeighbor` is invariant under simultaneous `z`-reflection. -/
@[simp]
theorem isBoxNeighbor_rev (p q : GridIdx) :
    isBoxNeighbor (p.1, p.2.1, p.2.2.rev) (q.1, q.2.1, q.2.2.rev) = isBoxNeighbor p q := by
  rcases p with ⟨pi, pj, pk⟩
  rcases q with ⟨qi, qj, qk⟩
  have hrev : (pk.rev.1 + 1 = qk.rev.1 ∨ qk.rev.1 + 1 = pk.rev.1) ↔
      (pk.1 + 1 = qk.1 ∨ qk.1 + 1 = pk.1) := by
    fin_cases pk <;> fin_cases qk <;> decide
  simp only [isBoxNeighbor, Fin.rev_inj, hrev]

/-- 6-neighbor grid adjacency `Finset` on `Fin 36` under `centrosymGridEquiv`. -/
@[expose] def boxNeighbors (i : Fin 36) : Finset (Fin 36) :=
  Finset.univ.filter fun j ↦
    isBoxNeighbor (centrosymGridEquiv.symm i) (centrosymGridEquiv.symm j)

/-- Membership characterization for `boxNeighbors`. -/
@[simp]
theorem mem_boxNeighbors_iff (i j : Fin 36) :
    j ∈ boxNeighbors i ↔
      isBoxNeighbor (centrosymGridEquiv.symm i) (centrosymGridEquiv.symm j) = true := by
  simp [boxNeighbors]

/-- Erasing `i` from `boxNeighbors i` leaves `boxNeighbors i` unchanged. -/
theorem boxNeighbors_erase_self (i : Fin 36) :
    (boxNeighbors i).erase i = boxNeighbors i := by
  apply Finset.erase_eq_of_notMem
  simp

/-- Reflection equivariance `hnbr` for `boxNeighbors`: `boxNeighbors i.rev` equals the image
of `boxNeighbors i` under index reversal. -/
theorem boxNeighbors_rev (i : Fin 36) :
    boxNeighbors i.rev = (boxNeighbors i).map Fin.revPerm.toEmbedding := by
  ext k
  obtain ⟨p, rfl⟩ := centrosymGridEquiv.surjective i
  obtain ⟨q, rfl⟩ := centrosymGridEquiv.surjective k
  simp only [mem_boxNeighbors_iff, Finset.mem_map, Fin.revPerm_apply, Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine ⟨centrosymGridEquiv (q.1, q.2.1, q.2.2.rev), ?_, ?_⟩
    · simp only [← centrosymGridEquiv_rev, Equiv.symm_apply_apply] at h
      simp only [Equiv.symm_apply_apply]
      rw [← isBoxNeighbor_rev]
      simpa [Fin.rev_rev] using h
    · rw [centrosymGridEquiv_rev, Fin.rev_rev]
  · rintro ⟨m, hm, hmk⟩
    have hm_eq : m = centrosymGridEquiv (q.1, q.2.1, q.2.2.rev) := by
      calc m = m.rev.rev := (Fin.rev_rev m).symm
        _ = (centrosymGridEquiv q).rev := by rw [hmk]
        _ = centrosymGridEquiv (q.1, q.2.1, q.2.2.rev) := (centrosymGridEquiv_rev q).symm
    rw [hm_eq] at hm
    simp only [Equiv.symm_apply_apply] at hm
    simp only [← centrosymGridEquiv_rev, Equiv.symm_apply_apply]
    rw [← isBoxNeighbor_rev]
    simpa [Fin.rev_rev] using hm

/-- Outward normal vector on the box boundary `∂([0, 2 h_x] × [0, 2 h_y] × [0, 3 h_z])`,
vanishing strictly inside the box. -/
@[expose] noncomputable def boxOutwardNormal (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![if x 0 = 0 then -1 else if x 0 = 2 * hxBox then 1 else 0,
      if x 1 = 0 then -1 else if x 1 = 2 * hyBox then 1 else 0,
      if x 2 = 0 then -1 else if x 2 = 3 * hzBox then 1 else 0]

/-- Reflection equivariance `hn` of `boxOutwardNormal` across `Π : z = (3/2) h_z`. -/
theorem boxOutwardNormal_equivariant (x : EuclideanSpace ℝ (Fin 3)) :
    boxOutwardNormal (planeReflection (boxSymmetryOrigin hzBox) boxSymmetryNormal x) =
      (planeReflection (boxSymmetryOrigin hzBox) boxSymmetryNormal).linearIsometryEquiv
        (boxOutwardNormal x) := by
  rw [planeReflection_box_apply, planeReflection_box_linear_apply]
  ext c
  fin_cases c
  · by_cases h0 : x 0 = 0 <;> by_cases h2 : x 0 = 2 * hxBox <;>
      simp [boxOutwardNormal, h0, h2]
  · by_cases h0 : x 1 = 0 <;> by_cases h2 : x 1 = 2 * hyBox <;>
      simp [boxOutwardNormal, h0, h2]
  · have hnz : hzBox ≠ 0 := by norm_num [hzBox]
    by_cases h0 : x 2 = 0
    · simp [boxOutwardNormal, h0, hnz]
    · by_cases h3 : x 2 = 3 * hzBox
      · simp [boxOutwardNormal, h3, hnz]
      · have hne0 : 3 * hzBox - x 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
        have hne3 : 3 * hzBox - x 2 ≠ 3 * hzBox := fun h ↦ h0 (by linarith)
        simp [boxOutwardNormal, h0, h3, hne0, hne3]

/-- Constant identity diffusivity `a _ = LinearMap.id` is reflection-equivariant (`ha`). -/
theorem boxDiffusivity_equivariant (x v : EuclideanSpace ℝ (Fin 3)) :
    (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
      (planeReflection (boxSymmetryOrigin hzBox) boxSymmetryNormal x)
      ((planeReflection (boxSymmetryOrigin hzBox) boxSymmetryNormal).linearIsometryEquiv v) =
    (planeReflection (boxSymmetryOrigin hzBox) boxSymmetryNormal).linearIsometryEquiv
      ((fun _ : EuclideanSpace ℝ (Fin 3) ↦
          (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) x v) :=
  rfl

/-- Geometric neighbor-star stencil weight `φ(d, aQuad, nDot, angleSum)` for the Section 3
3D Poisson FDM discretization: returns `2 / d²` along inward Neumann-face directions (`nDot < 0`)
and `1 / d²` otherwise. -/
@[expose] noncomputable def boxStencilWeight (d _aQuad nDot _angleSum : ℝ) : ℝ :=
  if nDot < 0 then 2 / d ^ 2 else 1 / d ^ 2

/-- Definitional expansion of `boxStencilWeight`. -/
theorem boxStencilWeight_def :
    boxStencilWeight = fun d _aQuad nDot _angleSum ↦
      if nDot < 0 then 2 / d ^ 2 else 1 / d ^ 2 :=
  rfl

/-- Application rule for `boxStencilWeight`. -/
@[simp]
theorem boxStencilWeight_apply (d aQuad nDot angleSum : ℝ) :
    boxStencilWeight d aQuad nDot angleSum = if nDot < 0 then 2 / d ^ 2 else 1 / d ^ 2 :=
  rfl

private lemma fin3_adj_sub_sq {a b : Fin 3} (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) :
    ((a : ℝ) - (b : ℝ)) ^ 2 = 1 := by
  fin_cases a <;> fin_cases b <;> simp at h <;> norm_num

private lemma fin4_adj_sub_sq {a b : Fin 4} (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) :
    ((a : ℝ) - (b : ℝ)) ^ 2 = 1 := by
  fin_cases a <;> fin_cases b <;> simp at h <;> norm_num

private lemma dist_gridPoint_x {p q : GridIdx} (hy : p.2.1 = q.2.1) (hz : p.2.2 = q.2.2)
    (hx : p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) :
    dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) = hxBox := by
  have hdist :
      dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) =
        √(((p.1 : ℝ) * hxBox - q.1 * hxBox) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp [gridPoint, hy, hz, Real.dist_eq, sq_abs]
  have hsq : ((p.1 : ℝ) - q.1) ^ 2 = 1 := fin3_adj_sub_sq hx
  have hpos : 0 ≤ hxBox := by norm_num [hxBox]
  rw [hdist, show ((p.1 : ℝ) * hxBox - q.1 * hxBox) ^ 2 =
      ((p.1 : ℝ) - q.1) ^ 2 * hxBox ^ 2 by ring, hsq, one_mul, Real.sqrt_sq hpos]

private lemma dist_gridPoint_y {p q : GridIdx} (hx : p.1 = q.1) (hz : p.2.2 = q.2.2)
    (hy : p.2.1.1 + 1 = q.2.1.1 ∨ q.2.1.1 + 1 = p.2.1.1) :
    dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) = hyBox := by
  have hdist :
      dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) =
        √(((p.2.1 : ℝ) * hyBox - q.2.1 * hyBox) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp [gridPoint, hx, hz, Real.dist_eq, sq_abs]
  have hsq : ((p.2.1 : ℝ) - q.2.1) ^ 2 = 1 := fin3_adj_sub_sq hy
  have hpos : 0 ≤ hyBox := by norm_num [hyBox]
  rw [hdist, show ((p.2.1 : ℝ) * hyBox - q.2.1 * hyBox) ^ 2 =
      ((p.2.1 : ℝ) - q.2.1) ^ 2 * hyBox ^ 2 by ring, hsq, one_mul, Real.sqrt_sq hpos]

private lemma dist_gridPoint_z {p q : GridIdx} (hx : p.1 = q.1) (hy : p.2.1 = q.2.1)
    (hz : p.2.2.1 + 1 = q.2.2.1 ∨ q.2.2.1 + 1 = p.2.2.1) :
    dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) = hzBox := by
  have hdist :
      dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) =
        √(((p.2.2 : ℝ) * hzBox - q.2.2 * hzBox) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp [gridPoint, hx, hy, Real.dist_eq, sq_abs]
  have hsq : ((p.2.2 : ℝ) - q.2.2) ^ 2 = 1 := fin4_adj_sub_sq hz
  have hpos : 0 ≤ hzBox := by norm_num [hzBox]
  rw [hdist, show ((p.2.2 : ℝ) * hzBox - q.2.2 * hzBox) ^ 2 =
      ((p.2.2 : ℝ) - q.2.2) ^ 2 * hzBox ^ 2 by ring, hsq, one_mul, Real.sqrt_sq hpos]

private lemma boxOutwardNormal_gridPoint_of_not_dirichlet {p : GridIdx}
    (hp : isDirichletBox p = false) :
    boxOutwardNormal (gridPoint hxBox hyBox hzBox p) =
      WithLp.toLp 2
        ![if p.1.1 = 0 then (-1 : ℝ) else 0,
          if p.2.1.1 = 0 then (-1 : ℝ) else 0,
          0] := by
  have hp' : ¬ (p.1.1 = 2 ∨ p.2.1.1 = 2 ∨ p.2.2.1 = 0 ∨ p.2.2.1 = 3) := by
    simpa [isDirichletBox] using hp
  have hp1 : p.1.1 ≠ 2 := fun h ↦ hp' (Or.inl h)
  have hp2 : p.2.1.1 ≠ 2 := fun h ↦ hp' (Or.inr (Or.inl h))
  have hp3a : p.2.2.1 ≠ 0 := fun h ↦ hp' (Or.inr (Or.inr (Or.inl h)))
  have hp3b : p.2.2.1 ≠ 3 := fun h ↦ hp' (Or.inr (Or.inr (Or.inr h)))
  have hx0 : (p.1 : ℝ) * hxBox = 0 ↔ p.1.1 = 0 := by
    have h : hxBox ≠ 0 := by norm_num [hxBox]
    simp [h]
  have hx2 : (p.1 : ℝ) * hxBox ≠ 2 * hxBox := by
    intro h
    have hne : (p.1 : ℝ) ≠ 2 := by exact_mod_cast hp1
    exact hne (mul_right_cancel₀ (by norm_num [hxBox]) h)
  have hy0 : (p.2.1 : ℝ) * hyBox = 0 ↔ p.2.1.1 = 0 := by
    have h : hyBox ≠ 0 := by norm_num [hyBox]
    simp [h]
  have hy2 : (p.2.1 : ℝ) * hyBox ≠ 2 * hyBox := by
    intro h
    have hne : (p.2.1 : ℝ) ≠ 2 := by exact_mod_cast hp2
    exact hne (mul_right_cancel₀ (by norm_num [hyBox]) h)
  have hz0 : (p.2.2 : ℝ) * hzBox ≠ 0 := by
    have h1 : (p.2.2 : ℝ) ≠ 0 := by exact_mod_cast hp3a
    have h2 : hzBox ≠ 0 := by norm_num [hzBox]
    exact mul_ne_zero h1 h2
  have hz3 : (p.2.2 : ℝ) * hzBox ≠ 3 * hzBox := by
    intro h
    have hne : (p.2.2 : ℝ) ≠ 3 := by exact_mod_cast hp3b
    exact hne (mul_right_cancel₀ (by norm_num [hzBox]) h)
  ext c
  fin_cases c <;>
    simp [boxOutwardNormal, gridPoint, hx0, hx2, hy0, hy2, hz0, hz3]

private lemma box_neighborStarOffDiag_eq_ite (i j : Fin 36) :
    neighborStarOffDiag (N := 18) (gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm)
        boxNeighbors (fun _ ↦ LinearMap.id) boxOutwardNormal boxStencilWeight i j =
      if j ∈ (boxNeighbors i).erase i then
        boxStencilWeight
          (dist (gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm i))
            (gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm j)))
          ⟪gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm j) -ᵥ
              gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm i),
            gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm j) -ᵥ
              gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm i)⟫
          ⟪gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm j) -ᵥ
              gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm i),
            boxOutwardNormal (gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm i))⟫
          (∑ k ∈ (boxNeighbors i).erase i,
            EuclideanGeometry.angle
              (gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm j))
              (gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm i))
              (gridPoint hxBox hyBox hzBox (centrosymGridEquiv.symm k)))
      else 0 :=
  rfl

private lemma box_neighborStarStencilMatrix_apply (i j : Fin 36) :
    neighborStarStencilMatrix (N := 18)
        (gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm)
        (boxBCType ∘ centrosymGridEquiv.symm)
        boxNeighbors
        (fun _ ↦ LinearMap.id)
        boxOutwardNormal
        boxStencilWeight
        (fun _ _ _ _ ↦ 0) i j =
      if boxBCType (centrosymGridEquiv.symm i) = BoundaryCondType.dirichlet then
        if i = j then 1 else 0
      else if i = j then
        0 - ∑ k ∈ (boxNeighbors i).erase i,
          neighborStarOffDiag (N := 18)
            (gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm)
            boxNeighbors (fun _ ↦ LinearMap.id) boxOutwardNormal boxStencilWeight i k
      else
        neighborStarOffDiag (N := 18)
          (gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm)
          boxNeighbors (fun _ ↦ LinearMap.id) boxOutwardNormal boxStencilWeight i j :=
  rfl

private lemma neighborStarOffDiag_box_eq_poissonStencilCoeff {i j : Fin 36} (hij : i ≠ j)
    (hp : isDirichletBox (centrosymGridEquiv.symm i) = false) :
    neighborStarOffDiag (N := 18) (gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm)
        boxNeighbors (fun _ ↦ LinearMap.id) boxOutwardNormal boxStencilWeight i j =
      poissonStencilCoeff (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
        (centrosymGridEquiv.symm i) (centrosymGridEquiv.symm j) := by
  set p := centrosymGridEquiv.symm i
  set q := centrosymGridEquiv.symm j
  have hpq : p ≠ q := fun h ↦ hij (centrosymGridEquiv.symm.injective h)
  have hp' : ¬ (p.1.1 = 2 ∨ p.2.1.1 = 2 ∨ p.2.2.1 = 0 ∨ p.2.2.1 = 3) := by
    simpa [isDirichletBox] using hp
  have hp1 : p.1.1 ≠ 2 := fun h ↦ hp' (Or.inl h)
  have hp2 : p.2.1.1 ≠ 2 := fun h ↦ hp' (Or.inr (Or.inl h))
  rw [box_neighborStarOffDiag_eq_ite, boxNeighbors_erase_self]
  by_cases hnbr : isBoxNeighbor p q = true
  · have hjmem : j ∈ boxNeighbors i := (mem_boxNeighbors_iff i j).mpr hnbr
    simp only [hjmem, ↓reduceIte, boxStencilWeight_apply]
    have hn := boxOutwardNormal_gridPoint_of_not_dirichlet hp
    simp only [isBoxNeighbor, decide_eq_true_eq] at hnbr
    rcases hnbr with ⟨hy, hz, hx⟩ | ⟨hx, hz, hy⟩ | ⟨hx, hy, hz⟩
    · have hdist : dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) =
          hxBox := dist_gridPoint_x hy hz hx
      have hdot :
          ⟪gridPoint hxBox hyBox hzBox q -ᵥ gridPoint hxBox hyBox hzBox p,
            boxOutwardNormal (gridPoint hxBox hyBox hzBox p)⟫ =
            ((q.1 : ℝ) - p.1) * hxBox * (if p.1.1 = 0 then (-1 : ℝ) else 0) := by
        rw [hn]
        simp [gridPoint, hy, hz, vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        ring
      rw [hdist, hdot]
      by_cases hp0 : p.1.1 = 0
      · have hq1 : q.1.1 = 1 := by omega
        have hdot_val :
            ((q.1 : ℝ) - p.1) * hxBox * (if p.1.1 = 0 then (-1 : ℝ) else 0) = -hxBox := by
          simp [hp0, hq1]
        have hdot_neg : (-hxBox) < 0 := by norm_num [hxBox]
        rw [hdot_val, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hdot_neg))]
        have hcond : p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧
            ((p.1.1 = 0 ∧ q.1.1 = 1) ∨ (p.1.1 = 1 ∧ (q.1.1 = 0 ∨ q.1.1 = 2))) :=
          ⟨hy, hz, Or.inl ⟨hp0, hq1⟩⟩
        rw [poissonStencilCoeff,
          ite_eq_right_iff.mpr (fun h ↦ by simp [hp] at h),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hp0)),
          div_eq_mul_inv, inv_pow]
      · have hp1_eq : p.1.1 = 1 := by omega
        have hq02 : q.1.1 = 0 ∨ q.1.1 = 2 := by omega
        have hdot_val :
            ((q.1 : ℝ) - p.1) * hxBox * (if p.1.1 = 0 then (-1 : ℝ) else 0) = 0 := by
          simp [hp0]
        rw [hdot_val, ite_eq_right_iff.mpr (fun h ↦ False.elim ((lt_irrefl (0 : ℝ)) h))]
        have hcond : p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧
            ((p.1.1 = 0 ∧ q.1.1 = 1) ∨ (p.1.1 = 1 ∧ (q.1.1 = 0 ∨ q.1.1 = 2))) :=
          ⟨hy, hz, Or.inr ⟨hp1_eq, hq02⟩⟩
        rw [poissonStencilCoeff,
          ite_eq_right_iff.mpr (fun h ↦ by simp [hp] at h),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hp0 h)),
          one_div, inv_pow]
    · have hdist : dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) =
          hyBox := dist_gridPoint_y hx hz hy
      have hdot :
          ⟪gridPoint hxBox hyBox hzBox q -ᵥ gridPoint hxBox hyBox hzBox p,
            boxOutwardNormal (gridPoint hxBox hyBox hzBox p)⟫ =
            ((q.2.1 : ℝ) - p.2.1) * hyBox * (if p.2.1.1 = 0 then (-1 : ℝ) else 0) := by
        rw [hn]
        simp [gridPoint, hx, hz, vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        ring
      have hpy_ne : p.2.1 ≠ q.2.1 := by
        intro h
        rw [h] at hy
        omega
      have hnotx : ¬ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧
          ((p.1.1 = 0 ∧ q.1.1 = 1) ∨ (p.1.1 = 1 ∧ (q.1.1 = 0 ∨ q.1.1 = 2)))) :=
        fun h ↦ hpy_ne h.1
      rw [hdist, hdot]
      by_cases hp0 : p.2.1.1 = 0
      · have hq1 : q.2.1.1 = 1 := by omega
        have hdot_val :
            ((q.2.1 : ℝ) - p.2.1) * hyBox * (if p.2.1.1 = 0 then (-1 : ℝ) else 0) = -hyBox := by
          simp [hp0, hq1]
        have hdot_neg : (-hyBox) < 0 := by norm_num [hyBox]
        rw [hdot_val, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hdot_neg))]
        have hcond : p.1 = q.1 ∧ p.2.2 = q.2.2 ∧
            ((p.2.1.1 = 0 ∧ q.2.1.1 = 1) ∨ (p.2.1.1 = 1 ∧ (q.2.1.1 = 0 ∨ q.2.1.1 = 2))) :=
          ⟨hx, hz, Or.inl ⟨hp0, hq1⟩⟩
        rw [poissonStencilCoeff,
          ite_eq_right_iff.mpr (fun h ↦ by simp [hp] at h),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotx h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hp0)),
          div_eq_mul_inv, inv_pow]
      · have hp2_eq : p.2.1.1 = 1 := by omega
        have hq02 : q.2.1.1 = 0 ∨ q.2.1.1 = 2 := by omega
        have hdot_val :
            ((q.2.1 : ℝ) - p.2.1) * hyBox * (if p.2.1.1 = 0 then (-1 : ℝ) else 0) = 0 := by
          simp [hp0]
        rw [hdot_val, ite_eq_right_iff.mpr (fun h ↦ False.elim ((lt_irrefl (0 : ℝ)) h))]
        have hcond : p.1 = q.1 ∧ p.2.2 = q.2.2 ∧
            ((p.2.1.1 = 0 ∧ q.2.1.1 = 1) ∨ (p.2.1.1 = 1 ∧ (q.2.1.1 = 0 ∨ q.2.1.1 = 2))) :=
          ⟨hx, hz, Or.inr ⟨hp2_eq, hq02⟩⟩
        rw [poissonStencilCoeff,
          ite_eq_right_iff.mpr (fun h ↦ by simp [hp] at h),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotx h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hp0 h)),
          one_div, inv_pow]
    · have hdist : dist (gridPoint hxBox hyBox hzBox p) (gridPoint hxBox hyBox hzBox q) =
          hzBox := dist_gridPoint_z hx hy hz
      have hdot :
          ⟪gridPoint hxBox hyBox hzBox q -ᵥ gridPoint hxBox hyBox hzBox p,
            boxOutwardNormal (gridPoint hxBox hyBox hzBox p)⟫ = 0 := by
        rw [hn]
        simp [gridPoint, hx, hy, vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
      have hpz_ne : p.2.2 ≠ q.2.2 := by
        intro h
        rw [h] at hz
        omega
      have hnotx : ¬ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧
          ((p.1.1 = 0 ∧ q.1.1 = 1) ∨ (p.1.1 = 1 ∧ (q.1.1 = 0 ∨ q.1.1 = 2)))) :=
        fun h ↦ hpz_ne h.2.1
      have hnoty : ¬ (p.1 = q.1 ∧ p.2.2 = q.2.2 ∧
          ((p.2.1.1 = 0 ∧ q.2.1.1 = 1) ∨ (p.2.1.1 = 1 ∧ (q.2.1.1 = 0 ∨ q.2.1.1 = 2)))) :=
        fun h ↦ hpz_ne h.2.1
      have hcond : p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
          (p.2.2.1 + 1 = q.2.2.1 ∨ q.2.2.1 + 1 = p.2.2.1) := ⟨hx, hy, hz⟩
      rw [hdist, hdot, ite_eq_right_iff.mpr (fun h ↦ False.elim ((lt_irrefl (0 : ℝ)) h))]
      rw [poissonStencilCoeff,
        ite_eq_right_iff.mpr (fun h ↦ by simp [hp] at h),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotx h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoty h)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)),
        one_div, inv_pow]
  · have hjmem : j ∉ boxNeighbors i := by
      rw [mem_boxNeighbors_iff]
      exact hnbr
    simp only [hjmem, ↓reduceIte]
    have hnotx : ¬ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧
        ((p.1.1 = 0 ∧ q.1.1 = 1) ∨ (p.1.1 = 1 ∧ (q.1.1 = 0 ∨ q.1.1 = 2)))) := by
      rintro ⟨hy, hz, h⟩
      apply hnbr
      simp only [isBoxNeighbor, decide_eq_true_eq]
      exact Or.inl ⟨hy, hz, by omega⟩
    have hnoty : ¬ (p.1 = q.1 ∧ p.2.2 = q.2.2 ∧
        ((p.2.1.1 = 0 ∧ q.2.1.1 = 1) ∨ (p.2.1.1 = 1 ∧ (q.2.1.1 = 0 ∨ q.2.1.1 = 2)))) := by
      rintro ⟨hx, hz, h⟩
      apply hnbr
      simp only [isBoxNeighbor, decide_eq_true_eq]
      exact Or.inr (Or.inl ⟨hx, hz, by omega⟩)
    have hnotz : ¬ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
        (p.2.2.1 + 1 = q.2.2.1 ∨ q.2.2.1 + 1 = p.2.2.1)) := by
      rintro ⟨hx, hy, h⟩
      apply hnbr
      simp only [isBoxNeighbor, decide_eq_true_eq]
      exact Or.inr (Or.inr ⟨hx, hy, h⟩)
    simp only [poissonStencilCoeff, hp, Bool.false_eq_true, ↓reduceIte, hpq, hnotx, hnoty, hnotz]

/-- **Section 3 → Section 2 Bridge Theorem**:
The Section 3 `36 × 36` centrosymmetric Poisson matrix
`poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) centrosymGridEquiv` coincides entrywise
with the Section 2 neighbor-star matrix `neighborStarStencilMatrix` instantiated on the physical
`3 × 3 × 4` box mesh `gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm`, BC type assignment
`boxBCType ∘ centrosymGridEquiv.symm`, 6-neighbor adjacency `boxNeighbors`, identity diffusivity
`fun _ ↦ LinearMap.id`, outward normal `boxOutwardNormal`, geometric weight `boxStencilWeight`,
and `diagInv := fun _ _ _ _ ↦ 0`. -/
theorem poissonBoxMatrix_centrosym_eq_neighborStarStencilMatrix :
    poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) centrosymGridEquiv =
      neighborStarStencilMatrix (N := 18)
        (gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm)
        (boxBCType ∘ centrosymGridEquiv.symm)
        boxNeighbors
        (fun _ ↦ LinearMap.id)
        boxOutwardNormal
        boxStencilWeight
        (fun _ _ _ _ ↦ 0) := by
  ext i j
  simp only [poissonBoxMatrix, Matrix.of_apply]
  rw [box_neighborStarStencilMatrix_apply]
  set p := centrosymGridEquiv.symm i
  set q := centrosymGridEquiv.symm j
  cases hp : isDirichletBox p
  · have hnotdir : boxBCType p ≠ BoundaryCondType.dirichlet := by
      rw [ne_eq, boxBCType_eq_dirichlet_iff, hp]
      decide
    simp only [hnotdir, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, zero_sub]
      have hrow := poissonBox_mulVec_nonDirichlet (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
        centrosymGridEquiv (fun _ ↦ (1 : ℝ)) hp
      have hrow_zero :
          (poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) centrosymGridEquiv *ᵥ
            (fun _ ↦ (1 : ℝ))) (centrosymGridEquiv p) = 0 := by
        rw [hrow]
        simp only [ite_self]
        ring
      have heq_idx : centrosymGridEquiv p = i := Equiv.apply_symm_apply centrosymGridEquiv i
      rw [heq_idx, Matrix.mulVec, dotProduct] at hrow_zero
      simp only [mul_one, poissonBoxMatrix, Matrix.of_apply] at hrow_zero
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow_zero
      have hsum_off :
          ∑ k ∈ Finset.univ.erase i,
              poissonStencilCoeff (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
                p (centrosymGridEquiv.symm k) =
            ∑ k ∈ (boxNeighbors i).erase i,
              neighborStarOffDiag (N := 18)
                (gridPoint hxBox hyBox hzBox ∘ centrosymGridEquiv.symm)
                boxNeighbors (fun _ ↦ LinearMap.id) boxOutwardNormal boxStencilWeight i k := by
        have hsub : (boxNeighbors i).erase i ⊆ Finset.univ.erase i :=
          Finset.erase_subset_erase i (Finset.subset_univ _)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact (neighborStarOffDiag_box_eq_poissonStencilCoeff
            (Finset.ne_of_mem_erase hk).symm hp).symm
        · intro k hk_univ hk_not_nbr
          rw [← neighborStarOffDiag_box_eq_poissonStencilCoeff
            (Finset.ne_of_mem_erase hk_univ).symm hp]
          rw [box_neighborStarOffDiag_eq_ite]
          simp only [hk_not_nbr, ↓reduceIte]
      rw [hsum_off] at hrow_zero
      linarith
    · simp only [hij, ↓reduceIte]
      exact (neighborStarOffDiag_box_eq_poissonStencilCoeff hij hp).symm
  · have hdir : boxBCType p = BoundaryCondType.dirichlet := (boxBCType_eq_dirichlet_iff p).mpr hp
    have hpq_iff : p = q ↔ i = j :=
      ⟨fun h ↦ centrosymGridEquiv.symm.injective h, congrArg centrosymGridEquiv.symm⟩
    simp only [hdir, ↓reduceIte, poissonStencilCoeff, hp, hpq_iff]

/-- **Section 3 Centrosymmetry via Section 2**:
Applying `neighborStarStencilMatrix_isCentrosymmetric` directly to `hM`,
`boxBCType_centrosym_isSymmetric`, `boxNeighbors_rev`, `boxDiffusivity_equivariant`, and
`boxOutwardNormal_equivariant` recovers centrosymmetry of the Section 3 `36 × 36` Poisson matrix at
`(hxBox⁻², hyBox⁻², hzBox⁻²)`. -/
theorem poissonBoxCentrosymMatrix_isCentrosymmetric_of_neighborStar :
    (poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
      centrosymGridEquiv).IsCentrosymmetric := by
  rw [poissonBoxMatrix_centrosym_eq_neighborStarStencilMatrix]
  exact neighborStarStencilMatrix_isCentrosymmetric (N := 18)
    (planeReflection (boxSymmetryOrigin hzBox) boxSymmetryNormal)
    (gridPoint_centrosymGridEquiv_rev hxBox hyBox hzBox)
    boxBCType_centrosym_isSymmetric
    boxNeighbors_rev
    boxDiffusivity_equivariant
    boxOutwardNormal_equivariant
    boxStencilWeight
    (fun _ _ _ _ ↦ 0)

end NeighborStarBridge

/-! ### 5. Section 3 Source Note Counterexamples and Repairs -/

section Section3SourceNotes

/-- Printed diagonal multiplier in `\label{eq:laplacian}` (line 225): repeats `h_y⁻²` twice
instead of `h_x⁻² + h_y⁻² + h_z⁻²`. -/
@[expose] noncomputable def printedLaplacianStencil (hx hy hz : ℝ)
    (fCenter fX1 fX2 fY1 fY2 fZ1 fZ2 : ℝ) : ℝ :=
  hx⁻¹ ^ 2 * (fX1 + fX2) + hy⁻¹ ^ 2 * (fY1 + fY2) + hz⁻¹ ^ 2 * (fZ1 + fZ2) -
    2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2 + hy⁻¹ ^ 2) * fCenter

/-- Repaired 7-point Laplacian stencil `-2 (h_x⁻² + h_y⁻² + h_z⁻²) f_center`. -/
@[expose] noncomputable def repairedLaplacianStencil (hx hy hz : ℝ)
    (fCenter fX1 fX2 fY1 fY2 fZ1 fZ2 : ℝ) : ℝ :=
  hx⁻¹ ^ 2 * (fX1 + fX2) + hy⁻¹ ^ 2 * (fY1 + fY2) + hz⁻¹ ^ 2 * (fZ1 + fZ2) -
    2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2 + hz⁻¹ ^ 2) * fCenter

/-- **Source note 2 counterexample (`\label{eq:laplacian}`, line 225)**: for `(h_x, h_y, h_z) =
(1/2, 1/3, 1/4)`, the printed stencil evaluates on the constant function `f ≡ 1` to `14 ≠ 0`
(violating `Δ1 = 0`), whereas the repaired stencil vanishes identically on every constant `c`. -/
theorem eq_laplacian_printed_constant_counterexample :
    printedLaplacianStencil hxBox hyBox hzBox 1 1 1 1 1 1 1 = 14 ∧
      printedLaplacianStencil hxBox hyBox hzBox 1 1 1 1 1 1 1 ≠ 0 ∧
      ∀ c : ℝ, repairedLaplacianStencil hxBox hyBox hzBox c c c c c c c = 0 := by
  refine ⟨?_, ?_, fun c ↦ ?_⟩
  · norm_num [printedLaplacianStencil, hxBox, hyBox, hzBox]
  · norm_num [printedLaplacianStencil, hxBox, hyBox, hzBox]
  · simp [repairedLaplacianStencil]; ring

/-- Literal line-217 Dirichlet predicate: Neumann on `(xOy)` (`k = 0`) and `(xOz)` (`j = 0`),
Dirichlet elsewhere (in particular on `k = 3`, the mirror of `k = 0`). -/
@[expose] def printedLine217IsDirichlet (p : GridIdx) : Bool :=
  p.1.1 = 0 ∨ p.1.1 = 2 ∨ p.2.1.1 = 2 ∨ p.2.2.1 = 3

/-- 7-point FDM stencil built using the literal line-217 BC faces (Neumann ghost-node elimination
on `(xOy)` `k = 0` and `(xOz)` `j = 0`, Dirichlet elsewhere). -/
@[expose] def printedLine217StencilCoeff {R : Type*} [Ring R] (ax ay az : R) (p q : GridIdx) : R :=
  if printedLine217IsDirichlet p then
    if p = q then 1 else 0
  else if p = q then
    -(2 : R) * (ax + ay + az)
  else if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧ p.1.1 = 1 ∧ (q.1.1 = 0 ∨ q.1.1 = 2) then
    ax
  else if p.1 = q.1 ∧ p.2.2 = q.2.2 ∧
      ((p.2.1.1 = 0 ∧ q.2.1.1 = 1) ∨ (p.2.1.1 = 1 ∧ (q.2.1.1 = 0 ∨ q.2.1.1 = 2))) then
    if p.2.1.1 = 0 then (2 : R) * ay else ay
  else if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
      ((p.2.2.1 = 0 ∧ q.2.2.1 = 1) ∨
       (p.2.2.1 ≠ 0 ∧ ((p.2.2.1 + 1 = q.2.2.1) ∨ (q.2.2.1 + 1 = p.2.2.1)))) then
    if p.2.2.1 = 0 then (2 : R) * az else az
  else 0

/-- **Source note 3 counterexample (Section 3, line 217)**: assigning Neumann BCs to `(xOy)`
(`k = 0`) and Dirichlet BCs to the mirror face `k = 3` breaks `Π`-symmetry of BC types and makes the
resulting 7-point FDM matrix fail centrosymmetry even under `centrosymGridEquiv`. -/
theorem sec3_printed_bc_planes_not_centrosymmetric :
    let A_printed : Matrix (Fin 36) (Fin 36) ℝ :=
      Matrix.of fun r s ↦
        printedLine217StencilCoeff (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
          (centrosymGridEquiv.symm r) (centrosymGridEquiv.symm s)
    ¬ A_printed.IsCentrosymmetric := by
  intro A_printed h
  have h1 := h.apply (centrosymGridEquiv (1, 1, 0)) (centrosymGridEquiv (1, 1, 0))
  rw [← centrosymGridEquiv_rev] at h1
  simp only [A_printed, Matrix.of_apply, Equiv.symm_apply_apply, printedLine217StencilCoeff,
    printedLine217IsDirichlet, Fin.rev] at h1
  norm_num [hxBox, hyBox, hzBox] at h1

/-- **Source note 3 index-convention witness (Section 3, lines 238 and 242)**:
Under `0`-based grid coordinates `(i, j, k)` (`i, j ∈ [0, 2]`, `k ∈ [0, 3]`), `(xOz)` (`y = 0`)
corresponds to `j = 0` and `(yOz)` (`x = 0`) to `i = 0`, whereas the printed indices `j = 1` and
`i = 1` sit at `y = 1/3 ≠ 0` and `x = 1/2 ≠ 0` (interior to the box). -/
theorem box_neumann_face_zero_index (i j : Fin 3) (k : Fin 4) :
    gridPoint hxBox hyBox hzBox (i, 0, k) 1 = 0 ∧
      gridPoint hxBox hyBox hzBox (i, 1, k) 1 = (1 / 3 : ℝ) ∧
      gridPoint hxBox hyBox hzBox (0, j, k) 0 = 0 ∧
      gridPoint hxBox hyBox hzBox (1, j, k) 0 = (1 / 2 : ℝ) := by
  simp [gridPoint, hxBox, hyBox]

/-- Concrete integer-entry verification on the Section 3 `36 × 36` centrosymmetric matrix
with `(h_x, h_y, h_z) = (1/2, 1/3, 1/4)`. -/
theorem poissonBoxIntMatrix_centrosym_witness :
    (poissonBoxIntMatrix centrosymGridEquiv).IsCentrosymmetric ∧
      poissonBoxIntMatrix centrosymGridEquiv
          (centrosymGridEquiv (0, 0, 1)) (centrosymGridEquiv (0, 0, 1)) = -58 ∧
      poissonBoxIntMatrix centrosymGridEquiv
          (centrosymGridEquiv (0, 0, 1)) (centrosymGridEquiv (1, 0, 1)) = 8 := by
  refine ⟨poissonBoxCentrosymMatrix_isCentrosymmetric 4 9 16, ?_, ?_⟩ <;>
    simp [poissonBoxIntMatrix, poissonBoxMatrix, poissonStencilCoeff, isDirichletBox]

end Section3SourceNotes

end Papers.arxiv_2503_08227
