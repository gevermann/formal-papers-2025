module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons II: isomorphisms of dyadic triangles", arXiv:2510.07244,
   https://arxiv.org/abs/2510.07244. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.DyadicRing
public import PaperLib.Geometry.Convex.Polytope.DyadicMode
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dyadic Convex Sets, Intervals, Triangles, and Hats

This module establishes the canonical definitions and basic API for the paper
"Geometry of dyadic polygons II: Isomorphisms of dyadic triangles" (`arXiv:2510.07244`) on top of
`Dyadic`, `Convex`, `Affine.Triangle`, and `AffineEquiv`:

1. **The dyadic plane, embeddings, and $\mathrm{GA}(2, \mathbb{D})$**: `DyadicPlane`,
   `RealPlane`, `RatPlane`, the embeddings `toRealVec` and `toRatVec`, the affine group
   `DyadicAffineGroup` ($\mathrm{GA}(2, \mathbb{D})$), and row-vector affine equivalences
   `rowAffineEquiv`.
2. **$\mathcal{CB}$-mode subreducts and isomorphisms**: `subtypeMidpoint` and `CBModeIso` for
   `Dyadic`-convex subsets, together with restrictions of affine equivalences (`cbModeIsoOfAffine`).
3. **Dyadic intervals, segments, triangles, and hats**: `dyadicInterval` ($\mathbb{D}_k = [0, k]$),
   `dyadicSegment`, `IsSideType`, `DyadicTriangle`, `dyadicTriangleSet`, `triangleArea`,
   `IsClockwise`, `hatVertices`, `hatTriangle` ($T_{i,j,m,0}$), `rightHat` ($T_{j,m}$),
   `pointedTriangle` ($T_{i,j,m,n}$), parameter predicates (`IsAlmostRepParams`, `IsRepParams`,
   `IsEvenRepParams`, `IsEncodingTriple`), and cyclic boundary type relations.

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 2, Eq. `(2.1)`–`(2.2)`.
- Section 3.1 (dyadic intervals $\mathbb{D}_k$), Section 3.2 (Figure `\ref{F:1}`, $T_{i,j,m,n}$,
  hats $T_{i,j,m,0}$, right/proper/crooked hats, representative hats $T_{i,j,m}$), Section 3.3
  (pointed representative hats and encoding triples).
- Section 4 (`\label{S:isomreprhats}`, triangle presentations $T = ABC$, side types).
- Section 6 (`\label{S:isomorphisms}`, almost representative hats $\overline{T}_{i,j,m}$,
  even representative hats).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### 1. Dyadic Plane, Embeddings, and Affine Group `GA(2, D)` -/

/-- The two-dimensional dyadic plane $\mathbb{D}^2$. -/
abbrev DyadicPlane := Fin 2 → Dyadic

/-- The two-dimensional real plane $\mathbb{R}^2$. -/
abbrev RealPlane := Fin 2 → ℝ

/-- The two-dimensional rational plane $\mathbb{Q}^2$. -/
abbrev RatPlane := Fin 2 → ℚ

/-- The affine group $\mathrm{GA}(2, \mathbb{D})$ of $\mathbb{D}$-affine automorphisms of
$\mathbb{D}^2$. -/
abbrev DyadicAffineGroup := DyadicPlane ≃ᵃ[Dyadic] DyadicPlane

/-- Canonical embedding $\mathbb{D}^2 \hookrightarrow \mathbb{R}^2$. -/
noncomputable def toRealVec (x : DyadicPlane) : RealPlane :=
  fun i ↦ (x i).toReal

/-- Unapplied unfolding of `toRealVec`. -/
theorem toRealVec_def : toRealVec = fun x i ↦ (x i).toReal := by
  rfl

/-- Pointwise evaluation of `toRealVec`. -/
@[simp, grind =]
theorem toRealVec_apply (x : DyadicPlane) (i : Fin 2) : toRealVec x i = (x i).toReal := by
  rfl

/-- `toRealVec` is injective. -/
theorem toRealVec_injective : Function.Injective toRealVec := by
  intro x y h
  ext i
  exact Dyadic.toReal_injective (congr_fun h i)

@[simp]
theorem toRealVec_zero : toRealVec 0 = 0 := by
  ext i
  simp [Dyadic.toReal_zero]

@[simp]
theorem toRealVec_add (x y : DyadicPlane) : toRealVec (x + y) = toRealVec x + toRealVec y := by
  ext i
  simp [Dyadic.toReal_add]

@[simp]
theorem toRealVec_neg (x : DyadicPlane) : toRealVec (-x) = -toRealVec x := by
  ext i
  simp [Dyadic.toReal_neg]

@[simp]
theorem toRealVec_sub (x y : DyadicPlane) : toRealVec (x - y) = toRealVec x - toRealVec y := by
  ext i
  simp [Dyadic.toReal_sub]

@[simp]
theorem toRealVec_smul (d : Dyadic) (x : DyadicPlane) :
    toRealVec (d • x) = d.toReal • toRealVec x := by
  ext i
  simp [Dyadic.toReal_mul]

/-- `toRealVec` preserves `midpoint Dyadic` as `midpoint ℝ`. -/
@[simp]
theorem toRealVec_midpoint (x y : DyadicPlane) :
    toRealVec (midpoint Dyadic x y) = midpoint ℝ (toRealVec x) (toRealVec y) := by
  rw [midpoint_eq_smul_add Dyadic, midpoint_eq_smul_add ℝ, Dyadic.invOf_two,
    toRealVec_smul, toRealVec_add, Dyadic.toReal_step_one]
  ext i
  simp [invOf_eq_inv]

/-- `toRealVec` bundled as a `Dyadic`-linear map into `RealPlane`. -/
noncomputable def toRealVecLinearMap : DyadicPlane →ₗ[Dyadic] RealPlane where
  toFun := toRealVec
  map_add' := toRealVec_add
  map_smul' d x := by
    ext i
    simp [Dyadic.smul_real_def, Dyadic.toReal_mul]

/-- `toRealVec` bundled as a `Dyadic`-affine map into `RealPlane`. -/
noncomputable def toRealVecAffineMap : DyadicPlane →ᵃ[Dyadic] RealPlane :=
  toRealVecLinearMap.toAffineMap

@[simp, grind =]
theorem toRealVecAffineMap_apply (x : DyadicPlane) :
    toRealVecAffineMap x = toRealVec x := by
  rfl

/-- Canonical embedding $\mathbb{D}^2 \hookrightarrow \mathbb{Q}^2$. -/
def toRatVec (x : DyadicPlane) : RatPlane :=
  fun i ↦ (x i).toRat

/-- Unapplied unfolding of `toRatVec`. -/
theorem toRatVec_def : toRatVec = fun x i ↦ (x i).toRat := by
  rfl

/-- Pointwise evaluation of `toRatVec`. -/
@[simp, grind =]
theorem toRatVec_apply (x : DyadicPlane) (i : Fin 2) : toRatVec x i = (x i).toRat := by
  rfl

/-- `toRatVec` is injective. -/
theorem toRatVec_injective : Function.Injective toRatVec := by
  intro x y h
  ext i
  exact Dyadic.toRat_injective (congr_fun h i)

@[simp]
theorem toRatVec_zero : toRatVec 0 = 0 := by
  ext i
  simp [Dyadic.toRat_zero]

@[simp]
theorem toRatVec_add (x y : DyadicPlane) : toRatVec (x + y) = toRatVec x + toRatVec y := by
  ext i
  simp [Dyadic.toRat_add]

@[simp]
theorem toRatVec_sub (x y : DyadicPlane) : toRatVec (x - y) = toRatVec x - toRatVec y := by
  ext i
  simp [Dyadic.toRat_sub]

@[simp]
theorem toRatVec_smul (d : Dyadic) (x : DyadicPlane) :
    toRatVec (d • x) = d.toRat • toRatVec x := by
  ext i
  simp [Dyadic.toRat_mul]

/-- `toRealVec` agrees with casting `toRatVec` from `ℚ` to `ℝ`. -/
theorem toRealVec_eq_ratCast (x : DyadicPlane) (i : Fin 2) :
    toRealVec x i = ((toRatVec x i : ℚ) : ℝ) := by
  rfl

/-- Row-vector linear map $x \mapsto x M$ on $\mathbb{D}^2$ induced by a $2 \times 2$ dyadic
matrix $M$. -/
def rowLinearMap (M : Matrix (Fin 2) (Fin 2) Dyadic) : DyadicPlane →ₗ[Dyadic] DyadicPlane where
  toFun x := Matrix.vecMul x M
  map_add' x y := by
    ext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  map_smul' c x := by
    ext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring

@[simp, grind =]
theorem rowLinearMap_apply (M : Matrix (Fin 2) (Fin 2) Dyadic) (x : DyadicPlane) :
    rowLinearMap M x = Matrix.vecMul x M := by
  rfl

/-- Row-vector affine equivalence $x \mapsto x M + v$ on $\mathbb{D}^2$ for any matrix
$M \in \mathrm{GL}(2, \mathbb{D})$ (equivalently `IsUnit M.det`) and
translation $v \in \mathbb{D}^2$. -/
noncomputable def rowAffineEquiv (M : Matrix (Fin 2) (Fin 2) Dyadic) (hM : IsUnit M.det)
    (v : DyadicPlane) : DyadicAffineGroup :=
  let lin : DyadicPlane ≃ₗ[Dyadic] DyadicPlane :=
    { toLinearMap := rowLinearMap M
      invFun := fun y ↦ Matrix.vecMul y M⁻¹
      left_inv := fun x ↦ by
        simp [rowLinearMap, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hM]
      right_inv := fun y ↦ by
        simp [rowLinearMap, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hM] }
  lin.toAffineEquiv.trans (AffineEquiv.constVAdd Dyadic DyadicPlane v)

@[simp, grind =]
theorem rowAffineEquiv_apply (M : Matrix (Fin 2) (Fin 2) Dyadic) (hM : IsUnit M.det)
    (v x : DyadicPlane) :
    rowAffineEquiv M hM v x = v +ᵥ Matrix.vecMul x M := by
  rfl

/-- Construct a $2 \times 2$ matrix from its four entries `a b c d`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp, grind =]
theorem mat2_apply_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := by rfl

@[simp, grind =]
theorem mat2_apply_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := by rfl

@[simp, grind =]
theorem mat2_apply_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := by rfl

@[simp, grind =]
theorem mat2_apply_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := by rfl

@[simp]
theorem det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- Explicit coordinates of `Matrix.vecMul ![x, y] (mat2 a b c d)`. -/
@[simp]
theorem vecMul_mat2 {R : Type*} [CommRing R] (x y a b c d : R) :
    Matrix.vecMul ![x, y] (mat2 a b c d) = ![x * a + y * c, x * b + y * d] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Extract the $2 \times 2$ row matrix of an affine equivalence
$\Phi \in \mathrm{GA}(2, \mathbb{D})$. -/
def rowMatrixOfAffineEquiv (Φ : DyadicAffineGroup) : Matrix (Fin 2) (Fin 2) Dyadic :=
  Matrix.of fun i j ↦ Φ.linear (Pi.single i 1) j

@[simp, grind =]
theorem rowMatrixOfAffineEquiv_apply (Φ : DyadicAffineGroup) (i j : Fin 2) :
    rowMatrixOfAffineEquiv Φ i j = Φ.linear (Pi.single i 1) j := by
  rfl

/-- Every $\Phi \in \mathrm{GA}(2, \mathbb{D})$ acts via `rowMatrixOfAffineEquiv Φ` and `Φ 0`. -/
theorem affineEquiv_apply_eq_vecMul (Φ : DyadicAffineGroup) (x : DyadicPlane) :
    Φ x = Φ 0 + Matrix.vecMul x (rowMatrixOfAffineEquiv Φ) := by
  have hlin : Φ x = Φ.linear x +ᵥ Φ 0 := by
    simpa [vsub_eq_sub, sub_zero] using Φ.map_vadd 0 x
  have hvec : Φ.linear x = Matrix.vecMul x (rowMatrixOfAffineEquiv Φ) := by
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hx]
    ext j
    simp [rowMatrixOfAffineEquiv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_smul]
  rw [hlin, vadd_eq_add, add_comm, hvec]

/-- The row matrix of any $\Phi \in \mathrm{GA}(2, \mathbb{D})$ has unit determinant in `Dyadic`. -/
theorem isUnit_det_rowMatrixOfAffineEquiv (Φ : DyadicAffineGroup) :
    IsUnit (rowMatrixOfAffineEquiv Φ).det := by
  let invM := rowMatrixOfAffineEquiv Φ.symm
  have hlin : ∀ (Ψ : DyadicAffineGroup) (v : DyadicPlane),
      Ψ.linear v = Matrix.vecMul v (rowMatrixOfAffineEquiv Ψ) := by
    intro Ψ v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext k
      fin_cases k <;> simp
    conv_lhs => rw [hv]
    ext k
    simp [rowMatrixOfAffineEquiv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_smul]
  have hmul : rowMatrixOfAffineEquiv Φ * invM = 1 := by
    ext i j
    have hcomp : Φ.symm.linear (Φ.linear (Pi.single i 1)) = Pi.single i 1 :=
      Φ.linear.symm_apply_apply _
    rw [hlin Φ, hlin Φ.symm, Matrix.vecMul_vecMul] at hcomp
    have hrow := congr_fun hcomp j
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply] using hrow
  have hdet : (rowMatrixOfAffineEquiv Φ).det * invM.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨invM.det, hdet⟩

/-! ### 2. $\mathcal{CB}$-Mode Subreducts and Isomorphisms -/

/-- The midpoint operation on a `Dyadic`-convex subset `S` of a `Dyadic`-module. -/
def subtypeMidpoint {M : Type*} [AddCommGroup M] [Module Dyadic M] {S : Set M}
    (hS : Convex Dyadic S) (x y : S) : S :=
  ⟨midpoint Dyadic x.1 y.1, hS.midpoint_mem x.2 y.2⟩

@[simp, grind =]
theorem subtypeMidpoint_coe {M : Type*} [AddCommGroup M] [Module Dyadic M] {S : Set M}
    (hS : Convex Dyadic S) (x y : S) :
    (subtypeMidpoint hS x y).1 = midpoint Dyadic x.1 y.1 := by
  rfl

/-- Every `Dyadic`-convex subset equipped with `subtypeMidpoint` is a commutative binary mode. -/
theorem isCommBinaryMode_subtypeMidpoint {M : Type*} [AddCommGroup M] [Module Dyadic M]
    {S : Set M} (hS : Convex Dyadic S) :
    Convex.IsCommBinaryMode (subtypeMidpoint hS) where
  idem x := Subtype.ext (midpoint_self Dyadic x.1)
  comm x y := Subtype.ext (by apply midpoint_comm)
  entropic x y z w := by
    apply Subtype.ext
    simpa [subtypeMidpoint] using
      (Convex.instIsCommBinaryModeMidpointDyadic (M := M)).entropic x.1 y.1 z.1 w.1

/-- An isomorphism of `Dyadic`-convex sets viewed as commutative binary modes under `midpoint`. -/
abbrev CBModeIso {M N : Type*} [AddCommGroup M] [Module Dyadic M]
    [AddCommGroup N] [Module Dyadic N] {S : Set M} {T : Set N}
    (hS : Convex Dyadic S) (hT : Convex Dyadic T) :=
  Convex.CommBinaryModeEquiv (subtypeMidpoint hS) (subtypeMidpoint hT)

/-- Restrict a `Dyadic`-affine equivalence `Φ` mapping `S` onto `T` to a `CBModeIso`. -/
def cbModeIsoOfAffine {M N : Type*} [AddCommGroup M] [Module Dyadic M]
    [AddCommGroup N] [Module Dyadic N] {S : Set M} {T : Set N}
    (hS : Convex Dyadic S) (hT : Convex Dyadic T)
    (Φ : M ≃ᵃ[Dyadic] N) (hΦ : Φ '' S = T) :
    CBModeIso hS hT where
  toEquiv :=
    { toFun := fun x ↦ ⟨Φ x.1, hΦ ▸ Set.mem_image_of_mem Φ x.2⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, by
        have hy : y.1 ∈ Φ '' S := hΦ.symm ▸ y.2
        rcases hy with ⟨x, hx, hxy⟩
        rw [← hxy]
        simpa using hx⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1) }
  map_op' x y := by
    apply Subtype.ext
    change Φ (midpoint Dyadic x.1 y.1) = midpoint Dyadic (Φ x.1) (Φ y.1)
    exact Φ.map_midpoint x.1 y.1

@[simp, grind =]
theorem cbModeIsoOfAffine_coe {M N : Type*} [AddCommGroup M] [Module Dyadic M]
    [AddCommGroup N] [Module Dyadic N] {S : Set M} {T : Set N}
    (hS : Convex Dyadic S) (hT : Convex Dyadic T)
    (Φ : M ≃ᵃ[Dyadic] N) (hΦ : Φ '' S = T) (x : S) :
    (cbModeIsoOfAffine hS hT Φ hΦ x).1 = Φ x.1 := by
  rfl

/-! ### 3. Dyadic Intervals, Segments, Triangles, and Hats -/

/-- The dyadic interval $\mathbb{D}_k = [0, k] \subseteq \mathbb{D}$ of type $k$. -/
def dyadicInterval (k : ℕ) : Set Dyadic :=
  Set.Icc (0 : Dyadic) (k : Dyadic)

theorem dyadicInterval_def (k : ℕ) : dyadicInterval k = Set.Icc (0 : Dyadic) (k : Dyadic) := by
  rfl

@[simp, grind =]
theorem mem_dyadicInterval_iff {k : ℕ} {x : Dyadic} :
    x ∈ dyadicInterval k ↔ (0 : Dyadic) ≤ x ∧ x ≤ (k : Dyadic) := by
  rfl

theorem convex_dyadicInterval (k : ℕ) : Convex Dyadic (dyadicInterval k) :=
  convex_Icc (0 : Dyadic) (k : Dyadic)

/-- A closed dyadic segment $[p, q] \cap \mathbb{D}^2$ in $\mathbb{D}^2$. -/
def dyadicSegment (p q : DyadicPlane) : Set DyadicPlane :=
  {x : DyadicPlane | toRealVec x ∈ segment ℝ (toRealVec p) (toRealVec q)}

theorem dyadicSegment_def (p q : DyadicPlane) :
    dyadicSegment p q =
      {x : DyadicPlane | toRealVec x ∈ segment ℝ (toRealVec p) (toRealVec q)} := by
  rfl

@[simp, grind =]
theorem mem_dyadicSegment_iff {p q x : DyadicPlane} :
    x ∈ dyadicSegment p q ↔ toRealVec x ∈ segment ℝ (toRealVec p) (toRealVec q) := by
  rfl

theorem convex_dyadicSegment (p q : DyadicPlane) : Convex Dyadic (dyadicSegment p q) :=
  Convex.dyadic_preimage_toReal (convex_segment (toRealVec p) (toRealVec q))

/-- Predicate asserting that `k` is the odd side type of the segment `p q` (`p ≠ q`). -/
def IsSideType (p q : DyadicPlane) (k : ℕ) : Prop :=
  0 < k ∧ Odd k ∧ Nonempty (CBModeIso (convex_dyadicSegment p q) (convex_dyadicInterval k))

theorem isSideType_iff (p q : DyadicPlane) (k : ℕ) :
    IsSideType p q k ↔
      0 < k ∧ Odd k ∧
        Nonempty (CBModeIso (convex_dyadicSegment p q) (convex_dyadicInterval k)) := by
  rfl

/-- Canonical carrier for a dyadic triangle in $\mathbb{D}^2$: three `Dyadic`-affinely
independent vertices in $\mathbb{D}^2$. -/
abbrev DyadicTriangle := Affine.Triangle Dyadic DyadicPlane

/-- Lift a `Dyadic`-affine triangle to a real triangle in $\mathbb{R}^2$. -/
noncomputable def toRealTriangle (t : DyadicTriangle) : Affine.Triangle ℝ RealPlane where
  points := toRealVec ∘ t.points
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
    let d1 := t.points 1 - t.points 0
    let d2 := t.points 2 - t.points 0
    have hind : AffineIndependent Dyadic t.points := t.independent
    rw [affineIndependent_iff_linearIndependent_vsub Dyadic t.points 0,
      Fintype.linearIndependent_iff] at hind
    have hu : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have hdetD : d1 0 * d2 1 - d1 1 * d2 0 ≠ 0 := by
      intro h0
      let g0 : {x : Fin 3 // x ≠ 0} → Dyadic := fun x ↦
        if x.1 = 1 then d2 0 else -d1 0
      have hsum0 : ∑ x : {x : Fin 3 // x ≠ 0}, g0 x • (t.points x.1 -ᵥ t.points 0) = 0 := by
        rw [hu, Finset.sum_pair (by decide)]
        ext j
        have hd10 : t.points 1 0 - t.points 0 0 = d1 0 := rfl
        have hd20 : t.points 2 0 - t.points 0 0 = d2 0 := rfl
        have hd11 : t.points 1 1 - t.points 0 1 = d1 1 := rfl
        have hd21 : t.points 2 1 - t.points 0 1 = d2 1 := rfl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
          Pi.sub_apply, g0, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        fin_cases j
        · rw [Fin.zero_eta, hd10, hd20]
          ring
        · rw [Fin.mk_one, hd11, hd21]
          linear_combination -h0
      have hc0 := hind g0 hsum0
      have hd20 : d2 0 = 0 := by simpa [g0] using hc0 ⟨1, by decide⟩
      have hd10 : d1 0 = 0 := by
        have := hc0 ⟨2, by decide⟩
        simp only [g0] at this
        exact neg_eq_zero.mp this
      let g1 : {x : Fin 3 // x ≠ 0} → Dyadic := fun x ↦
        if x.1 = 1 then d2 1 else -d1 1
      have hsum1 : ∑ x : {x : Fin 3 // x ≠ 0}, g1 x • (t.points x.1 -ᵥ t.points 0) = 0 := by
        rw [hu, Finset.sum_pair (by decide)]
        ext j
        have hd10' : t.points 1 0 - t.points 0 0 = d1 0 := rfl
        have hd20' : t.points 2 0 - t.points 0 0 = d2 0 := rfl
        have hd11' : t.points 1 1 - t.points 0 1 = d1 1 := rfl
        have hd21' : t.points 2 1 - t.points 0 1 = d2 1 := rfl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
          Pi.sub_apply, g1, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        fin_cases j
        · rw [Fin.zero_eta, hd10', hd20', hd10, hd20]
          ring
        · rw [Fin.mk_one, hd11', hd21']
          ring
      have hc1 := hind g1 hsum1
      have hd21 : d2 1 = 0 := by simpa [g1] using hc1 ⟨1, by decide⟩
      have hd11 : d1 1 = 0 := by
        have := hc1 ⟨2, by decide⟩
        simp only [g1] at this
        exact neg_eq_zero.mp this
      let g2 : {x : Fin 3 // x ≠ 0} → Dyadic := fun x ↦ if x.1 = 1 then 1 else 0
      have hsum2 : ∑ x : {x : Fin 3 // x ≠ 0}, g2 x • (t.points x.1 -ᵥ t.points 0) = 0 := by
        rw [hu, Finset.sum_pair (by decide)]
        ext j
        have hd10' : t.points 1 0 - t.points 0 0 = d1 0 := rfl
        have hd11' : t.points 1 1 - t.points 0 1 = d1 1 := rfl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
          Pi.sub_apply, g2, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, add_zero]
        fin_cases j
        · rw [Fin.zero_eta, hd10', hd10]
        · rw [Fin.mk_one, hd11', hd11]
      have h10 : (1 : Dyadic) = 0 := by simpa [g2] using hind g2 hsum2 ⟨1, by decide⟩
      norm_num at h10
    have hdetR :
        (d1 0).toReal * (d2 1).toReal - (d1 1).toReal * (d2 0).toReal ≠ 0 := by
      rw [← Dyadic.toReal_mul, ← Dyadic.toReal_mul, ← Dyadic.toReal_sub]
      exact fun h ↦ hdetD (Dyadic.toReal_eq_zero_iff.mp h)
    intro g hg i
    rw [hu, Finset.sum_pair (by decide)] at hg
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
      vsub_eq_sub] at h0 h1
    have eq1 : g ⟨1, by decide⟩ * (d1 0).toReal + g ⟨2, by decide⟩ * (d2 0).toReal = 0 := by
      simpa [d1, d2, Dyadic.toReal_sub] using h0
    have eq2 : g ⟨1, by decide⟩ * (d1 1).toReal + g ⟨2, by decide⟩ * (d2 1).toReal = 0 := by
      simpa [d1, d2, Dyadic.toReal_sub] using h1
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have hmul : g ⟨1, by decide⟩ *
          ((d1 0).toReal * (d2 1).toReal - (d1 1).toReal * (d2 0).toReal) = 0 := by
        linear_combination (d2 1).toReal * eq1 - (d2 0).toReal * eq2
      exact (mul_eq_zero.mp hmul).resolve_right hdetR
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have hmul : g ⟨2, by decide⟩ *
          ((d1 0).toReal * (d2 1).toReal - (d1 1).toReal * (d2 0).toReal) = 0 := by
        linear_combination (d1 0).toReal * eq2 - (d1 1).toReal * eq1
      exact (mul_eq_zero.mp hmul).resolve_right hdetR
    rcases i with ⟨i, hi0⟩
    fin_cases i
    · exact absurd rfl hi0
    · exact hg1
    · exact hg2

@[simp, grind =]
theorem toRealTriangle_points (t : DyadicTriangle) (i : Fin 3) :
    (toRealTriangle t).points i = toRealVec (t.points i) := by
  rfl

/-- The dyadic triangle point set in $\mathbb{D}^2$, defined as the intersection of $\mathbb{D}^2$
with the real convex hull (`closedInterior`) of its vertices (cf. Eq. `(2.2)`). -/
def dyadicTriangleSet (t : DyadicTriangle) : Set DyadicPlane :=
  {x : DyadicPlane | toRealVec x ∈ (toRealTriangle t).closedInterior}

theorem dyadicTriangleSet_def (t : DyadicTriangle) :
    dyadicTriangleSet t = {x : DyadicPlane | toRealVec x ∈ (toRealTriangle t).closedInterior} := by
  rfl

@[simp, grind =]
theorem mem_dyadicTriangleSet_iff (t : DyadicTriangle) (x : DyadicPlane) :
    x ∈ dyadicTriangleSet t ↔ toRealVec x ∈ (toRealTriangle t).closedInterior := by
  rfl

/-- Every dyadic triangle point set is `Dyadic`-convex. -/
theorem convex_dyadicTriangleSet (t : DyadicTriangle) : Convex Dyadic (dyadicTriangleSet t) := by
  refine Convex.dyadic_preimage_toReal ?_
  rw [convex_iff_add_mem]
  rintro _ ⟨w₁, hw₁, hw₁01, rfl⟩ _ ⟨w₂, hw₂, hw₂01, rfl⟩ a b ha hb hab
  have hsum : ∑ i, (a * w₁ i + b * w₂ i) = 1 := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₂, hab]
  refine ⟨fun i ↦ a * w₁ i + b * w₂ i, hsum, fun i ↦ ?_, ?_⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hw₁01 i).1) (mul_nonneg hb (hw₂01 i).1),
      by
        have hle : a * w₁ i + b * w₂ i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hw₁01 i).2 ha)
            (mul_le_mul_of_nonneg_left (hw₂01 i).2 hb)
        linarith⟩
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc]

/-- Every vertex of a dyadic triangle belongs to `dyadicTriangleSet t`. -/
theorem point_mem_dyadicTriangleSet (t : DyadicTriangle) (i : Fin 3) :
    t.points i ∈ dyadicTriangleSet t := by
  rw [mem_dyadicTriangleSet_iff, ← toRealTriangle_points]
  exact (toRealTriangle t).point_mem_closedInterior i

/-- The Euclidean area of the convex $\mathbb{R}$-hull $\mathrm{conv}_{\mathbb{R}}(T)$ of a
dyadic triangle $T$. -/
noncomputable def triangleArea (t : DyadicTriangle) : ℝ :=
  |((t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
    (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0)).toReal| / 2

theorem triangleArea_def (t : DyadicTriangle) :
    triangleArea t =
      |((t.points 1 0 - t.points 0 0) * (t.points 2 1 - t.points 0 1) -
        (t.points 1 1 - t.points 0 1) * (t.points 2 0 - t.points 0 0)).toReal| / 2 := by
  rfl

/-- Clockwise orientation predicate for an ordered triple `(A, B, C)` in $\mathbb{D}^2$:
the signed area determinant $(B - A) \times (C - A)$ is strictly negative. -/
def IsClockwise (A B C : DyadicPlane) : Prop :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) < 0

theorem isClockwise_iff (A B C : DyadicPlane) :
    IsClockwise A B C ↔ (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) < 0 := by
  rfl

/-- Vertices of a dyadic hat $T_{i,j,m,0}$: $A = (0,0)$, $B = (i,j)$, $C = (m,0)$. -/
def hatVertices (i : ℤ) (j m : ℕ) : Fin 3 → DyadicPlane :=
  ![![(0 : Dyadic), 0], ![(i : Dyadic), (j : Dyadic)], ![(m : Dyadic), 0]]

@[simp, grind =]
theorem hatVertices_zero (i : ℤ) (j m : ℕ) : hatVertices i j m 0 = ![0, 0] := by rfl

@[simp, grind =]
theorem hatVertices_one (i : ℤ) (j m : ℕ) :
    hatVertices i j m 1 = ![(i : Dyadic), (j : Dyadic)] := by rfl

@[simp, grind =]
theorem hatVertices_two (i : ℤ) (j m : ℕ) :
    hatVertices i j m 2 = ![(m : Dyadic), 0] := by rfl

/-- The dyadic hat triangle $T_{i,j,m,0}$ with vertices $A = (0,0)$, $B = (i,j)$, $C = (m,0)$
for $i \in \mathbb{Z}$ and positive $j, m \in \mathbb{N}$. -/
def hatTriangle (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) : DyadicTriangle where
  points := hatVertices i j m
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub Dyadic _ 0, Fintype.linearIndependent_iff]
    intro g hg k
    have hu : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)] at hg
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
      Pi.sub_apply, hatVertices_one, hatVertices_two, hatVertices_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0 h1
    change g ⟨1, _⟩ * (i : Dyadic) + g ⟨2, _⟩ * (m : Dyadic) = 0 at h0
    change g ⟨1, _⟩ * (j : Dyadic) + g ⟨2, _⟩ * 0 = 0 at h1
    rw [mul_zero, add_zero] at h1
    have hj_ne : (j : Dyadic) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have hm_ne : (m : Dyadic) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right hj_ne
    rw [hg1, zero_mul, zero_add] at h0
    have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right hm_ne
    rcases k with ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · exact hg1
    · exact hg2

@[simp, grind =]
theorem hatTriangle_points (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (hatTriangle i j m hj hm).points = hatVertices i j m := by
  rfl

/-- Every hat triangle $T_{i,j,m,0}$ with $j, m > 0$ has clockwise vertex ordering $A, B, C$. -/
theorem isClockwise_hatTriangle (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    IsClockwise (hatVertices i j m 0) (hatVertices i j m 1) (hatVertices i j m 2) := by
  rw [isClockwise_iff]
  simp only [hatVertices_zero, hatVertices_one, hatVertices_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, mul_zero, zero_sub]
  have hj_pos : (0 : Dyadic) < (j : Dyadic) := Nat.cast_pos.mpr hj
  have hm_pos : (0 : Dyadic) < (m : Dyadic) := Nat.cast_pos.mpr hm
  exact neg_lt_zero.mpr (mul_pos hj_pos hm_pos)

/-- Area of the convex $\mathbb{R}$-hull of a hat triangle $T_{i,j,m,0}$ is $j m / 2$. -/
theorem triangleArea_hatTriangle (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    triangleArea (hatTriangle i j m hj hm) = (j : ℝ) * (m : ℝ) / 2 := by
  rw [triangleArea_def]
  simp only [hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_zero, zero_sub]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hreal : (-((j : Dyadic) * (m : Dyadic))).toReal = -((j : ℝ) * (m : ℝ)) := by
    simp [Dyadic.toReal_neg, Dyadic.toReal_mul, Dyadic.toReal_natCast]
  rw [hreal, abs_neg, abs_of_pos (mul_pos hj_pos hm_pos)]

/-- The right hat $T_{j,m} = T_{0,j,m,0}$ with $A=(0,0)$, $B=(0,j)$, $C=(m,0)$. -/
def rightHat (j m : ℕ) (hj : 0 < j) (hm : 0 < m) : DyadicTriangle :=
  hatTriangle 0 j m hj hm

theorem rightHat_def (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    rightHat j m hj hm = hatTriangle 0 j m hj hm := by
  rfl

/-- General pointed triangle $T_{i,j,m,n}$ (Figure 1) with $A=(0,0)$, $B=(i,j)$, $C=(m,n)$. -/
def pointedVertices (i j m n : ℕ) : Fin 3 → DyadicPlane :=
  ![![(0 : Dyadic), 0], ![(i : Dyadic), (j : Dyadic)], ![(m : Dyadic), (n : Dyadic)]]

@[simp, grind =]
theorem pointedVertices_zero (i j m n : ℕ) : pointedVertices i j m n 0 = ![0, 0] := by rfl

@[simp, grind =]
theorem pointedVertices_one (i j m n : ℕ) :
    pointedVertices i j m n 1 = ![(i : Dyadic), (j : Dyadic)] := by rfl

@[simp, grind =]
theorem pointedVertices_two (i j m n : ℕ) :
    pointedVertices i j m n 2 = ![(m : Dyadic), (n : Dyadic)] := by rfl

/-- Construct a pointed triangle $T_{i,j,m,n}$ when $i n \neq j m$. -/
def pointedTriangle (i j m n : ℕ) (hdet : (i : ℤ) * n ≠ (j : ℤ) * m) : DyadicTriangle where
  points := pointedVertices i j m n
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub Dyadic _ 0, Fintype.linearIndependent_iff]
    intro g hg k
    have hu : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)] at hg
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
      Pi.sub_apply, pointedVertices_one, pointedVertices_two, pointedVertices_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0 h1
    change g ⟨1, _⟩ * (i : Dyadic) + g ⟨2, _⟩ * (m : Dyadic) = 0 at h0
    change g ⟨1, _⟩ * (j : Dyadic) + g ⟨2, _⟩ * (n : Dyadic) = 0 at h1
    have hdetD : (i : Dyadic) * (n : Dyadic) - (j : Dyadic) * (m : Dyadic) ≠ 0 := by
      intro h
      have hrat := congrArg Dyadic.toRat h
      rw [Dyadic.toRat_sub, Dyadic.toRat_mul, Dyadic.toRat_mul, Dyadic.toRat_natCast,
        Dyadic.toRat_natCast, Dyadic.toRat_natCast, Dyadic.toRat_natCast, Dyadic.toRat_zero,
        sub_eq_zero] at hrat
      have : (i : ℤ) * n = (j : ℤ) * m := by exact_mod_cast hrat
      exact hdet this
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have hmul : g ⟨1, by decide⟩ *
          ((i : Dyadic) * (n : Dyadic) - (j : Dyadic) * (m : Dyadic)) = 0 := by
        linear_combination (n : Dyadic) * h0 - (m : Dyadic) * h1
      exact (mul_eq_zero.mp hmul).resolve_right hdetD
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have hmul : g ⟨2, by decide⟩ *
          ((i : Dyadic) * (n : Dyadic) - (j : Dyadic) * (m : Dyadic)) = 0 := by
        linear_combination (i : Dyadic) * h1 - (j : Dyadic) * h0
      exact (mul_eq_zero.mp hmul).resolve_right hdetD
    rcases k with ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · exact hg1
    · exact hg2

@[simp, grind =]
theorem pointedTriangle_points (i j m n : ℕ) (hdet : (i : ℤ) * n ≠ (j : ℤ) * m) :
    (pointedTriangle i j m n hdet).points = pointedVertices i j m n := by
  rfl

/-- Parameter condition for an almost representative hat $\overline{T}_{i,j,m}$: $j, m > 0$ odd. -/
def IsAlmostRepParams (j m : ℕ) : Prop :=
  0 < j ∧ 0 < m ∧ Odd j ∧ Odd m

theorem isAlmostRepParams_iff (j m : ℕ) :
    IsAlmostRepParams j m ↔ 0 < j ∧ 0 < m ∧ Odd j ∧ Odd m := by
  rfl

/-- Parameter condition for a representative (odd representative) hat $T_{i,j,m}$. -/
def IsRepParams (i : ℤ) (j m : ℕ) : Prop :=
  Odd i ∧ IsAlmostRepParams j m

theorem isRepParams_iff (i : ℤ) (j m : ℕ) :
    IsRepParams i j m ↔ Odd i ∧ IsAlmostRepParams j m := by
  rfl

/-- Parameter condition for an even representative hat $T_{i,j,m,0}$ ($i$ even, $j, m$ odd). -/
def IsEvenRepParams (i : ℤ) (j m : ℕ) : Prop :=
  Even i ∧ IsAlmostRepParams j m

theorem isEvenRepParams_iff (i : ℤ) (j m : ℕ) :
    IsEvenRepParams i j m ↔ Even i ∧ IsAlmostRepParams j m := by
  rfl

/-- Encoding triple condition: $j, m > 0$ odd and $i \in \{1, 3, \dots, 2j - 1\}$. -/
def IsEncodingTriple (i : ℤ) (j m : ℕ) : Prop :=
  IsRepParams i j m ∧ 1 ≤ i ∧ i < 2 * (j : ℤ)

theorem isEncodingTriple_iff (i : ℤ) (j m : ℕ) :
    IsEncodingTriple i j m ↔ IsRepParams i j m ∧ 1 ≤ i ∧ i < 2 * (j : ℤ) := by
  rfl

/-- Right-hat parameter condition ($i = 0$ or $i = m$). -/
def IsRightHatParam (i : ℤ) (m : ℕ) : Prop :=
  i = 0 ∨ i = (m : ℤ)

theorem isRightHatParam_iff (i : ℤ) (m : ℕ) :
    IsRightHatParam i m ↔ i = 0 ∨ i = (m : ℤ) := by
  rfl

/-- Proper-hat parameter condition ($0 < i < m$). -/
def IsProperHatParam (i : ℤ) (m : ℕ) : Prop :=
  0 < i ∧ i < (m : ℤ)

theorem isProperHatParam_iff (i : ℤ) (m : ℕ) :
    IsProperHatParam i m ↔ 0 < i ∧ i < (m : ℤ) := by
  rfl

/-- Crooked-hat parameter condition ($i < 0$ or $m < i$). -/
def IsCrookedHatParam (i : ℤ) (m : ℕ) : Prop :=
  i < 0 ∨ (m : ℤ) < i

theorem isCrookedHatParam_iff (i : ℤ) (m : ℕ) :
    IsCrookedHatParam i m ↔ i < 0 ∨ (m : ℤ) < i := by
  rfl

/-- Cyclic equivalence of ordered triples `(r, s, t)`. -/
def CyclicTripleEq (a b : ℕ × ℕ × ℕ) : Prop :=
  a = b ∨ a = (b.2.1, b.2.2, b.1) ∨ a = (b.2.2, b.1, b.2.1)

theorem cyclicTripleEq_iff (a b : ℕ × ℕ × ℕ) :
    CyclicTripleEq a b ↔ a = b ∨ a = (b.2.1, b.2.2, b.1) ∨ a = (b.2.2, b.1, b.2.1) := by
  rfl

/-- Equal or oppositely oriented cyclic triples `(r, s, t)`. -/
def EqualOrOppTriple (a b : ℕ × ℕ × ℕ) : Prop :=
  CyclicTripleEq a b ∨ CyclicTripleEq a (b.1, b.2.2, b.2.1)

theorem equalOrOppTriple_iff (a b : ℕ × ℕ × ℕ) :
    EqualOrOppTriple a b ↔ CyclicTripleEq a b ∨ CyclicTripleEq a (b.1, b.2.2, b.2.1) := by
  rfl

theorem cyclicTripleEq_refl (a : ℕ × ℕ × ℕ) : CyclicTripleEq a a :=
  Or.inl rfl

theorem equalOrOppTriple_refl (a : ℕ × ℕ × ℕ) : EqualOrOppTriple a a :=
  Or.inl (cyclicTripleEq_refl a)

end Papers.arxiv_2510_07244
