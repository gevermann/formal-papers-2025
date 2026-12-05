module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.LocalSolve

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Dirichlet-to-Neumann Octree Merge Stage for HPS Methods

Formalization under standard Lean axioms of the 3D Dirichlet-to-Neumann (DtN) 8-to-1 octree
merge stage from Appendix C.2 of Melia, Fortunato, Hoskins, and Willett (`arXiv:2503.17535`):

* **Appendix C.2 (3D DtN 8-to-1 octree merge)**: `MergeExtIdx3D`, `MergeIntIdx3D`,
  `panelPoint3D`, physical Gauss--Legendre node alignment `panelPoint3D_interface_eq` across all
  12 interior faces `9..20`, boundary-decomposition equivalence `childBdryEquiv3D`, assembled merge
  blocks `dtn3DChildG`, `dtn3DMergeHExt`, `dtn3DMergeA`, `dtn3DMergeB`, `dtn3DMergeHInt`,
  `dtn3DMergeC`, `dtn3DMergeD`, entry-level block verification against Appendix C.2, flux
  conservation and Schur reduction equivalences `dtn3DMerge_constraints_iff` and
  `dtn3DMerge_iff_schurOutputs`, and symmetry preservation `isSymm_dtn3DMerge_mergeT`.
* **Concrete `p = 3, q = 1` 3D Poisson leaf DtN octree merge witness**:
  `poisson3DLeafDtN`, exact `6 × 6` leaf DtN evaluation `poisson3DLeafDtN_eq`,
  `poisson3D_three_interior_submatrix`, `poisson3D_three_dtn3DMergeD_isUnit` (invertibility of
  the `12 × 12` interior interface system `D` and symmetry of the merged parent DtN matrix).

## Source correspondence

* `appendix_3D_DtN_uniform.tex` (Appendix C.2, `fig:3D_merges`,
  `eq:3D_DtN_merge_1`--`eq:3D_DtN_merge_2` and definitions of `h^{(child)}_{ext}`, `A`, `B`,
  `h^{(child)}_{int}`, `C`, `D`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Appendix C.2 — 3D Octant Geometry, Faces, and Physical Node Alignment -/

/-- Exterior boundary index type `Fin 8 × Fin (3 * q ^ 2)` for 3D octree merges (exterior boundary
sections `1..8` on octant children `0..7 = a..h`). -/
abbrev MergeExtIdx3D (q : ℕ) : Type := Fin 8 × Fin (3 * q ^ 2)

/-- Interior interface index type `Fin 12 × Fin (q ^ 2)` for 3D DtN octree merges (interior
faces `9..20`, indexed by `0..11` corresponding to `{a,b}, {b,c}, {c,d}, {d,a}, {e,f}, {f,g},
{g,h}, {h,e}, {a,e}, {b,f}, {c,g}, {d,h}`). -/
abbrev MergeIntIdx3D (q : ℕ) : Type := Fin 12 × Fin (q ^ 2)

/-- Physical 3D Gauss--Legendre panel coordinate on `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]` for
`fuv : PanelIdx3D q`, matching the face orientation of `faceGridIdx3D`. -/
noncomputable def panelPoint3D (q : ℕ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) (fuv : PanelIdx3D q) :
    ℝ × ℝ × ℝ :=
  let u := glNode q fuv.2.1
  let v := glNode q fuv.2.2
  match fuv.1.val with
  | 0 => (x₀, affineNode y₀ y₁ u, affineNode z₀ z₁ v)
  | 1 => (x₁, affineNode y₀ y₁ u, affineNode z₀ z₁ v)
  | 2 => (affineNode x₀ x₁ u, y₀, affineNode z₀ z₁ v)
  | 3 => (affineNode x₀ x₁ u, y₁, affineNode z₀ z₁ v)
  | 4 => (affineNode x₀ x₁ u, affineNode y₀ y₁ v, z₀)
  | _ => (affineNode x₀ x₁ u, affineNode y₀ y₁ v, z₁)
theorem panelPoint3D_def (q : ℕ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) (fuv : PanelIdx3D q) :
    panelPoint3D q x₀ x₁ y₀ y₁ z₀ z₁ fuv =
      let u := glNode q fuv.2.1; let v := glNode q fuv.2.2
      match fuv.1.val with
      | 0 => (x₀, affineNode y₀ y₁ u, affineNode z₀ z₁ v)
      | 1 => (x₁, affineNode y₀ y₁ u, affineNode z₀ z₁ v)
      | 2 => (affineNode x₀ x₁ u, y₀, affineNode z₀ z₁ v)
      | 3 => (affineNode x₀ x₁ u, y₁, affineNode z₀ z₁ v)
      | 4 => (affineNode x₀ x₁ u, affineNode y₀ y₁ v, z₀)
      | _ => (affineNode x₀ x₁ u, affineNode y₀ y₁ v, z₁) := rfl
@[simp, grind =] theorem panelPoint3D_apply (q : ℕ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ)
    (fuv : PanelIdx3D q) :
    panelPoint3D q x₀ x₁ y₀ y₁ z₀ z₁ fuv =
      let u := glNode q fuv.2.1; let v := glNode q fuv.2.2
      match fuv.1.val with
      | 0 => (x₀, affineNode y₀ y₁ u, affineNode z₀ z₁ v)
      | 1 => (x₁, affineNode y₀ y₁ u, affineNode z₀ z₁ v)
      | 2 => (affineNode x₀ x₁ u, y₀, affineNode z₀ z₁ v)
      | 3 => (affineNode x₀ x₁ u, y₁, affineNode z₀ z₁ v)
      | 4 => (affineNode x₀ x₁ u, affineNode y₀ y₁ v, z₀)
      | _ => (affineNode x₀ x₁ u, affineNode y₀ y₁ v, z₁) := rfl

/-- Equivalence between `Fin (q ^ 2)` and `Fin q × Fin q` on a 3D boundary face. -/
def facePairEquiv (q : ℕ) : Fin (q ^ 2) ≃ Fin q × Fin q :=
  (finCongr (sq q)).trans finProdFinEquiv.symm

/-- Equivalence decomposing `Fin (3 * q ^ 2)` into `(exteriorFacePos, nodeIdx)`. -/
def extPanelEquiv3D (q : ℕ) : Fin (3 * q ^ 2) ≃ Fin 3 × Fin (q ^ 2) :=
  finProdFinEquiv.symm

/-- First (canonical) octant child `Fin 8` adjacent to interior interface `s : Fin 12` (`9..20`). -/
def ifaceFirstChild (s : Fin 12) : Fin 8 :=
  match s.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 0 | 9 => 1 | 10 => 2 | _ => 3
@[simp, grind =] theorem ifaceFirstChild_apply (s : Fin 12) :
    ifaceFirstChild s = match s.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
      | 8 => 0 | 9 => 1 | 10 => 2 | _ => 3 := rfl

/-- Second octant child `Fin 8` adjacent to interior interface `s : Fin 12` (`9..20`). -/
def ifaceSecondChild (s : Fin 12) : Fin 8 :=
  match s.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 4
  | 8 => 4 | 9 => 5 | 10 => 6 | _ => 7
@[simp, grind =] theorem ifaceSecondChild_apply (s : Fin 12) :
    ifaceSecondChild s = match s.val with
      | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 4
      | 8 => 4 | 9 => 5 | 10 => 6 | _ => 7 := rfl

/-- Local face `Fin 6` of `ifaceFirstChild s` lying on interior interface `s : Fin 12`. -/
def ifaceFirstFace (s : Fin 12) : Fin 6 :=
  match s.val with
  | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 0 | 7 => 2
  | 8 => 5 | 9 => 5 | 10 => 5 | _ => 5
@[simp, grind =] theorem ifaceFirstFace_apply (s : Fin 12) :
    ifaceFirstFace s = match s.val with
      | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 0 | 7 => 2
      | 8 => 5 | 9 => 5 | 10 => 5 | _ => 5 := rfl

/-- Local face `Fin 6` of `ifaceSecondChild s` lying on interior interface `s : Fin 12`. -/
def ifaceSecondFace (s : Fin 12) : Fin 6 :=
  match s.val with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 0 | 5 => 2 | 6 => 1 | 7 => 3
  | 8 => 4 | 9 => 4 | 10 => 4 | _ => 4
@[simp, grind =] theorem ifaceSecondFace_apply (s : Fin 12) :
    ifaceSecondFace s = match s.val with
      | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 0 | 5 => 2 | 6 => 1 | 7 => 3
      | 8 => 4 | 9 => 4 | 10 => 4 | _ => 4 := rfl

/-- Panel index of node `k : Fin (q ^ 2)` on `ifaceFirstChild s`'s face for interface `s`. -/
def ifaceFirstIdx3D (q : ℕ) (s : Fin 12) (k : Fin (q ^ 2)) : PanelIdx3D q :=
  (ifaceFirstFace s, facePairEquiv q k)
@[simp, grind =] theorem ifaceFirstIdx3D_apply (q : ℕ) (s : Fin 12) (k : Fin (q ^ 2)) :
    ifaceFirstIdx3D q s k = (ifaceFirstFace s, facePairEquiv q k) := rfl

/-- Panel index of node `k : Fin (q ^ 2)` on `ifaceSecondChild s`'s face for interface `s`. -/
def ifaceSecondIdx3D (q : ℕ) (s : Fin 12) (k : Fin (q ^ 2)) : PanelIdx3D q :=
  (ifaceSecondFace s, facePairEquiv q k)
@[simp, grind =] theorem ifaceSecondIdx3D_apply (q : ℕ) (s : Fin 12) (k : Fin (q ^ 2)) :
    ifaceSecondIdx3D q s k = (ifaceSecondFace s, facePairEquiv q k) := rfl

/-- Exterior face `Fin 6` corresponding to local exterior block `b : Fin 3` of octant
`o : Fin 8`. -/
def childExtFace3D (o : Fin 8) (b : Fin 3) : Fin 6 :=
  match o.val, b.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 4
  | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 4
  | 2, 0 => 1 | 2, 1 => 3 | 2, _ => 4
  | 3, 0 => 0 | 3, 1 => 3 | 3, _ => 4
  | 4, 0 => 0 | 4, 1 => 2 | 4, _ => 5
  | 5, 0 => 1 | 5, 1 => 2 | 5, _ => 5
  | 6, 0 => 1 | 6, 1 => 3 | 6, _ => 5
  | _, 0 => 0 | _, 1 => 3 | _, _ => 5
@[simp, grind =] theorem childExtFace3D_apply (o : Fin 8) (b : Fin 3) :
    childExtFace3D o b = match o.val, b.val with
      | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 4 | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 4
      | 2, 0 => 1 | 2, 1 => 3 | 2, _ => 4 | 3, 0 => 0 | 3, 1 => 3 | 3, _ => 4
      | 4, 0 => 0 | 4, 1 => 2 | 4, _ => 5 | 5, 0 => 1 | 5, 1 => 2 | 5, _ => 5
      | 6, 0 => 1 | 6, 1 => 3 | 6, _ => 5 | _, 0 => 0 | _, 1 => 3 | _, _ => 5 := rfl

/-- Panel index of the `j`-th exterior node of octant child `o : Fin 8`. -/
def childExtIdx3D (q : ℕ) (o : Fin 8) (j : Fin (3 * q ^ 2)) : PanelIdx3D q :=
  let bk := extPanelEquiv3D q j
  (childExtFace3D o bk.1, facePairEquiv q bk.2)
@[simp, grind =] theorem childExtIdx3D_apply (q : ℕ) (o : Fin 8) (j : Fin (3 * q ^ 2)) :
    childExtIdx3D q o j =
      let bk := extPanelEquiv3D q j
      (childExtFace3D o bk.1, facePairEquiv q bk.2) := rfl

/-- Global interior interface index `0..11` (`9..20`) for octant `o`'s first interior face. -/
def childFstSec3D (o : Fin 8) : Fin 12 :=
  match o.val with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 4 | 6 => 5 | _ => 6
@[simp, grind =] theorem childFstSec3D_apply (o : Fin 8) :
    childFstSec3D o = match o.val with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 4 | 6 => 5 | _ => 6 := rfl

/-- Global interior interface index `0..11` (`9..20`) for octant `o`'s second interior face. -/
def childSndSec3D (o : Fin 8) : Fin 12 :=
  match o.val with
  | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 7 | 5 => 5 | 6 => 6 | _ => 7
@[simp, grind =] theorem childSndSec3D_apply (o : Fin 8) :
    childSndSec3D o = match o.val with
      | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 7 | 5 => 5 | 6 => 6 | _ => 7 := rfl

/-- Global interior interface index `0..11` (`9..20`) for octant `o`'s third (`z`) interior face. -/
def childThdSec3D (o : Fin 8) : Fin 12 :=
  match o.val with
  | 0 => 8 | 1 => 9 | 2 => 10 | 3 => 11 | 4 => 8 | 5 => 9 | 6 => 10 | _ => 11
@[simp, grind =] theorem childThdSec3D_apply (o : Fin 8) :
    childThdSec3D o = match o.val with
      | 0 => 8 | 1 => 9 | 2 => 10 | 3 => 11 | 4 => 8 | 5 => 9 | 6 => 10 | _ => 11 := rfl

/-- Local interior panel index for octant `o` on its `pos : Fin 3` interior face (`0, 1, 2`). -/
def childIntFace3D (o : Fin 8) (pos : Fin 3) : Fin 6 :=
  match o.val, pos.val with
  | 0, 0 => 1 | 0, 1 => 3 | 0, _ => 5
  | 1, 0 => 0 | 1, 1 => 3 | 1, _ => 5
  | 2, 0 => 2 | 2, 1 => 0 | 2, _ => 5
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 5
  | 4, 0 => 1 | 4, 1 => 3 | 4, _ => 4
  | 5, 0 => 0 | 5, 1 => 3 | 5, _ => 4
  | 6, 0 => 2 | 6, 1 => 0 | 6, _ => 4
  | _, 0 => 1 | _, 1 => 2 | _, _ => 4
@[simp, grind =] theorem childIntFace3D_apply (o : Fin 8) (pos : Fin 3) :
    childIntFace3D o pos = match o.val, pos.val with
      | 0, 0 => 1 | 0, 1 => 3 | 0, _ => 5 | 1, 0 => 0 | 1, 1 => 3 | 1, _ => 5
      | 2, 0 => 2 | 2, 1 => 0 | 2, _ => 5 | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 5
      | 4, 0 => 1 | 4, 1 => 3 | 4, _ => 4 | 5, 0 => 0 | 5, 1 => 3 | 5, _ => 4
      | 6, 0 => 2 | 6, 1 => 0 | 6, _ => 4 | _, 0 => 1 | _, 1 => 2 | _, _ => 4 := rfl

/-- Panel index of node `k : Fin (q ^ 2)` on octant `o`'s first interior interface. -/
def childIntFstIdx3D (q : ℕ) (o : Fin 8) (k : Fin (q ^ 2)) : PanelIdx3D q :=
  (childIntFace3D o 0, facePairEquiv q k)
@[simp, grind =] theorem childIntFstIdx3D_apply (q : ℕ) (o : Fin 8) (k : Fin (q ^ 2)) :
    childIntFstIdx3D q o k = (childIntFace3D o 0, facePairEquiv q k) := rfl

/-- Panel index of node `k : Fin (q ^ 2)` on octant `o`'s second interior interface. -/
def childIntSndIdx3D (q : ℕ) (o : Fin 8) (k : Fin (q ^ 2)) : PanelIdx3D q :=
  (childIntFace3D o 1, facePairEquiv q k)
@[simp, grind =] theorem childIntSndIdx3D_apply (q : ℕ) (o : Fin 8) (k : Fin (q ^ 2)) :
    childIntSndIdx3D q o k = (childIntFace3D o 1, facePairEquiv q k) := rfl

/-- Panel index of node `k : Fin (q ^ 2)` on octant `o`'s third (`z`) interior interface. -/
def childIntThdIdx3D (q : ℕ) (o : Fin 8) (k : Fin (q ^ 2)) : PanelIdx3D q :=
  (childIntFace3D o 2, facePairEquiv q k)
@[simp, grind =] theorem childIntThdIdx3D_apply (q : ℕ) (o : Fin 8) (k : Fin (q ^ 2)) :
    childIntThdIdx3D q o k = (childIntFace3D o 2, facePairEquiv q k) := rfl

/-- Coordinate box `[x_lo, x_hi] × [y_lo, y_hi] × [z_lo, z_hi]` of octant `o : Fin 8` (`a..h`)
within parent cuboid `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]` split at `(xₘ, yₘ, zₘ)`. -/
def octantBounds3D (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ) (o : Fin 8) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  match o.val with
  | 0 => ((x₀, xₘ), (y₀, yₘ), (z₀, zₘ)) | 1 => ((xₘ, x₁), (y₀, yₘ), (z₀, zₘ))
  | 2 => ((xₘ, x₁), (yₘ, y₁), (z₀, zₘ)) | 3 => ((x₀, xₘ), (yₘ, y₁), (z₀, zₘ))
  | 4 => ((x₀, xₘ), (y₀, yₘ), (zₘ, z₁)) | 5 => ((xₘ, x₁), (y₀, yₘ), (zₘ, z₁))
  | 6 => ((xₘ, x₁), (yₘ, y₁), (zₘ, z₁)) | _ => ((x₀, xₘ), (yₘ, y₁), (zₘ, z₁))

/-- Physical 3D Gauss--Legendre node coincidence across all twelve interior octree interfaces
`9..20` (`s : Fin 12`): for every `k : Fin (q ^ 2)`, the physical point on `ifaceFirstChild s`
coincides node-for-node with the physical point on `ifaceSecondChild s`. -/
theorem panelPoint3D_interface_eq (q : ℕ) (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ)
    (s : Fin 12) (k : Fin (q ^ 2)) :
    let b₁ := octantBounds3D x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ (ifaceFirstChild s)
    let b₂ := octantBounds3D x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ (ifaceSecondChild s)
    panelPoint3D q b₁.1.1 b₁.1.2 b₁.2.1.1 b₁.2.1.2 b₁.2.2.1 b₁.2.2.2
        (ifaceFirstIdx3D q s k) =
      panelPoint3D q b₂.1.1 b₂.1.2 b₂.2.1.1 b₂.2.1.2 b₂.2.2.1 b₂.2.2.2
        (ifaceSecondIdx3D q s k) := by
  fin_cases s <;>
    simp [octantBounds3D, ifaceFirstChild_apply, ifaceSecondChild_apply,
      ifaceFirstIdx3D_apply, ifaceSecondIdx3D_apply, ifaceFirstFace_apply,
      ifaceSecondFace_apply, panelPoint3D_apply]

/-- Face permutation decomposing `Fin 6` into 3 exterior faces and 3 interior faces for octant
`o : Fin 8`. -/
def octantFaceEquiv (o : Fin 8) : Fin 3 ⊕ (Unit ⊕ Unit ⊕ Unit) ≃ Fin 6 where
  toFun := Sum.elim (childExtFace3D o)
    (Sum.elim (fun _ ↦ childIntFace3D o 0)
      (Sum.elim (fun _ ↦ childIntFace3D o 1) (fun _ ↦ childIntFace3D o 2)))
  invFun f := match o.val, f.val with
    | 0, 0 => .inl 0 | 0, 2 => .inl 1 | 0, 4 => .inl 2
    | 0, 1 => .inr (.inl ()) | 0, 3 => .inr (.inr (.inl ())) | 0, _ => .inr (.inr (.inr ()))
    | 1, 1 => .inl 0 | 1, 2 => .inl 1 | 1, 4 => .inl 2
    | 1, 0 => .inr (.inl ()) | 1, 3 => .inr (.inr (.inl ())) | 1, _ => .inr (.inr (.inr ()))
    | 2, 1 => .inl 0 | 2, 3 => .inl 1 | 2, 4 => .inl 2
    | 2, 2 => .inr (.inl ()) | 2, 0 => .inr (.inr (.inl ())) | 2, _ => .inr (.inr (.inr ()))
    | 3, 0 => .inl 0 | 3, 3 => .inl 1 | 3, 4 => .inl 2
    | 3, 1 => .inr (.inl ()) | 3, 2 => .inr (.inr (.inl ())) | 3, _ => .inr (.inr (.inr ()))
    | 4, 0 => .inl 0 | 4, 2 => .inl 1 | 4, 5 => .inl 2
    | 4, 1 => .inr (.inl ()) | 4, 3 => .inr (.inr (.inl ())) | 4, _ => .inr (.inr (.inr ()))
    | 5, 1 => .inl 0 | 5, 2 => .inl 1 | 5, 5 => .inl 2
    | 5, 0 => .inr (.inl ()) | 5, 3 => .inr (.inr (.inl ())) | 5, _ => .inr (.inr (.inr ()))
    | 6, 1 => .inl 0 | 6, 3 => .inl 1 | 6, 5 => .inl 2
    | 6, 2 => .inr (.inl ()) | 6, 0 => .inr (.inr (.inl ())) | 6, _ => .inr (.inr (.inr ()))
    | _, 0 => .inl 0 | _, 3 => .inl 1 | _, 5 => .inl 2
    | _, 1 => .inr (.inl ()) | _, 2 => .inr (.inr (.inl ())) | _, _ => .inr (.inr (.inr ()))
  left_inv x := by
    fin_cases o <;> rcases x with b | (_ | (_ | _))
    all_goals first | rfl | (fin_cases b <;> rfl)
  right_inv f := by fin_cases o <;> fin_cases f <;> rfl

/-- Boundary-index equivalence decomposing octant child `o : Fin 8`'s 6-face Gauss--Legendre
panel index `PanelIdx3D q` into its `3 * q ^ 2` exterior boundary points and three `q ^ 2`
interior interface faces. -/
def childBdryEquiv3D (q : ℕ) (o : Fin 8) :
    Fin (3 * q ^ 2) ⊕ (Fin (q ^ 2) ⊕ Fin (q ^ 2) ⊕ Fin (q ^ 2)) ≃ PanelIdx3D q where
  toFun := Sum.elim (childExtIdx3D q o)
    (Sum.elim (childIntFstIdx3D q o) (Sum.elim (childIntSndIdx3D q o) (childIntThdIdx3D q o)))
  invFun fuv :=
    let k := (facePairEquiv q).symm fuv.2
    match (octantFaceEquiv o).symm fuv.1 with
    | .inl b => .inl ((extPanelEquiv3D q).symm (b, k))
    | .inr (.inl _) => .inr (.inl k)
    | .inr (.inr (.inl _)) => .inr (.inr (.inl k))
    | .inr (.inr (.inr _)) => .inr (.inr (.inr k))
  left_inv x := by
    rcases x with j | (k | k | k)
    · dsimp only [Sum.elim_inl, childExtIdx3D_apply]
      rw [Equiv.symm_apply_apply, show childExtFace3D o (extPanelEquiv3D q j).1 =
        octantFaceEquiv o (.inl (extPanelEquiv3D q j).1) from rfl,
        (octantFaceEquiv o).symm_apply_apply]
      exact congrArg Sum.inl ((extPanelEquiv3D q).symm_apply_apply j)
    · dsimp only [Sum.elim_inr, Sum.elim_inl, childIntFstIdx3D_apply]
      rw [Equiv.symm_apply_apply, show childIntFace3D o 0 =
        octantFaceEquiv o (.inr (.inl ())) from rfl, (octantFaceEquiv o).symm_apply_apply]
    · dsimp only [Sum.elim_inr, Sum.elim_inl, childIntSndIdx3D_apply]
      rw [Equiv.symm_apply_apply, show childIntFace3D o 1 =
        octantFaceEquiv o (.inr (.inr (.inl ()))) from rfl, (octantFaceEquiv o).symm_apply_apply]
    · dsimp only [Sum.elim_inr, childIntThdIdx3D_apply]
      rw [Equiv.symm_apply_apply, show childIntFace3D o 2 =
        octantFaceEquiv o (.inr (.inr (.inr ()))) from rfl, (octantFaceEquiv o).symm_apply_apply]
  right_inv fuv := by
    rcases fuv with ⟨f, uv⟩
    have hf := (octantFaceEquiv o).apply_symm_apply f
    dsimp only
    rcases h : (octantFaceEquiv o).symm f with b | (_ | (_ | _)) <;> rw [h] at hf
    · simp only [Sum.elim_inl, childExtIdx3D_apply, Equiv.apply_symm_apply]
      exact Prod.ext hf rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, childIntFstIdx3D_apply, Equiv.apply_symm_apply]
      exact Prod.ext hf rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, childIntSndIdx3D_apply, Equiv.apply_symm_apply]
      exact Prod.ext hf rfl
    · simp only [Sum.elim_inr, childIntThdIdx3D_apply, Equiv.apply_symm_apply]
      exact Prod.ext hf rfl

theorem childBdryEquiv3D_def (q : ℕ) (o : Fin 8) :
    ⇑(childBdryEquiv3D q o) = Sum.elim (childExtIdx3D q o)
      (Sum.elim (childIntFstIdx3D q o)
        (Sum.elim (childIntSndIdx3D q o) (childIntThdIdx3D q o))) := rfl
@[simp, grind =] theorem childBdryEquiv3D_apply (q : ℕ) (o : Fin 8)
    (x : Fin (3 * q ^ 2) ⊕ (Fin (q ^ 2) ⊕ Fin (q ^ 2) ⊕ Fin (q ^ 2))) :
    childBdryEquiv3D q o x = Sum.elim (childExtIdx3D q o)
      (Sum.elim (childIntFstIdx3D q o)
        (Sum.elim (childIntSndIdx3D q o) (childIntThdIdx3D q o))) x := rfl

/-! ### Section 2: 3D DtN Octree Merge Matrices and Schur-Complement Equivalence -/

/-- Restriction of `(gExt, gInt)` to octant child `o`'s continuous Dirichlet data `g^{(o)}`. -/
def dtn3DChildG {𝕜 : Type*} {q : ℕ} (gExt : MergeExtIdx3D q → 𝕜)
    (gInt : MergeIntIdx3D q → 𝕜) (o : Fin 8) : PanelIdx3D q → 𝕜 :=
  Sum.elim (fun j ↦ gExt (o, j))
    (Sum.elim (fun k ↦ gInt (childFstSec3D o, k))
      (Sum.elim (fun k ↦ gInt (childSndSec3D o, k)) (fun k ↦ gInt (childThdSec3D o, k)))) ∘
    (childBdryEquiv3D q o).symm
theorem dtn3DChildG_def {𝕜 : Type*} {q : ℕ} (gExt : MergeExtIdx3D q → 𝕜)
    (gInt : MergeIntIdx3D q → 𝕜) (o : Fin 8) :
    dtn3DChildG gExt gInt o =
      Sum.elim (fun j ↦ gExt (o, j))
        (Sum.elim (fun k ↦ gInt (childFstSec3D o, k))
          (Sum.elim (fun k ↦ gInt (childSndSec3D o, k))
            (fun k ↦ gInt (childThdSec3D o, k)))) ∘
        (childBdryEquiv3D q o).symm := rfl
@[simp, grind =] theorem dtn3DChildG_apply {𝕜 : Type*} {q : ℕ} (gExt : MergeExtIdx3D q → 𝕜)
    (gInt : MergeIntIdx3D q → 𝕜) (o : Fin 8) (p : PanelIdx3D q) :
    dtn3DChildG gExt gInt o p =
      Sum.elim (fun j ↦ gExt (o, j))
        (Sum.elim (fun k ↦ gInt (childFstSec3D o, k))
          (Sum.elim (fun k ↦ gInt (childSndSec3D o, k))
            (fun k ↦ gInt (childThdSec3D o, k))))
        ((childBdryEquiv3D q o).symm p) := rfl

/-- Exterior outgoing particular vector `h^{(child)}_{ext}`
(`appendix_3D_DtN_uniform.tex:50-59`). -/
def dtn3DMergeHExt {𝕜 : Type*} {q : ℕ} (h : Fin 8 → PanelIdx3D q → 𝕜) :
    MergeExtIdx3D q → 𝕜 :=
  fun oj ↦ h oj.1 (childExtIdx3D q oj.1 oj.2)
theorem dtn3DMergeHExt_def {𝕜 : Type*} {q : ℕ} (h : Fin 8 → PanelIdx3D q → 𝕜) :
    dtn3DMergeHExt h = fun oj ↦ h oj.1 (childExtIdx3D q oj.1 oj.2) := rfl
@[simp, grind =] theorem dtn3DMergeHExt_apply {𝕜 : Type*} {q : ℕ}
    (h : Fin 8 → PanelIdx3D q → 𝕜) (oj : MergeExtIdx3D q) :
    dtn3DMergeHExt h oj = h oj.1 (childExtIdx3D q oj.1 oj.2) := rfl

section DtN3DMerge

variable {𝕜 : Type*} [CommRing 𝕜] {q : ℕ}

/-- Block-diagonal exterior-to-exterior matrix `A` (`appendix_3D_DtN_uniform.tex:60-69`). -/
def dtn3DMergeA (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    Matrix (MergeExtIdx3D q) (MergeExtIdx3D q) 𝕜 :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then T r.1 (childExtIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2) else 0
theorem dtn3DMergeA_def (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    dtn3DMergeA T = Matrix.of fun r c ↦
      if r.1 = c.1 then T r.1 (childExtIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
      else 0 := rfl
@[simp, grind =] theorem dtn3DMergeA_apply
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (r c : MergeExtIdx3D q) :
    dtn3DMergeA T r c =
      if r.1 = c.1 then T r.1 (childExtIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
      else 0 := rfl

/-- Interior-to-exterior coupling matrix `B` (`appendix_3D_DtN_uniform.tex:74-83`). -/
def dtn3DMergeB (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    Matrix (MergeExtIdx3D q) (MergeIntIdx3D q) 𝕜 :=
  Matrix.of fun r c ↦
    if r.1 = ifaceFirstChild c.1 then
      T r.1 (childExtIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
    else if r.1 = ifaceSecondChild c.1 then
      T r.1 (childExtIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
    else 0
theorem dtn3DMergeB_def (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    dtn3DMergeB T = Matrix.of fun r c ↦
      if r.1 = ifaceFirstChild c.1 then
        T r.1 (childExtIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
      else if r.1 = ifaceSecondChild c.1 then
        T r.1 (childExtIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
      else 0 := rfl
@[simp, grind =] theorem dtn3DMergeB_apply
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (r : MergeExtIdx3D q) (c : MergeIntIdx3D q) :
    dtn3DMergeB T r c =
      if r.1 = ifaceFirstChild c.1 then
        T r.1 (childExtIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
      else if r.1 = ifaceSecondChild c.1 then
        T r.1 (childExtIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
      else 0 := rfl

/-- Summed interior particular normal-flux vector `h^{(child)}_{int}`
(`appendix_3D_DtN_uniform.tex:95-108`). -/
def dtn3DMergeHInt (h : Fin 8 → PanelIdx3D q → 𝕜) : MergeIntIdx3D q → 𝕜 :=
  fun sk ↦
    h (ifaceFirstChild sk.1) (ifaceFirstIdx3D q sk.1 sk.2) +
      h (ifaceSecondChild sk.1) (ifaceSecondIdx3D q sk.1 sk.2)
theorem dtn3DMergeHInt_def (h : Fin 8 → PanelIdx3D q → 𝕜) :
    dtn3DMergeHInt h = fun sk ↦
      h (ifaceFirstChild sk.1) (ifaceFirstIdx3D q sk.1 sk.2) +
        h (ifaceSecondChild sk.1) (ifaceSecondIdx3D q sk.1 sk.2) := rfl
@[simp, grind =] theorem dtn3DMergeHInt_apply (h : Fin 8 → PanelIdx3D q → 𝕜)
    (sk : MergeIntIdx3D q) :
    dtn3DMergeHInt h sk =
      h (ifaceFirstChild sk.1) (ifaceFirstIdx3D q sk.1 sk.2) +
        h (ifaceSecondChild sk.1) (ifaceSecondIdx3D q sk.1 sk.2) := rfl

/-- Exterior-to-interior coupling matrix `C` (`appendix_3D_DtN_uniform.tex:109-122`). -/
def dtn3DMergeC (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    Matrix (MergeIntIdx3D q) (MergeExtIdx3D q) 𝕜 :=
  Matrix.of fun r c ↦
    if c.1 = ifaceFirstChild r.1 then
      T c.1 (ifaceFirstIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
    else if c.1 = ifaceSecondChild r.1 then
      T c.1 (ifaceSecondIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
    else 0
theorem dtn3DMergeC_def (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    dtn3DMergeC T = Matrix.of fun r c ↦
      if c.1 = ifaceFirstChild r.1 then
        T c.1 (ifaceFirstIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
      else if c.1 = ifaceSecondChild r.1 then
        T c.1 (ifaceSecondIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
      else 0 := rfl
@[simp, grind =] theorem dtn3DMergeC_apply
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (r : MergeIntIdx3D q) (c : MergeExtIdx3D q) :
    dtn3DMergeC T r c =
      if c.1 = ifaceFirstChild r.1 then
        T c.1 (ifaceFirstIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
      else if c.1 = ifaceSecondChild r.1 then
        T c.1 (ifaceSecondIdx3D q r.1 r.2) (childExtIdx3D q c.1 c.2)
      else 0 := rfl

/-- Interior-to-interior flux-sum matrix `D` (`appendix_3D_DtN_uniform.tex:127-140`). -/
def dtn3DMergeD (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    Matrix (MergeIntIdx3D q) (MergeIntIdx3D q) 𝕜 :=
  Matrix.of fun r c ↦
    let o₁ := ifaceFirstChild r.1
    let o₂ := ifaceSecondChild r.1
    (if o₁ = ifaceFirstChild c.1 then
        T o₁ (ifaceFirstIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
      else if o₁ = ifaceSecondChild c.1 then
        T o₁ (ifaceFirstIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
      else 0) +
    (if o₂ = ifaceFirstChild c.1 then
        T o₂ (ifaceSecondIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
      else if o₂ = ifaceSecondChild c.1 then
        T o₂ (ifaceSecondIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
      else 0)
theorem dtn3DMergeD_def (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) :
    dtn3DMergeD T = Matrix.of fun r c ↦
      let o₁ := ifaceFirstChild r.1; let o₂ := ifaceSecondChild r.1
      (if o₁ = ifaceFirstChild c.1 then
          T o₁ (ifaceFirstIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
        else if o₁ = ifaceSecondChild c.1 then
          T o₁ (ifaceFirstIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
        else 0) +
      (if o₂ = ifaceFirstChild c.1 then
          T o₂ (ifaceSecondIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
        else if o₂ = ifaceSecondChild c.1 then
          T o₂ (ifaceSecondIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
        else 0) := rfl
@[simp, grind =] theorem dtn3DMergeD_apply
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (r c : MergeIntIdx3D q) :
    dtn3DMergeD T r c =
      let o₁ := ifaceFirstChild r.1; let o₂ := ifaceSecondChild r.1
      (if o₁ = ifaceFirstChild c.1 then
          T o₁ (ifaceFirstIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
        else if o₁ = ifaceSecondChild c.1 then
          T o₁ (ifaceFirstIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
        else 0) +
      (if o₂ = ifaceFirstChild c.1 then
          T o₂ (ifaceSecondIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
        else if o₂ = ifaceSecondChild c.1 then
          T o₂ (ifaceSecondIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
        else 0) := rfl

private lemma ifaceFirstChild_ne_ifaceSecondChild (s : Fin 12) :
    ifaceFirstChild s ≠ ifaceSecondChild s := by
  fin_cases s <;> decide

/-- Explicit block verification for `dtn3DMergeB` matching all 8 rows (`a..h`) and 12 columns
(`9..20`) of `appendix_3D_DtN_uniform.tex:74-83`. -/
theorem dtn3DMergeB_blocks (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (o : Fin 8) (j : Fin (3 * q ^ 2)) (s : Fin 12) (k : Fin (q ^ 2)) :
    dtn3DMergeB T (o, j) (s, k) =
      let row (s₁ s₂ s₃ : Fin 12) :=
        if s = s₁ then T o (childExtIdx3D q o j) (childIntFstIdx3D q o k)
        else if s = s₂ then T o (childExtIdx3D q o j) (childIntSndIdx3D q o k)
        else if s = s₃ then T o (childExtIdx3D q o j) (childIntThdIdx3D q o k)
        else 0
      match o.val with
      | 0 => row 0 3 8 | 1 => row 0 1 9 | 2 => row 1 2 10 | 3 => row 2 3 11
      | 4 => row 4 7 8 | 5 => row 4 5 9 | 6 => row 5 6 10 | _ => row 6 7 11 := by
  fin_cases o <;> fin_cases s <;>
    simp [dtn3DMergeB_apply, ifaceFirstChild_apply, ifaceSecondChild_apply,
      ifaceFirstIdx3D_apply, ifaceSecondIdx3D_apply, ifaceFirstFace_apply, ifaceSecondFace_apply,
      childIntFstIdx3D_apply, childIntSndIdx3D_apply, childIntThdIdx3D_apply, childIntFace3D_apply]

/-- Explicit block verification for `dtn3DMergeHInt` matching all twelve rows (`9..20`) of
`appendix_3D_DtN_uniform.tex:95-108`. -/
theorem dtn3DMergeHInt_blocks (h : Fin 8 → PanelIdx3D q → 𝕜) (s : Fin 12) (k : Fin (q ^ 2)) :
    dtn3DMergeHInt h (s, k) =
      match s.val with
      | 0 => h 0 (childIntFstIdx3D q 0 k) + h 1 (childIntFstIdx3D q 1 k)
      | 1 => h 1 (childIntSndIdx3D q 1 k) + h 2 (childIntFstIdx3D q 2 k)
      | 2 => h 2 (childIntSndIdx3D q 2 k) + h 3 (childIntFstIdx3D q 3 k)
      | 3 => h 3 (childIntSndIdx3D q 3 k) + h 0 (childIntSndIdx3D q 0 k)
      | 4 => h 4 (childIntFstIdx3D q 4 k) + h 5 (childIntFstIdx3D q 5 k)
      | 5 => h 5 (childIntSndIdx3D q 5 k) + h 6 (childIntFstIdx3D q 6 k)
      | 6 => h 6 (childIntSndIdx3D q 6 k) + h 7 (childIntFstIdx3D q 7 k)
      | 7 => h 7 (childIntSndIdx3D q 7 k) + h 4 (childIntSndIdx3D q 4 k)
      | 8 => h 0 (childIntThdIdx3D q 0 k) + h 4 (childIntThdIdx3D q 4 k)
      | 9 => h 1 (childIntThdIdx3D q 1 k) + h 5 (childIntThdIdx3D q 5 k)
      | 10 => h 2 (childIntThdIdx3D q 2 k) + h 6 (childIntThdIdx3D q 6 k)
      | _ => h 3 (childIntThdIdx3D q 3 k) + h 7 (childIntThdIdx3D q 7 k) := by
  fin_cases s <;>
    simp [dtn3DMergeHInt_apply, ifaceFirstChild_apply, ifaceSecondChild_apply,
      ifaceFirstIdx3D_apply, ifaceSecondIdx3D_apply, ifaceFirstFace_apply, ifaceSecondFace_apply,
      childIntFstIdx3D_apply, childIntSndIdx3D_apply, childIntThdIdx3D_apply, childIntFace3D_apply]

/-- Explicit block verification for `dtn3DMergeC` matching all 12 rows (`9..20`) and 8 columns
(`a..h`) of `appendix_3D_DtN_uniform.tex:109-122`. -/
theorem dtn3DMergeC_blocks (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (s : Fin 12) (k : Fin (q ^ 2)) (o : Fin 8) (j : Fin (3 * q ^ 2)) :
    dtn3DMergeC T (s, k) (o, j) =
      let row (o₁ o₂ : Fin 8) (i₁ i₂ : PanelIdx3D q) :=
        if o = o₁ then T o₁ i₁ (childExtIdx3D q o₁ j)
        else if o = o₂ then T o₂ i₂ (childExtIdx3D q o₂ j)
        else 0
      match s.val with
      | 0 => row 0 1 (childIntFstIdx3D q 0 k) (childIntFstIdx3D q 1 k)
      | 1 => row 1 2 (childIntSndIdx3D q 1 k) (childIntFstIdx3D q 2 k)
      | 2 => row 2 3 (childIntSndIdx3D q 2 k) (childIntFstIdx3D q 3 k)
      | 3 => row 3 0 (childIntSndIdx3D q 3 k) (childIntSndIdx3D q 0 k)
      | 4 => row 4 5 (childIntFstIdx3D q 4 k) (childIntFstIdx3D q 5 k)
      | 5 => row 5 6 (childIntSndIdx3D q 5 k) (childIntFstIdx3D q 6 k)
      | 6 => row 6 7 (childIntSndIdx3D q 6 k) (childIntFstIdx3D q 7 k)
      | 7 => row 7 4 (childIntSndIdx3D q 7 k) (childIntSndIdx3D q 4 k)
      | 8 => row 0 4 (childIntThdIdx3D q 0 k) (childIntThdIdx3D q 4 k)
      | 9 => row 1 5 (childIntThdIdx3D q 1 k) (childIntThdIdx3D q 5 k)
      | 10 => row 2 6 (childIntThdIdx3D q 2 k) (childIntThdIdx3D q 6 k)
      | _ => row 3 7 (childIntThdIdx3D q 3 k) (childIntThdIdx3D q 7 k) := by
  fin_cases s <;> fin_cases o <;>
    simp [dtn3DMergeC_apply, ifaceFirstChild_apply, ifaceSecondChild_apply,
      ifaceFirstIdx3D_apply, ifaceSecondIdx3D_apply, ifaceFirstFace_apply, ifaceSecondFace_apply,
      childIntFstIdx3D_apply, childIntSndIdx3D_apply, childIntThdIdx3D_apply, childIntFace3D_apply]

/-- Explicit nonzero-block support for `dtn3DMergeB`: an entry `((o, j), (s, k))` can be nonzero
only when `o = ifaceFirstChild s` or `o = ifaceSecondChild s`. -/
theorem dtn3DMergeB_eq_zero_of_ne
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    {r : MergeExtIdx3D q} {c : MergeIntIdx3D q}
    (h1 : r.1 ≠ ifaceFirstChild c.1) (h2 : r.1 ≠ ifaceSecondChild c.1) :
    dtn3DMergeB T r c = 0 := by
  rw [dtn3DMergeB_apply, ite_eq_right h1, ite_eq_right h2]

/-- Explicit nonzero-block support for `dtn3DMergeC`: an entry `((s, k), (o, j))` can be nonzero
only when `o = ifaceFirstChild s` or `o = ifaceSecondChild s`. -/
theorem dtn3DMergeC_eq_zero_of_ne
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    {r : MergeIntIdx3D q} {c : MergeExtIdx3D q}
    (h1 : c.1 ≠ ifaceFirstChild r.1) (h2 : c.1 ≠ ifaceSecondChild r.1) :
    dtn3DMergeC T r c = 0 := by
  rw [dtn3DMergeC_apply, ite_eq_right h1, ite_eq_right h2]

/-- Explicit block-diagonal evaluation for `dtn3DMergeD` on interface `s : Fin 12` (`9..20`),
giving `T^{(o₁)}_{s,s} + T^{(o₂)}_{s,s}` matching the diagonal of `D` in
`appendix_3D_DtN_uniform.tex:127-140`. -/
theorem dtn3DMergeD_diag_block
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) (s : Fin 12) (k₁ k₂ : Fin (q ^ 2)) :
    dtn3DMergeD T (s, k₁) (s, k₂) =
      T (ifaceFirstChild s) (ifaceFirstIdx3D q s k₁) (ifaceFirstIdx3D q s k₂) +
        T (ifaceSecondChild s) (ifaceSecondIdx3D q s k₁) (ifaceSecondIdx3D q s k₂) := by
  have hne := ifaceFirstChild_ne_ifaceSecondChild s
  rw [dtn3DMergeD_apply]
  dsimp only
  simp only [↓reduceIte, hne.symm]

/-- Explicit nonzero-block support for `dtn3DMergeD`: `dtn3DMergeD T (r, k₁) (c, k₂)` sums
`T o i_r i_c` over every octant `o ∈ {ifaceFirstChild r, ifaceSecondChild r}` that also contains
interface `c`, matching all 12 × 12 blocks of `D` in `appendix_3D_DtN_uniform.tex:127-140`. -/
theorem dtn3DMergeD_blocks (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (r c : Fin 12) (k₁ k₂ : Fin (q ^ 2)) :
    dtn3DMergeD T (r, k₁) (c, k₂) =
      (if ifaceFirstChild r = ifaceFirstChild c then
          T (ifaceFirstChild r) (ifaceFirstIdx3D q r k₁) (ifaceFirstIdx3D q c k₂)
        else if ifaceFirstChild r = ifaceSecondChild c then
          T (ifaceFirstChild r) (ifaceFirstIdx3D q r k₁) (ifaceSecondIdx3D q c k₂)
        else 0) +
      (if ifaceSecondChild r = ifaceFirstChild c then
          T (ifaceSecondChild r) (ifaceSecondIdx3D q r k₁) (ifaceFirstIdx3D q c k₂)
        else if ifaceSecondChild r = ifaceSecondChild c then
          T (ifaceSecondChild r) (ifaceSecondIdx3D q r k₁) (ifaceSecondIdx3D q c k₂)
        else 0) :=
  rfl

private lemma childDtN_mulVec_decomp3D
    (T : Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (o : Fin 8) (gE : Fin (3 * q ^ 2) → 𝕜) (g1 g2 g3 : Fin (q ^ 2) → 𝕜)
    (r : PanelIdx3D q) :
    (T *ᵥ (Sum.elim gE (Sum.elim g1 (Sum.elim g2 g3)) ∘ (childBdryEquiv3D q o).symm)) r =
      (∑ j : Fin (3 * q ^ 2), T r (childExtIdx3D q o j) * gE j) +
        (∑ k : Fin (q ^ 2), T r (childIntFstIdx3D q o k) * g1 k) +
        (∑ k : Fin (q ^ 2), T r (childIntSndIdx3D q o k) * g2 k) +
        (∑ k : Fin (q ^ 2), T r (childIntThdIdx3D q o k) * g3 k) := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [← Equiv.sum_comp (childBdryEquiv3D q o)]
  simp_rw [(childBdryEquiv3D q o).symm_apply_apply]
  simp only [childBdryEquiv3D_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]

private lemma iface_child_mem_iff : ∀ (o : Fin 8) (s : Fin 12),
    (o = ifaceFirstChild s ∨ o = ifaceSecondChild s) ↔
      (s = childFstSec3D o ∨ s = childSndSec3D o ∨ s = childThdSec3D o) := by
  decide

private lemma childSec3D_ne : ∀ o : Fin 8,
    childFstSec3D o ≠ childSndSec3D o ∧ childFstSec3D o ≠ childThdSec3D o ∧
      childSndSec3D o ≠ childThdSec3D o := by
  decide

private lemma child_int_sum_eq_sum_iface (o : Fin 8) (F : Fin 12 → Fin (q ^ 2) → 𝕜) :
    (∑ s : Fin 12, ∑ k : Fin (q ^ 2),
        if o = ifaceFirstChild s then F s k
        else if o = ifaceSecondChild s then F s k else 0) =
      (∑ k : Fin (q ^ 2), F (childFstSec3D o) k) +
        (∑ k : Fin (q ^ 2), F (childSndSec3D o) k) +
        (∑ k : Fin (q ^ 2), F (childThdSec3D o) k) := by
  obtain ⟨h12, h13, h23⟩ := childSec3D_ne o
  have hterm : ∀ s : Fin 12,
      (∑ k : Fin (q ^ 2),
        if o = ifaceFirstChild s then F s k else if o = ifaceSecondChild s then F s k else 0) =
      (if s = childFstSec3D o then ∑ k : Fin (q ^ 2), F (childFstSec3D o) k else 0) +
      (if s = childSndSec3D o then ∑ k : Fin (q ^ 2), F (childSndSec3D o) k else 0) +
      (if s = childThdSec3D o then ∑ k : Fin (q ^ 2), F (childThdSec3D o) k else 0) := by
    intro s
    by_cases h1 : o = ifaceFirstChild s
    · simp only [← h1, ↓reduceIte]
      rcases (iface_child_mem_iff o s).mp (.inl h1) with rfl | rfl | rfl <;>
        simp only [↓reduceIte, h12, h13, h23, h12.symm, h13.symm, h23.symm, add_zero, zero_add]
    · by_cases h2 : o = ifaceSecondChild s
      · simp only [h1, ← h2, ↓reduceIte]
        rcases (iface_child_mem_iff o s).mp (.inr h2) with rfl | rfl | rfl <;>
          simp only [↓reduceIte, h12, h13, h23, h12.symm, h13.symm, h23.symm, add_zero, zero_add]
      · have hnm : s ≠ childFstSec3D o ∧ s ≠ childSndSec3D o ∧ s ≠ childThdSec3D o :=
          ⟨fun hs ↦ ((iface_child_mem_iff o s).mpr (.inl hs)).elim h1 h2,
           fun hs ↦ ((iface_child_mem_iff o s).mpr (.inr (.inl hs))).elim h1 h2,
           fun hs ↦ ((iface_child_mem_iff o s).mpr (.inr (.inr hs))).elim h1 h2⟩
        simp only [h1, h2, hnm.1, hnm.2.1, hnm.2.2, ↓reduceIte, Finset.sum_const_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma childInt_match_iface (o : Fin 8) :
    (∀ k : Fin (q ^ 2),
      (if o = ifaceFirstChild (childFstSec3D o) then
          ifaceFirstIdx3D q (childFstSec3D o) k
        else ifaceSecondIdx3D q (childFstSec3D o) k) = childIntFstIdx3D q o k) ∧
    (∀ k : Fin (q ^ 2),
      (if o = ifaceFirstChild (childSndSec3D o) then
          ifaceFirstIdx3D q (childSndSec3D o) k
        else ifaceSecondIdx3D q (childSndSec3D o) k) = childIntSndIdx3D q o k) ∧
    (∀ k : Fin (q ^ 2),
      (if o = ifaceFirstChild (childThdSec3D o) then
          ifaceFirstIdx3D q (childThdSec3D o) k
        else ifaceSecondIdx3D q (childThdSec3D o) k) = childIntThdIdx3D q o k) := by
  fin_cases o <;> refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    simp [ifaceFirstChild_apply, childFstSec3D_apply, childSndSec3D_apply, childThdSec3D_apply,
      ifaceFirstIdx3D_apply, ifaceSecondIdx3D_apply, ifaceFirstFace_apply, ifaceSecondFace_apply,
      childIntFstIdx3D_apply, childIntSndIdx3D_apply, childIntThdIdx3D_apply, childIntFace3D_apply]

private lemma sum_iface_terms_eq_child (o : Fin 8) (T : Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (r : PanelIdx3D q) (gInt : MergeIntIdx3D q → 𝕜) :
    (∑ s : Fin 12, ∑ k : Fin (q ^ 2),
        (if o = ifaceFirstChild s then T r (ifaceFirstIdx3D q s k) * gInt (s, k)
          else if o = ifaceSecondChild s then T r (ifaceSecondIdx3D q s k) * gInt (s, k)
          else 0)) =
      (∑ k : Fin (q ^ 2), T r (childIntFstIdx3D q o k) * gInt (childFstSec3D o, k)) +
        (∑ k : Fin (q ^ 2), T r (childIntSndIdx3D q o k) * gInt (childSndSec3D o, k)) +
        (∑ k : Fin (q ^ 2), T r (childIntThdIdx3D q o k) * gInt (childThdSec3D o, k)) := by
  obtain ⟨hfst, hsnd, hthd⟩ := childInt_match_iface (q := q) o
  have h := child_int_sum_eq_sum_iface o fun s k ↦
    if o = ifaceFirstChild s then T r (ifaceFirstIdx3D q s k) * gInt (s, k)
    else T r (ifaceSecondIdx3D q s k) * gInt (s, k)
  have hite : ∀ (s : Fin 12) (k : Fin (q ^ 2)),
      (if o = ifaceFirstChild s then T r (ifaceFirstIdx3D q s k) * gInt (s, k)
        else if o = ifaceSecondChild s then T r (ifaceSecondIdx3D q s k) * gInt (s, k)
        else 0) =
      (if o = ifaceFirstChild s then
          if o = ifaceFirstChild s then T r (ifaceFirstIdx3D q s k) * gInt (s, k)
          else T r (ifaceSecondIdx3D q s k) * gInt (s, k)
        else if o = ifaceSecondChild s then
          if o = ifaceFirstChild s then T r (ifaceFirstIdx3D q s k) * gInt (s, k)
          else T r (ifaceSecondIdx3D q s k) * gInt (s, k)
        else 0) := fun s k ↦ by
    split_ifs <;> rfl
  simp_rw [hite, h]
  have hterm : ∀ (sec : Fin 12) (idx : Fin (q ^ 2) → PanelIdx3D q),
      (∀ k, (if o = ifaceFirstChild sec then ifaceFirstIdx3D q sec k
        else ifaceSecondIdx3D q sec k) = idx k) →
      (∑ k : Fin (q ^ 2), (if o = ifaceFirstChild sec then
        T r (ifaceFirstIdx3D q sec k) * gInt (sec, k)
        else T r (ifaceSecondIdx3D q sec k) * gInt (sec, k))) =
      ∑ k : Fin (q ^ 2), T r (idx k) * gInt (sec, k) := by
    intro sec idx heq
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← heq k]; split_ifs <;> rfl
  rw [hterm _ _ hfst, hterm _ _ hsnd, hterm _ _ hthd]

/-- **3D DtN Interface Continuity & Flux Conservation Equivalence (`eq:3D_DtN_merge_1`--
`eq:3D_DtN_merge_2`)**:
Given child DtN relations `u o = T o *ᵥ dtn3DChildG gExt gInt o + h o` across octants `0..7`, the
exterior Neumann output `uExt (o, j) = u o (childExtIdx3D q o j)` and zero-sum outward normal
flux equations across all twelve interior faces `9..20` hold if and only if
`A *ᵥ gExt + B *ᵥ gInt = uExt - hExt ∧ C *ᵥ gExt + D *ᵥ gInt = -hInt`. -/
theorem dtn3DMerge_constraints_iff
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (h u : Fin 8 → PanelIdx3D q → 𝕜)
    (gExt uExt : MergeExtIdx3D q → 𝕜) (gInt : MergeIntIdx3D q → 𝕜)
    (hchild : ∀ o : Fin 8, u o = T o *ᵥ dtn3DChildG gExt gInt o + h o) :
    ((∀ (o : Fin 8) (j : Fin (3 * q ^ 2)), uExt (o, j) = u o (childExtIdx3D q o j)) ∧
      (∀ (s : Fin 12) (k : Fin (q ^ 2)),
        u (ifaceFirstChild s) (ifaceFirstIdx3D q s k) +
          u (ifaceSecondChild s) (ifaceSecondIdx3D q s k) = 0)) ↔
    (dtn3DMergeA T *ᵥ gExt + dtn3DMergeB T *ᵥ gInt = uExt - dtn3DMergeHExt h ∧
      dtn3DMergeC T *ᵥ gExt + dtn3DMergeD T *ᵥ gInt = -dtn3DMergeHInt h) := by
  have hExtExpand : ∀ (o : Fin 8) (j : Fin (3 * q ^ 2)),
      (dtn3DMergeA T *ᵥ gExt + dtn3DMergeB T *ᵥ gInt) (o, j) + dtn3DMergeHExt h (o, j) =
        u o (childExtIdx3D q o j) := by
    intro o j
    change (dtn3DMergeA T *ᵥ gExt) (o, j) + (dtn3DMergeB T *ᵥ gInt) (o, j) +
        dtn3DMergeHExt h (o, j) = u o (childExtIdx3D q o j)
    rw [hchild o, Pi.add_apply, dtn3DChildG_def, childDtN_mulVec_decomp3D]
    have hA : (dtn3DMergeA T *ᵥ gExt) (o, j) =
        ∑ i : Fin (3 * q ^ 2), T o (childExtIdx3D q o j) (childExtIdx3D q o i) * gExt (o, i) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dtn3DMergeA_apply]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hB : (dtn3DMergeB T *ᵥ gInt) (o, j) =
        (∑ k : Fin (q ^ 2),
            T o (childExtIdx3D q o j) (childIntFstIdx3D q o k) * gInt (childFstSec3D o, k)) +
          (∑ k : Fin (q ^ 2),
            T o (childExtIdx3D q o j) (childIntSndIdx3D q o k) * gInt (childSndSec3D o, k)) +
          (∑ k : Fin (q ^ 2),
            T o (childExtIdx3D q o j) (childIntThdIdx3D q o k) * gInt (childThdSec3D o, k)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dtn3DMergeB_apply]
      simp_rw [ite_mul, zero_mul]
      exact sum_iface_terms_eq_child o (T o) (childExtIdx3D q o j) gInt
    rw [hA, hB, dtn3DMergeHExt_apply]
    ring
  have hIntExpand : ∀ (s : Fin 12) (k : Fin (q ^ 2)),
      (dtn3DMergeC T *ᵥ gExt + dtn3DMergeD T *ᵥ gInt) (s, k) + dtn3DMergeHInt h (s, k) =
        u (ifaceFirstChild s) (ifaceFirstIdx3D q s k) +
          u (ifaceSecondChild s) (ifaceSecondIdx3D q s k) := by
    intro s k
    set o₁ := ifaceFirstChild s
    set o₂ := ifaceSecondChild s
    have hne : o₁ ≠ o₂ := ifaceFirstChild_ne_ifaceSecondChild s
    change (dtn3DMergeC T *ᵥ gExt) (s, k) + (dtn3DMergeD T *ᵥ gInt) (s, k) +
        dtn3DMergeHInt h (s, k) = _
    rw [hchild o₁, hchild o₂, Pi.add_apply, Pi.add_apply, dtn3DChildG_def, dtn3DChildG_def,
      childDtN_mulVec_decomp3D, childDtN_mulVec_decomp3D]
    have hC : (dtn3DMergeC T *ᵥ gExt) (s, k) =
        (∑ i : Fin (3 * q ^ 2),
            T o₁ (ifaceFirstIdx3D q s k) (childExtIdx3D q o₁ i) * gExt (o₁, i)) +
          (∑ i : Fin (3 * q ^ 2),
            T o₂ (ifaceSecondIdx3D q s k) (childExtIdx3D q o₂ i) * gExt (o₂, i)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dtn3DMergeC_apply]
      have hsplit : ∀ o : Fin 8,
          (∑ i : Fin (3 * q ^ 2),
            (if o = ifaceFirstChild s then
                T o (ifaceFirstIdx3D q s k) (childExtIdx3D q o i)
              else if o = ifaceSecondChild s then
                T o (ifaceSecondIdx3D q s k) (childExtIdx3D q o i)
              else 0) * gExt (o, i)) =
          (if o = o₁ then ∑ i : Fin (3 * q ^ 2),
              T o₁ (ifaceFirstIdx3D q s k) (childExtIdx3D q o₁ i) * gExt (o₁, i) else 0) +
          (if o = o₂ then ∑ i : Fin (3 * q ^ 2),
              T o₂ (ifaceSecondIdx3D q s k) (childExtIdx3D q o₂ i) * gExt (o₂, i) else 0) := by
        intro o
        dsimp only [o₁, o₂]
        by_cases h1 : o = ifaceFirstChild s
        · subst h1
          simp only [↓reduceIte, ifaceFirstChild_ne_ifaceSecondChild s, add_zero]
        · by_cases h2 : o = ifaceSecondChild s
          · subst h2
            simp only [h1, ↓reduceIte, zero_add]
          · simp only [h1, h2, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hD : (dtn3DMergeD T *ᵥ gInt) (s, k) =
        ((∑ k' : Fin (q ^ 2),
            T o₁ (ifaceFirstIdx3D q s k) (childIntFstIdx3D q o₁ k') *
              gInt (childFstSec3D o₁, k')) +
          (∑ k' : Fin (q ^ 2),
            T o₁ (ifaceFirstIdx3D q s k) (childIntSndIdx3D q o₁ k') *
              gInt (childSndSec3D o₁, k')) +
          (∑ k' : Fin (q ^ 2),
            T o₁ (ifaceFirstIdx3D q s k) (childIntThdIdx3D q o₁ k') *
              gInt (childThdSec3D o₁, k'))) +
        ((∑ k' : Fin (q ^ 2),
            T o₂ (ifaceSecondIdx3D q s k) (childIntFstIdx3D q o₂ k') *
              gInt (childFstSec3D o₂, k')) +
          (∑ k' : Fin (q ^ 2),
            T o₂ (ifaceSecondIdx3D q s k) (childIntSndIdx3D q o₂ k') *
              gInt (childSndSec3D o₂, k')) +
          (∑ k' : Fin (q ^ 2),
            T o₂ (ifaceSecondIdx3D q s k) (childIntThdIdx3D q o₂ k') *
              gInt (childThdSec3D o₂, k'))) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dtn3DMergeD_apply, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · simp_rw [ite_mul, zero_mul]
        exact sum_iface_terms_eq_child o₁ (T o₁) (ifaceFirstIdx3D q s k) gInt
      · simp_rw [ite_mul, zero_mul]
        exact sum_iface_terms_eq_child o₂ (T o₂) (ifaceSecondIdx3D q s k) gInt
    rw [hC, hD, dtn3DMergeHInt_apply]
    ring
  constructor
  · rintro ⟨huE, huI⟩
    refine ⟨?_, ?_⟩
    · ext ⟨o, j⟩
      have he := hExtExpand o j; rw [← huE o j] at he
      simp only [Pi.sub_apply]; linear_combination he
    · ext ⟨s, k⟩
      have hi := hIntExpand s k; rw [huI s k] at hi
      simp only [Pi.neg_apply]; linear_combination hi
  · rintro ⟨hSysE, hSysI⟩
    refine ⟨fun o j ↦ ?_, fun s k ↦ ?_⟩
    · have he := hExtExpand o j; have hs := congrFun hSysE (o, j)
      simp only [Pi.sub_apply] at hs; linear_combination he - hs
    · have hi := hIntExpand s k; have hs := congrFun hSysI (s, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi

/-- **3D DtN Schur-Complement Merge Theorem (`eq:3D_DtN_merge_1`--`eq:3D_DtN_merge_2` +
`eq:merge_outputs_1`--`eq:merge_outputs_2`)**:
When `IsUnit (dtn3DMergeD T)`, exterior evaluation and zero-sum normal flux conservation across all
twelve interior octree interfaces `9..20` are equivalent to the merged parent DtN relation and
interior propagation formula. -/
theorem dtn3DMerge_iff_schurOutputs
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜)
    (hD : IsUnit (dtn3DMergeD T))
    (h u : Fin 8 → PanelIdx3D q → 𝕜)
    (gExt uExt : MergeExtIdx3D q → 𝕜) (gInt : MergeIntIdx3D q → 𝕜)
    (hchild : ∀ o : Fin 8, u o = T o *ᵥ dtn3DChildG gExt gInt o + h o) :
    ((∀ (o : Fin 8) (j : Fin (3 * q ^ 2)), uExt (o, j) = u o (childExtIdx3D q o j)) ∧
      (∀ (s : Fin 12) (k : Fin (q ^ 2)),
        u (ifaceFirstChild s) (ifaceFirstIdx3D q s k) +
          u (ifaceSecondChild s) (ifaceSecondIdx3D q s k) = 0)) ↔
    (uExt = mergeT (dtn3DMergeA T) (dtn3DMergeB T) (dtn3DMergeC T) (dtn3DMergeD T) *ᵥ gExt +
        mergeH (dtn3DMergeB T) (dtn3DMergeD T) (dtn3DMergeHExt h) (dtn3DMergeHInt h) ∧
      gInt = mergeS (dtn3DMergeC T) (dtn3DMergeD T) *ᵥ gExt +
        mergeGTilde (dtn3DMergeD T) (dtn3DMergeHInt h)) :=
  (dtn3DMerge_constraints_iff T h u gExt uExt gInt hchild).trans
    (mergeSystem_iff_schurOutputs (dtn3DMergeA T) (dtn3DMergeB T) (dtn3DMergeC T) (dtn3DMergeD T)
      hD (dtn3DMergeHExt h) (dtn3DMergeHInt h) gExt uExt gInt)

/-- Symmetry of `dtn3DMergeA` when every octant child DtN matrix is symmetric. -/
theorem isSymm_dtn3DMergeA {T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜}
    (hT : ∀ o, (T o).IsSymm) : (dtn3DMergeA T).IsSymm := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp only [Matrix.transpose_apply, dtn3DMergeA_apply]
  by_cases hrc : c = r
  · subst hrc; simp only [↓reduceIte]; exact Matrix.IsSymm.apply (hT c) _ _
  · simp only [hrc, Ne.symm hrc, ↓reduceIte]

private lemma ite_else_ite_eq_add {α : Type*} [AddZeroClass α]
    {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : ¬(P ∧ Q)) (a b : α) :
    (if P then a else if Q then b else 0) = (if P then a else 0) + (if Q then b else 0) := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact False.elim (hPQ ⟨hP, hQ⟩)
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ]

private lemma dtn3DMergeD_eq_sum_octants
    (T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜) (r c : MergeIntIdx3D q) :
    dtn3DMergeD T r c =
      (if ifaceFirstChild r.1 = ifaceFirstChild c.1 then
          T (ifaceFirstChild r.1) (ifaceFirstIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
        else 0) +
      (if ifaceFirstChild r.1 = ifaceSecondChild c.1 then
          T (ifaceFirstChild r.1) (ifaceFirstIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
        else 0) +
      (if ifaceSecondChild r.1 = ifaceFirstChild c.1 then
          T (ifaceSecondChild r.1) (ifaceSecondIdx3D q r.1 r.2) (ifaceFirstIdx3D q c.1 c.2)
        else 0) +
      (if ifaceSecondChild r.1 = ifaceSecondChild c.1 then
          T (ifaceSecondChild r.1) (ifaceSecondIdx3D q r.1 r.2) (ifaceSecondIdx3D q c.1 c.2)
        else 0) := by
  have hc := ifaceFirstChild_ne_ifaceSecondChild c.1
  rw [dtn3DMergeD_apply]
  dsimp only
  rw [ite_else_ite_eq_add (fun ⟨h1, h2⟩ ↦ hc (h1.symm.trans h2)),
    ite_else_ite_eq_add (fun ⟨h1, h2⟩ ↦ hc (h1.symm.trans h2)), ← add_assoc]

private lemma ite_symm_T {T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜}
    (hT : ∀ o, (T o).IsSymm) (o₁ o₂ : Fin 8) (i₁ i₂ : PanelIdx3D q) :
    (if o₂ = o₁ then T o₂ i₂ i₁ else 0) = (if o₁ = o₂ then T o₁ i₁ i₂ else 0) := by
  by_cases h : o₂ = o₁
  · subst h; simp only [↓reduceIte]; exact Matrix.IsSymm.apply (hT o₂) _ _
  · simp [h, Ne.symm h]

/-- Symmetry of `dtn3DMergeD` when every octant child DtN matrix is symmetric. -/
theorem isSymm_dtn3DMergeD {T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜}
    (hT : ∀ o, (T o).IsSymm) : (dtn3DMergeD T).IsSymm := by
  ext ⟨r, i⟩ ⟨c, j⟩
  rw [Matrix.transpose_apply, dtn3DMergeD_eq_sum_octants, dtn3DMergeD_eq_sum_octants,
    ite_symm_T hT (ifaceFirstChild r) (ifaceFirstChild c) _ _,
    ite_symm_T hT (ifaceSecondChild r) (ifaceFirstChild c) _ _,
    ite_symm_T hT (ifaceFirstChild r) (ifaceSecondChild c) _ _,
    ite_symm_T hT (ifaceSecondChild r) (ifaceSecondChild c) _ _]
  ring

/-- Transpose duality `dtn3DMergeC T = (dtn3DMergeB T)ᵀ` for symmetric child DtN matrices. -/
theorem dtn3DMergeC_eq_transpose_dtn3DMergeB
    {T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜}
    (hT : ∀ o, (T o).IsSymm) : dtn3DMergeC T = (dtn3DMergeB T)ᵀ := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp only [Matrix.transpose_apply, dtn3DMergeC_apply, dtn3DMergeB_apply]
  split_ifs
  · exact Matrix.IsSymm.apply (hT c) _ _
  · exact Matrix.IsSymm.apply (hT c) _ _
  · rfl

/-- **3D DtN Symmetry Preservation Theorem**:
If each octant child DtN matrix `T o` is symmetric, then `dtn3DMergeA T` and `dtn3DMergeD T` are
symmetric, `dtn3DMergeC T = (dtn3DMergeB T)ᵀ`, and the merged parent DtN matrix is symmetric. -/
theorem isSymm_dtn3DMerge_mergeT {T : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜}
    (hT : ∀ o, (T o).IsSymm) :
    (dtn3DMergeA T).IsSymm ∧ (dtn3DMergeD T).IsSymm ∧
      dtn3DMergeC T = (dtn3DMergeB T)ᵀ ∧
      (mergeT (dtn3DMergeA T) (dtn3DMergeB T) (dtn3DMergeC T) (dtn3DMergeD T)).IsSymm :=
  ⟨isSymm_dtn3DMergeA hT, isSymm_dtn3DMergeD hT, dtn3DMergeC_eq_transpose_dtn3DMergeB hT,
    isSymm_mergeT (isSymm_dtn3DMergeA hT) (isSymm_dtn3DMergeD hT)
      (dtn3DMergeC_eq_transpose_dtn3DMergeB hT)⟩

end DtN3DMerge

/-! ### Section 3: Concrete `p = 3, q = 1` 3D Leaf Poisson DtN Octree Merge Witness -/

/-- Leaf-level `p = 3, q = 1` 3D Poisson DtN matrix on `[-1, 1]^3` indexed by `PanelIdx3D 1`. -/
noncomputable def poisson3DLeafDtN : Matrix (PanelIdx3D 1) (PanelIdx3D 1) ℝ :=
  (dtnLocalT (splitEquiv3D (p := 3) (by omega)) (laplacian3D 3)
    (dtnInterpP3D 3 1) (dtnDiffQ3D 3 1)).submatrix (panelEquiv3D 1) (panelEquiv3D 1)
theorem poisson3DLeafDtN_def :
    poisson3DLeafDtN =
      (dtnLocalT (splitEquiv3D (p := 3) (by omega)) (laplacian3D 3)
        (dtnInterpP3D 3 1) (dtnDiffQ3D 3 1)).submatrix (panelEquiv3D 1)
        (panelEquiv3D 1) := rfl
@[simp, grind =] theorem poisson3DLeafDtN_apply (r c : PanelIdx3D 1) :
    poisson3DLeafDtN r c =
      dtnLocalT (splitEquiv3D (p := 3) (by omega)) (laplacian3D 3)
        (dtnInterpP3D 3 1) (dtnDiffQ3D 3 1) (panelEquiv3D 1 r) (panelEquiv3D 1 c) := rfl

private lemma cglDiff1D_three_all3D :
    cglDiff1D 3 0 0 = -3 / 2 ∧ cglDiff1D 3 0 1 = 2 ∧ cglDiff1D 3 0 2 = -1 / 2 ∧
    cglDiff1D 3 1 0 = -1 / 2 ∧ cglDiff1D 3 1 1 = 0 ∧ cglDiff1D 3 1 2 = 1 / 2 ∧
    cglDiff1D 3 2 0 = 1 / 2 ∧ cglDiff1D 3 2 1 = -2 ∧ cglDiff1D 3 2 2 = 3 / 2 := by
  have hcgl := Polynomial.Chebyshev.cglNode_three_eq.1
  have h0 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := 1) (by simp)
  have h1 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := Polynomial.X) (by simp)
  have h2 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := Polynomial.X ^ 2) (by simp)
  have hsimp : ∀ r : Fin 3,
      cglDiff1D 3 r 0 * 1 + cglDiff1D 3 r 1 * 1 + cglDiff1D 3 r 2 * 1 = 0 ∧
      cglDiff1D 3 r 0 * (-1) + cglDiff1D 3 r 1 * 0 + cglDiff1D 3 r 2 * 1 = 1 ∧
      cglDiff1D 3 r 0 * (-1) ^ 2 + cglDiff1D 3 r 1 * 0 ^ 2 + cglDiff1D 3 r 2 * 1 ^ 2 =
        2 * (![-1, 0, 1] : Fin 3 → ℝ) r := by
    intro r
    have e0 := congrFun h0 r; have e1 := congrFun h1 r; have e2 := congrFun h2 r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue] at e0 e1 e2
    rw [hcgl] at e0 e1 e2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Polynomial.eval_one, Polynomial.derivative_one, Polynomial.eval_zero, Polynomial.eval_X,
      Polynomial.derivative_X, Polynomial.eval_pow, Polynomial.derivative_X_pow, Nat.cast_ofNat,
      Polynomial.eval_mul, Polynomial.eval_C, Nat.reduceSub, pow_one] at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  obtain ⟨h00, h10, h20⟩ := hsimp 0
  obtain ⟨h01, h11, h21⟩ := hsimp 1
  obtain ⟨h02, h12, h22⟩ := hsimp 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h20 h21 h22
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private lemma cglToGl1D_three_one3D :
    cglToGl1D 3 1 0 0 = 0 ∧ cglToGl1D 3 1 0 1 = 1 ∧ cglToGl1D 3 1 0 2 = 0 := by
  have hgl : glNode 1 0 = Polynomial.Chebyshev.cglNode 3 1 := by
    rw [glNode_apply, Polynomial.Chebyshev.cglNode_three_eq.1]
    change 2 * Quadrature.gaussLegendreUnitNodes 0 0 - 1 = ![-1, 0, 1] 1
    rw [Quadrature.gaussLegendreUnitNodes_zero_zero]; norm_num
  have hinj : Set.InjOn (Polynomial.Chebyshev.cglNode 3) ↑(Finset.univ : Finset (Fin 3)) :=
    (injective_cglNode_of_one_le (p := 3) (by omega)).injOn
  simp only [cglToGl1D_apply, hgl]
  refine ⟨Lagrange.eval_basis_of_ne (by decide : (0 : Fin 3) ≠ 1) (Finset.mem_univ (1 : Fin 3)),
    Lagrange.eval_basis_self hinj (Finset.mem_univ (1 : Fin 3)),
    Lagrange.eval_basis_of_ne (by decide : (2 : Fin 3) ≠ 1) (Finset.mem_univ (1 : Fin 3))⟩

private lemma glToCgl1D_three_one3D (i : Fin 3) : glToCgl1D 3 1 i 0 = 1 := by
  have h := congrFun (glToCgl1D_mulVec_one 3 (q := 1) (by omega)) i
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  simpa only [Matrix.mulVec, dotProduct, mul_one, huniv, Finset.sum_singleton] using h

private lemma hdcgl3D (a b : Fin 3) :
    cglDiff1D 3 a b =
      (!![(-3 / 2 : ℝ), 2, -1 / 2; -1 / 2, 0, 1 / 2; 1 / 2, -2, 3 / 2] :
        Matrix (Fin 3) (Fin 3) ℝ) a b := by
  obtain ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩ := cglDiff1D_three_all3D
  fin_cases a <;> fin_cases b <;> assumption

private lemma reindex3D_kronecker_mul_apply (A₁ A₂ B₁ B₂ C₁ C₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (r c : (Fin 3 × Fin 3) × Fin 3) :
    (Matrix.reindex (gridEquiv3D 3) (gridEquiv3D 3) ((A₁ ⊗ₖ B₁) ⊗ₖ C₁) *
      Matrix.reindex (gridEquiv3D 3) (gridEquiv3D 3) ((A₂ ⊗ₖ B₂) ⊗ₖ C₂))
        (gridEquiv3D 3 r) (gridEquiv3D 3 c) =
      (A₁ * A₂) r.1.1 c.1.1 * (B₁ * B₂) r.1.2 c.1.2 * (C₁ * C₂) r.2 c.2 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (gridEquiv3D 3)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ (x y z : Fin 3),
      ((A₁ r.1.1 x * B₁ r.1.2 y) * C₁ r.2 z) * ((A₂ x c.1.1 * B₂ y c.1.2) * C₂ z c.2) =
        (A₁ r.1.1 x * A₂ x c.1.1) * ((B₁ r.1.2 y * B₂ y c.1.2) * (C₁ r.2 z * C₂ z c.2))
      from fun _ _ _ ↦ by ring]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Matrix.mul_apply, mul_assoc]

private lemma reindex3D_kronecker_dot (A B C : Matrix (Fin 3) (Fin 3) ℝ)
    (i₀ j₀ k₀ : Fin 3) (u : Fin (3 ^ 3) → ℝ) :
    (Matrix.reindex (gridEquiv3D 3) (gridEquiv3D 3) ((A ⊗ₖ B) ⊗ₖ C))
        (gridEquiv3D 3 ((i₀, j₀), k₀)) ⬝ᵥ u =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        A i₀ i * B j₀ j * C k₀ k * u (gridEquiv3D 3 ((i, j), k)) := by
  rw [dotProduct, ← Equiv.sum_comp (gridEquiv3D 3)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

private lemma cglDiff1D_sq_center (a : Fin 3) :
    (cglDiff1D 3 * cglDiff1D 3) 1 a = if a = 1 then -2 else 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp_rw [hdcgl3D]
  fin_cases a <;> norm_num

private lemma diffX3D_sq_center (i j k : Fin 3) :
    (diffX3D 3 * diffX3D 3) (gridEquiv3D 3 ((1, 1), 1)) (gridEquiv3D 3 ((i, j), k)) =
      if j = 1 ∧ k = 1 then if i = 1 then -2 else 1 else 0 := by
  rw [diffX3D_def, reindex3D_kronecker_mul_apply]
  simp only [mul_one, Matrix.one_apply, cglDiff1D_sq_center]
  fin_cases j <;> fin_cases k <;> simp

private lemma diffY3D_sq_center (i j k : Fin 3) :
    (diffY3D 3 * diffY3D 3) (gridEquiv3D 3 ((1, 1), 1)) (gridEquiv3D 3 ((i, j), k)) =
      if i = 1 ∧ k = 1 then if j = 1 then -2 else 1 else 0 := by
  rw [diffY3D_def, reindex3D_kronecker_mul_apply]
  simp only [mul_one, Matrix.one_apply, cglDiff1D_sq_center]
  fin_cases i <;> fin_cases k <;> simp

private lemma diffZ3D_sq_center (i j k : Fin 3) :
    (diffZ3D 3 * diffZ3D 3) (gridEquiv3D 3 ((1, 1), 1)) (gridEquiv3D 3 ((i, j), k)) =
      if i = 1 ∧ j = 1 then if k = 1 then -2 else 1 else 0 := by
  rw [diffZ3D_def, reindex3D_kronecker_mul_apply]
  simp only [mul_one, Matrix.one_apply, cglDiff1D_sq_center]
  fin_cases i <;> fin_cases j <;> simp

private lemma laplacian3D_three_center_row (i j k : Fin 3) :
    laplacian3D 3 (gridEquiv3D 3 ((1, 1), 1)) (gridEquiv3D 3 ((i, j), k)) =
      if i = 1 ∧ j = 1 ∧ k = 1 then (-6 : ℝ)
      else if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ k = 1) ∨ (j = 1 ∧ k = 1) then 1
      else 0 := by
  rw [laplacian3D_apply, Matrix.add_apply, Matrix.add_apply,
    diffX3D_sq_center, diffY3D_sq_center, diffZ3D_sq_center]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

private lemma diffX3D_center_dot (i₀ : Fin 3) (u : Fin (3 ^ 3) → ℝ) :
    diffX3D 3 (gridEquiv3D 3 ((i₀, 1), 1)) ⬝ᵥ u =
      cglDiff1D 3 i₀ 0 * u (gridEquiv3D 3 ((0, 1), 1)) +
        cglDiff1D 3 i₀ 1 * u (gridEquiv3D 3 ((1, 1), 1)) +
        cglDiff1D 3 i₀ 2 * u (gridEquiv3D 3 ((2, 1), 1)) := by
  rw [diffX3D_def, reindex3D_kronecker_dot]
  simp [Fin.sum_univ_three, Matrix.one_apply]

private lemma diffY3D_center_dot (j₀ : Fin 3) (u : Fin (3 ^ 3) → ℝ) :
    diffY3D 3 (gridEquiv3D 3 ((1, j₀), 1)) ⬝ᵥ u =
      cglDiff1D 3 j₀ 0 * u (gridEquiv3D 3 ((1, 0), 1)) +
        cglDiff1D 3 j₀ 1 * u (gridEquiv3D 3 ((1, 1), 1)) +
        cglDiff1D 3 j₀ 2 * u (gridEquiv3D 3 ((1, 2), 1)) := by
  rw [diffY3D_def, reindex3D_kronecker_dot]
  simp [Fin.sum_univ_three, Matrix.one_apply]

private lemma diffZ3D_center_dot (k₀ : Fin 3) (u : Fin (3 ^ 3) → ℝ) :
    diffZ3D 3 (gridEquiv3D 3 ((1, 1), k₀)) ⬝ᵥ u =
      cglDiff1D 3 k₀ 0 * u (gridEquiv3D 3 ((1, 1), 0)) +
        cglDiff1D 3 k₀ 1 * u (gridEquiv3D 3 ((1, 1), 1)) +
        cglDiff1D 3 k₀ 2 * u (gridEquiv3D 3 ((1, 1), 2)) := by
  rw [diffZ3D_def, reindex3D_kronecker_dot]
  simp [Fin.sum_univ_three, Matrix.one_apply]

/-- Concrete `p = 3` 3D Poisson interior collocation block witness:
`(laplacian3D 3).submatrix (intIdx3D 3) (intIdx3D 3) = !![-6]` and is a unit. -/
theorem poisson3D_three_interior_submatrix :
    (laplacian3D 3).submatrix (intIdx3D 3) (intIdx3D 3) = !![-6] ∧
      IsUnit ((laplacian3D 3).submatrix (intIdx3D 3) (intIdx3D 3)) := by
  have hint0 : intIdx3D 3 0 = gridEquiv3D 3 ((1, 1), 1) := by decide
  have hmat : (laplacian3D 3).submatrix (intIdx3D 3) (intIdx3D 3) = !![-6] := by
    ext i j; fin_cases i; fin_cases j
    change laplacian3D 3 (intIdx3D 3 0) (intIdx3D 3 0) = -6
    rw [hint0, laplacian3D_three_center_row]; norm_num
  refine ⟨hmat, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hmat, Matrix.det_fin_one]; norm_num

private lemma face_center_eq_iff3D (f f' : Fin 6) (u v : Fin 3) :
    faceGridIdx3D 3 f' u v = faceGridIdx3D 3 f 1 1 ↔ f' = f ∧ u = 1 ∧ v = 1 := by
  constructor
  · intro h'
    have heq := congrArg (gridEquiv3D 3).symm h'
    fin_cases f <;> fin_cases f' <;>
      simp only [faceGridIdx3D_apply, Equiv.symm_apply_apply, Prod.mk.injEq, Fin.ext_iff,
        Fin.val_one, Nat.reduceSub] at heq <;>
      omega
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma exists_bdryIdx3D_face_center (f : Fin 6) :
    ∃ b : Fin (3 ^ 3 - (3 - 2) ^ 3), bdryIdx3D 3 b = faceGridIdx3D 3 f 1 1 := by
  set e := splitEquiv3D (p := 3) (by omega)
  have hisb : IsBoundaryIdx3D 3 (faceGridIdx3D 3 f 1 1) := by
    fin_cases f <;> simp [IsBoundaryIdx3D_iff, faceGridIdx3D_apply]
  rcases h : e.symm (faceGridIdx3D 3 f 1 1) with b | i
  · refine ⟨b, ?_⟩
    have happ := congrArg e h
    rw [Equiv.apply_symm_apply] at happ
    exact happ.symm
  · exfalso
    have happ := congrArg e h
    rw [Equiv.apply_symm_apply, splitEquiv3D_apply, Sum.elim_inr] at happ
    exact intIdx3D_not_isBoundary 3 i (happ ▸ hisb)

private lemma poisson3DLeafDtN_mulVec_eq (g : Fin (6 * 1 ^ 2) → ℝ) :
    dtnLocalT (splitEquiv3D (p := 3) (by omega)) (laplacian3D 3)
        (dtnInterpP3D 3 1) (dtnDiffQ3D 3 1) *ᵥ g =
      ![7 / 6 * g 0 + 1 / 6 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5,
        1 / 6 * g 0 + 7 / 6 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5,
        -1 / 3 * g 0 - 1 / 3 * g 1 + 7 / 6 * g 2 + 1 / 6 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5,
        -1 / 3 * g 0 - 1 / 3 * g 1 + 1 / 6 * g 2 + 7 / 6 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5,
        -1 / 3 * g 0 - 1 / 3 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 + 7 / 6 * g 4 + 1 / 6 * g 5,
        -1 / 3 * g 0 - 1 / 3 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 + 1 / 6 * g 4 + 7 / 6 * g 5] := by
  obtain ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩ := cglDiff1D_three_all3D
  obtain ⟨hq0, hq1, hq2⟩ := cglToGl1D_three_one3D
  set e := splitEquiv3D (p := 3) (by omega)
  have hsp : ∀ f : Fin 6, panelEquiv3D 1 (f, (0, 0)) = ⟨f.val, by omega⟩ := fun f ↦ by
    fin_cases f <;> decide
  have hsp_symm : ∀ s : Fin (6 * 1 ^ 2),
      (panelEquiv3D 1).symm s = (⟨s.val, s.isLt⟩, (0, 0)) := fun s ↦ by
    apply (panelEquiv3D 1).injective
    rw [Equiv.apply_symm_apply, hsp]
  set u := dtnLocalY e (laplacian3D 3) (dtnInterpP3D 3 1) *ᵥ g
  have hv0 : dtnLocalV e (laplacian3D 3) (0 : Fin ((3 - 2) ^ 3) → ℝ) = 0 := by
    ext r; simp only [dtnLocalV_apply, Matrix.mulVec_zero, Pi.zero_apply]
    cases e.symm r <;> rfl
  have hbdry : u ∘ (bdryIdx3D 3) = dtnInterpP3D 3 1 *ᵥ g := by
    have hb := dtnLocalSolve_boundary_eq e (laplacian3D 3) (dtnInterpP3D 3 1) g 0
    rw [hv0, add_zero] at hb; exact hb
  have hb_center : ∀ f : Fin 6, u (faceGridIdx3D 3 f 1 1) = g ⟨f.val, by omega⟩ := by
    intro f
    obtain ⟨b, hb⟩ := exists_bdryIdx3D_face_center f
    have hbval := congrFun hbdry b
    rw [Function.comp_apply, hb] at hbval
    have hcard : (adjoiningFaces3D 3 (faceGridIdx3D 3 f 1 1)).card = 1 := by
      have hadj : adjoiningFaces3D 3 (faceGridIdx3D 3 f 1 1) = {(f, (1, 1))} := by
        ext ⟨f', u', v'⟩
        simp only [adjoiningFaces3D_mem, Finset.mem_singleton, Prod.mk.injEq, face_center_eq_iff3D]
      rw [hadj, Finset.card_singleton]
    have hsum_uv : ∀ (P : Prop) [Decidable P],
        (∑ u' : Fin 3, ∑ v' : Fin 3, if P ∧ u' = 1 ∧ v' = 1 then (1 : ℝ) else 0) =
          if P then 1 else 0 := fun P _ ↦ by
      by_cases hP : P
      · simp only [hP, true_and]
        rw [Finset.sum_eq_single (1 : Fin 3) (fun u' _ hu' ↦ by simp [hu']) (by simp),
          Finset.sum_eq_single (1 : Fin 3) (fun v' _ hv' ↦ by simp [hv']) (by simp)]
        simp
      · simp only [hP, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hterm : ∀ c : Fin (6 * 1 ^ 2),
        dtnInterpP3D 3 1 b c * g c = if c = ⟨f.val, by omega⟩ then g ⟨f.val, by omega⟩ else 0 := by
      intro c
      rw [dtnInterpP3D_apply, hb, hcard, Nat.cast_one, inv_one, one_mul, hsp_symm]
      dsimp only
      rw [Fintype.sum_prod_type]
      simp_rw [glToCgl1D_three_one3D, mul_one, face_center_eq_iff3D, hsum_uv]
      by_cases hcf : c = ⟨f.val, by omega⟩
      · subst hcf
        have hf' : (⟨(⟨f.val, by omega⟩ : Fin (6 * 1 ^ 2)).val, by omega⟩ : Fin 6) = f :=
          Fin.ext rfl
        simp only [hf', ↓reduceIte, one_mul]
      · have hf' : (⟨c.val, c.isLt⟩ : Fin 6) ≠ f := fun h ↦ hcf (Fin.ext (congrArg Fin.val h))
        simp only [hf', hcf, ↓reduceIte, zero_mul]
    rw [hbval, Matrix.mulVec, dotProduct]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hu011 : u (gridEquiv3D 3 ((0, 1), 1)) = g 0 := hb_center 0
  have hu211 : u (gridEquiv3D 3 ((2, 1), 1)) = g 1 := hb_center 1
  have hu101 : u (gridEquiv3D 3 ((1, 0), 1)) = g 2 := hb_center 2
  have hu121 : u (gridEquiv3D 3 ((1, 2), 1)) = g 3 := hb_center 3
  have hu110 : u (gridEquiv3D 3 ((1, 1), 0)) = g 4 := hb_center 4
  have hu112 : u (gridEquiv3D 3 ((1, 1), 2)) = g 5 := hb_center 5
  have hcol : ((laplacian3D 3).submatrix (e ∘ Sum.inr) id *ᵥ u) 0 = 0 := by
    have hc := dtnLocalSolve_collocation_eq e (laplacian3D 3)
      poisson3D_three_interior_submatrix.2 (dtnInterpP3D 3 1) g 0
    rw [hv0, add_zero] at hc; exact congrFun hc 0
  have hint0 : (e ∘ Sum.inr) 0 = gridEquiv3D 3 ((1, 1), 1) := by decide
  have hu111 : u (gridEquiv3D 3 ((1, 1), 1)) =
      (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) / 6 := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (gridEquiv3D 3)] at hcol
    simp only [Matrix.submatrix_apply, hint0, id_eq, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.isValue, laplacian3D_three_center_row, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte,
      hu011, hu211, hu101, hu121, hu110, hu112] at hcol
    linarith
  have hT : dtnLocalT e (laplacian3D 3) (dtnInterpP3D 3 1) (dtnDiffQ3D 3 1) *ᵥ g =
      faceCglToGl3D 3 1 *ᵥ (normalMat3D 3 *ᵥ u) := by
    rw [dtnLocalT_def, dtnDiffQ3D_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  rw [hT]
  have hQ : ∀ r : Fin (6 * 1 ^ 2), (faceCglToGl3D 3 1 *ᵥ (normalMat3D 3 *ᵥ u)) r =
      dotProduct (faceNormal3D 3 ⟨r.val, r.isLt⟩ 1 1) u := by
    intro r
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (panelEquiv3D 3)]
    simp only [faceCglToGl3D_apply, Equiv.symm_apply_apply, hsp_symm,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, hq0, hq1, hq2,
      mul_zero, mul_one, zero_mul, one_mul, ite_mul, ite_self, add_zero, zero_add]
    have hrow : (∑ f : Fin 6, if (⟨r.val, r.isLt⟩ : Fin 6) = f then
        (normalMat3D 3 *ᵥ u) (panelEquiv3D 3 (f, (1, 1))) else 0) =
        (normalMat3D 3 *ᵥ u) (panelEquiv3D 3 (⟨r.val, r.isLt⟩, (1, 1))) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hrow, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [normalMat3D_apply, Equiv.symm_apply_apply]
  have hf6 : ∀ r : Fin (6 * 1 ^ 2), r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by decide
  ext r
  rcases hf6 r with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hQ]; change (-(diffX3D 3 (gridEquiv3D 3 ((0, 1), 1)))) ⬝ᵥ u = _
    rw [neg_dotProduct, diffX3D_center_dot, hd00, hd01, hd02, hu011, hu111, hu211]
    change _ = 7 / 6 * g 0 + 1 / 6 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5
    ring
  · rw [hQ]; change (diffX3D 3 (gridEquiv3D 3 ((2, 1), 1))) ⬝ᵥ u = _
    rw [diffX3D_center_dot, hd20, hd21, hd22, hu011, hu111, hu211]
    change _ = 1 / 6 * g 0 + 7 / 6 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5
    ring
  · rw [hQ]; change (-(diffY3D 3 (gridEquiv3D 3 ((1, 0), 1)))) ⬝ᵥ u = _
    rw [neg_dotProduct, diffY3D_center_dot, hd00, hd01, hd02, hu101, hu111, hu121]
    change _ = -1 / 3 * g 0 - 1 / 3 * g 1 + 7 / 6 * g 2 + 1 / 6 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5
    ring
  · rw [hQ]; change (diffY3D 3 (gridEquiv3D 3 ((1, 2), 1))) ⬝ᵥ u = _
    rw [diffY3D_center_dot, hd20, hd21, hd22, hu101, hu111, hu121]
    change _ = -1 / 3 * g 0 - 1 / 3 * g 1 + 1 / 6 * g 2 + 7 / 6 * g 3 - 1 / 3 * g 4 - 1 / 3 * g 5
    ring
  · rw [hQ]; change (-(diffZ3D 3 (gridEquiv3D 3 ((1, 1), 0)))) ⬝ᵥ u = _
    rw [neg_dotProduct, diffZ3D_center_dot, hd00, hd01, hd02, hu110, hu111, hu112]
    change _ = -1 / 3 * g 0 - 1 / 3 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 + 7 / 6 * g 4 + 1 / 6 * g 5
    ring
  · rw [hQ]; change (diffZ3D 3 (gridEquiv3D 3 ((1, 1), 2))) ⬝ᵥ u = _
    rw [diffZ3D_center_dot, hd20, hd21, hd22, hu110, hu111, hu112]
    change _ = -1 / 3 * g 0 - 1 / 3 * g 1 - 1 / 3 * g 2 - 1 / 3 * g 3 + 1 / 6 * g 4 + 7 / 6 * g 5
    ring

/-- Explicit symmetric `6 × 6` evaluation of the `p = 3, q = 1` 3D Poisson leaf DtN matrix
`poisson3DLeafDtN`: diagonal `7 / 6`, opposite-face coupling `1 / 6`, orthogonal-face coupling
`-1 / 3`. -/
theorem poisson3DLeafDtN_eq :
    ∀ r c : PanelIdx3D 1,
      poisson3DLeafDtN r c =
        (!![(7 / 6 : ℝ), 1 / 6, -1 / 3, -1 / 3, -1 / 3, -1 / 3;
            1 / 6, 7 / 6, -1 / 3, -1 / 3, -1 / 3, -1 / 3;
            -1 / 3, -1 / 3, 7 / 6, 1 / 6, -1 / 3, -1 / 3;
            -1 / 3, -1 / 3, 1 / 6, 7 / 6, -1 / 3, -1 / 3;
            -1 / 3, -1 / 3, -1 / 3, -1 / 3, 7 / 6, 1 / 6;
            -1 / 3, -1 / 3, -1 / 3, -1 / 3, 1 / 6, 7 / 6] :
          Matrix (Fin 6) (Fin 6) ℝ) r.1 c.1 := by
  have hsp : ∀ f : Fin 6, panelEquiv3D 1 (f, (0, 0)) = ⟨f.val, by omega⟩ := fun f ↦ by
    fin_cases f <;> decide
  intro ⟨r, uv⟩ ⟨c, vw⟩
  have huv : uv = (0, 0) :=
    Prod.ext (Fin.ext (Nat.lt_one_iff.mp uv.1.isLt)) (Fin.ext (Nat.lt_one_iff.mp uv.2.isLt))
  have hvw : vw = (0, 0) :=
    Prod.ext (Fin.ext (Nat.lt_one_iff.mp vw.1.isLt)) (Fin.ext (Nat.lt_one_iff.mp vw.2.isLt))
  subst huv hvw
  rw [poisson3DLeafDtN_apply, hsp r, hsp c]
  have hcol :=
    congrFun (poisson3DLeafDtN_mulVec_eq (Pi.single ⟨c.val, by omega⟩ 1)) ⟨r.val, by omega⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
  change dtnLocalT (splitEquiv3D (p := 3) (by omega)) (laplacian3D 3)
    (dtnInterpP3D 3 1) (dtnDiffQ3D 3 1) ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = _
  rw [hcol]
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num

private lemma poisson3DLeafDtN_formula (r c : PanelIdx3D 1) :
    poisson3DLeafDtN r c =
      ((if r.1 = c.1 then (7 : ℤ)
        else if r.1.val / 2 = c.1.val / 2 then 1 else -2 : ℤ) : ℝ) / 6 := by
  rw [poisson3DLeafDtN_eq]
  rcases r with ⟨r, _⟩; rcases c with ⟨c, _⟩
  fin_cases r <;> fin_cases c <;> norm_num

private def poisson3DD3Int : Matrix (Fin 12) (Fin 12) ℤ :=
  !![7, -1, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0;
    -1, 7, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0;
    0, -1, 7, -1, 0, 0, 0, 0, 0, 0, -1, -1;
    -1, 0, -1, 7, 0, 0, 0, 0, -1, 0, 0, -1;
    0, 0, 0, 0, 7, -1, 0, -1, -1, -1, 0, 0;
    0, 0, 0, 0, -1, 7, -1, 0, 0, -1, -1, 0;
    0, 0, 0, 0, 0, -1, 7, -1, 0, 0, -1, -1;
    0, 0, 0, 0, -1, 0, -1, 7, -1, 0, 0, -1;
    -1, 0, 0, -1, -1, 0, 0, -1, 7, 0, 0, 0;
    -1, -1, 0, 0, -1, -1, 0, 0, 0, 7, 0, 0;
    0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 7, 0;
    0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 7]

private def poisson3DD315InvInt : Matrix (Fin 12) (Fin 12) ℤ :=
  !![151, 28, 10, 28, 10, 7, 4, 7, 28, 28, 7, 7;
    28, 151, 28, 10, 7, 10, 7, 4, 7, 28, 28, 7;
    10, 28, 151, 28, 4, 7, 10, 7, 7, 7, 28, 28;
    28, 10, 28, 151, 7, 4, 7, 10, 28, 7, 7, 28;
    10, 7, 4, 7, 151, 28, 10, 28, 28, 28, 7, 7;
    7, 10, 7, 4, 28, 151, 28, 10, 7, 28, 28, 7;
    4, 7, 10, 7, 10, 28, 151, 28, 7, 7, 28, 28;
    7, 4, 7, 10, 28, 10, 28, 151, 28, 7, 7, 28;
    28, 7, 7, 28, 28, 7, 7, 28, 151, 10, 4, 10;
    28, 28, 7, 7, 28, 28, 7, 7, 10, 151, 10, 4;
    7, 28, 28, 7, 7, 28, 28, 7, 4, 10, 151, 10;
    7, 7, 28, 28, 7, 7, 28, 28, 10, 4, 10, 151]

private lemma poisson3DD_int_inv :
    (∀ r c : Fin 12,
      (∑ k : Fin 12, poisson3DD3Int r k * poisson3DD315InvInt k c) =
        if r = c then (945 : ℤ) else 0) ∧
    (∀ r c : Fin 12,
      (∑ k : Fin 12, poisson3DD315InvInt r k * poisson3DD3Int k c) =
        if r = c then (945 : ℤ) else 0) := by
  decide

private def poisson3DDMatchInt (r c : Fin 12) : ℤ :=
  (if ifaceFirstChild r = ifaceFirstChild c then
      if ifaceFirstFace r = ifaceFirstFace c then (7 : ℤ)
      else if (ifaceFirstFace r).val / 2 = (ifaceFirstFace c).val / 2 then 1 else -2
    else if ifaceFirstChild r = ifaceSecondChild c then
      if ifaceFirstFace r = ifaceSecondFace c then 7
      else if (ifaceFirstFace r).val / 2 = (ifaceSecondFace c).val / 2 then 1 else -2
    else 0) +
  (if ifaceSecondChild r = ifaceFirstChild c then
      if ifaceSecondFace r = ifaceFirstFace c then 7
      else if (ifaceSecondFace r).val / 2 = (ifaceFirstFace c).val / 2 then 1 else -2
    else if ifaceSecondChild r = ifaceSecondChild c then
      if ifaceSecondFace r = ifaceSecondFace c then 7
      else if (ifaceSecondFace r).val / 2 = (ifaceSecondFace c).val / 2 then 1 else -2
    else 0)

private lemma poisson3DD_int_match :
    ∀ r c : Fin 12, poisson3DDMatchInt r c = 2 * poisson3DD3Int r c := by
  decide

private lemma poisson3DD_entry (r c : MergeIntIdx3D 1) :
    dtn3DMergeD (fun _ : Fin 8 ↦ poisson3DLeafDtN) r c =
      (poisson3DD3Int r.1 c.1 : ℝ) / 3 := by
  have hm := congrArg (fun z : ℤ ↦ (z : ℝ) / 6) (poisson3DD_int_match r.1 c.1)
  have hlift : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℤ),
      (if P then (a : ℝ) / 6 else if Q then (b : ℝ) / 6 else 0) =
        ((if P then a else if Q then b else 0 : ℤ) : ℝ) / 6 := by
    intro P Q _ _ a b; split_ifs <;> norm_num
  rw [dtn3DMergeD_apply]
  simp only [poisson3DLeafDtN_formula, ifaceFirstIdx3D_apply, ifaceSecondIdx3D_apply]
  rw [hlift, hlift, ← add_div, ← Int.cast_add]
  change (poisson3DDMatchInt r.1 c.1 : ℝ) / 6 = _
  rw [hm]; push_cast; ring

/-- **End-to-End 3D Leaf Poisson Octree Merge Non-Vacuity Theorem**:
On eight `p = 3, q = 1` 3D Poisson leaf DtN matrices (`poisson3DLeafDtN`), the leaf DtN matrix is
symmetric, the assembled `12 × 12` interior interface matrix
`dtn3DMergeD (fun _ ↦ poisson3DLeafDtN)` is invertible (`IsUnit`, with determinant
`42875 / 3 ≠ 0`), and the merged parent DtN matrix is symmetric. -/
theorem poisson3D_three_dtn3DMergeD_isUnit :
    poisson3DLeafDtN.IsSymm ∧
      IsUnit (dtn3DMergeD (fun _ : Fin 8 ↦ poisson3DLeafDtN)) ∧
      (mergeT (dtn3DMergeA (fun _ : Fin 8 ↦ poisson3DLeafDtN))
        (dtn3DMergeB (fun _ : Fin 8 ↦ poisson3DLeafDtN))
        (dtn3DMergeC (fun _ : Fin 8 ↦ poisson3DLeafDtN))
        (dtn3DMergeD (fun _ : Fin 8 ↦ poisson3DLeafDtN))).IsSymm := by
  have hsymm : poisson3DLeafDtN.IsSymm := by
    ext ⟨r, uv⟩ ⟨c, vw⟩
    rw [Matrix.transpose_apply, poisson3DLeafDtN_eq, poisson3DLeafDtN_eq]
    fin_cases r <;> fin_cases c <;> norm_num
  have hsum1 : ∀ f : Fin (1 ^ 2) → ℝ, (∑ k : Fin (1 ^ 2), f k) = f 0 := fun f ↦
    Finset.sum_eq_single 0 (fun b _ hb ↦ False.elim (hb (Fin.ext (Nat.lt_one_iff.mp (by omega)))))
      (fun h ↦ False.elim (h (Finset.mem_univ 0)))
  have hunit : IsUnit (dtn3DMergeD (fun _ : Fin 8 ↦ poisson3DLeafDtN)) := by
    let Dinv : Matrix (MergeIntIdx3D 1) (MergeIntIdx3D 1) ℝ :=
      Matrix.of fun r c ↦ (poisson3DD315InvInt r.1 c.1 : ℝ) / 315
    obtain ⟨hmulR, hmulL⟩ := poisson3DD_int_inv
    rw [isUnit_iff_exists]
    refine ⟨Dinv, ?_, ?_⟩
    · ext ⟨r, k⟩ ⟨c, l⟩
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp (by omega))
      have hl : l = 0 := Fin.ext (Nat.lt_one_iff.mp (by omega))
      subst hk hl
      have hrc := congrArg (fun z : ℤ ↦ (z : ℝ) / 945) (hmulR r c)
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hsum1, poisson3DD_entry]
      simp only [Dinv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
      have hsum : (∑ x : Fin 12, (poisson3DD3Int r x : ℝ) / 3 *
          ((poisson3DD315InvInt x c : ℝ) / 315)) =
          (∑ x : Fin 12, (poisson3DD3Int r x : ℝ) * (poisson3DD315InvInt x c : ℝ)) / 945 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; push_cast at hrc ⊢; rw [hrc]; split_ifs <;> norm_num
    · ext ⟨r, k⟩ ⟨c, l⟩
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp (by omega))
      have hl : l = 0 := Fin.ext (Nat.lt_one_iff.mp (by omega))
      subst hk hl
      have hrc := congrArg (fun z : ℤ ↦ (z : ℝ) / 945) (hmulL r c)
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hsum1, poisson3DD_entry]
      simp only [Dinv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
      have hsum : (∑ x : Fin 12, (poisson3DD315InvInt r x : ℝ) / 315 *
          ((poisson3DD3Int x c : ℝ) / 3)) =
          (∑ x : Fin 12, (poisson3DD315InvInt r x : ℝ) * (poisson3DD3Int x c : ℝ)) / 945 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; push_cast at hrc ⊢; rw [hrc]; split_ifs <;> norm_num
  exact ⟨hsymm, hunit, (isSymm_dtn3DMerge_mergeT fun _ ↦ hsymm).2.2.2⟩

end Papers.arxiv_2503_17535
