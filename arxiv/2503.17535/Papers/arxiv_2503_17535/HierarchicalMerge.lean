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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Dirichlet-to-Neumann Quadtree Merge Stage for HPS Methods

Formalization under standard Lean axioms of the 2D Dirichlet-to-Neumann (DtN) 4-to-1 quadtree
merge stage from Appendix A.2 of Melia, Fortunato, Hoskins, and Willett (`arXiv:2503.17535`):

* **Appendix A.2 (2D DtN 4-to-1 quadtree merge)**: `MergeExtIdx2D`, `MergeIntIdx2D`,
  `childBdryEquiv2D`, physical Gauss--Legendre interface node alignment `panelPoint2D_interface_eq`,
  assembled merge blocks `dtn2DMergeHExt`, `dtn2DMergeA`, `dtn2DMergeB`, `dtn2DMergeHInt`,
  `dtn2DMergeC`, `dtn2DMergeD`, flux conservation and Schur reduction equivalences
  `dtn2DMerge_constraints_iff` and `dtn2DMerge_iff_schurOutputs`, symmetry preservation
  `isSymm_dtn2DMerge_mergeT`, and end-to-end non-vacuity on the `p = 3, q = 1` 2D leaf Poisson
  DtN operator (`poisson2DLeafDtN_eq`, `poisson2D_three_dtn2DMergeD_isUnit`).

The companion 2D impedance-to-impedance (ItI) 4-to-1 quadtree merge (Appendix B.2) and 3D DtN
8-to-1 octree merge (Appendix C.2) are formalized in
`Papers.arxiv_2503_17535.HierarchicalMerge.ItI2D` and
`Papers.arxiv_2503_17535.HierarchicalMerge.DtN3D`.

## Source correspondence

* `appendix_2D_DtN.tex` (Appendix A.2, `fig:2D_merges`,
  `eq:2D_DtN_merge_1`--`eq:2D_DtN_D`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Appendix A.2 — 2D DtN 4-to-1 Quadtree Merge -/

/-- Exterior boundary index type `Fin 4 × Fin (2 * nSide)` for 2D quadtree merges (sections `1..4`
on children `0 = a, 1 = b, 2 = c, 3 = d`). -/
abbrev MergeExtIdx2D (nSide : ℕ) : Type := Fin 4 × Fin (2 * nSide)

/-- Interior interface index type `Fin 4 × Fin nSide` for 2D DtN quadtree merges (interfaces `5..8`
indexed as `0 ↦ 5` `{a, b}`, `1 ↦ 6` `{b, c}`, `2 ↦ 7` `{c, d}`, `3 ↦ 8` `{d, a}`). -/
abbrev MergeIntIdx2D (nSide : ℕ) : Type := Fin 4 × Fin nSide

/-- Physical 2D Gauss--Legendre boundary node coordinate on `[x₀, x₁] × [y₀, y₁]` for panel index
`sk : PanelIdx2D nSide`, matching the counterclockwise side orientation of `sideGridIdx2D`. -/
noncomputable def panelPoint2D (nSide : ℕ) (x₀ x₁ y₀ y₁ : ℝ) (sk : PanelIdx2D nSide) : ℝ × ℝ :=
  match sk.1.val with
  | 0 => (affineNode x₀ x₁ (glNode nSide sk.2), y₀)
  | 1 => (x₁, affineNode y₀ y₁ (glNode nSide sk.2))
  | 2 => (affineNode x₀ x₁ (glNode nSide sk.2.rev), y₁)
  | _ => (x₀, affineNode y₀ y₁ (glNode nSide sk.2.rev))
theorem panelPoint2D_def (nSide : ℕ) (x₀ x₁ y₀ y₁ : ℝ) (sk : PanelIdx2D nSide) :
    panelPoint2D nSide x₀ x₁ y₀ y₁ sk = match sk.1.val with
      | 0 => (affineNode x₀ x₁ (glNode nSide sk.2), y₀)
      | 1 => (x₁, affineNode y₀ y₁ (glNode nSide sk.2))
      | 2 => (affineNode x₀ x₁ (glNode nSide sk.2.rev), y₁)
      | _ => (x₀, affineNode y₀ y₁ (glNode nSide sk.2.rev)) := rfl
@[simp, grind =] theorem panelPoint2D_apply (nSide : ℕ) (x₀ x₁ y₀ y₁ : ℝ)
    (sk : PanelIdx2D nSide) :
    panelPoint2D nSide x₀ x₁ y₀ y₁ sk = match sk.1.val with
      | 0 => (affineNode x₀ x₁ (glNode nSide sk.2), y₀)
      | 1 => (x₁, affineNode y₀ y₁ (glNode nSide sk.2))
      | 2 => (affineNode x₀ x₁ (glNode nSide sk.2.rev), y₁)
      | _ => (x₀, affineNode y₀ y₁ (glNode nSide sk.2.rev)) := rfl

/-- Panel index of the `j`-th exterior node of quadtree child `c : Fin 4`. -/
def childExtIdx2D (nSide : ℕ) (c : Fin 4) (j : Fin (2 * nSide)) : PanelIdx2D nSide :=
  let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm j
  match c.val, bk.1.val with
  | 0, 0 => (0, bk.2) | 0, _ => (3, bk.2.rev)
  | 1, 0 => (0, bk.2) | 1, _ => (1, bk.2)
  | 2, 0 => (1, bk.2) | 2, _ => (2, bk.2.rev)
  | _, 0 => (2, bk.2.rev) | _, _ => (3, bk.2.rev)
theorem childExtIdx2D_def (nSide : ℕ) (c : Fin 4) (j : Fin (2 * nSide)) :
    childExtIdx2D nSide c j =
      let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm j
      match c.val, bk.1.val with
      | 0, 0 => (0, bk.2) | 0, _ => (3, bk.2.rev)
      | 1, 0 => (0, bk.2) | 1, _ => (1, bk.2)
      | 2, 0 => (1, bk.2) | 2, _ => (2, bk.2.rev)
      | _, 0 => (2, bk.2.rev) | _, _ => (3, bk.2.rev) := rfl
@[simp, grind =] theorem childExtIdx2D_apply (nSide : ℕ) (c : Fin 4) (j : Fin (2 * nSide)) :
    childExtIdx2D nSide c j =
      let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm j
      match c.val, bk.1.val with
      | 0, 0 => (0, bk.2) | 0, _ => (3, bk.2.rev)
      | 1, 0 => (0, bk.2) | 1, _ => (1, bk.2)
      | 2, 0 => (1, bk.2) | 2, _ => (2, bk.2.rev)
      | _, 0 => (2, bk.2.rev) | _, _ => (3, bk.2.rev) := rfl

/-- First interior interface panel index of child `c : Fin 4` (`5` on `a`, `5` on `b`, `6` on `c`,
`7` on `d`), oriented in increasing Cartesian coordinate order. -/
def childIntFstIdx2D (nSide : ℕ) (c : Fin 4) (k : Fin nSide) : PanelIdx2D nSide :=
  match c.val with | 0 => (1, k) | 1 => (3, k.rev) | 2 => (0, k) | _ => (1, k)
theorem childIntFstIdx2D_def (nSide : ℕ) (c : Fin 4) (k : Fin nSide) :
    childIntFstIdx2D nSide c k =
      match c.val with | 0 => (1, k) | 1 => (3, k.rev) | 2 => (0, k) | _ => (1, k) := rfl
@[simp, grind =] theorem childIntFstIdx2D_apply (nSide : ℕ) (c : Fin 4) (k : Fin nSide) :
    childIntFstIdx2D nSide c k =
      match c.val with | 0 => (1, k) | 1 => (3, k.rev) | 2 => (0, k) | _ => (1, k) := rfl

/-- Second interior interface panel index of child `c : Fin 4` (`8` on `a`, `6` on `b`, `7` on `c`,
`8` on `d`), oriented in increasing Cartesian coordinate order. -/
def childIntSndIdx2D (nSide : ℕ) (c : Fin 4) (k : Fin nSide) : PanelIdx2D nSide :=
  match c.val with | 0 => (2, k.rev) | 1 => (2, k.rev) | 2 => (3, k.rev) | _ => (0, k)
theorem childIntSndIdx2D_def (nSide : ℕ) (c : Fin 4) (k : Fin nSide) :
    childIntSndIdx2D nSide c k =
      match c.val with | 0 => (2, k.rev) | 1 => (2, k.rev) | 2 => (3, k.rev) | _ => (0, k) := rfl
@[simp, grind =] theorem childIntSndIdx2D_apply (nSide : ℕ) (c : Fin 4) (k : Fin nSide) :
    childIntSndIdx2D nSide c k =
      match c.val with | 0 => (2, k.rev) | 1 => (2, k.rev) | 2 => (3, k.rev) | _ => (0, k) := rfl

/-- Point-for-point physical Gauss--Legendre node alignment across all four interior quadtree
interfaces `5` (`{a, b}`), `6` (`{b, c}`), `7` (`{c, d}`), and `8` (`{d, a}`). -/
theorem panelPoint2D_interface_eq (nSide : ℕ) (x₀ xₘ x₁ y₀ yₘ y₁ : ℝ) (k : Fin nSide) :
    panelPoint2D nSide x₀ xₘ y₀ yₘ (childIntFstIdx2D nSide 0 k) =
        panelPoint2D nSide xₘ x₁ y₀ yₘ (childIntFstIdx2D nSide 1 k) ∧
      panelPoint2D nSide xₘ x₁ y₀ yₘ (childIntSndIdx2D nSide 1 k) =
        panelPoint2D nSide xₘ x₁ yₘ y₁ (childIntFstIdx2D nSide 2 k) ∧
      panelPoint2D nSide xₘ x₁ yₘ y₁ (childIntSndIdx2D nSide 2 k) =
        panelPoint2D nSide x₀ xₘ yₘ y₁ (childIntFstIdx2D nSide 3 k) ∧
      panelPoint2D nSide x₀ xₘ yₘ y₁ (childIntSndIdx2D nSide 3 k) =
        panelPoint2D nSide x₀ xₘ y₀ yₘ (childIntSndIdx2D nSide 0 k) := by
  simp only [childIntFstIdx2D_apply, childIntSndIdx2D_apply, panelPoint2D_apply, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Fin.rev_rev,
    and_self]

/-- Boundary-index equivalence decomposing child `c : Fin 4`'s 4-side Gauss--Legendre panel index
`PanelIdx2D nSide` into its `2 * nSide` exterior nodes and two `nSide` interior interface panels. -/
def childBdryEquiv2D (nSide : ℕ) (c : Fin 4) :
    Fin (2 * nSide) ⊕ (Fin nSide ⊕ Fin nSide) ≃ PanelIdx2D nSide where
  toFun := Sum.elim (childExtIdx2D nSide c)
    (Sum.elim (childIntFstIdx2D nSide c) (childIntSndIdx2D nSide c))
  invFun sk :=
    let e2 : Fin 2 × Fin nSide ≃ Fin (2 * nSide) := finProdFinEquiv
    match c.val, sk.1.val with
    | 0, 0 => Sum.inl (e2 (0, sk.2)) | 0, 3 => Sum.inl (e2 (1, sk.2.rev))
    | 0, 1 => Sum.inr (Sum.inl sk.2) | 0, _ => Sum.inr (Sum.inr sk.2.rev)
    | 1, 0 => Sum.inl (e2 (0, sk.2)) | 1, 1 => Sum.inl (e2 (1, sk.2))
    | 1, 3 => Sum.inr (Sum.inl sk.2.rev) | 1, _ => Sum.inr (Sum.inr sk.2.rev)
    | 2, 1 => Sum.inl (e2 (0, sk.2)) | 2, 2 => Sum.inl (e2 (1, sk.2.rev))
    | 2, 0 => Sum.inr (Sum.inl sk.2) | 2, _ => Sum.inr (Sum.inr sk.2.rev)
    | _, 2 => Sum.inl (e2 (0, sk.2.rev)) | _, 3 => Sum.inl (e2 (1, sk.2.rev))
    | _, 1 => Sum.inr (Sum.inl sk.2) | _, _ => Sum.inr (Sum.inr sk.2)
  left_inv x := by
    fin_cases c
    all_goals
      rcases x with j | (k | k)
      · rcases hj : (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm j with ⟨b, k⟩
        have happ : (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)) (b, k) = j :=
          hj ▸ finProdFinEquiv.apply_symm_apply j
        fin_cases b <;>
          · simp only [Sum.elim_inl, childExtIdx2D, hj, Fin.isValue, Fin.val_zero, Fin.val_one,
              Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Fin.rev_rev]
            exact congrArg Sum.inl happ
      · first | rfl | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.rev_rev k)
      · first | rfl | exact congrArg (Sum.inr ∘ Sum.inr) (Fin.rev_rev k)
  right_inv sk := by
    rcases sk with ⟨s, k⟩
    fin_cases c <;> fin_cases s <;>
      first
      | rfl
      | exact Prod.ext rfl (Fin.rev_rev k)
      | (dsimp only [Sum.elim, childExtIdx2D, childIntFstIdx2D, childIntSndIdx2D]
         simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Equiv.symm_apply_apply, Fin.rev_rev]
         rfl)

theorem childBdryEquiv2D_def (nSide : ℕ) (c : Fin 4) :
    ⇑(childBdryEquiv2D nSide c) = Sum.elim (childExtIdx2D nSide c)
      (Sum.elim (childIntFstIdx2D nSide c) (childIntSndIdx2D nSide c)) := rfl
@[simp, grind =] theorem childBdryEquiv2D_apply (nSide : ℕ) (c : Fin 4)
    (x : Fin (2 * nSide) ⊕ (Fin nSide ⊕ Fin nSide)) :
    childBdryEquiv2D nSide c x = Sum.elim (childExtIdx2D nSide c)
      (Sum.elim (childIntFstIdx2D nSide c) (childIntSndIdx2D nSide c)) x := rfl

/-- Global interior interface index `0..3` (`5..8`) of child `c`'s first interior interface. -/
def childFstSec2D (c : Fin 4) : Fin 4 :=
  match c.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2
theorem childFstSec2D_def (c : Fin 4) :
    childFstSec2D c = match c.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2 := rfl
@[simp, grind =] theorem childFstSec2D_apply (c : Fin 4) :
    childFstSec2D c = match c.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2 := rfl

/-- Global interior interface index `0..3` (`5..8`) of child `c`'s second interior interface. -/
def childSndSec2D (c : Fin 4) : Fin 4 :=
  match c.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 3
theorem childSndSec2D_def (c : Fin 4) :
    childSndSec2D c = match c.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 3 := rfl
@[simp, grind =] theorem childSndSec2D_apply (c : Fin 4) :
    childSndSec2D c = match c.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 3 := rfl

/-- Restriction of `(gExt, gInt)` to child `c`'s continuous Dirichlet boundary data `g^{(c)}`. -/
def dtn2DChildG {𝕜 : Type*} {nSide : ℕ} (gExt : MergeExtIdx2D nSide → 𝕜)
    (gInt : MergeIntIdx2D nSide → 𝕜) (c : Fin 4) : PanelIdx2D nSide → 𝕜 :=
  Sum.elim (fun j ↦ gExt (c, j))
    (Sum.elim (fun k ↦ gInt (childFstSec2D c, k)) (fun k ↦ gInt (childSndSec2D c, k))) ∘
    (childBdryEquiv2D nSide c).symm
theorem dtn2DChildG_def {𝕜 : Type*} {nSide : ℕ} (gExt : MergeExtIdx2D nSide → 𝕜)
    (gInt : MergeIntIdx2D nSide → 𝕜) (c : Fin 4) :
    dtn2DChildG gExt gInt c =
      Sum.elim (fun j ↦ gExt (c, j))
        (Sum.elim (fun k ↦ gInt (childFstSec2D c, k)) (fun k ↦ gInt (childSndSec2D c, k))) ∘
        (childBdryEquiv2D nSide c).symm := rfl
@[simp, grind =] theorem dtn2DChildG_apply {𝕜 : Type*} {nSide : ℕ}
    (gExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeIntIdx2D nSide → 𝕜) (c : Fin 4)
    (p : PanelIdx2D nSide) :
    dtn2DChildG gExt gInt c p =
      Sum.elim (fun j ↦ gExt (c, j))
        (Sum.elim (fun k ↦ gInt (childFstSec2D c, k)) (fun k ↦ gInt (childSndSec2D c, k)))
        ((childBdryEquiv2D nSide c).symm p) := rfl

/-- Exterior outgoing particular vector `h^{(child)}_{ext}` (`eq:2D_DtN_h_child_ext`). -/
def dtn2DMergeHExt {𝕜 : Type*} {nSide : ℕ} (h : Fin 4 → PanelIdx2D nSide → 𝕜) :
    MergeExtIdx2D nSide → 𝕜 :=
  fun cj ↦ h cj.1 (childExtIdx2D nSide cj.1 cj.2)
theorem dtn2DMergeHExt_def {𝕜 : Type*} {nSide : ℕ} (h : Fin 4 → PanelIdx2D nSide → 𝕜) :
    dtn2DMergeHExt h = fun cj ↦ h cj.1 (childExtIdx2D nSide cj.1 cj.2) := rfl
@[simp, grind =] theorem dtn2DMergeHExt_apply {𝕜 : Type*} {nSide : ℕ}
    (h : Fin 4 → PanelIdx2D nSide → 𝕜) (cj : MergeExtIdx2D nSide) :
    dtn2DMergeHExt h cj = h cj.1 (childExtIdx2D nSide cj.1 cj.2) := rfl

section DtN2DMerge

variable {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}

/-- Block-diagonal exterior-to-exterior matrix `A` (`eq:2D_DtN_A`). -/
def dtn2DMergeA (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeExtIdx2D nSide) (MergeExtIdx2D nSide) 𝕜 :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then T r.1 (childExtIdx2D nSide r.1 r.2) (childExtIdx2D nSide c.1 c.2) else 0
theorem dtn2DMergeA_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    dtn2DMergeA T = Matrix.of fun r c ↦
      if r.1 = c.1 then T r.1 (childExtIdx2D nSide r.1 r.2) (childExtIdx2D nSide c.1 c.2)
      else 0 := rfl
@[simp, grind =] theorem dtn2DMergeA_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r c : MergeExtIdx2D nSide) :
    dtn2DMergeA T r c =
      if r.1 = c.1 then T r.1 (childExtIdx2D nSide r.1 r.2) (childExtIdx2D nSide c.1 c.2)
      else 0 := rfl

/-- Interior-to-exterior coupling matrix `B` (`eq:2D_DtN_B`). -/
def dtn2DMergeB (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeExtIdx2D nSide) (MergeIntIdx2D nSide) 𝕜 :=
  Matrix.of fun r c ↦
    match r.1.val, c.1.val with
    | 0, 0 => T 0 (childExtIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
    | 0, 3 => T 0 (childExtIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
    | 1, 0 => T 1 (childExtIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
    | 1, 1 => T 1 (childExtIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
    | 2, 1 => T 2 (childExtIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
    | 2, 2 => T 2 (childExtIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
    | 3, 2 => T 3 (childExtIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
    | 3, 3 => T 3 (childExtIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
    | _, _ => 0
theorem dtn2DMergeB_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    dtn2DMergeB T = Matrix.of fun r c ↦
      match r.1.val, c.1.val with
      | 0, 0 => T 0 (childExtIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 0, 3 => T 0 (childExtIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 0 => T 1 (childExtIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 1, 1 => T 1 (childExtIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 2, 1 => T 2 (childExtIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childExtIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 3, 2 => T 3 (childExtIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 3 => T 3 (childExtIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl
@[simp, grind =] theorem dtn2DMergeB_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r : MergeExtIdx2D nSide) (c : MergeIntIdx2D nSide) :
    dtn2DMergeB T r c =
      match r.1.val, c.1.val with
      | 0, 0 => T 0 (childExtIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 0, 3 => T 0 (childExtIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 0 => T 1 (childExtIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 1, 1 => T 1 (childExtIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 2, 1 => T 2 (childExtIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childExtIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 3, 2 => T 3 (childExtIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 3 => T 3 (childExtIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl

/-- Summed interior particular normal-flux vector `h^{(child)}_{int}` (`eq:2D_DtN_h_child_int`). -/
def dtn2DMergeHInt (h : Fin 4 → PanelIdx2D nSide → 𝕜) : MergeIntIdx2D nSide → 𝕜 :=
  fun sk ↦ match sk.1.val with
    | 0 => h 0 (childIntFstIdx2D nSide 0 sk.2) + h 1 (childIntFstIdx2D nSide 1 sk.2)
    | 1 => h 1 (childIntSndIdx2D nSide 1 sk.2) + h 2 (childIntFstIdx2D nSide 2 sk.2)
    | 2 => h 2 (childIntSndIdx2D nSide 2 sk.2) + h 3 (childIntFstIdx2D nSide 3 sk.2)
    | _ => h 3 (childIntSndIdx2D nSide 3 sk.2) + h 0 (childIntSndIdx2D nSide 0 sk.2)
theorem dtn2DMergeHInt_def (h : Fin 4 → PanelIdx2D nSide → 𝕜) :
    dtn2DMergeHInt h = fun sk ↦ match sk.1.val with
      | 0 => h 0 (childIntFstIdx2D nSide 0 sk.2) + h 1 (childIntFstIdx2D nSide 1 sk.2)
      | 1 => h 1 (childIntSndIdx2D nSide 1 sk.2) + h 2 (childIntFstIdx2D nSide 2 sk.2)
      | 2 => h 2 (childIntSndIdx2D nSide 2 sk.2) + h 3 (childIntFstIdx2D nSide 3 sk.2)
      | _ => h 3 (childIntSndIdx2D nSide 3 sk.2) + h 0 (childIntSndIdx2D nSide 0 sk.2) := rfl
@[simp, grind =] theorem dtn2DMergeHInt_apply (h : Fin 4 → PanelIdx2D nSide → 𝕜)
    (sk : MergeIntIdx2D nSide) :
    dtn2DMergeHInt h sk = match sk.1.val with
      | 0 => h 0 (childIntFstIdx2D nSide 0 sk.2) + h 1 (childIntFstIdx2D nSide 1 sk.2)
      | 1 => h 1 (childIntSndIdx2D nSide 1 sk.2) + h 2 (childIntFstIdx2D nSide 2 sk.2)
      | 2 => h 2 (childIntSndIdx2D nSide 2 sk.2) + h 3 (childIntFstIdx2D nSide 3 sk.2)
      | _ => h 3 (childIntSndIdx2D nSide 3 sk.2) + h 0 (childIntSndIdx2D nSide 0 sk.2) := rfl

/-- Exterior-to-interior coupling matrix `C` (`eq:2D_DtN_C`). -/
def dtn2DMergeC (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeIntIdx2D nSide) (MergeExtIdx2D nSide) 𝕜 :=
  Matrix.of fun r c ↦
    match r.1.val, c.1.val with
    | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
    | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
    | 1, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
    | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
    | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
    | 2, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
    | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
    | 3, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
    | _, _ => 0
theorem dtn2DMergeC_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    dtn2DMergeC T = Matrix.of fun r c ↦
      match r.1.val, c.1.val with
      | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 1, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 2, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | 3, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl
@[simp, grind =] theorem dtn2DMergeC_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r : MergeIntIdx2D nSide) (c : MergeExtIdx2D nSide) :
    dtn2DMergeC T r c =
      match r.1.val, c.1.val with
      | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 1, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 2, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | 3, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl

/-- Interior-to-interior flux-sum matrix `D` (`eq:2D_DtN_D`). -/
def dtn2DMergeD (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeIntIdx2D nSide) (MergeIntIdx2D nSide) 𝕜 :=
  Matrix.of fun r c ↦ match r.1.val, c.1.val with
    | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2) +
        T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
    | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
    | 0, 3 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
    | 1, 0 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
    | 1, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2) +
        T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
    | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
    | 2, 1 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
    | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2) +
        T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
    | 2, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
    | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
    | 3, 2 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
    | 3, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2) +
        T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
    | _, _ => 0
theorem dtn2DMergeD_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    dtn2DMergeD T = Matrix.of fun r c ↦ match r.1.val, c.1.val with
      | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2) +
          T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 0, 3 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 0 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 1, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2) +
          T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 2, 1 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2) +
          T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 2, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 3, 2 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2) +
          T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | _, _ => 0 := rfl
@[simp, grind =] theorem dtn2DMergeD_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r c : MergeIntIdx2D nSide) :
    dtn2DMergeD T r c = match r.1.val, c.1.val with
      | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2) +
          T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 0, 3 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 0 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 1, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2) +
          T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 2, 1 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2) +
          T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 2, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 3, 2 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2) +
          T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | _, _ => 0 := rfl

private lemma childDtN_mulVec_decomp
    (T : Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (c : Fin 4) (gE : Fin (2 * nSide) → 𝕜) (g1 g2 : Fin nSide → 𝕜)
    (r : PanelIdx2D nSide) :
    (T *ᵥ (Sum.elim gE (Sum.elim g1 g2) ∘ (childBdryEquiv2D nSide c).symm)) r =
      (∑ j : Fin (2 * nSide), T r (childExtIdx2D nSide c j) * gE j) +
        (∑ k : Fin nSide, T r (childIntFstIdx2D nSide c k) * g1 k) +
        (∑ k : Fin nSide, T r (childIntSndIdx2D nSide c k) * g2 k) := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [← Equiv.sum_comp (childBdryEquiv2D nSide c)]
  simp_rw [(childBdryEquiv2D nSide c).symm_apply_apply]
  simp only [childBdryEquiv2D_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]

/-- **2D DtN Interface Continuity & Flux Conservation Equivalence (`eq:2D_DtN_merge_1`--
`eq:2D_DtN_merge_2`)**:
Given child DtN relations `u c = T c *ᵥ dtn2DChildG gExt gInt c + h c`, the exterior Neumann output
`uExt (c, j) = u c (childExtIdx2D nSide c j)` and zero-sum outward normal flux equations across
interfaces `5, 6, 7, 8` hold if and only if
`A *ᵥ gExt + B *ᵥ gInt = uExt - hExt ∧ C *ᵥ gExt + D *ᵥ gInt = -hInt`. -/
theorem dtn2DMerge_constraints_iff
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (h u : Fin 4 → PanelIdx2D nSide → 𝕜)
    (gExt uExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeIntIdx2D nSide → 𝕜)
    (hchild : ∀ c : Fin 4, u c = T c *ᵥ dtn2DChildG gExt gInt c + h c) :
    ((∀ (c : Fin 4) (j : Fin (2 * nSide)), uExt (c, j) = u c (childExtIdx2D nSide c j)) ∧
      (∀ k : Fin nSide, u 0 (childIntFstIdx2D nSide 0 k) + u 1 (childIntFstIdx2D nSide 1 k) = 0) ∧
      (∀ k : Fin nSide, u 1 (childIntSndIdx2D nSide 1 k) + u 2 (childIntFstIdx2D nSide 2 k) = 0) ∧
      (∀ k : Fin nSide, u 2 (childIntSndIdx2D nSide 2 k) + u 3 (childIntFstIdx2D nSide 3 k) = 0) ∧
      (∀ k : Fin nSide, u 3 (childIntSndIdx2D nSide 3 k) + u 0 (childIntSndIdx2D nSide 0 k) = 0)) ↔
    (dtn2DMergeA T *ᵥ gExt + dtn2DMergeB T *ᵥ gInt = uExt - dtn2DMergeHExt h ∧
      dtn2DMergeC T *ᵥ gExt + dtn2DMergeD T *ᵥ gInt = -dtn2DMergeHInt h) := by
  have hf4 : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hExtExpand : ∀ (c : Fin 4) (j : Fin (2 * nSide)),
      (dtn2DMergeA T *ᵥ gExt + dtn2DMergeB T *ᵥ gInt) (c, j) + dtn2DMergeHExt h (c, j) =
        u c (childExtIdx2D nSide c j) := by
    intro c j
    have hv3 : (3 : Fin 4).val = 3 := rfl
    rcases hf4 c with rfl | rfl | rfl | rfl
    · change (dtn2DMergeA T *ᵥ gExt) _ + (dtn2DMergeB T *ᵥ gInt) _ + dtn2DMergeHExt h _ = _
      rw [hchild, Pi.add_apply, dtn2DChildG_def, childDtN_mulVec_decomp]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        dtn2DMergeA_apply, dtn2DMergeB_apply, dtn2DMergeHExt_apply, childFstSec2D_apply,
        childSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, ↓reduceIte,
        Fin.reduceEq, zero_mul, Finset.sum_const_zero]
      ring
    · change (dtn2DMergeA T *ᵥ gExt) _ + (dtn2DMergeB T *ᵥ gInt) _ + dtn2DMergeHExt h _ = _
      rw [hchild, Pi.add_apply, dtn2DChildG_def, childDtN_mulVec_decomp]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        dtn2DMergeA_apply, dtn2DMergeB_apply, dtn2DMergeHExt_apply, childFstSec2D_apply,
        childSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, ↓reduceIte,
        Fin.reduceEq, zero_mul, Finset.sum_const_zero]
      ring
    · change (dtn2DMergeA T *ᵥ gExt) _ + (dtn2DMergeB T *ᵥ gInt) _ + dtn2DMergeHExt h _ = _
      rw [hchild, Pi.add_apply, dtn2DChildG_def, childDtN_mulVec_decomp]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        dtn2DMergeA_apply, dtn2DMergeB_apply, dtn2DMergeHExt_apply, childFstSec2D_apply,
        childSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, ↓reduceIte,
        Fin.reduceEq, zero_mul, Finset.sum_const_zero]
      ring
    · change (dtn2DMergeA T *ᵥ gExt) _ + (dtn2DMergeB T *ᵥ gInt) _ + dtn2DMergeHExt h _ = _
      rw [hchild, Pi.add_apply, dtn2DChildG_def, childDtN_mulVec_decomp]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        dtn2DMergeA_apply, dtn2DMergeB_apply, dtn2DMergeHExt_apply, childFstSec2D_apply,
        childSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, ↓reduceIte,
        Fin.reduceEq, zero_mul, Finset.sum_const_zero]
      ring
  have hInt0 : ∀ k : Fin nSide,
      (dtn2DMergeC T *ᵥ gExt + dtn2DMergeD T *ᵥ gInt) (0, k) + dtn2DMergeHInt h (0, k) =
        u 0 (childIntFstIdx2D nSide 0 k) + u 1 (childIntFstIdx2D nSide 1 k) := fun k ↦ by
    change (dtn2DMergeC T *ᵥ gExt) _ + (dtn2DMergeD T *ᵥ gInt) _ + dtn2DMergeHInt h _ = _
    rw [hchild 0, hchild 1, Pi.add_apply, Pi.add_apply, dtn2DChildG_def, dtn2DChildG_def,
      childDtN_mulVec_decomp, childDtN_mulVec_decomp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      dtn2DMergeC_apply, dtn2DMergeD_apply, dtn2DMergeHInt_apply, childFstSec2D_apply,
      childSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      show (3 : Fin 4).val = 3 from rfl, zero_mul, Finset.sum_const_zero, add_mul,
      Finset.sum_add_distrib]
    ring
  have hInt1 : ∀ k : Fin nSide,
      (dtn2DMergeC T *ᵥ gExt + dtn2DMergeD T *ᵥ gInt) (1, k) + dtn2DMergeHInt h (1, k) =
        u 1 (childIntSndIdx2D nSide 1 k) + u 2 (childIntFstIdx2D nSide 2 k) := fun k ↦ by
    change (dtn2DMergeC T *ᵥ gExt) _ + (dtn2DMergeD T *ᵥ gInt) _ + dtn2DMergeHInt h _ = _
    rw [hchild 1, hchild 2, Pi.add_apply, Pi.add_apply, dtn2DChildG_def, dtn2DChildG_def,
      childDtN_mulVec_decomp, childDtN_mulVec_decomp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      dtn2DMergeC_apply, dtn2DMergeD_apply, dtn2DMergeHInt_apply, childFstSec2D_apply,
      childSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      zero_mul, Finset.sum_const_zero, add_mul, Finset.sum_add_distrib]
    ring
  have hInt2 : ∀ k : Fin nSide,
      (dtn2DMergeC T *ᵥ gExt + dtn2DMergeD T *ᵥ gInt) (2, k) + dtn2DMergeHInt h (2, k) =
        u 2 (childIntSndIdx2D nSide 2 k) + u 3 (childIntFstIdx2D nSide 3 k) := fun k ↦ by
    change (dtn2DMergeC T *ᵥ gExt) _ + (dtn2DMergeD T *ᵥ gInt) _ + dtn2DMergeHInt h _ = _
    rw [hchild 2, hchild 3, Pi.add_apply, Pi.add_apply, dtn2DChildG_def, dtn2DChildG_def,
      childDtN_mulVec_decomp, childDtN_mulVec_decomp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      dtn2DMergeC_apply, dtn2DMergeD_apply, dtn2DMergeHInt_apply, childFstSec2D_apply,
      childSndSec2D_apply, Fin.isValue, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, zero_mul, Finset.sum_const_zero, add_mul,
      Finset.sum_add_distrib]
    ring
  have hInt3 : ∀ k : Fin nSide,
      (dtn2DMergeC T *ᵥ gExt + dtn2DMergeD T *ᵥ gInt) (3, k) + dtn2DMergeHInt h (3, k) =
        u 3 (childIntSndIdx2D nSide 3 k) + u 0 (childIntSndIdx2D nSide 0 k) := fun k ↦ by
    change (dtn2DMergeC T *ᵥ gExt) _ + (dtn2DMergeD T *ᵥ gInt) _ + dtn2DMergeHInt h _ = _
    rw [hchild 3, hchild 0, Pi.add_apply, Pi.add_apply, dtn2DChildG_def, dtn2DChildG_def,
      childDtN_mulVec_decomp, childDtN_mulVec_decomp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      dtn2DMergeC_apply, dtn2DMergeD_apply, dtn2DMergeHInt_apply, childFstSec2D_apply,
      childSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, zero_mul, Finset.sum_const_zero, add_mul,
      Finset.sum_add_distrib]
    ring
  constructor
  · rintro ⟨huE, h5, h6, h7, h8⟩
    refine ⟨?_, ?_⟩
    · ext ⟨c, j⟩
      have he := hExtExpand c j
      rw [← huE c j] at he
      simp only [Pi.sub_apply]
      linear_combination he
    · ext ⟨s, k⟩
      simp only [Pi.neg_apply]
      rcases hf4 s with rfl | rfl | rfl | rfl
      · have hi := hInt0 k; rw [h5 k] at hi; linear_combination hi
      · have hi := hInt1 k; rw [h6 k] at hi; linear_combination hi
      · have hi := hInt2 k; rw [h7 k] at hi; linear_combination hi
      · have hi := hInt3 k; rw [h8 k] at hi; linear_combination hi
  · rintro ⟨hSysE, hSysI⟩
    refine ⟨fun c j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · have he := hExtExpand c j
      have hs := congrFun hSysE (c, j)
      simp only [Pi.sub_apply] at hs
      linear_combination he - hs
    · have hi := hInt0 k; have hs := congrFun hSysI (0, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hInt1 k; have hs := congrFun hSysI (1, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hInt2 k; have hs := congrFun hSysI (2, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hInt3 k; have hs := congrFun hSysI (3, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi

/-- **2D DtN Schur-Complement Merge Theorem (`eq:2D_DtN_merge_1`--`eq:2D_DtN_merge_2` +
`eq:merge_outputs_1`--`eq:merge_outputs_2`)**:
When `IsUnit (dtn2DMergeD T)`, exterior evaluation and zero-sum normal flux conservation across the
four interior quadtree interfaces are equivalent to the merged parent DtN relation and interior
propagation formula. -/
theorem dtn2DMerge_iff_schurOutputs
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (hD : IsUnit (dtn2DMergeD T))
    (h u : Fin 4 → PanelIdx2D nSide → 𝕜)
    (gExt uExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeIntIdx2D nSide → 𝕜)
    (hchild : ∀ c : Fin 4, u c = T c *ᵥ dtn2DChildG gExt gInt c + h c) :
    ((∀ (c : Fin 4) (j : Fin (2 * nSide)), uExt (c, j) = u c (childExtIdx2D nSide c j)) ∧
      (∀ k : Fin nSide, u 0 (childIntFstIdx2D nSide 0 k) + u 1 (childIntFstIdx2D nSide 1 k) = 0) ∧
      (∀ k : Fin nSide, u 1 (childIntSndIdx2D nSide 1 k) + u 2 (childIntFstIdx2D nSide 2 k) = 0) ∧
      (∀ k : Fin nSide, u 2 (childIntSndIdx2D nSide 2 k) + u 3 (childIntFstIdx2D nSide 3 k) = 0) ∧
      (∀ k : Fin nSide, u 3 (childIntSndIdx2D nSide 3 k) + u 0 (childIntSndIdx2D nSide 0 k) = 0)) ↔
    (uExt = mergeT (dtn2DMergeA T) (dtn2DMergeB T) (dtn2DMergeC T) (dtn2DMergeD T) *ᵥ gExt +
        mergeH (dtn2DMergeB T) (dtn2DMergeD T) (dtn2DMergeHExt h) (dtn2DMergeHInt h) ∧
      gInt = mergeS (dtn2DMergeC T) (dtn2DMergeD T) *ᵥ gExt +
        mergeGTilde (dtn2DMergeD T) (dtn2DMergeHInt h)) :=
  (dtn2DMerge_constraints_iff T h u gExt uExt gInt hchild).trans
    (mergeSystem_iff_schurOutputs (dtn2DMergeA T) (dtn2DMergeB T) (dtn2DMergeC T) (dtn2DMergeD T)
      hD (dtn2DMergeHExt h) (dtn2DMergeHInt h) gExt uExt gInt)

/-- Symmetry of `dtn2DMergeA` when every child DtN matrix is symmetric. -/
theorem isSymm_dtn2DMergeA {T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜}
    (hT : ∀ c, (T c).IsSymm) : (dtn2DMergeA T).IsSymm := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp only [Matrix.transpose_apply, dtn2DMergeA_apply]
  by_cases hrc : c = r
  · subst hrc; simp only [↓reduceIte]; exact Matrix.IsSymm.apply (hT c) _ _
  · simp only [hrc, Ne.symm hrc, ↓reduceIte]

/-- Symmetry of `dtn2DMergeD` when every child DtN matrix is symmetric. -/
theorem isSymm_dtn2DMergeD {T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜}
    (hT : ∀ c, (T c).IsSymm) : (dtn2DMergeD T).IsSymm := by
  ext ⟨⟨r, hr⟩, i⟩ ⟨⟨c, hc⟩, j⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.transpose_apply, dtn2DMergeD_apply] <;>
    first
    | rw [Matrix.IsSymm.apply (hT 0), Matrix.IsSymm.apply (hT 1)]
    | rw [Matrix.IsSymm.apply (hT 1), Matrix.IsSymm.apply (hT 2)]
    | rw [Matrix.IsSymm.apply (hT 2), Matrix.IsSymm.apply (hT 3)]
    | rw [Matrix.IsSymm.apply (hT 3), Matrix.IsSymm.apply (hT 0)]
    | rw [Matrix.IsSymm.apply (hT 0)]
    | rw [Matrix.IsSymm.apply (hT 1)]
    | rw [Matrix.IsSymm.apply (hT 2)]
    | rw [Matrix.IsSymm.apply (hT 3)]

/-- Transpose duality `dtn2DMergeC T = (dtn2DMergeB T)ᵀ` for symmetric child DtN matrices. -/
theorem dtn2DMergeC_eq_transpose_dtn2DMergeB
    {T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜}
    (hT : ∀ c, (T c).IsSymm) : dtn2DMergeC T = (dtn2DMergeB T)ᵀ := by
  ext ⟨⟨r, hr⟩, i⟩ ⟨⟨c, hc⟩, j⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.transpose_apply, dtn2DMergeC_apply, dtn2DMergeB_apply] <;>
    first
    | exact Matrix.IsSymm.apply (hT 0) _ _
    | exact Matrix.IsSymm.apply (hT 1) _ _
    | exact Matrix.IsSymm.apply (hT 2) _ _
    | exact Matrix.IsSymm.apply (hT 3) _ _

/-- **2D DtN Symmetry Preservation Theorem**:
If each child DtN matrix `T c` is symmetric, then `dtn2DMergeA T` and `dtn2DMergeD T` are
symmetric, `dtn2DMergeC T = (dtn2DMergeB T)ᵀ`, and the merged parent DtN matrix is symmetric. -/
theorem isSymm_dtn2DMerge_mergeT {T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜}
    (hT : ∀ c, (T c).IsSymm) :
    (dtn2DMergeA T).IsSymm ∧ (dtn2DMergeD T).IsSymm ∧
      dtn2DMergeC T = (dtn2DMergeB T)ᵀ ∧
      (mergeT (dtn2DMergeA T) (dtn2DMergeB T) (dtn2DMergeC T) (dtn2DMergeD T)).IsSymm :=
  ⟨isSymm_dtn2DMergeA hT, isSymm_dtn2DMergeD hT, dtn2DMergeC_eq_transpose_dtn2DMergeB hT,
    isSymm_mergeT (isSymm_dtn2DMergeA hT) (isSymm_dtn2DMergeD hT)
      (dtn2DMergeC_eq_transpose_dtn2DMergeB hT)⟩

end DtN2DMerge

/-! #### Concrete `p = 3, q = 1` 2D Leaf Poisson DtN Merge Non-Vacuity Witness -/

/-- Leaf-level `p = 3, q = 1` 2D Poisson DtN matrix on `[-1, 1]^2` indexed by `PanelIdx2D 1`. -/
noncomputable def poisson2DLeafDtN : Matrix (PanelIdx2D 1) (PanelIdx2D 1) ℝ :=
  (dtnLocalT (splitEquiv2D (p := 3) (by omega)) (laplacian2D 3)
    (dtnInterpP2D 3 1) (dtnDiffQ2D 3 1)).submatrix (sidePanelEquiv2D 1) (sidePanelEquiv2D 1)
theorem poisson2DLeafDtN_def :
    poisson2DLeafDtN =
      (dtnLocalT (splitEquiv2D (p := 3) (by omega)) (laplacian2D 3)
        (dtnInterpP2D 3 1) (dtnDiffQ2D 3 1)).submatrix (sidePanelEquiv2D 1)
        (sidePanelEquiv2D 1) := rfl
@[simp, grind =] theorem poisson2DLeafDtN_apply (r c : PanelIdx2D 1) :
    poisson2DLeafDtN r c =
      dtnLocalT (splitEquiv2D (p := 3) (by omega)) (laplacian2D 3)
        (dtnInterpP2D 3 1) (dtnDiffQ2D 3 1) (sidePanelEquiv2D 1 r) (sidePanelEquiv2D 1 c) := rfl

private lemma cglDiff1D_three_all :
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

private lemma cglToGl1D_three_one :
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

private lemma glToCgl1D_three_one (i : Fin 3) : glToCgl1D 3 1 i 0 = 1 := by
  have h := congrFun (glToCgl1D_mulVec_one 3 (q := 1) (by omega)) i
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  simpa only [Matrix.mulVec, dotProduct, mul_one, huniv, Finset.sum_singleton] using h

/-- Explicit symmetric `4 × 4` evaluation of the `p = 3, q = 1` 2D Poisson leaf DtN matrix
`poisson2DLeafDtN`: diagonal `1`, adjacent-side coupling `-1 / 2`, opposite-side coupling `0`. -/
theorem poisson2DLeafDtN_eq :
    ∀ r c : PanelIdx2D 1,
      poisson2DLeafDtN r c =
        (!![(1 : ℝ), -1 / 2, 0, -1 / 2;
            -1 / 2, 1, -1 / 2, 0;
            0, -1 / 2, 1, -1 / 2;
            -1 / 2, 0, -1 / 2, 1] : Matrix (Fin 4) (Fin 4) ℝ) r.1 c.1 := by
  obtain ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩ := cglDiff1D_three_all
  obtain ⟨hq0, hq1, hq2⟩ := cglToGl1D_three_one
  set e := splitEquiv2D (p := 3) (by omega)
  have hsp : ∀ s : Fin 4, sidePanelEquiv2D 1 (s, 0) = ⟨s.val, by omega⟩ := fun s ↦ by
    fin_cases s <;> decide
  have hsp_symm : ∀ s : Fin (4 * 1), (sidePanelEquiv2D 1).symm s = (⟨s.val, s.isLt⟩, 0) :=
    fun s ↦ by
      apply (sidePanelEquiv2D 1).injective
      rw [Equiv.apply_symm_apply, hsp]
  have huniv4 : (Finset.univ : Finset (Fin (4 * 1))) = {0, 1, 2, 3} := by decide
  have hmk4 : ∀ (s : Fin (4 * 1)) (t : Fin 4),
      ((⟨s.val, s.isLt⟩ : Fin 4) = t) ↔ (s.val = t.val) := fun _ _ ↦ Fin.ext_iff
  have hmulVec : ∀ g : Fin (4 * 1) → ℝ,
      dtnLocalT e (laplacian2D 3) (dtnInterpP2D 3 1) (dtnDiffQ2D 3 1) *ᵥ g =
        ![g 0 - 1 / 2 * g 1 - 1 / 2 * g 3,
          -1 / 2 * g 0 + g 1 - 1 / 2 * g 2,
          -1 / 2 * g 1 + g 2 - 1 / 2 * g 3,
          -1 / 2 * g 0 - 1 / 2 * g 2 + g 3] := by
    intro g
    set u := dtnLocalY e (laplacian2D 3) (dtnInterpP2D 3 1) *ᵥ g
    have hv0 : dtnLocalV e (laplacian2D 3) (0 : Fin ((3 - 2) ^ 2) → ℝ) = 0 := by
      ext r; simp only [dtnLocalV_apply, Matrix.mulVec_zero, Pi.zero_apply]
      cases e.symm r <;> rfl
    have hbdry : u ∘ (bdryIdx2D 3) = dtnInterpP2D 3 1 *ᵥ g := by
      have hb := dtnLocalSolve_boundary_eq e (laplacian2D 3) (dtnInterpP2D 3 1) g 0
      rw [hv0, add_zero] at hb; exact hb
    have hb_idx : bdryIdx2D 3 1 = gridEquiv2D 3 (1, 0) ∧ bdryIdx2D 3 3 = gridEquiv2D 3 (2, 1) ∧
        bdryIdx2D 3 5 = gridEquiv2D 3 (1, 2) ∧ bdryIdx2D 3 7 = gridEquiv2D 3 (0, 1) := by decide
    have hbs : bdrySplit2D (p := 3) 1 = (0, 1) ∧ bdrySplit2D (p := 3) 3 = (1, 1) ∧
        bdrySplit2D (p := 3) 5 = (2, 1) ∧ bdrySplit2D (p := 3) 7 = (3, 1) := by decide
    have hmid : u (gridEquiv2D 3 (1, 0)) = g 0 ∧ u (gridEquiv2D 3 (2, 1)) = g 1 ∧
        u (gridEquiv2D 3 (1, 2)) = g 2 ∧ u (gridEquiv2D 3 (0, 1)) = g 3 := by
      have hb1 := congrFun hbdry 1; have hb3 := congrFun hbdry 3
      have hb5 := congrFun hbdry 5; have hb7 := congrFun hbdry 7
      rw [Function.comp_apply, hb_idx.1] at hb1
      rw [Function.comp_apply, hb_idx.2.1] at hb3
      rw [Function.comp_apply, hb_idx.2.2.1] at hb5
      rw [Function.comp_apply, hb_idx.2.2.2] at hb7
      simp only [Matrix.mulVec, dotProduct, huniv4, dtnInterpP2D_apply, hbs.1, hbs.2.1,
        hbs.2.2.1, hbs.2.2.2, hsp_symm, glToCgl1D_three_one, hmk4, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, one_ne_zero,
        ↓reduceIte] at hb1 hb3 hb5 hb7
      norm_num [Finset.sum_insert, Finset.sum_singleton] at hb1 hb3 hb5 hb7
      exact ⟨hb1, hb3, hb5, hb7⟩
    obtain ⟨hu10, hu21, hu12, hu01⟩ := hmid
    have hcol : ((laplacian2D 3).submatrix (e ∘ Sum.inr) id *ᵥ u) 0 = 0 := by
      have hc := dtnLocalSolve_collocation_eq e (laplacian2D 3)
        poisson2D_three_interior_submatrix.2 (dtnInterpP2D 3 1) g 0
      rw [hv0, add_zero] at hc; exact congrFun hc 0
    have hint0 : (e ∘ Sum.inr) 0 = gridEquiv2D 3 (1, 1) := by
      change intIdx2D 3 0 = gridEquiv2D 3 (1, 1); simp [intIdx2D_apply]
    have h1ne : ∀ (a b : Fin 3), a ≠ b → (1 : Matrix (Fin 3) (Fin 3) ℝ) a b = 0 :=
      fun _ _ h ↦ Matrix.one_apply_ne h
    have hdcgl : ∀ a b : Fin 3, cglDiff1D 3 a b =
        (!![(-3 / 2 : ℝ), 2, -1 / 2; -1 / 2, 0, 1 / 2; 1 / 2, -2, 3 / 2] :
          Matrix (Fin 3) (Fin 3) ℝ) a b := by
      have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      intro a b
      rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl
      · exact hd00
      · exact hd01
      · exact hd02
      · exact hd10
      · exact hd11
      · exact hd12
      · exact hd20
      · exact hd21
      · exact hd22
    have hlap11 : ∀ i j : Fin 3,
        laplacian2D 3 (gridEquiv2D 3 (1, 1)) (gridEquiv2D 3 (i, j)) =
          if i = 1 ∧ j = 1 then (-4 : ℝ) else if i = 1 ∨ j = 1 then 1 else 0 := by
      have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      intro i j
      rw [laplacian2D_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Equiv.sum_comp (gridEquiv2D 3), ← Equiv.sum_comp (gridEquiv2D 3)]
      simp only [diffX2D_apply, diffY2D_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.isValue, hdcgl]
      rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl <;>
        norm_num [Matrix.one_apply]
    have hu11 : u (gridEquiv2D 3 (1, 1)) = (g 0 + g 1 + g 2 + g 3) / 4 := by
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (gridEquiv2D 3)] at hcol
      simp only [Matrix.submatrix_apply, hint0, id_eq, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.isValue, hlap11, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, ↓reduceIte, hu10, hu21, hu12, hu01] at hcol
      linarith
    have hT : dtnLocalT e (laplacian2D 3) (dtnInterpP2D 3 1) (dtnDiffQ2D 3 1) *ᵥ g =
        itiInterpQ2D 3 1 *ᵥ (normalMat2D 3 *ᵥ u) := by
      rw [dtnLocalT_def, dtnDiffQ2D_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [hT]
    have hQ : ∀ r : Fin (4 * 1), (itiInterpQ2D 3 1 *ᵥ (normalMat2D 3 *ᵥ u)) r =
        dotProduct (sideNormal2D 3 ⟨r.val, r.isLt⟩ 1) u := by
      intro r
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (sidePanelEquiv2D 3)]
      simp only [itiInterpQ2D_apply, Equiv.symm_apply_apply, hsp_symm,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, hq0, hq1, hq2, ite_self, ite_mul,
        zero_mul, one_mul, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      rw [normalMat2D_apply, Equiv.symm_apply_apply]
    have hf41 : ∀ r : Fin (4 * 1), r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
    ext r
    have hrev1 : (1 : Fin 3).rev = 1 := by decide
    rcases hf41 r with rfl | rfl | rfl | rfl
    · rw [hQ, dotProduct, ← Equiv.sum_comp (gridEquiv2D 3)]
      simp only [sideNormal2D_apply, sideGridIdx2D_apply, diffY2D_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Matrix.one_apply_eq,
        h1ne 1 0 (by decide), h1ne 1 2 (by decide), hd00, hd01, hd02, hu10, hu12, hu11]
      change _ = g 0 - 1 / 2 * g 1 - 1 / 2 * g 3
      ring
    · rw [hQ, dotProduct, ← Equiv.sum_comp (gridEquiv2D 3)]
      simp only [sideNormal2D_apply, sideGridIdx2D_apply, diffX2D_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, Nat.reduceSub,
        show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, Matrix.one_apply_eq,
        h1ne 1 0 (by decide), h1ne 1 2 (by decide), hd20, hd21, hd22, hu01, hu21, hu11]
      change _ = -1 / 2 * g 0 + g 1 - 1 / 2 * g 2
      ring
    · rw [hQ, dotProduct, ← Equiv.sum_comp (gridEquiv2D 3)]
      simp only [sideNormal2D_apply, sideGridIdx2D_apply, diffY2D_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, hrev1, Nat.reduceSub,
        show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, Matrix.one_apply_eq,
        h1ne 1 0 (by decide), h1ne 1 2 (by decide), hd20, hd21, hd22, hu10, hu12, hu11]
      change _ = -1 / 2 * g 1 + g 2 - 1 / 2 * g 3
      ring
    · rw [hQ, dotProduct, ← Equiv.sum_comp (gridEquiv2D 3)]
      simp only [sideNormal2D_apply, sideGridIdx2D_apply, diffX2D_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, hrev1,
        Matrix.one_apply_eq, h1ne 1 0 (by decide), h1ne 1 2 (by decide), hd00, hd01, hd02,
        hu01, hu21, hu11]
      change _ = -1 / 2 * g 0 - 1 / 2 * g 2 + g 3
      ring
  intro ⟨r, k⟩ ⟨c, l⟩
  have hk : k = 0 := Subsingleton.elim k 0
  have hl : l = 0 := Subsingleton.elim l 0
  subst hk hl
  rw [poisson2DLeafDtN_apply, hsp r, hsp c]
  have hcol := congrFun (hmulVec (Pi.single ⟨c.val, by omega⟩ 1)) ⟨r.val, by omega⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
  change dtnLocalT e (laplacian2D 3) (dtnInterpP2D 3 1) (dtnDiffQ2D 3 1)
    ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = _
  rw [hcol]
  fin_cases r <;> fin_cases c <;> simp <;> norm_num

/-- **End-to-End 2D Leaf Poisson Quadtree Merge Non-Vacuity Theorem**:
On four `p = 3, q = 1` 2D Poisson leaf DtN matrices (`poisson2DLeafDtN`), the leaf DtN matrix is
symmetric, the assembled `4 × 4` interior interface matrix `dtn2DMergeD (fun _ ↦ poisson2DLeafDtN)`
is invertible (`IsUnit`, with determinant `12 ≠ 0`), and the merged parent DtN matrix is
symmetric. -/
theorem poisson2D_three_dtn2DMergeD_isUnit :
    poisson2DLeafDtN.IsSymm ∧
      IsUnit (dtn2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafDtN)) ∧
      (mergeT (dtn2DMergeA (fun _ : Fin 4 ↦ poisson2DLeafDtN))
        (dtn2DMergeB (fun _ : Fin 4 ↦ poisson2DLeafDtN))
        (dtn2DMergeC (fun _ : Fin 4 ↦ poisson2DLeafDtN))
        (dtn2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafDtN))).IsSymm := by
  have hsymm : poisson2DLeafDtN.IsSymm := by
    ext ⟨r, k⟩ ⟨c, l⟩
    rw [Matrix.transpose_apply, poisson2DLeafDtN_eq, poisson2DLeafDtN_eq]
    fin_cases r <;> fin_cases c <;> norm_num
  have hD_entry : ∀ r c : MergeIntIdx2D 1,
      dtn2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafDtN) r c =
        (!![(2 : ℝ), -1 / 2, 0, -1 / 2;
            -1 / 2, 2, -1 / 2, 0;
            0, -1 / 2, 2, -1 / 2;
            -1 / 2, 0, -1 / 2, 2] : Matrix (Fin 4) (Fin 4) ℝ) r.1 c.1 := by
    intro ⟨r, k⟩ ⟨c, l⟩
    have hk : k = 0 := Subsingleton.elim k 0
    have hl : l = 0 := Subsingleton.elim l 0
    subst hk hl
    fin_cases r <;> fin_cases c <;>
      simp only [dtn2DMergeD_apply, childIntFstIdx2D_apply, childIntSndIdx2D_apply,
        poisson2DLeafDtN_eq] <;> norm_num
  have hunit : IsUnit (dtn2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafDtN)) := by
    let Dinv : Matrix (MergeIntIdx2D 1) (MergeIntIdx2D 1) ℝ :=
      Matrix.of fun r c ↦
        (!![(7 / 12 : ℝ), 1 / 6, 1 / 12, 1 / 6;
            1 / 6, 7 / 12, 1 / 6, 1 / 12;
            1 / 12, 1 / 6, 7 / 12, 1 / 6;
            1 / 6, 1 / 12, 1 / 6, 7 / 12] : Matrix (Fin 4) (Fin 4) ℝ) r.1 c.1
    rw [isUnit_iff_exists]
    refine ⟨Dinv, ?_, ?_⟩
    · ext ⟨r, k⟩ ⟨c, l⟩
      have hk : k = 0 := Subsingleton.elim k 0
      have hl : l = 0 := Subsingleton.elim l 0
      subst hk hl
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four,
        hD_entry, Dinv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
      fin_cases r <;> fin_cases c <;> norm_num
    · ext ⟨r, k⟩ ⟨c, l⟩
      have hk : k = 0 := Subsingleton.elim k 0
      have hl : l = 0 := Subsingleton.elim l 0
      subst hk hl
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four,
        hD_entry, Dinv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
      fin_cases r <;> fin_cases c <;> norm_num
  exact ⟨hsymm, hunit, (isSymm_dtn2DMerge_mergeT fun _ ↦ hsymm).2.2.2⟩

end Papers.arxiv_2503_17535
