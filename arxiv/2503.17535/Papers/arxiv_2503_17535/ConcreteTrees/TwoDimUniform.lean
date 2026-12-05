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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2503_17535.HierarchicalMerge
public import Papers.arxiv_2503_17535.HierarchicalMerge.ItI2D
public import Papers.arxiv_2503_17535.Recomputation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Multi-Level Two-Dimensional DtN and ItI HPS Solver Trees

Concrete multi-level 2D Hierarchical Poincaré--Steklov (HPS) solver trees instantiated on the
`p = 3, q = 1` (and `η = 1` for ItI) 2D Poisson operators from `arXiv:2503.17535`:

* **Exterior boundary alignment**: `mergeExtEquiv2D` aligning `MergeExtIdx2D nSide` with
  `PanelIdx2D (2 * nSide)`, and physical subpanel coordinate coincidence
  `panelPoint2D_mergeExtEquiv2D` (with `nSide = 1` midpoint corollary).
* **Concrete 2D merge operators**: `dtn2DMergeOp` and `iti2DMergeOp` as `HPSMergeOperator`
  instances, with `isFluxConsistent_dtn2DMergeOp` and `isFluxConsistent_iti2DMergeOp` deduced
  from `dtn2DMerge_constraints_iff` and `iti2DMerge_constraints_iff`.
* **Concrete 1-level (`4`-leaf) and 2-level (`16`-leaf) 2D Poisson DtN & ItI trees**:
  `poisson2DLeafDtNProb`, `poisson2DLeafItIProb`, `uniform2DDtNTreeLevel1`,
  `uniform2DDtNTreeLevel2`, `uniform2DItITreeLevel1`, and `uniform2DItITreeLevel2`, together with
  well-posedness (`Matrix.IsStrictlyRowDiagDominant.isUnit` on `8 × 8` level-2 DtN `D` and exact
  `ℤ[i]` Schur-complement inversion on `8 × 8` `iti2DSchurW`), global exactness, and batched leaf
  and subtree recomputation equivalences (`subtreeCutAtTopDepth 1`).

## Source correspondence

* `appendix_2D_DtN.tex` (Appendix A.1–A.2).
* `appendix_2D_ItI.tex` (Appendix B.1–B.2).
* `hardware_acceleration.tex` (Sections 4.1–4.2).

## Formalization Notes

None (uses the corrected `+` sign in `dtnLocalV` and the exact `iti2DMergeC`/`D`/`HInt` blocks).
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Geometric Exterior Boundary Alignment (`mergeExtEquiv2D`) -/

private lemma finProdFinEquiv_rev_2 (n : ℕ) (b : Fin 2) (k : Fin n) :
    ((finProdFinEquiv (m := 2) (n := n)) (b, k)).rev =
      finProdFinEquiv (m := 2) (n := n) (b.rev, k.rev) := by
  ext
  simp only [Fin.val_rev, finProdFinEquiv, Equiv.coe_fn_mk]
  have hk := k.isLt
  fin_cases b <;> simp <;> omega

/-- Bijection matching the `8 * nSide` child exterior half-sides `MergeExtIdx2D nSide` to the
`4 * (2 * nSide)` parent exterior boundary indices `PanelIdx2D (2 * nSide)`. -/
def mergeExtEquiv2D (nSide : ℕ) : MergeExtIdx2D nSide ≃ PanelIdx2D (2 * nSide) where
  toFun cj :=
    let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm cj.2
    let e2 : Fin 2 × Fin nSide ≃ Fin (2 * nSide) := finProdFinEquiv
    match cj.1.val, bk.1.val with
    | 0, 0 => (0, e2 (0, bk.2)) | 0, _ => (3, e2 (1, bk.2.rev))
    | 1, 0 => (0, e2 (1, bk.2)) | 1, _ => (1, e2 (0, bk.2))
    | 2, 0 => (1, e2 (1, bk.2)) | 2, _ => (2, e2 (0, bk.2.rev))
    | _, 0 => (2, e2 (1, bk.2.rev)) | _, _ => (3, e2 (0, bk.2.rev))
  invFun sm :=
    let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2
    let e2 : Fin 2 × Fin nSide ≃ Fin (2 * nSide) := finProdFinEquiv
    match sm.1.val, bk.1.val with
    | 0, 0 => (0, e2 (0, bk.2)) | 0, _ => (1, e2 (0, bk.2))
    | 1, 0 => (1, e2 (1, bk.2)) | 1, _ => (2, e2 (0, bk.2))
    | 2, 0 => (2, e2 (1, bk.2.rev)) | 2, _ => (3, e2 (0, bk.2.rev))
    | _, 0 => (3, e2 (1, bk.2.rev)) | _, _ => (0, e2 (1, bk.2.rev))
  left_inv cj := by
    rcases cj with ⟨c, j⟩
    rcases (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).surjective j with
      ⟨⟨b, k⟩, rfl⟩
    dsimp only; rw [Equiv.symm_apply_apply]
    fin_cases c <;> fin_cases b <;>
      simp [Equiv.symm_apply_apply, Fin.rev_rev]
  right_inv sm := by
    rcases sm with ⟨s, m⟩
    rcases (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).surjective m with
      ⟨⟨b, k⟩, rfl⟩
    dsimp only; rw [Equiv.symm_apply_apply]
    fin_cases s <;> fin_cases b <;>
      simp [Equiv.symm_apply_apply, Fin.rev_rev]

theorem mergeExtEquiv2D_def (nSide : ℕ) :
    ⇑(mergeExtEquiv2D nSide) = fun cj ↦
      let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm cj.2
      let e2 : Fin 2 × Fin nSide ≃ Fin (2 * nSide) := finProdFinEquiv
      match cj.1.val, bk.1.val with
      | 0, 0 => (0, e2 (0, bk.2)) | 0, _ => (3, e2 (1, bk.2.rev))
      | 1, 0 => (0, e2 (1, bk.2)) | 1, _ => (1, e2 (0, bk.2))
      | 2, 0 => (1, e2 (1, bk.2)) | 2, _ => (2, e2 (0, bk.2.rev))
      | _, 0 => (2, e2 (1, bk.2.rev)) | _, _ => (3, e2 (0, bk.2.rev)) := rfl

@[simp, grind =] theorem mergeExtEquiv2D_apply (nSide : ℕ) (cj : MergeExtIdx2D nSide) :
    mergeExtEquiv2D nSide cj =
      let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm cj.2
      let e2 : Fin 2 × Fin nSide ≃ Fin (2 * nSide) := finProdFinEquiv
      match cj.1.val, bk.1.val with
      | 0, 0 => (0, e2 (0, bk.2)) | 0, _ => (3, e2 (1, bk.2.rev))
      | 1, 0 => (0, e2 (1, bk.2)) | 1, _ => (1, e2 (0, bk.2))
      | 2, 0 => (1, e2 (1, bk.2)) | 2, _ => (2, e2 (0, bk.2.rev))
      | _, 0 => (2, e2 (1, bk.2.rev)) | _, _ => (3, e2 (0, bk.2.rev)) := rfl

@[simp, grind =] theorem mergeExtEquiv2D_symm_apply (nSide : ℕ) (sm : PanelIdx2D (2 * nSide)) :
    (mergeExtEquiv2D nSide).symm sm =
      let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2
      let e2 : Fin 2 × Fin nSide ≃ Fin (2 * nSide) := finProdFinEquiv
      match sm.1.val, bk.1.val with
      | 0, 0 => (0, e2 (0, bk.2)) | 0, _ => (1, e2 (0, bk.2))
      | 1, 0 => (1, e2 (1, bk.2)) | 1, _ => (2, e2 (0, bk.2))
      | 2, 0 => (2, e2 (1, bk.2.rev)) | 2, _ => (3, e2 (0, bk.2.rev))
      | _, 0 => (3, e2 (1, bk.2.rev)) | _, _ => (0, e2 (1, bk.2.rev)) := rfl

/-- Bounding sub-rectangle `((x_lo, x_hi), (y_lo, y_hi))` of 2D quadtree child `c : Fin 4` within
`[x₀, x₁] × [y₀, y₁]` split at midpoints `(x₀ + x₁) / 2` and `(y₀ + y₁) / 2`. -/
noncomputable def quadChildBounds2D (x₀ x₁ y₀ y₁ : ℝ) (c : Fin 4) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let xₘ := (x₀ + x₁) / 2; let yₘ := (y₀ + y₁) / 2
  match c.val with
  | 0 => ((x₀, xₘ), (y₀, yₘ)) | 1 => ((xₘ, x₁), (y₀, yₘ))
  | 2 => ((xₘ, x₁), (yₘ, y₁)) | _ => ((x₀, xₘ), (yₘ, y₁))

theorem quadChildBounds2D_def (x₀ x₁ y₀ y₁ : ℝ) (c : Fin 4) :
    quadChildBounds2D x₀ x₁ y₀ y₁ c =
      let xₘ := (x₀ + x₁) / 2; let yₘ := (y₀ + y₁) / 2
      match c.val with
      | 0 => ((x₀, xₘ), (y₀, yₘ)) | 1 => ((xₘ, x₁), (y₀, yₘ))
      | 2 => ((xₘ, x₁), (yₘ, y₁)) | _ => ((x₀, xₘ), (yₘ, y₁)) := rfl

@[simp, grind =] theorem quadChildBounds2D_apply (x₀ x₁ y₀ y₁ : ℝ) (c : Fin 4) :
    quadChildBounds2D x₀ x₁ y₀ y₁ c =
      let xₘ := (x₀ + x₁) / 2; let yₘ := (y₀ + y₁) / 2
      match c.val with
      | 0 => ((x₀, xₘ), (y₀, yₘ)) | 1 => ((xₘ, x₁), (y₀, yₘ))
      | 2 => ((xₘ, x₁), (yₘ, y₁)) | _ => ((x₀, xₘ), (yₘ, y₁)) := rfl

/-- Physical 2D Gauss--Legendre coordinate on the two-subpanel composite boundary of
`[x₀, x₁] × [y₀, y₁]` split at midpoints `(x₀ + x₁) / 2`, `(y₀ + y₁) / 2`. -/
noncomputable def compositePanelPoint2D (nSide : ℕ) (x₀ x₁ y₀ y₁ : ℝ)
    (sm : PanelIdx2D (2 * nSide)) : ℝ × ℝ :=
  let xₘ := (x₀ + x₁) / 2; let yₘ := (y₀ + y₁) / 2
  let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2
  let bkRev := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2.rev
  match sm.1.val with
  | 0 => (affineNode (if bk.1 = 0 then x₀ else xₘ) (if bk.1 = 0 then xₘ else x₁)
      (glNode nSide bk.2), y₀)
  | 1 => (x₁, affineNode (if bk.1 = 0 then y₀ else yₘ) (if bk.1 = 0 then yₘ else y₁)
      (glNode nSide bk.2))
  | 2 => (affineNode (if bkRev.1 = 0 then x₀ else xₘ) (if bkRev.1 = 0 then xₘ else x₁)
      (glNode nSide bkRev.2), y₁)
  | _ => (x₀, affineNode (if bkRev.1 = 0 then y₀ else yₘ) (if bkRev.1 = 0 then yₘ else y₁)
      (glNode nSide bkRev.2))

theorem compositePanelPoint2D_def (nSide : ℕ) (x₀ x₁ y₀ y₁ : ℝ) (sm : PanelIdx2D (2 * nSide)) :
    compositePanelPoint2D nSide x₀ x₁ y₀ y₁ sm =
      let xₘ := (x₀ + x₁) / 2; let yₘ := (y₀ + y₁) / 2
      let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2
      let bkRev := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2.rev
      match sm.1.val with
      | 0 => (affineNode (if bk.1 = 0 then x₀ else xₘ) (if bk.1 = 0 then xₘ else x₁)
          (glNode nSide bk.2), y₀)
      | 1 => (x₁, affineNode (if bk.1 = 0 then y₀ else yₘ) (if bk.1 = 0 then yₘ else y₁)
          (glNode nSide bk.2))
      | 2 => (affineNode (if bkRev.1 = 0 then x₀ else xₘ) (if bkRev.1 = 0 then xₘ else x₁)
          (glNode nSide bkRev.2), y₁)
      | _ => (x₀, affineNode (if bkRev.1 = 0 then y₀ else yₘ) (if bkRev.1 = 0 then yₘ else y₁)
          (glNode nSide bkRev.2)) := rfl

@[simp, grind =] theorem compositePanelPoint2D_apply (nSide : ℕ) (x₀ x₁ y₀ y₁ : ℝ)
    (sm : PanelIdx2D (2 * nSide)) :
    compositePanelPoint2D nSide x₀ x₁ y₀ y₁ sm =
      let xₘ := (x₀ + x₁) / 2; let yₘ := (y₀ + y₁) / 2
      let bk := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2
      let bkRev := (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm sm.2.rev
      match sm.1.val with
      | 0 => (affineNode (if bk.1 = 0 then x₀ else xₘ) (if bk.1 = 0 then xₘ else x₁)
          (glNode nSide bk.2), y₀)
      | 1 => (x₁, affineNode (if bk.1 = 0 then y₀ else yₘ) (if bk.1 = 0 then yₘ else y₁)
          (glNode nSide bk.2))
      | 2 => (affineNode (if bkRev.1 = 0 then x₀ else xₘ) (if bkRev.1 = 0 then xₘ else x₁)
          (glNode nSide bkRev.2), y₁)
      | _ => (x₀, affineNode (if bkRev.1 = 0 then y₀ else yₘ) (if bkRev.1 = 0 then yₘ else y₁)
          (glNode nSide bkRev.2)) := rfl

/-- Physical Gauss--Legendre coordinate coincidence across `mergeExtEquiv2D` for every `nSide`. -/
theorem panelPoint2D_mergeExtEquiv2D (nSide : ℕ) (x₀ x₁ y₀ y₁ : ℝ) (c : Fin 4)
    (j : Fin (2 * nSide)) :
    let b := quadChildBounds2D x₀ x₁ y₀ y₁ c
    panelPoint2D nSide b.1.1 b.1.2 b.2.1 b.2.2 (childExtIdx2D nSide c j) =
      compositePanelPoint2D nSide x₀ x₁ y₀ y₁ (mergeExtEquiv2D nSide (c, j)) := by
  rcases hj : (finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm j with ⟨b, k⟩
  have hrev1 : ∀ q : Fin 2,
      ((finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)).symm
        ((finProdFinEquiv : Fin 2 × Fin nSide ≃ Fin (2 * nSide)) (q, k.rev)).rev) =
        (q.rev, k) := fun q ↦ by
    rw [finProdFinEquiv_rev_2, Equiv.symm_apply_apply, Fin.rev_rev]
  fin_cases c <;> fin_cases b <;>
    simp [quadChildBounds2D_apply, childExtIdx2D_apply, mergeExtEquiv2D_apply,
      compositePanelPoint2D_apply, panelPoint2D_apply, hj, hrev1, Fin.rev_rev]

/-- Explicit `nSide = 1` midpoint verification of `panelPoint2D_mergeExtEquiv2D`. -/
theorem panelPoint2D_mergeExtEquiv2D_one (x₀ x₁ y₀ y₁ : ℝ) (c : Fin 4) (j : Fin (2 * 1)) :
    let b := quadChildBounds2D x₀ x₁ y₀ y₁ c
    panelPoint2D 1 b.1.1 b.1.2 b.2.1 b.2.2 (childExtIdx2D 1 c j) =
      match mergeExtEquiv2D 1 (c, j) with
      | (0, 0) => ((3 * x₀ + x₁) / 4, y₀) | (0, 1) => ((x₀ + 3 * x₁) / 4, y₀)
      | (1, 0) => (x₁, (3 * y₀ + y₁) / 4) | (1, 1) => (x₁, (y₀ + 3 * y₁) / 4)
      | (2, 0) => ((x₀ + 3 * x₁) / 4, y₁) | (2, 1) => ((3 * x₀ + x₁) / 4, y₁)
      | (3, 0) => (x₀, (y₀ + 3 * y₁) / 4) | (3, 1) => (x₀, (3 * y₀ + y₁) / 4) := by
  dsimp only
  have hpt := panelPoint2D_mergeExtEquiv2D 1 x₀ x₁ y₀ y₁ c j
  dsimp only at hpt
  rw [hpt]
  generalize mergeExtEquiv2D 1 (c, j) = sm
  rcases sm with ⟨s, m⟩
  have hgl0 : Quadrature.gaussLegendreUnitNodes 0 0 = 1 / 2 :=
    Quadrature.gaussLegendreUnitNodes_zero_zero
  have h01 : ∀ x : Fin (2 * 1),
      (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin (2 * 1)).symm x =
        if x.val = 0 then (0, 0) else (1, 0) := by decide
  fin_cases s <;> fin_cases m <;>
    · simp [compositePanelPoint2D_apply, affineNode_apply, glNode_apply, hgl0, h01]; ring

/-! ### Section 2: Concrete 2D DtN & 2D ItI `HPSMergeOperator` Instances -/

/-- Exterior index equivalence combining `mergeExtEquiv2D` and `sidePanelEquiv2D`. -/
def mergeExtFinEquiv2D (nSide : ℕ) : MergeExtIdx2D nSide ≃ Fin (4 * (2 * nSide)) :=
  (mergeExtEquiv2D nSide).trans (sidePanelEquiv2D (2 * nSide))

theorem mergeExtFinEquiv2D_def (nSide : ℕ) :
    mergeExtFinEquiv2D nSide = (mergeExtEquiv2D nSide).trans (sidePanelEquiv2D (2 * nSide)) := by
  exact rfl

@[simp, grind =] theorem mergeExtFinEquiv2D_apply (nSide : ℕ) (cj : MergeExtIdx2D nSide) :
    mergeExtFinEquiv2D nSide cj =
      sidePanelEquiv2D (2 * nSide) (mergeExtEquiv2D nSide cj) := rfl

/-- Outward normal-flux jump summed over the `4` interior interfaces of a 2D DtN quadtree
merge. -/
def dtnJump2D {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ) (uChild : Fin 4 → Fin (4 * nSide) → 𝕜)
    (i : Fin (4 * nSide)) : 𝕜 :=
  let sk := (finProdFinEquiv : MergeIntIdx2D nSide ≃ Fin (4 * nSide)).symm i
  match sk.1.val with
  | 0 => uChild 0 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 0 sk.2)) +
      uChild 1 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 1 sk.2))
  | 1 => uChild 1 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 1 sk.2)) +
      uChild 2 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 2 sk.2))
  | 2 => uChild 2 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 2 sk.2)) +
      uChild 3 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 3 sk.2))
  | _ => uChild 3 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 3 sk.2)) +
      uChild 0 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 0 sk.2))

/-- Interior Robin interface residual across the `8` directed half-interfaces of a 2D ItI
quadtree merge. -/
def itiJump2D {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ) (gInt : Fin (8 * nSide) → 𝕜)
    (uChild : Fin 4 → Fin (4 * nSide) → 𝕜) (i : Fin (8 * nSide)) : 𝕜 :=
  let ik := (finProdFinEquiv : MergeItIIntIdx2D nSide ≃ Fin (8 * nSide)).symm i
  (match ik.1.val with
  | 0 => uChild 1 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 1 ik.2))
  | 1 => uChild 3 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 3 ik.2))
  | 2 => uChild 1 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 1 ik.2))
  | 3 => uChild 3 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 3 ik.2))
  | 4 => uChild 0 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 0 ik.2))
  | 5 => uChild 2 (sidePanelEquiv2D nSide (childIntFstIdx2D nSide 2 ik.2))
  | 6 => uChild 2 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 2 ik.2))
  | _ => uChild 0 (sidePanelEquiv2D nSide (childIntSndIdx2D nSide 0 ik.2))) + gInt i

private def itiOtherFstSec2D (c : Fin 4) : Fin 8 :=
  match c.val with | 0 => 4 | 1 => 0 | 2 => 5 | _ => 3
private def itiOtherSndSec2D (c : Fin 4) : Fin 8 :=
  match c.val with | 0 => 7 | 1 => 2 | 2 => 6 | _ => 1

/-- Concrete 2D DtN 4-to-1 `HPSMergeOperator` built from `dtn2DMergeA/B/C/D/HExt/HInt` and
`dtn2DChildG`. -/
def dtn2DMergeOp {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ) :
    HPSMergeOperator 𝕜 (4 * (2 * nSide)) (4 * nSide) (Fin 4) (fun _ ↦ 4 * nSide) where
  assembleA T := Matrix.reindex (mergeExtFinEquiv2D nSide) (mergeExtFinEquiv2D nSide)
    (dtn2DMergeA fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleB T := Matrix.reindex (mergeExtFinEquiv2D nSide) finProdFinEquiv
    (dtn2DMergeB fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleC T := Matrix.reindex finProdFinEquiv (mergeExtFinEquiv2D nSide)
    (dtn2DMergeC fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleD T := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (dtn2DMergeD fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleHExt h := dtn2DMergeHExt (fun c p ↦ h c (sidePanelEquiv2D nSide p)) ∘
    (mergeExtFinEquiv2D nSide).symm
  assembleHInt h := dtn2DMergeHInt (fun c p ↦ h c (sidePanelEquiv2D nSide p)) ∘
    finProdFinEquiv.symm
  childBoundary gExt gInt c j :=
    dtn2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c
      ((sidePanelEquiv2D nSide).symm j)
  extractUExt uChild j :=
    let cj := (mergeExtFinEquiv2D nSide).symm j
    uChild cj.1 (sidePanelEquiv2D nSide (childExtIdx2D nSide cj.1 cj.2))
  interfaceJump _ := dtnJump2D nSide

@[simp, grind =] theorem dtn2DMergeOp_assembleA_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r c : Fin (4 * (2 * nSide))) :
    (dtn2DMergeOp nSide).assembleA T r c =
      dtn2DMergeA (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        ((mergeExtFinEquiv2D nSide).symm r) ((mergeExtFinEquiv2D nSide).symm c) := rfl

@[simp, grind =] theorem dtn2DMergeOp_assembleB_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r : Fin (4 * (2 * nSide)))
    (c : Fin (4 * nSide)) :
    (dtn2DMergeOp nSide).assembleB T r c =
      dtn2DMergeB (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        ((mergeExtFinEquiv2D nSide).symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem dtn2DMergeOp_assembleC_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r : Fin (4 * nSide))
    (c : Fin (4 * (2 * nSide))) :
    (dtn2DMergeOp nSide).assembleC T r c =
      dtn2DMergeC (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        (finProdFinEquiv.symm r) ((mergeExtFinEquiv2D nSide).symm c) := rfl

@[simp, grind =] theorem dtn2DMergeOp_assembleD_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r c : Fin (4 * nSide)) :
    (dtn2DMergeOp nSide).assembleD T r c =
      dtn2DMergeD (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        (finProdFinEquiv.symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem dtn2DMergeOp_assembleHExt_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (h : Fin 4 → Fin (4 * nSide) → 𝕜) (j : Fin (4 * (2 * nSide))) :
    (dtn2DMergeOp nSide).assembleHExt h j =
      dtn2DMergeHExt (fun c p ↦ h c (sidePanelEquiv2D nSide p))
        ((mergeExtFinEquiv2D nSide).symm j) := rfl

@[simp, grind =] theorem dtn2DMergeOp_assembleHInt_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (h : Fin 4 → Fin (4 * nSide) → 𝕜) (i : Fin (4 * nSide)) :
    (dtn2DMergeOp nSide).assembleHInt h i =
      dtn2DMergeHInt (fun c p ↦ h c (sidePanelEquiv2D nSide p)) (finProdFinEquiv.symm i) := rfl

@[simp, grind =] theorem dtn2DMergeOp_childBoundary_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (gExt : Fin (4 * (2 * nSide)) → 𝕜) (gInt : Fin (4 * nSide) → 𝕜) (c : Fin 4)
    (j : Fin (4 * nSide)) :
    (dtn2DMergeOp nSide).childBoundary gExt gInt c j =
      dtn2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c
        ((sidePanelEquiv2D nSide).symm j) := rfl

@[simp, grind =] theorem dtn2DMergeOp_extractUExt_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (uChild : Fin 4 → Fin (4 * nSide) → 𝕜) (j : Fin (4 * (2 * nSide))) :
    (dtn2DMergeOp nSide).extractUExt uChild j =
      let cj := (mergeExtFinEquiv2D nSide).symm j
      uChild cj.1 (sidePanelEquiv2D nSide (childExtIdx2D nSide cj.1 cj.2)) := rfl

@[simp, grind =] theorem dtn2DMergeOp_interfaceJump_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (gInt : Fin (4 * nSide) → 𝕜) (uChild : Fin 4 → Fin (4 * nSide) → 𝕜) (i : Fin (4 * nSide)) :
    (dtn2DMergeOp nSide).interfaceJump gInt uChild i = dtnJump2D nSide uChild i := rfl

/-- Concrete 2D ItI 4-to-1 `HPSMergeOperator` built from `iti2DMergeA/B/C/D/HExt/HInt` and
`iti2DChildG`, with `interfaceJump` implementing `u_{other} + g_{int} = 0`. -/
def iti2DMergeOp {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ) :
    HPSMergeOperator 𝕜 (4 * (2 * nSide)) (8 * nSide) (Fin 4) (fun _ ↦ 4 * nSide) where
  assembleA T := Matrix.reindex (mergeExtFinEquiv2D nSide) (mergeExtFinEquiv2D nSide)
    (iti2DMergeA fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleB T := Matrix.reindex (mergeExtFinEquiv2D nSide) finProdFinEquiv
    (iti2DMergeB fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleC T := Matrix.reindex finProdFinEquiv (mergeExtFinEquiv2D nSide)
    (iti2DMergeC fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleD T := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (iti2DMergeD fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
  assembleHExt h := iti2DMergeHExt (fun c p ↦ h c (sidePanelEquiv2D nSide p)) ∘
    (mergeExtFinEquiv2D nSide).symm
  assembleHInt h := iti2DMergeHInt (fun c p ↦ h c (sidePanelEquiv2D nSide p)) ∘
    finProdFinEquiv.symm
  childBoundary gExt gInt c j :=
    iti2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c
      ((sidePanelEquiv2D nSide).symm j)
  extractUExt uChild j :=
    let cj := (mergeExtFinEquiv2D nSide).symm j
    uChild cj.1 (sidePanelEquiv2D nSide (childExtIdx2D nSide cj.1 cj.2))
  interfaceJump := itiJump2D nSide

@[simp, grind =] theorem iti2DMergeOp_assembleA_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r c : Fin (4 * (2 * nSide))) :
    (iti2DMergeOp nSide).assembleA T r c =
      iti2DMergeA (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        ((mergeExtFinEquiv2D nSide).symm r) ((mergeExtFinEquiv2D nSide).symm c) := rfl

@[simp, grind =] theorem iti2DMergeOp_assembleB_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r : Fin (4 * (2 * nSide)))
    (c : Fin (8 * nSide)) :
    (iti2DMergeOp nSide).assembleB T r c =
      iti2DMergeB (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        ((mergeExtFinEquiv2D nSide).symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem iti2DMergeOp_assembleC_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r : Fin (8 * nSide))
    (c : Fin (4 * (2 * nSide))) :
    (iti2DMergeOp nSide).assembleC T r c =
      iti2DMergeC (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        (finProdFinEquiv.symm r) ((mergeExtFinEquiv2D nSide).symm c) := rfl

@[simp, grind =] theorem iti2DMergeOp_assembleD_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜) (r c : Fin (8 * nSide)) :
    (iti2DMergeOp nSide).assembleD T r c =
      iti2DMergeD (fun c' ↦ (T c').submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide))
        (finProdFinEquiv.symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem iti2DMergeOp_assembleHExt_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (h : Fin 4 → Fin (4 * nSide) → 𝕜) (j : Fin (4 * (2 * nSide))) :
    (iti2DMergeOp nSide).assembleHExt h j =
      iti2DMergeHExt (fun c p ↦ h c (sidePanelEquiv2D nSide p))
        ((mergeExtFinEquiv2D nSide).symm j) := rfl

@[simp, grind =] theorem iti2DMergeOp_assembleHInt_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (h : Fin 4 → Fin (4 * nSide) → 𝕜) (i : Fin (8 * nSide)) :
    (iti2DMergeOp nSide).assembleHInt h i =
      iti2DMergeHInt (fun c p ↦ h c (sidePanelEquiv2D nSide p)) (finProdFinEquiv.symm i) := rfl

@[simp, grind =] theorem iti2DMergeOp_childBoundary_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (gExt : Fin (4 * (2 * nSide)) → 𝕜) (gInt : Fin (8 * nSide) → 𝕜) (c : Fin 4)
    (j : Fin (4 * nSide)) :
    (iti2DMergeOp nSide).childBoundary gExt gInt c j =
      iti2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c
        ((sidePanelEquiv2D nSide).symm j) := rfl

@[simp, grind =] theorem iti2DMergeOp_extractUExt_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (uChild : Fin 4 → Fin (4 * nSide) → 𝕜) (j : Fin (4 * (2 * nSide))) :
    (iti2DMergeOp nSide).extractUExt uChild j =
      let cj := (mergeExtFinEquiv2D nSide).symm j
      uChild cj.1 (sidePanelEquiv2D nSide (childExtIdx2D nSide cj.1 cj.2)) := rfl

@[simp, grind =] theorem iti2DMergeOp_interfaceJump_apply {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (gInt : Fin (8 * nSide) → 𝕜) (uChild : Fin 4 → Fin (4 * nSide) → 𝕜) (i : Fin (8 * nSide)) :
    (iti2DMergeOp nSide).interfaceJump gInt uChild i = itiJump2D nSide gInt uChild i := rfl

private lemma reindex_mulVec_comp {𝕜 α β γ δ : Type*} [CommRing 𝕜] [Fintype β] [Fintype δ]
    (e1 : α ≃ γ) (e2 : β ≃ δ) (M : Matrix α β 𝕜) (v : δ → 𝕜) :
    (Matrix.reindex e1 e2 M) *ᵥ v = (M *ᵥ (v ∘ e2)) ∘ e1.symm := by
  ext r; simp [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e2]

private lemma mulVec_reindex_comp {𝕜 α β γ δ : Type*} [CommRing 𝕜] [Fintype β] [Fintype δ]
    (e1 : α ≃ γ) (e2 : β ≃ δ) (M : Matrix γ δ 𝕜) (v : β → 𝕜) :
    (M.submatrix e1 e2 *ᵥ v) = (M *ᵥ (v ∘ e2.symm)) ∘ e1 := by
  ext r; simp [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e2]

private lemma dtn2D_assemble_mulVec_ext {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜)
    (gExt : Fin (4 * (2 * nSide)) → 𝕜) (gInt : Fin (4 * nSide) → 𝕜) (j : Fin (4 * (2 * nSide))) :
    ((dtn2DMergeOp nSide).assembleA T *ᵥ gExt + (dtn2DMergeOp nSide).assembleB T *ᵥ gInt) j =
      (dtn2DMergeA (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
        (gExt ∘ mergeExtFinEquiv2D nSide) +
        dtn2DMergeB (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
          (gInt ∘ finProdFinEquiv)) ((mergeExtFinEquiv2D nSide).symm j) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (mergeExtFinEquiv2D nSide),
    ← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx2D nSide ≃ Fin (4 * nSide))]
  simp only [dtn2DMergeOp_assembleA_apply, dtn2DMergeOp_assembleB_apply,
    Equiv.symm_apply_apply, Function.comp_apply]

private lemma dtn2D_assemble_mulVec_int {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜)
    (gExt : Fin (4 * (2 * nSide)) → 𝕜) (gInt : Fin (4 * nSide) → 𝕜) (i : Fin (4 * nSide)) :
    ((dtn2DMergeOp nSide).assembleC T *ᵥ gExt + (dtn2DMergeOp nSide).assembleD T *ᵥ gInt) i =
      (dtn2DMergeC (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
        (gExt ∘ mergeExtFinEquiv2D nSide) +
        dtn2DMergeD (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
          (gInt ∘ finProdFinEquiv)) (finProdFinEquiv.symm i) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (mergeExtFinEquiv2D nSide),
    ← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx2D nSide ≃ Fin (4 * nSide))]
  simp only [dtn2DMergeOp_assembleC_apply, dtn2DMergeOp_assembleD_apply,
    Equiv.symm_apply_apply, Function.comp_apply]

private lemma iti2D_assemble_mulVec_ext {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜)
    (gExt : Fin (4 * (2 * nSide)) → 𝕜) (gInt : Fin (8 * nSide) → 𝕜) (j : Fin (4 * (2 * nSide))) :
    ((iti2DMergeOp nSide).assembleA T *ᵥ gExt + (iti2DMergeOp nSide).assembleB T *ᵥ gInt) j =
      (iti2DMergeA (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
        (gExt ∘ mergeExtFinEquiv2D nSide) +
        iti2DMergeB (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
          (gInt ∘ finProdFinEquiv)) ((mergeExtFinEquiv2D nSide).symm j) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (mergeExtFinEquiv2D nSide),
    ← Equiv.sum_comp (finProdFinEquiv : MergeItIIntIdx2D nSide ≃ Fin (8 * nSide))]
  simp only [iti2DMergeOp_assembleA_apply, iti2DMergeOp_assembleB_apply,
    Equiv.symm_apply_apply, Function.comp_apply]

private lemma iti2D_assemble_mulVec_int {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}
    (T : Fin 4 → Matrix (Fin (4 * nSide)) (Fin (4 * nSide)) 𝕜)
    (gExt : Fin (4 * (2 * nSide)) → 𝕜) (gInt : Fin (8 * nSide) → 𝕜) (i : Fin (8 * nSide)) :
    ((iti2DMergeOp nSide).assembleC T *ᵥ gExt + (iti2DMergeOp nSide).assembleD T *ᵥ gInt) i =
      (iti2DMergeC (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
        (gExt ∘ mergeExtFinEquiv2D nSide) +
        iti2DMergeD (fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)) *ᵥ
          (gInt ∘ finProdFinEquiv)) (finProdFinEquiv.symm i) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (mergeExtFinEquiv2D nSide),
    ← Equiv.sum_comp (finProdFinEquiv : MergeItIIntIdx2D nSide ≃ Fin (8 * nSide))]
  simp only [iti2DMergeOp_assembleC_apply, iti2DMergeOp_assembleD_apply,
    Equiv.symm_apply_apply, Function.comp_apply]

/-- Flux consistency of `dtn2DMergeOp` for every `nSide`, deduced from
`dtn2DMerge_constraints_iff`. -/
theorem isFluxConsistent_dtn2DMergeOp {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (children : ∀ _ : Fin 4, HPSSolverTree 𝕜 (4 * nSide))
    (hch : ∀ c, IsFluxConsistentTree (children c)) :
    IsFluxConsistentTree (.merge (dtn2DMergeOp nSide) children) := by
  rw [isFluxConsistentTree_merge]
  refine ⟨fun T h gExt gInt ↦ ?_, hch⟩
  let Tp : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜 :=
    fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)
  let hp : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c p ↦ h c (sidePanelEquiv2D nSide p)
  let uChild : ∀ c : Fin 4, Fin (4 * nSide) → 𝕜 :=
    fun c ↦ T c *ᵥ (dtn2DMergeOp nSide).childBoundary gExt gInt c + h c
  let u : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c p ↦ uChild c (sidePanelEquiv2D nSide p)
  have hu : ∀ c : Fin 4,
      u c = Tp c *ᵥ dtn2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c +
        hp c := fun c ↦ by
    ext p; dsimp only [u, uChild, Tp, hp]
    rw [Pi.add_apply, Pi.add_apply, mulVec_reindex_comp]
    rfl
  let h0 : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c p ↦
    match (childBdryEquiv2D nSide c).symm p with
    | .inl _ => hp c p
    | .inr _ => hp c p - u c p
  let u0 : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c ↦
    Tp c *ᵥ dtn2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c + h0 c
  have hu0Ext : ∀ (c : Fin 4) (j : Fin (2 * nSide)),
      u c (childExtIdx2D nSide c j) = u0 c (childExtIdx2D nSide c j) := fun c j ↦ by
    have hsy : (childBdryEquiv2D nSide c).symm (childExtIdx2D nSide c j) = .inl j :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inl j)
    have hu_c := congrFun (hu c) (childExtIdx2D nSide c j)
    dsimp only [u0, Pi.add_apply, h0]; rw [hsy]; exact hu_c
  have hu0Fst : ∀ (c : Fin 4) (k : Fin nSide), u0 c (childIntFstIdx2D nSide c k) = 0 := fun c k ↦ by
    have hsy : (childBdryEquiv2D nSide c).symm (childIntFstIdx2D nSide c k) = .inr (.inl k) :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inl k))
    have hdiff := congrFun (hu c) (childIntFstIdx2D nSide c k)
    dsimp only [u0, Pi.add_apply, h0] at hdiff ⊢; rw [hsy]; dsimp only; linear_combination -hdiff
  have hu0Snd : ∀ (c : Fin 4) (k : Fin nSide), u0 c (childIntSndIdx2D nSide c k) = 0 := fun c k ↦ by
    have hsy : (childBdryEquiv2D nSide c).symm (childIntSndIdx2D nSide c k) = .inr (.inr k) :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inr k))
    have hdiff := congrFun (hu c) (childIntSndIdx2D nSide c k)
    dsimp only [u0, Pi.add_apply, h0] at hdiff ⊢; rw [hsy]; dsimp only; linear_combination -hdiff
  obtain ⟨hSysE, hSysI⟩ := (dtn2DMerge_constraints_iff Tp h0 u0
    (gExt ∘ mergeExtFinEquiv2D nSide) (fun cj ↦ u cj.1 (childExtIdx2D nSide cj.1 cj.2))
    (gInt ∘ finProdFinEquiv) (fun _ ↦ rfl)).mp
    ⟨hu0Ext,
      fun k ↦ by rw [hu0Fst 0 k, hu0Fst 1 k, add_zero],
      fun k ↦ by rw [hu0Snd 1 k, hu0Fst 2 k, add_zero],
      fun k ↦ by rw [hu0Snd 2 k, hu0Fst 3 k, add_zero],
      fun k ↦ by rw [hu0Snd 3 k, hu0Snd 0 k, add_zero]⟩
  have hExt0 : dtn2DMergeHExt h0 = dtn2DMergeHExt hp := by
    ext ⟨c, j⟩
    have hsy : (childBdryEquiv2D nSide c).symm (childExtIdx2D nSide c j) = .inl j :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inl j)
    dsimp only [dtn2DMergeHExt_apply, h0]; rw [hsy]
  have hInt0 : ∀ sk : MergeIntIdx2D nSide,
      dtn2DMergeHInt h0 sk = dtn2DMergeHInt hp sk -
        (dtn2DMergeOp nSide).interfaceJump gInt uChild (finProdFinEquiv sk) := by
    intro ⟨s, k⟩
    have hsyF : ∀ c : Fin 4,
        (childBdryEquiv2D nSide c).symm (childIntFstIdx2D nSide c k) = .inr (.inl k) := fun c ↦
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inl k))
    have hsyS : ∀ c : Fin 4,
        (childBdryEquiv2D nSide c).symm (childIntSndIdx2D nSide c k) = .inr (.inr k) := fun c ↦
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inr k))
    rw [dtn2DMergeOp_interfaceJump_apply]; dsimp only [dtnJump2D]
    rw [Equiv.symm_apply_apply]
    dsimp only [dtn2DMergeHInt_apply, h0]
    fin_cases s <;>
      · simp only [hsyF, hsyS, u]
        ring
  refine ⟨?_, ?_⟩
  · ext j
    have he := congrFun hSysE ((mergeExtFinEquiv2D nSide).symm j)
    rw [hExt0] at he
    conv_rhs => rw [Pi.add_apply, dtn2D_assemble_mulVec_ext, dtn2DMergeOp_assembleHExt_apply]
    rw [dtn2DMergeOp_extractUExt_apply]
    change u _ _ = _
    simp only [Pi.sub_apply] at he
    linear_combination -he
  · ext i
    rcases hi : (finProdFinEquiv : MergeIntIdx2D nSide ≃ Fin (4 * nSide)).symm i with ⟨s, k⟩
    have happ : (finProdFinEquiv : MergeIntIdx2D nSide ≃ Fin (4 * nSide)) (s, k) = i :=
      hi ▸ finProdFinEquiv.apply_symm_apply i
    have hi' := congrFun hSysI (s, k)
    simp only [Pi.neg_apply] at hi'
    rw [hInt0 (s, k), happ] at hi'
    conv_rhs => rw [Pi.add_apply, dtn2D_assemble_mulVec_int, dtn2DMergeOp_assembleHInt_apply]
    rw [hi]
    linear_combination -hi'

/-- Flux consistency of `iti2DMergeOp` for every `nSide`, deduced from
`iti2DMerge_constraints_iff`. -/
theorem isFluxConsistent_iti2DMergeOp {𝕜 : Type*} [CommRing 𝕜] (nSide : ℕ)
    (children : ∀ _ : Fin 4, HPSSolverTree 𝕜 (4 * nSide))
    (hch : ∀ c, IsFluxConsistentTree (children c)) :
    IsFluxConsistentTree (.merge (iti2DMergeOp nSide) children) := by
  rw [isFluxConsistentTree_merge]
  refine ⟨fun T h gExt gInt ↦ ?_, hch⟩
  let Tp : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜 :=
    fun c ↦ (T c).submatrix (sidePanelEquiv2D nSide) (sidePanelEquiv2D nSide)
  let hp : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c p ↦ h c (sidePanelEquiv2D nSide p)
  let uChild : ∀ c : Fin 4, Fin (4 * nSide) → 𝕜 :=
    fun c ↦ T c *ᵥ (iti2DMergeOp nSide).childBoundary gExt gInt c + h c
  let u : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c p ↦ uChild c (sidePanelEquiv2D nSide p)
  have hu : ∀ c : Fin 4,
      u c = Tp c *ᵥ iti2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c +
        hp c := fun c ↦ by
    ext p; dsimp only [u, uChild, Tp, hp]
    rw [Pi.add_apply, Pi.add_apply, mulVec_reindex_comp]
    rfl
  let h0 : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c p ↦
    match (childBdryEquiv2D nSide c).symm p with
    | .inl _ => hp c p
    | .inr (.inl k) => hp c p - u c p - gInt (finProdFinEquiv (itiOtherFstSec2D c, k))
    | .inr (.inr k) => hp c p - u c p - gInt (finProdFinEquiv (itiOtherSndSec2D c, k))
  let u0 : Fin 4 → PanelIdx2D nSide → 𝕜 := fun c ↦
    Tp c *ᵥ iti2DChildG (gExt ∘ mergeExtFinEquiv2D nSide) (gInt ∘ finProdFinEquiv) c + h0 c
  have hu0Ext : ∀ (c : Fin 4) (j : Fin (2 * nSide)),
      u c (childExtIdx2D nSide c j) = u0 c (childExtIdx2D nSide c j) := fun c j ↦ by
    have hsy : (childBdryEquiv2D nSide c).symm (childExtIdx2D nSide c j) = .inl j :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inl j)
    have hu_c := congrFun (hu c) (childExtIdx2D nSide c j)
    dsimp only [u0, Pi.add_apply, h0]; rw [hsy]; exact hu_c
  have hu0Fst : ∀ (c : Fin 4) (k : Fin nSide),
      u0 c (childIntFstIdx2D nSide c k) + gInt (finProdFinEquiv (itiOtherFstSec2D c, k)) = 0 :=
    fun c k ↦ by
    have hsy : (childBdryEquiv2D nSide c).symm (childIntFstIdx2D nSide c k) = .inr (.inl k) :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inl k))
    have hdiff := congrFun (hu c) (childIntFstIdx2D nSide c k)
    dsimp only [u0, Pi.add_apply, h0] at hdiff ⊢; rw [hsy]; dsimp only; linear_combination -hdiff
  have hu0Snd : ∀ (c : Fin 4) (k : Fin nSide),
      u0 c (childIntSndIdx2D nSide c k) + gInt (finProdFinEquiv (itiOtherSndSec2D c, k)) = 0 :=
    fun c k ↦ by
    have hsy : (childBdryEquiv2D nSide c).symm (childIntSndIdx2D nSide c k) = .inr (.inr k) :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inr k))
    have hdiff := congrFun (hu c) (childIntSndIdx2D nSide c k)
    dsimp only [u0, Pi.add_apply, h0] at hdiff ⊢; rw [hsy]; dsimp only; linear_combination -hdiff
  obtain ⟨hSysE, hSysI⟩ := (iti2DMerge_constraints_iff Tp h0 u0
    (gExt ∘ mergeExtFinEquiv2D nSide) (fun cj ↦ u cj.1 (childExtIdx2D nSide cj.1 cj.2))
    (gInt ∘ finProdFinEquiv) (fun _ ↦ rfl)).mp
    ⟨hu0Ext, hu0Fst 1, hu0Snd 3, hu0Snd 1, hu0Fst 3, hu0Fst 0, hu0Fst 2, hu0Snd 2, hu0Snd 0⟩
  have hExt0 : iti2DMergeHExt h0 = iti2DMergeHExt hp := by
    ext ⟨c, j⟩
    have hsy : (childBdryEquiv2D nSide c).symm (childExtIdx2D nSide c j) = .inl j :=
      (childBdryEquiv2D nSide c).symm_apply_apply (.inl j)
    dsimp only [iti2DMergeHExt_apply, dtn2DMergeHExt_apply, h0]; rw [hsy]
  have hInt0 : ∀ ik : MergeItIIntIdx2D nSide,
      iti2DMergeHInt h0 ik = iti2DMergeHInt hp ik -
        (iti2DMergeOp nSide).interfaceJump gInt uChild (finProdFinEquiv ik) := by
    intro ⟨s, k⟩
    have hsyF : ∀ c : Fin 4,
        (childBdryEquiv2D nSide c).symm (childIntFstIdx2D nSide c k) = .inr (.inl k) := fun c ↦
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inl k))
    have hsyS : ∀ c : Fin 4,
        (childBdryEquiv2D nSide c).symm (childIntSndIdx2D nSide c k) = .inr (.inr k) := fun c ↦
      (childBdryEquiv2D nSide c).symm_apply_apply (.inr (.inr k))
    rw [iti2DMergeOp_interfaceJump_apply]; dsimp only [itiJump2D]
    rw [Equiv.symm_apply_apply]
    dsimp only [iti2DMergeHInt_apply, h0]
    have hOther :
        (itiOtherFstSec2D 0 = ⟨4, by decide⟩ ∧ itiOtherFstSec2D 1 = ⟨0, by decide⟩ ∧
          itiOtherFstSec2D 2 = ⟨5, by decide⟩ ∧ itiOtherFstSec2D 3 = ⟨3, by decide⟩) ∧
        (itiOtherSndSec2D 0 = ⟨7, by decide⟩ ∧ itiOtherSndSec2D 1 = ⟨2, by decide⟩ ∧
          itiOtherSndSec2D 2 = ⟨6, by decide⟩ ∧ itiOtherSndSec2D 3 = ⟨1, by decide⟩) :=
      ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    fin_cases s <;>
      · simp only [hsyF, hsyS, u, hOther]
        ring
  refine ⟨?_, ?_⟩
  · ext j
    have he := congrFun hSysE ((mergeExtFinEquiv2D nSide).symm j)
    rw [hExt0] at he
    conv_rhs => rw [Pi.add_apply, iti2D_assemble_mulVec_ext, iti2DMergeOp_assembleHExt_apply]
    rw [iti2DMergeOp_extractUExt_apply]
    change u _ _ = _
    simp only [Pi.sub_apply] at he
    linear_combination -he
  · ext i
    rcases hi : (finProdFinEquiv : MergeItIIntIdx2D nSide ≃ Fin (8 * nSide)).symm i with ⟨s, k⟩
    have happ : (finProdFinEquiv : MergeItIIntIdx2D nSide ≃ Fin (8 * nSide)) (s, k) = i :=
      hi ▸ finProdFinEquiv.apply_symm_apply i
    have hi' := congrFun hSysI (s, k)
    simp only [Pi.neg_apply] at hi'
    rw [hInt0 (s, k), happ] at hi'
    conv_rhs => rw [Pi.add_apply, iti2D_assemble_mulVec_int, iti2DMergeOp_assembleHInt_apply]
    rw [hi]
    linear_combination -hi'

/-! ### Section 3: Concrete 2D Poisson Leaf Problems and Multi-Level Solver Trees -/

/-- Concrete `p = 3, q = 1` 2D Poisson DtN leaf problem. -/
noncomputable def poisson2DLeafDtNProb (fI : Fin ((3 - 2) ^ 2) → ℝ) :
    HPSLeafProblem ℝ (3 ^ 2) (4 * 3 - 4) ((3 - 2) ^ 2) (4 * 1) :=
  .dtn (splitEquiv2D (p := 3) (by omega)) (laplacian2D 3) (dtnInterpP2D 3 1) (dtnDiffQ2D 3 1) fI

/-- Local Poincaré--Steklov matrix of `poisson2DLeafDtNProb fI` equals reindexed
`poisson2DLeafDtN`. -/
@[simp, grind =] theorem poisson2DLeafDtNProb_localT (fI : Fin ((3 - 2) ^ 2) → ℝ) :
    (poisson2DLeafDtNProb fI).localT =
      poisson2DLeafDtN.submatrix (sidePanelEquiv2D 1).symm (sidePanelEquiv2D 1).symm := by
  ext r c
  rw [poisson2DLeafDtNProb, HPSLeafProblem.localT_dtn, Matrix.submatrix_apply,
    poisson2DLeafDtN_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Local well-posedness of `poisson2DLeafDtNProb fI`. -/
theorem poisson2DLeafDtNProb_isWellPosed (fI : Fin ((3 - 2) ^ 2) → ℝ) :
    (poisson2DLeafDtNProb fI).IsWellPosed := by
  rw [poisson2DLeafDtNProb, HPSLeafProblem.isWellPosed_dtn]
  exact poisson2D_three_interior_submatrix.2

/-- Concrete `p = 3, q = 1, η = 1` 2D Poisson ItI leaf problem. -/
noncomputable def poisson2DLeafItIProb (fI : Fin ((3 - 2) ^ 2) → ℂ) :
    HPSLeafProblem ℂ (3 ^ 2) (4 * 3 - 4) ((3 - 2) ^ 2) (4 * 1) :=
  .iti (splitEquiv2D (p := 3) (by omega)) (incomingImpedanceMat2D 3 1)
    ((laplacian2D 3).map Complex.ofReal) ((itiInterpP2D 3 1).map Complex.ofReal)
    ((itiInterpQ2D 3 1).map Complex.ofReal) (outgoingImpedanceMat2D 3 1) fI

/-- Local Poincaré--Steklov matrix of `poisson2DLeafItIProb fI` equals reindexed
`poisson2DLeafItI`. -/
@[simp, grind =] theorem poisson2DLeafItIProb_localT (fI : Fin ((3 - 2) ^ 2) → ℂ) :
    (poisson2DLeafItIProb fI).localT =
      poisson2DLeafItI.submatrix (sidePanelEquiv2D 1).symm (sidePanelEquiv2D 1).symm := by
  ext r c
  rw [poisson2DLeafItIProb, HPSLeafProblem.localT_iti, Matrix.submatrix_apply,
    poisson2DLeafItI_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Local well-posedness of `poisson2DLeafItIProb fI`. -/
theorem poisson2DLeafItIProb_isWellPosed (fI : Fin ((3 - 2) ^ 2) → ℂ) :
    (poisson2DLeafItIProb fI).IsWellPosed := by
  rw [poisson2DLeafItIProb, HPSLeafProblem.isWellPosed_iti]
  exact poisson2D_three_itiLocalB_isUnit

/-- Level-1 (`4`-leaf) uniform 2D DtN HPS solver tree. -/
noncomputable def uniform2DDtNTreeLevel1 (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℝ) :
    HPSSolverTree ℝ (4 * 2) :=
  .merge (dtn2DMergeOp 1) fun c ↦ .leaf (poisson2DLeafDtNProb (fI c))

/-- Level-2 (`16`-leaf) uniform 2D DtN HPS solver tree with distinct nonzero leaf sources. -/
noncomputable def uniform2DDtNTreeLevel2 : HPSSolverTree ℝ (4 * (2 * 2)) :=
  .merge (dtn2DMergeOp 2) fun c₁ ↦
    uniform2DDtNTreeLevel1 fun c₂ _ ↦ (c₁.val : ℝ) + 4 * (c₂.val : ℝ) + 1

/-- Level-1 (`4`-leaf) uniform 2D ItI HPS solver tree. -/
noncomputable def uniform2DItITreeLevel1 (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℂ) :
    HPSSolverTree ℂ (4 * 2) :=
  .merge (iti2DMergeOp 1) fun c ↦ .leaf (poisson2DLeafItIProb (fI c))

/-- Level-2 (`16`-leaf) uniform 2D ItI HPS solver tree with distinct nonzero complex sources. -/
noncomputable def uniform2DItITreeLevel2 : HPSSolverTree ℂ (4 * (2 * 2)) :=
  .merge (iti2DMergeOp 2) fun c₁ ↦
    uniform2DItITreeLevel1 fun c₂ _ ↦ ((c₁.val : ℂ) + 1) + ((c₂.val : ℂ) + 1) * Complex.I

private lemma submatrix_leafDtN (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℝ) (c : Fin 4) :
    (nodeT (.leaf (poisson2DLeafDtNProb (fI c)))).submatrix
        (sidePanelEquiv2D 1) (sidePanelEquiv2D 1) = poisson2DLeafDtN := by
  ext p q; simp [nodeT_leaf, poisson2DLeafDtNProb_localT]

private lemma submatrix_leafItI (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℂ) (c : Fin 4) :
    (nodeT (.leaf (poisson2DLeafItIProb (fI c)))).submatrix
        (sidePanelEquiv2D 1) (sidePanelEquiv2D 1) = poisson2DLeafItI := by
  ext p q; simp [nodeT_leaf, poisson2DLeafItIProb_localT]

/-- Level-1 (`4`-leaf) 2D DtN tree well-posedness and flux consistency. -/
theorem uniform2DDtNTreeLevel1_wellPosed_and_fluxConsistent
    (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℝ) :
    IsWellPosedTree (uniform2DDtNTreeLevel1 fI) ∧
      IsFluxConsistentTree (uniform2DDtNTreeLevel1 fI) := by
  refine ⟨?_, isFluxConsistent_dtn2DMergeOp 1 _ fun _ ↦ trivial⟩
  rw [uniform2DDtNTreeLevel1, isWellPosedTree_merge]
  refine ⟨?_, fun c ↦ poisson2DLeafDtNProb_isWellPosed (fI c)⟩
  have hD : (dtn2DMergeOp 1).assembleD
      (fun c ↦ nodeT (.leaf (poisson2DLeafDtNProb (fI c)))) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (dtn2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafDtN)) := by
    ext r c; rw [dtn2DMergeOp_assembleD_apply]; simp_rw [submatrix_leafDtN]; rfl
  rw [hD, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact poisson2D_three_dtn2DMergeD_isUnit.2.1

/-- Level-1 (`4`-leaf) 2D ItI tree well-posedness and flux consistency. -/
theorem uniform2DItITreeLevel1_wellPosed_and_fluxConsistent
    (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℂ) :
    IsWellPosedTree (uniform2DItITreeLevel1 fI) ∧
      IsFluxConsistentTree (uniform2DItITreeLevel1 fI) := by
  refine ⟨?_, isFluxConsistent_iti2DMergeOp 1 _ fun _ ↦ trivial⟩
  rw [uniform2DItITreeLevel1, isWellPosedTree_merge]
  refine ⟨?_, fun c ↦ poisson2DLeafItIProb_isWellPosed (fI c)⟩
  have hD : (iti2DMergeOp 1).assembleD
      (fun c ↦ nodeT (.leaf (poisson2DLeafItIProb (fI c)))) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (iti2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafItI)) := by
    ext r c; rw [iti2DMergeOp_assembleD_apply]; simp_rw [submatrix_leafItI]; rfl
  rw [hD, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact poisson2D_three_iti2DMergeD_isUnit.2.1

/-! ### Section 4: Exact Level-1 `T₁` and Level-2 `D₂` Invertibility (`uniform2DDtNTreeLevel2`) -/

private def dtn2DT0Int2 : Matrix (PanelIdx2D 1) (PanelIdx2D 1) ℤ :=
  fun r c ↦ (!![2, -1, 0, -1; -1, 2, -1, 0; 0, -1, 2, -1; -1, 0, -1, 2] :
    Matrix (Fin 4) (Fin 4) ℤ) r.1 c.1

private def dtn2DD1InvInt12 : Matrix (MergeIntIdx2D 1) (MergeIntIdx2D 1) ℤ :=
  fun r c ↦ (!![7, 2, 1, 2; 2, 7, 2, 1; 1, 2, 7, 2; 2, 1, 2, 7] :
    Matrix (Fin 4) (Fin 4) ℤ) r.1 c.1

/-- Exact integer-scaled `8 × 8` level-1 DtN matrix `48 * T₁`. -/
def dtn2DT1Int48 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![41, -7, -2, -2, -1, -1, -2, -26; -7, 41, -26, -2, -1, -1, -2, -2;
    -2, -26, 41, -7, -2, -2, -1, -1; -2, -2, -7, 41, -26, -2, -1, -1;
    -1, -1, -2, -26, 41, -7, -2, -2; -1, -1, -2, -2, -7, 41, -26, -2;
    -2, -2, -1, -1, -2, -26, 41, -7; -26, -2, -1, -1, -2, -2, -7, 41]

@[simp, grind =] theorem dtn2DT1Int48_apply (r c : Fin 8) :
    dtn2DT1Int48 r c =
      (!![41, -7, -2, -2, -1, -1, -2, -26; -7, 41, -26, -2, -1, -1, -2, -2;
        -2, -26, 41, -7, -2, -2, -1, -1; -2, -2, -7, 41, -26, -2, -1, -1;
        -1, -1, -2, -26, 41, -7, -2, -2; -1, -1, -2, -2, -7, 41, -26, -2;
        -2, -2, -1, -1, -2, -26, 41, -7; -26, -2, -1, -1, -2, -2, -7, 41] :
        Matrix (Fin 8) (Fin 8) ℤ) r c := rfl

private def dtn2DD2Int48 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![82, -14, -2, -2, 0, 0, -2, -2; -14, 82, -26, -2, 0, 0, -2, -26;
    -2, -26, 82, -14, -26, -2, 0, 0; -2, -2, -14, 82, -2, -2, 0, 0;
    0, 0, -26, -2, 82, -14, -2, -26; 0, 0, -2, -2, -14, 82, -2, -2;
    -2, -2, 0, 0, -2, -2, 82, -14; -2, -26, 0, 0, -26, -2, -14, 82]

private lemma dtn2DD1_int_inv (r c : MergeIntIdx2D 1) :
    (dtn2DMergeD (fun _ : Fin 4 ↦ dtn2DT0Int2) * dtn2DD1InvInt12) r c =
      if r = c then 24 else 0 := by
  rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
  have hr0 : hr = 0 := Subsingleton.elim hr 0
  have hc0 : hc = 0 := Subsingleton.elim hc 0
  subst hr0 hc0; fin_cases r <;> fin_cases c <;> decide

private lemma dtn2DT1_int_id (r c : Fin 8) :
    (((24 : ℤ) • (dtn2DMergeOp 1).assembleA (fun _ ↦ dtn2DT0Int2.submatrix (sidePanelEquiv2D 1).symm
        (sidePanelEquiv2D 1).symm) -
      (dtn2DMergeOp 1).assembleB (fun _ ↦ dtn2DT0Int2.submatrix (sidePanelEquiv2D 1).symm
        (sidePanelEquiv2D 1).symm) *
      Matrix.reindex finProdFinEquiv finProdFinEquiv dtn2DD1InvInt12 *
      (dtn2DMergeOp 1).assembleC (fun _ ↦ dtn2DT0Int2.submatrix (sidePanelEquiv2D 1).symm
        (sidePanelEquiv2D 1).symm) : Matrix (Fin 8) (Fin 8) ℤ) r c) = dtn2DT1Int48 r c := by
  fin_cases r <;> fin_cases c <;> decide

private lemma dtn2DD2_int_match (r c : Fin 8) :
    (dtn2DMergeOp 2).assembleD (fun _ ↦ dtn2DT1Int48) r c = dtn2DD2Int48 r c := by
  fin_cases r <;> fin_cases c <;> decide

private lemma dtn2DD2_int_diagDom (i : Fin 8) :
    (∑ j ∈ Finset.univ.erase i, (dtn2DD2Int48 i j).natAbs) < (dtn2DD2Int48 i i).natAbs := by
  fin_cases i <;> decide

private lemma isStrictlyRowDiagDominant_of_int_div {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (d : ℝ) (hd : 0 < d) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = (M i j : ℝ) / d)
    (hdom : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, (M i j).natAbs) < (M i i).natAbs) :
    A.IsStrictlyRowDiagDominant := by
  intro i
  have hnorm : ∀ r c : Fin n, ‖A r c‖ = ((M r c).natAbs : ℝ) / d := fun r c ↦ by
    rw [hA, Real.norm_eq_abs, abs_div, abs_of_pos hd, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [Matrix.offDiagRowSum_def, hnorm i i]
  simp_rw [hnorm, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hdom i)) hd

private lemma dtn2DLeaf_entry_int (r c : PanelIdx2D 1) :
    poisson2DLeafDtN r c = (dtn2DT0Int2 r c : ℝ) / 2 := by
  rw [poisson2DLeafDtN_eq]; rcases r with ⟨r, _⟩; rcases c with ⟨c, _⟩
  fin_cases r <;> fin_cases c <;> simp [dtn2DT0Int2]

/-- Exact `8 × 8` evaluation of `nodeT (uniform2DDtNTreeLevel1 fI)`: `48 * T₁` equals the integer
matrix `dtn2DT1Int48`. -/
theorem nodeT_uniform2DDtNTreeLevel1_eq (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℝ) (r c : Fin 8) :
    nodeT (uniform2DDtNTreeLevel1 fI) r c = (dtn2DT1Int48 r c : ℝ) / 48 := by
  let T0Z : Matrix (Fin (4 * 1)) (Fin (4 * 1)) ℤ :=
    dtn2DT0Int2.submatrix (sidePanelEquiv2D 1).symm (sidePanelEquiv2D 1).symm
  have hTleaf : ∀ c' : Fin 4, nodeT (.leaf (poisson2DLeafDtNProb (fI c'))) =
      ((2 : ℝ)⁻¹) • T0Z.map (Int.castRingHom ℝ) := fun c' ↦ by
    ext x y
    rw [nodeT_leaf, poisson2DLeafDtNProb_localT, Matrix.submatrix_apply, dtn2DLeaf_entry_int]
    simp [T0Z, div_eq_inv_mul]
  have hTfn : (fun c' ↦ nodeT (.leaf (poisson2DLeafDtNProb (fI c')))) =
      fun _ ↦ ((2 : ℝ)⁻¹) • T0Z.map (Int.castRingHom ℝ) := funext hTleaf
  have hAsmA : (dtn2DMergeOp 1).assembleA (fun c' ↦ nodeT (.leaf (poisson2DLeafDtNProb (fI c')))) =
      ((2 : ℝ)⁻¹) • ((dtn2DMergeOp 1).assembleA (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn2DMergeOp_assembleA_apply, dtn2DMergeA_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split_ifs <;> simp
  have hAsmB : (dtn2DMergeOp 1).assembleB (fun c' ↦ nodeT (.leaf (poisson2DLeafDtNProb (fI c')))) =
      ((2 : ℝ)⁻¹) • ((dtn2DMergeOp 1).assembleB (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn2DMergeOp_assembleB_apply, dtn2DMergeB_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split <;> simp
  have hAsmC : (dtn2DMergeOp 1).assembleC (fun c' ↦ nodeT (.leaf (poisson2DLeafDtNProb (fI c')))) =
      ((2 : ℝ)⁻¹) • ((dtn2DMergeOp 1).assembleC (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn2DMergeOp_assembleC_apply, dtn2DMergeC_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split <;> simp
  have hAsmD : (dtn2DMergeOp 1).assembleD (fun c' ↦ nodeT (.leaf (poisson2DLeafDtNProb (fI c')))) =
      ((2 : ℝ)⁻¹) • ((dtn2DMergeOp 1).assembleD (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn2DMergeOp_assembleD_apply, dtn2DMergeD_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split <;> simp [mul_add]
  have hDinv : ((dtn2DMergeOp 1).assembleD
      (fun c' ↦ nodeT (.leaf (poisson2DLeafDtNProb (fI c')))))⁻¹ =
      ((12 : ℝ)⁻¹) • (Matrix.reindex finProdFinEquiv finProdFinEquiv dtn2DD1InvInt12).map
        (Int.castRingHom ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hAsmD, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul]
    ext x y
    have hD1 : ((dtn2DMergeOp 1).assembleD (fun _ ↦ T0Z) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv dtn2DD1InvInt12) x y =
        (dtn2DMergeD (fun _ : Fin 4 ↦ dtn2DT0Int2) * dtn2DD1InvInt12)
          (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) := by
      simp only [Matrix.mul_apply, dtn2DMergeOp_assembleD_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx2D 1 ≃ Fin (4 * 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      congr 1; congr 1; ext a b; simp [T0Z]
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hD1, dtn2DD1_int_inv,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul]
    simp only [(finProdFinEquiv : MergeIntIdx2D 1 ≃ Fin (4 * 1)).symm.injective.eq_iff]
    split_ifs <;> norm_num
  rw [uniform2DDtNTreeLevel1, nodeT_merge, mergeT_apply, Matrix.sub_apply, hAsmA, hAsmB, hAsmC,
    hDinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, eq_intCast]
  have hid := congrArg (fun z : ℤ ↦ (z : ℝ) / 48) (dtn2DT1_int_id r c)
  simp only [Matrix.sub_apply, Matrix.smul_apply] at hid
  simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hid
  dsimp only [T0Z]
  linear_combination hid

/-- Level-2 (`16`-leaf) 2D DtN tree well-posedness and flux consistency (`min margin = 1/4`). -/
theorem uniform2DDtNTreeLevel2_wellPosed_and_fluxConsistent :
    IsWellPosedTree uniform2DDtNTreeLevel2 ∧
      IsFluxConsistentTree uniform2DDtNTreeLevel2 := by
  refine ⟨?_, isFluxConsistent_dtn2DMergeOp 2 _ fun _ ↦
    (uniform2DDtNTreeLevel1_wellPosed_and_fluxConsistent _).2⟩
  rw [uniform2DDtNTreeLevel2, isWellPosedTree_merge]
  refine ⟨?_, fun c ↦ (uniform2DDtNTreeLevel1_wellPosed_and_fluxConsistent _).1⟩
  have hD2 : ∀ i j : Fin 8,
      (dtn2DMergeOp 2).assembleD
        (fun c ↦ nodeT (uniform2DDtNTreeLevel1 fun c₂ _ ↦ (c.val : ℝ) + 4 * (c₂.val : ℝ) + 1))
        i j = (dtn2DD2Int48 i j : ℝ) / 48 := fun i j ↦ by
    have hT1 : (fun c : Fin 4 ↦ nodeT (uniform2DDtNTreeLevel1 fun c₂ _ ↦
        (c.val : ℝ) + 4 * (c₂.val : ℝ) + 1)) =
        fun _ ↦ ((48 : ℝ)⁻¹) • dtn2DT1Int48.map (Int.castRingHom ℝ) :=
      funext fun c ↦ by ext x y; simp [nodeT_uniform2DDtNTreeLevel1_eq, div_eq_inv_mul]
    have hD_hom : ∀ r c : MergeIntIdx2D 2,
        dtn2DMergeD (fun _ ↦ (((48 : ℝ)⁻¹) • dtn2DT1Int48.map (Int.castRingHom ℝ)).submatrix
            (sidePanelEquiv2D 2) (sidePanelEquiv2D 2)) r c =
          ((dtn2DMergeD (fun _ : Fin 4 ↦
              dtn2DT1Int48.submatrix (sidePanelEquiv2D 2) (sidePanelEquiv2D 2)) r c : ℤ) : ℝ) /
            48 := by
      rintro ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      fin_cases r₁ <;> fin_cases c₁ <;>
        · simp only [dtn2DMergeD_apply, Matrix.submatrix_apply, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul, eq_intCast]
          push_cast
          ring
    rw [hT1, dtn2DMergeOp_assembleD_apply, hD_hom, ← dtn2DMergeOp_assembleD_apply,
      dtn2DD2_int_match]
  exact (isStrictlyRowDiagDominant_of_int_div dtn2DD2Int48 48 (by norm_num) _ hD2
    dtn2DD2_int_diagDom).isUnit

/-! ### Section 5: Exact `ℤ[i]` Level-1 `T₁` and Level-2 `W₂` (`uniform2DItITreeLevel2`) -/

private def iti2DT0Int10 : Matrix (PanelIdx2D 1) (PanelIdx2D 1) GaussianInt :=
  fun r c ↦ (!![⟨-1, -7⟩, ⟨-4, 2⟩, ⟨-1, 3⟩, ⟨-4, 2⟩; ⟨-4, 2⟩, ⟨-1, -7⟩, ⟨-4, 2⟩, ⟨-1, 3⟩;
    ⟨-1, 3⟩, ⟨-4, 2⟩, ⟨-1, -7⟩, ⟨-4, 2⟩; ⟨-4, 2⟩, ⟨-1, 3⟩, ⟨-4, 2⟩, ⟨-1, -7⟩] :
    Matrix (Fin 4) (Fin 4) GaussianInt) r.1 c.1

private def iti2DD1InvInt17225 :
    Matrix (MergeItIIntIdx2D 1) (MergeItIIntIdx2D 1) GaussianInt :=
  fun r c ↦ (!![⟨10924, 1982⟩, ⟨1166, 2438⟩, ⟨1166, 2438⟩, ⟨524, 32⟩,
      ⟨659, 8587⟩, ⟨3176, -332⟩, ⟨984, 1112⟩, ⟨-1374, 968⟩;
    ⟨1166, 2438⟩, ⟨10924, 1982⟩, ⟨524, 32⟩, ⟨1166, 2438⟩,
      ⟨-1374, 968⟩, ⟨984, 1112⟩, ⟨3176, -332⟩, ⟨659, 8587⟩;
    ⟨1166, 2438⟩, ⟨524, 32⟩, ⟨10924, 1982⟩, ⟨1166, 2438⟩,
      ⟨3176, -332⟩, ⟨659, 8587⟩, ⟨-1374, 968⟩, ⟨984, 1112⟩;
    ⟨524, 32⟩, ⟨1166, 2438⟩, ⟨1166, 2438⟩, ⟨10924, 1982⟩,
      ⟨984, 1112⟩, ⟨-1374, 968⟩, ⟨659, 8587⟩, ⟨3176, -332⟩;
    ⟨659, 8587⟩, ⟨3176, -332⟩, ⟨-1374, 968⟩, ⟨984, 1112⟩,
      ⟨10924, 1982⟩, ⟨1166, 2438⟩, ⟨524, 32⟩, ⟨1166, 2438⟩;
    ⟨-1374, 968⟩, ⟨984, 1112⟩, ⟨659, 8587⟩, ⟨3176, -332⟩,
      ⟨1166, 2438⟩, ⟨10924, 1982⟩, ⟨1166, 2438⟩, ⟨524, 32⟩;
    ⟨984, 1112⟩, ⟨-1374, 968⟩, ⟨3176, -332⟩, ⟨659, 8587⟩,
      ⟨524, 32⟩, ⟨1166, 2438⟩, ⟨10924, 1982⟩, ⟨1166, 2438⟩;
    ⟨3176, -332⟩, ⟨659, 8587⟩, ⟨984, 1112⟩, ⟨-1374, 968⟩,
      ⟨1166, 2438⟩, ⟨524, 32⟩, ⟨1166, 2438⟩, ⟨10924, 1982⟩] :
    Matrix (Fin 8) (Fin 8) GaussianInt) r.1 c.1

/-- Exact Gaussian-integer-scaled `8 × 8` level-1 ItI matrix `17225 * T₁`. -/
def iti2DT1Int17225 : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-636, 1802⟩, ⟨-326, 1032⟩,
      ⟨-64, 1048⟩, ⟨51, 1318⟩, ⟨-636, 1802⟩, ⟨-9426, 3632⟩;
    ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-9426, 3632⟩, ⟨-636, 1802⟩,
      ⟨51, 1318⟩, ⟨-64, 1048⟩, ⟨-326, 1032⟩, ⟨-636, 1802⟩;
    ⟨-636, 1802⟩, ⟨-9426, 3632⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩,
      ⟨-636, 1802⟩, ⟨-326, 1032⟩, ⟨-64, 1048⟩, ⟨51, 1318⟩;
    ⟨-326, 1032⟩, ⟨-636, 1802⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩,
      ⟨-9426, 3632⟩, ⟨-636, 1802⟩, ⟨51, 1318⟩, ⟨-64, 1048⟩;
    ⟨-64, 1048⟩, ⟨51, 1318⟩, ⟨-636, 1802⟩, ⟨-9426, 3632⟩,
      ⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-636, 1802⟩, ⟨-326, 1032⟩;
    ⟨51, 1318⟩, ⟨-64, 1048⟩, ⟨-326, 1032⟩, ⟨-636, 1802⟩,
      ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-9426, 3632⟩, ⟨-636, 1802⟩;
    ⟨-636, 1802⟩, ⟨-326, 1032⟩, ⟨-64, 1048⟩, ⟨51, 1318⟩,
      ⟨-636, 1802⟩, ⟨-9426, 3632⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩;
    ⟨-9426, 3632⟩, ⟨-636, 1802⟩, ⟨51, 1318⟩, ⟨-64, 1048⟩,
      ⟨-326, 1032⟩, ⟨-636, 1802⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩]

@[simp, grind =] theorem iti2DT1Int17225_apply (r c : Fin 8) :
    iti2DT1Int17225 r c =
      (!![⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-636, 1802⟩, ⟨-326, 1032⟩,
          ⟨-64, 1048⟩, ⟨51, 1318⟩, ⟨-636, 1802⟩, ⟨-9426, 3632⟩;
        ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-9426, 3632⟩, ⟨-636, 1802⟩,
          ⟨51, 1318⟩, ⟨-64, 1048⟩, ⟨-326, 1032⟩, ⟨-636, 1802⟩;
        ⟨-636, 1802⟩, ⟨-9426, 3632⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩,
          ⟨-636, 1802⟩, ⟨-326, 1032⟩, ⟨-64, 1048⟩, ⟨51, 1318⟩;
        ⟨-326, 1032⟩, ⟨-636, 1802⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩,
          ⟨-9426, 3632⟩, ⟨-636, 1802⟩, ⟨51, 1318⟩, ⟨-64, 1048⟩;
        ⟨-64, 1048⟩, ⟨51, 1318⟩, ⟨-636, 1802⟩, ⟨-9426, 3632⟩,
          ⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-636, 1802⟩, ⟨-326, 1032⟩;
        ⟨51, 1318⟩, ⟨-64, 1048⟩, ⟨-326, 1032⟩, ⟨-636, 1802⟩,
          ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-9426, 3632⟩, ⟨-636, 1802⟩;
        ⟨-636, 1802⟩, ⟨-326, 1032⟩, ⟨-64, 1048⟩, ⟨51, 1318⟩,
          ⟨-636, 1802⟩, ⟨-9426, 3632⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩;
        ⟨-9426, 3632⟩, ⟨-636, 1802⟩, ⟨51, 1318⟩, ⟨-64, 1048⟩,
          ⟨-326, 1032⟩, ⟨-636, 1802⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩] :
        Matrix (Fin 8) (Fin 8) GaussianInt) r c := rfl

private def iti2DW2Int : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨438724581, -91154992⟩, ⟨-67233344, -40451392⟩, ⟨-12165656, 5241892⟩,
      ⟨-39045556, 25756192⟩, ⟨-23923956, 2064992⟩, ⟨-12165656, 5241892⟩,
      ⟨2202256, 20539408⟩, ⟨3801456, 2965008⟩;
    ⟨-67233344, -40451392⟩, ⟨438724581, -91154992⟩, ⟨-23923956, 2064992⟩,
      ⟨-81003256, -99129908⟩, ⟨-81003256, -99129908⟩, ⟨-39045556, 25756192⟩,
      ⟨-72815344, 70762608⟩, ⟨2202256, 20539408⟩;
    ⟨-12165656, 5241892⟩, ⟨-39045556, 25756192⟩, ⟨438724581, -91154992⟩,
      ⟨-67233344, -40451392⟩, ⟨2202256, 20539408⟩, ⟨3801456, 2965008⟩,
      ⟨-23923956, 2064992⟩, ⟨-12165656, 5241892⟩;
    ⟨-23923956, 2064992⟩, ⟨-81003256, -99129908⟩, ⟨-67233344, -40451392⟩,
      ⟨438724581, -91154992⟩, ⟨-72815344, 70762608⟩, ⟨2202256, 20539408⟩,
      ⟨-81003256, -99129908⟩, ⟨-39045556, 25756192⟩;
    ⟨-39045556, 25756192⟩, ⟨-81003256, -99129908⟩, ⟨2202256, 20539408⟩,
      ⟨-72815344, 70762608⟩, ⟨438724581, -91154992⟩, ⟨-67233344, -40451392⟩,
      ⟨-81003256, -99129908⟩, ⟨-23923956, 2064992⟩;
    ⟨-12165656, 5241892⟩, ⟨-23923956, 2064992⟩, ⟨3801456, 2965008⟩,
      ⟨2202256, 20539408⟩, ⟨-67233344, -40451392⟩, ⟨438724581, -91154992⟩,
      ⟨-39045556, 25756192⟩, ⟨-12165656, 5241892⟩;
    ⟨2202256, 20539408⟩, ⟨-72815344, 70762608⟩, ⟨-39045556, 25756192⟩,
      ⟨-81003256, -99129908⟩, ⟨-81003256, -99129908⟩, ⟨-23923956, 2064992⟩,
      ⟨438724581, -91154992⟩, ⟨-67233344, -40451392⟩;
    ⟨3801456, 2965008⟩, ⟨2202256, 20539408⟩, ⟨-12165656, 5241892⟩,
      ⟨-23923956, 2064992⟩, ⟨-39045556, 25756192⟩, ⟨-12165656, 5241892⟩,
      ⟨-67233344, -40451392⟩, ⟨438724581, -91154992⟩]

private def iti2DW2InvInt : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-593626755, 613355532⟩, ⟨-188953664, -21432128⟩, ⟨-43535608, 19360284⟩,
      ⟨-88815724, 28075344⟩, ⟨-85765164, -15585776⟩, ⟨-43535608, 19360284⟩,
      ⟨-48580304, 10312752⟩, ⟨-14433200, 11133872⟩;
    ⟨-188953664, -21432128⟩, ⟨-633775491, 433680140⟩, ⟨-85765164, -15585776⟩,
      ⟨-306731832, -122018764⟩, ⟨-306731832, -122018764⟩, ⟨-88815724, 28075344⟩,
      ⟨-108920016, -18778160⟩, ⟨-48580304, 10312752⟩;
    ⟨-43535608, 19360284⟩, ⟨-88815724, 28075344⟩, ⟨-593626755, 613355532⟩,
      ⟨-188953664, -21432128⟩, ⟨-48580304, 10312752⟩, ⟨-14433200, 11133872⟩,
      ⟨-85765164, -15585776⟩, ⟨-43535608, 19360284⟩;
    ⟨-85765164, -15585776⟩, ⟨-306731832, -122018764⟩, ⟨-188953664, -21432128⟩,
      ⟨-633775491, 433680140⟩, ⟨-108920016, -18778160⟩, ⟨-48580304, 10312752⟩,
      ⟨-306731832, -122018764⟩, ⟨-88815724, 28075344⟩;
    ⟨-88815724, 28075344⟩, ⟨-306731832, -122018764⟩, ⟨-48580304, 10312752⟩,
      ⟨-108920016, -18778160⟩, ⟨-633775491, 433680140⟩, ⟨-188953664, -21432128⟩,
      ⟨-306731832, -122018764⟩, ⟨-85765164, -15585776⟩;
    ⟨-43535608, 19360284⟩, ⟨-85765164, -15585776⟩, ⟨-14433200, 11133872⟩,
      ⟨-48580304, 10312752⟩, ⟨-188953664, -21432128⟩, ⟨-593626755, 613355532⟩,
      ⟨-88815724, 28075344⟩, ⟨-43535608, 19360284⟩;
    ⟨-48580304, 10312752⟩, ⟨-108920016, -18778160⟩, ⟨-88815724, 28075344⟩,
      ⟨-306731832, -122018764⟩, ⟨-306731832, -122018764⟩, ⟨-85765164, -15585776⟩,
      ⟨-633775491, 433680140⟩, ⟨-188953664, -21432128⟩;
    ⟨-14433200, 11133872⟩, ⟨-48580304, 10312752⟩, ⟨-43535608, 19360284⟩,
      ⟨-85765164, -15585776⟩, ⟨-88815724, 28075344⟩, ⟨-43535608, 19360284⟩,
      ⟨-188953664, -21432128⟩, ⟨-593626755, 613355532⟩]

private def iti2DD1GI10 : Matrix (MergeItIIntIdx2D 1) (MergeItIIntIdx2D 1) GaussianInt :=
  (⟨10, 0⟩ : GaussianInt) • (1 : Matrix (MergeItIIntIdx2D 1) (MergeItIIntIdx2D 1) GaussianInt) +
    (iti2DMergeD (fun _ : Fin 4 ↦ iti2DT0Int10) - 1)

private lemma iti2DD1_gi_inv (r c : MergeItIIntIdx2D 1) :
    (iti2DD1GI10 * iti2DD1InvInt17225) r c = if r = c then 172250 else 0 := by
  rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
  have hr0 : hr = 0 := Subsingleton.elim hr 0
  have hc0 : hc = 0 := Subsingleton.elim hc 0
  subst hr0 hc0; fin_cases r <;> fin_cases c <;> decide

private def iti2DA1Int : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-1, -7⟩, 0, 0, 0, 0, 0, 0, ⟨-4, 2⟩;
    0, ⟨-1, -7⟩, ⟨-4, 2⟩, 0, 0, 0, 0, 0;
    0, ⟨-4, 2⟩, ⟨-1, -7⟩, 0, 0, 0, 0, 0;
    0, 0, 0, ⟨-1, -7⟩, ⟨-4, 2⟩, 0, 0, 0;
    0, 0, 0, ⟨-4, 2⟩, ⟨-1, -7⟩, 0, 0, 0;
    0, 0, 0, 0, 0, ⟨-1, -7⟩, ⟨-4, 2⟩, 0;
    0, 0, 0, 0, 0, ⟨-4, 2⟩, ⟨-1, -7⟩, 0;
    ⟨-4, 2⟩, 0, 0, 0, 0, 0, 0, ⟨-1, -7⟩]

private def iti2DB1Int : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-4, 2⟩, ⟨-1, 3⟩, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, ⟨-4, 2⟩, ⟨-1, 3⟩, 0, 0;
    0, 0, 0, 0, ⟨-1, 3⟩, ⟨-4, 2⟩, 0, 0;
    0, 0, ⟨-4, 2⟩, ⟨-1, 3⟩, 0, 0, 0, 0;
    0, 0, ⟨-1, 3⟩, ⟨-4, 2⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, ⟨-4, 2⟩, ⟨-1, 3⟩;
    0, 0, 0, 0, 0, 0, ⟨-1, 3⟩, ⟨-4, 2⟩;
    ⟨-1, 3⟩, ⟨-4, 2⟩, 0, 0, 0, 0, 0, 0]

private def iti2DC1Int : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![0, ⟨-4, 2⟩, ⟨-1, 3⟩, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, ⟨-1, 3⟩, ⟨-4, 2⟩, 0;
    0, ⟨-1, 3⟩, ⟨-4, 2⟩, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, ⟨-4, 2⟩, ⟨-1, 3⟩, 0;
    ⟨-4, 2⟩, 0, 0, 0, 0, 0, 0, ⟨-1, 3⟩;
    0, 0, 0, ⟨-4, 2⟩, ⟨-1, 3⟩, 0, 0, 0;
    0, 0, 0, ⟨-1, 3⟩, ⟨-4, 2⟩, 0, 0, 0;
    ⟨-1, 3⟩, 0, 0, 0, 0, 0, 0, ⟨-4, 2⟩]

private def iti2DBD1InvInt : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-56140, 14980⟩, ⟨-26410, 23370⟩, ⟨-10160, -5880⟩, ⟨-10640, 1980⟩,
      ⟨-21340, -38120⟩, ⟨-16360, 9520⟩, ⟨-8340, 7380⟩, ⟨-22860, -13230⟩;
    ⟨-21340, -38120⟩, ⟨-16360, 9520⟩, ⟨-22860, -13230⟩, ⟨-8340, 7380⟩,
      ⟨-56140, 14980⟩, ⟨-26410, 23370⟩, ⟨-10640, 1980⟩, ⟨-10160, -5880⟩;
    ⟨-22860, -13230⟩, ⟨-8340, 7380⟩, ⟨-21340, -38120⟩, ⟨-16360, 9520⟩,
      ⟨-26410, 23370⟩, ⟨-56140, 14980⟩, ⟨-10160, -5880⟩, ⟨-10640, 1980⟩;
    ⟨-10160, -5880⟩, ⟨-10640, 1980⟩, ⟨-56140, 14980⟩, ⟨-26410, 23370⟩,
      ⟨-16360, 9520⟩, ⟨-21340, -38120⟩, ⟨-22860, -13230⟩, ⟨-8340, 7380⟩;
    ⟨-10640, 1980⟩, ⟨-10160, -5880⟩, ⟨-26410, 23370⟩, ⟨-56140, 14980⟩,
      ⟨-8340, 7380⟩, ⟨-22860, -13230⟩, ⟨-21340, -38120⟩, ⟨-16360, 9520⟩;
    ⟨-8340, 7380⟩, ⟨-22860, -13230⟩, ⟨-16360, 9520⟩, ⟨-21340, -38120⟩,
      ⟨-10640, 1980⟩, ⟨-10160, -5880⟩, ⟨-56140, 14980⟩, ⟨-26410, 23370⟩;
    ⟨-16360, 9520⟩, ⟨-21340, -38120⟩, ⟨-8340, 7380⟩, ⟨-22860, -13230⟩,
      ⟨-10160, -5880⟩, ⟨-10640, 1980⟩, ⟨-26410, 23370⟩, ⟨-56140, 14980⟩;
    ⟨-26410, 23370⟩, ⟨-56140, 14980⟩, ⟨-10640, 1980⟩, ⟨-10160, -5880⟩,
      ⟨-22860, -13230⟩, ⟨-8340, 7380⟩, ⟨-16360, 9520⟩, ⟨-21340, -38120⟩]

private def iti2DD12Int : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-636, 1802⟩, ⟨-326, 1032⟩, 0, 0, 0, 0;
    ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-9426, 3632⟩, ⟨-636, 1802⟩, 0, 0, 0, 0;
    0, 0, 0, 0, ⟨-636, 1802⟩, ⟨-326, 1032⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩;
    0, 0, 0, 0, ⟨-9426, 3632⟩, ⟨-636, 1802⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩;
    ⟨-636, 1802⟩, ⟨-9426, 3632⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩, 0, 0, 0, 0;
    ⟨-326, 1032⟩, ⟨-636, 1802⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, 0, 0, 0, 0;
    0, 0, 0, 0, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-636, 1802⟩, ⟨-9426, 3632⟩;
    0, 0, 0, 0, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-326, 1032⟩, ⟨-636, 1802⟩]

private def iti2DD21Int : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-326, 1032⟩, ⟨-636, 1802⟩, 0, 0, 0, 0;
    ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-636, 1802⟩, ⟨-9426, 3632⟩, 0, 0, 0, 0;
    0, 0, 0, 0, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩, ⟨-9426, 3632⟩, ⟨-636, 1802⟩;
    0, 0, 0, 0, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, ⟨-636, 1802⟩, ⟨-326, 1032⟩;
    0, 0, 0, 0, ⟨-9426, 3632⟩, ⟨-636, 1802⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩;
    0, 0, 0, 0, ⟨-636, 1802⟩, ⟨-326, 1032⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩;
    ⟨-326, 1032⟩, ⟨-636, 1802⟩, ⟨-3964, -12602⟩, ⟨-2224, 1968⟩, 0, 0, 0, 0;
    ⟨-636, 1802⟩, ⟨-9426, 3632⟩, ⟨-2224, 1968⟩, ⟨-3964, -12602⟩, 0, 0, 0, 0]

private def iti2DD1InvMat : Matrix (Fin 8) (Fin 8) GaussianInt :=
  fun r c ↦ iti2DD1InvInt17225 (⟨r.val, r.isLt⟩, 0) (⟨c.val, c.isLt⟩, 0)

private lemma iti2DT1_gi_id (r c : Fin 8) :
    let T0 := iti2DT0Int10.submatrix (sidePanelEquiv2D 1).symm (sidePanelEquiv2D 1).symm
    (((⟨172250, 0⟩ : GaussianInt) • (iti2DMergeOp 1).assembleA (fun _ ↦ T0) -
      (iti2DMergeOp 1).assembleB (fun _ ↦ T0) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv iti2DD1InvInt17225 *
        (iti2DMergeOp 1).assembleC (fun _ ↦ T0) : Matrix (Fin 8) (Fin 8) GaussianInt) r c) =
      ((⟨100, 0⟩ : GaussianInt) • iti2DT1Int17225) r c := by
  intro T0
  have hA : (iti2DMergeOp 1).assembleA (fun _ ↦ T0) = iti2DA1Int := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> decide
  have hB : (iti2DMergeOp 1).assembleB (fun _ ↦ T0) = iti2DB1Int := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> decide
  have hC : (iti2DMergeOp 1).assembleC (fun _ ↦ T0) = iti2DC1Int := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> decide
  have hD : Matrix.reindex finProdFinEquiv finProdFinEquiv iti2DD1InvInt17225 =
      iti2DD1InvMat := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> decide
  have hBD : iti2DB1Int * iti2DD1InvMat = iti2DBD1InvInt := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> decide
  have hFin : ∀ a b : Fin 8,
      (((⟨172250, 0⟩ : GaussianInt) • iti2DA1Int - iti2DBD1InvInt * iti2DC1Int :
        Matrix (Fin 8) (Fin 8) GaussianInt) a b) =
        ((⟨100, 0⟩ : GaussianInt) • iti2DT1Int17225) a b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rw [hA, hB, hC, hD, hBD]; exact hFin r c

private lemma iti2DW2_gi_match (r c : Fin 8) :
    let T1 : Fin 4 → Matrix (PanelIdx2D 2) (PanelIdx2D 2) GaussianInt :=
      fun _ ↦ iti2DT1Int17225.submatrix (sidePanelEquiv2D 2) (sidePanelEquiv2D 2)
    (((⟨296700625, 0⟩ : GaussianInt) • (1 : Matrix (Fin 8) (Fin 8) GaussianInt) -
      Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DMergeD12 T1) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DMergeD21 T1)) r c) =
      iti2DW2Int r c := by
  intro T1
  have hD12 : Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DMergeD12 T1) =
      iti2DD12Int := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> decide
  have hD21 : Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DMergeD21 T1) =
      iti2DD21Int := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> decide
  have hFin : ∀ a b : Fin 8,
      (((⟨296700625, 0⟩ : GaussianInt) • (1 : Matrix (Fin 8) (Fin 8) GaussianInt) -
        iti2DD12Int * iti2DD21Int) a b) = iti2DW2Int a b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rw [hD12, hD21]; exact hFin r c

private lemma iti2DW2_gi_inv (r c : Fin 8) :
    (iti2DW2Int * iti2DW2InvInt) r c =
      if r = c then ⟨-186424550454699375, 327932029440567500⟩ else 0 := by
  fin_cases r <;> fin_cases c <;> decide

private lemma iti2DLeaf_entry_gi (r c : PanelIdx2D 1) :
    poisson2DLeafItI r c = ((iti2DT0Int10 r c : GaussianInt) : ℂ) / 10 := by
  rw [poisson2DLeafItI_eq]; rcases r with ⟨r, _⟩; rcases c with ⟨c, _⟩
  fin_cases r <;> fin_cases c <;>
    simp [iti2DT0Int10, GaussianInt.toComplex_def']
  all_goals ring

/-- Exact `8 × 8` evaluation of `nodeT (uniform2DItITreeLevel1 fI)`: `17225 * T₁` equals the
Gaussian-integer matrix `iti2DT1Int17225`. -/
theorem nodeT_uniform2DItITreeLevel1_eq (fI : Fin 4 → Fin ((3 - 2) ^ 2) → ℂ) (r c : Fin 8) :
    nodeT (uniform2DItITreeLevel1 fI) r c = ((iti2DT1Int17225 r c : GaussianInt) : ℂ) / 17225 := by
  let T0Z : Matrix (Fin (4 * 1)) (Fin (4 * 1)) GaussianInt :=
    iti2DT0Int10.submatrix (sidePanelEquiv2D 1).symm (sidePanelEquiv2D 1).symm
  have hTleaf : ∀ c' : Fin 4, nodeT (.leaf (poisson2DLeafItIProb (fI c'))) =
      ((10 : ℂ)⁻¹) • T0Z.map GaussianInt.toComplex := fun c' ↦ by
    ext x y
    rw [nodeT_leaf, poisson2DLeafItIProb_localT, Matrix.submatrix_apply, iti2DLeaf_entry_gi]
    simp [T0Z, div_eq_inv_mul]
  have hTfn : (fun c' ↦ nodeT (.leaf (poisson2DLeafItIProb (fI c')))) =
      fun _ ↦ ((10 : ℂ)⁻¹) • T0Z.map GaussianInt.toComplex := funext hTleaf
  have hAsmA : (iti2DMergeOp 1).assembleA (fun c' ↦ nodeT (.leaf (poisson2DLeafItIProb (fI c')))) =
      ((10 : ℂ)⁻¹) • ((iti2DMergeOp 1).assembleA (fun _ ↦ T0Z)).map GaussianInt.toComplex := by
    rw [hTfn]; ext x y
    simp only [iti2DMergeOp_assembleA_apply, iti2DMergeA_apply, dtn2DMergeA_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul]
    split_ifs <;> simp
  have hAsmB : (iti2DMergeOp 1).assembleB (fun c' ↦ nodeT (.leaf (poisson2DLeafItIProb (fI c')))) =
      ((10 : ℂ)⁻¹) • ((iti2DMergeOp 1).assembleB (fun _ ↦ T0Z)).map GaussianInt.toComplex := by
    rw [hTfn]; ext x y
    simp only [iti2DMergeOp_assembleB_apply, iti2DMergeB_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul]
    split <;> simp
  have hAsmC : (iti2DMergeOp 1).assembleC (fun c' ↦ nodeT (.leaf (poisson2DLeafItIProb (fI c')))) =
      ((10 : ℂ)⁻¹) • ((iti2DMergeOp 1).assembleC (fun _ ↦ T0Z)).map GaussianInt.toComplex := by
    rw [hTfn]; ext x y
    simp only [iti2DMergeOp_assembleC_apply, iti2DMergeC_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul]
    split <;> simp
  have hDinv : ((iti2DMergeOp 1).assembleD
      (fun c' ↦ nodeT (.leaf (poisson2DLeafItIProb (fI c')))))⁻¹ =
      ((17225 : ℂ)⁻¹) • (Matrix.reindex finProdFinEquiv finProdFinEquiv iti2DD1InvInt17225).map
        GaussianInt.toComplex := by
    apply Matrix.inv_eq_right_inv
    have hD_eq : (iti2DMergeOp 1).assembleD
        (fun c' ↦ nodeT (.leaf (poisson2DLeafItIProb (fI c')))) =
        ((10 : ℂ)⁻¹) • (Matrix.reindex finProdFinEquiv finProdFinEquiv iti2DD1GI10).map
          GaussianInt.toComplex := by
      rw [hTfn]; ext x y
      rw [iti2DMergeOp_assembleD_apply, iti2DMergeD_apply]
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply, iti2DD1GI10, Matrix.add_apply, Matrix.sub_apply, iti2DMergeD_apply,
        smul_eq_mul,
        (finProdFinEquiv : MergeItIIntIdx2D 1 ≃ Fin (8 * 1)).symm.injective.eq_iff]
      by_cases heq : x = y
      · subst heq; simp only [↓reduceIte, T0Z]
        split <;> simp [GaussianInt.toComplex_def'] <;> ring
      · simp only [heq, ↓reduceIte, T0Z]
        split <;> simp
    rw [hD_eq, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul]
    ext x y
    have hD1 : (Matrix.reindex finProdFinEquiv finProdFinEquiv iti2DD1GI10 *
        Matrix.reindex finProdFinEquiv finProdFinEquiv iti2DD1InvInt17225) x y =
        (iti2DD1GI10 * iti2DD1InvInt17225) (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) := by
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv : MergeItIIntIdx2D 1 ≃ Fin (8 * 1))]
      simp only [Equiv.symm_apply_apply]
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hD1, iti2DD1_gi_inv,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul]
    simp only [(finProdFinEquiv : MergeItIIntIdx2D 1 ≃ Fin (8 * 1)).symm.injective.eq_iff]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, map_ofNat]; norm_num
    · simp only [hxy, ↓reduceIte, map_zero, mul_zero]
  rw [uniform2DItITreeLevel1, nodeT_merge, mergeT_apply, Matrix.sub_apply, hAsmA, hAsmB, hAsmC,
    hDinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  have hc172 : ((⟨172250, 0⟩ : GaussianInt) : ℂ) = 172250 := by simp [GaussianInt.toComplex_def']
  have hc100 : ((⟨100, 0⟩ : GaussianInt) : ℂ) = 100 := by simp [GaussianInt.toComplex_def']
  have hgi := congrArg (fun z : GaussianInt ↦ ((z : GaussianInt) : ℂ) / 1722500)
    (iti2DT1_gi_id r c)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, GaussianInt.toComplex_sub,
    GaussianInt.toComplex_mul, hc172, hc100] at hgi
  dsimp only [T0Z]
  linear_combination hgi

/-- Level-2 (`16`-leaf) 2D ItI tree well-posedness and flux consistency, via exact Schur complement
`iti2DSchurW` invertibility in `GaussianInt`. -/
theorem uniform2DItITreeLevel2_wellPosed_and_fluxConsistent :
    IsWellPosedTree uniform2DItITreeLevel2 ∧
      IsFluxConsistentTree uniform2DItITreeLevel2 := by
  refine ⟨?_, isFluxConsistent_iti2DMergeOp 2 _ fun _ ↦
    (uniform2DItITreeLevel1_wellPosed_and_fluxConsistent _).2⟩
  rw [uniform2DItITreeLevel2, isWellPosedTree_merge]
  refine ⟨?_, fun c ↦ (uniform2DItITreeLevel1_wellPosed_and_fluxConsistent _).1⟩
  let T1 : Fin 4 → Matrix (PanelIdx2D 2) (PanelIdx2D 2) ℂ :=
    fun c₁ ↦ (nodeT (uniform2DItITreeLevel1 fun c₂ _ ↦
      ((c₁.val : ℂ) + 1) + ((c₂.val : ℂ) + 1) * Complex.I)).submatrix
      (sidePanelEquiv2D 2) (sidePanelEquiv2D 2)
  let T1Z : Fin 4 → Matrix (PanelIdx2D 2) (PanelIdx2D 2) GaussianInt :=
    fun _ ↦ iti2DT1Int17225.submatrix (sidePanelEquiv2D 2) (sidePanelEquiv2D 2)
  have hT1 : ∀ c, T1 c = ((17225 : ℂ)⁻¹) • (T1Z c).map GaussianInt.toComplex := fun c ↦ by
    ext p q
    simp only [T1, T1Z, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      nodeT_uniform2DItITreeLevel1_eq, div_eq_inv_mul]
  have hT1fn : T1 = fun c ↦ ((17225 : ℂ)⁻¹) • (T1Z c).map GaussianInt.toComplex := funext hT1
  have hW_eq : Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DSchurW T1) =
      ((296700625 : ℂ)⁻¹) • iti2DW2Int.map GaussianInt.toComplex := by
    ext r c
    have hD12 : iti2DMergeD12 T1 =
        ((17225 : ℂ)⁻¹) • (iti2DMergeD12 T1Z).map GaussianInt.toComplex := by
      rw [hT1fn]; ext x y
      simp only [iti2DMergeD12_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      split <;> simp
    have hD21 : iti2DMergeD21 T1 =
        ((17225 : ℂ)⁻¹) • (iti2DMergeD21 T1Z).map GaussianInt.toComplex := by
      rw [hT1fn]; ext x y
      simp only [iti2DMergeD21_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      split <;> simp
    have hm := congrArg (fun z : GaussianInt ↦ ((z : GaussianInt) : ℂ) / 296700625)
      (iti2DW2_gi_match r c)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      GaussianInt.toComplex_sub, GaussianInt.toComplex_mul] at hm
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, iti2DSchurW_apply, Matrix.sub_apply,
      Matrix.one_apply, hD12, hD21]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul,
      (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm.injective.eq_iff]
    have hmul : (iti2DMergeD12 T1Z * iti2DMergeD21 T1Z) (finProdFinEquiv.symm r)
        (finProdFinEquiv.symm c) =
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DMergeD12 T1Z) *
          Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DMergeD21 T1Z)) r c := by
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8)]
      simp only [Equiv.symm_apply_apply]
    rw [hmul]
    have hcW : ((⟨296700625, 0⟩ : GaussianInt) : ℂ) = 296700625 := by
      simp [GaussianInt.toComplex_def']
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, map_one, hcW] at hm ⊢; linear_combination hm
    · simp only [hrc, ↓reduceIte, mul_zero, map_zero] at hm ⊢; linear_combination hm
  let s : ℂ := ((⟨-186424550454699375, 327932029440567500⟩ : GaussianInt) : ℂ) / 296700625
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp [s, GaussianInt.toComplex_def'] at hre
  let Winv : Matrix (Fin 8) (Fin 8) ℂ := (s⁻¹) • iti2DW2InvInt.map GaussianInt.toComplex
  have hWmul : Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DSchurW T1) * Winv = 1 := by
    rw [hW_eq, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul]
    ext r c
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, iti2DW2_gi_inv, Matrix.one_apply,
      smul_eq_mul, smul_eq_mul]
    split_ifs
    · have hs_eq : ((⟨-186424550454699375, 327932029440567500⟩ : GaussianInt) : ℂ) =
          296700625 * s := by
        dsimp only [s]; ring
      rw [hs_eq]; field_simp [hs_ne]
    · simp
  have hWunit : IsUnit (iti2DSchurW T1) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self finProdFinEquiv (iti2DSchurW T1)]
    have hdet : (Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DSchurW T1)).det * Winv.det =
        1 := by
      rw [← Matrix.det_mul, hWmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hD_eq : (iti2DMergeOp 2).assembleD (fun c ↦ nodeT (uniform2DItITreeLevel1 fun c₂ _ ↦
      ((c.val : ℂ) + 1) + ((c₂.val : ℂ) + 1) * Complex.I)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (iti2DMergeD T1) := rfl
  rw [hD_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact (isUnit_iti2DMergeD_iff_isUnit_schurW T1).mpr hWunit

/-! ### Section 6: Global Exactness & Recomputation Instantiations (`L = 2`, 16 Leaves) -/

/-- Global exactness, batched leaf recomputation, and depth-`1` complete-subtree recomputation
instantiated on the `16`-leaf uniform 2D DtN solver tree `uniform2DDtNTreeLevel2`. -/
theorem uniform2DDtNTreeLevel2_exactness_and_recomputation {BatchIdx : Type*}
    (batchOf : TreeLeafIdx uniform2DDtNTreeLevel2 → BatchIdx) (gRoot : Fin (4 * (2 * 2)) → ℝ) :
    (∀ l : TreeLeafIdx uniform2DDtNTreeLevel2,
      leafCollocationEval uniform2DDtNTreeLevel2 (fullHPSSolve uniform2DDtNTreeLevel2 gRoot) l =
        leafSourceVec uniform2DDtNTreeLevel2 l) ∧
    (∀ l : TreeLeafIdx uniform2DDtNTreeLevel2,
      leafBoundaryTrace uniform2DDtNTreeLevel2 (fullHPSSolve uniform2DDtNTreeLevel2 gRoot) l =
        leafInterpolatedBoundary uniform2DDtNTreeLevel2
          (propagatedLeafBoundary uniform2DDtNTreeLevel2 gRoot) l) ∧
    AllInternalMergeSystemsHold uniform2DDtNTreeLevel2 gRoot ∧
    treeOutgoingFlux uniform2DDtNTreeLevel2 gRoot =
      nodeT uniform2DDtNTreeLevel2 *ᵥ gRoot + nodeH uniform2DDtNTreeLevel2 ∧
    leafRecomputationSolve uniform2DDtNTreeLevel2 batchOf gRoot =
      fullHPSSolve uniform2DDtNTreeLevel2 gRoot ∧
    subtreeRecomputationSolve (subtreeCutAtTopDepth 1 uniform2DDtNTreeLevel2) gRoot =
      fullHPSSolve uniform2DDtNTreeLevel2 gRoot := by
  have ⟨hwp, hfc⟩ := uniform2DDtNTreeLevel2_wellPosed_and_fluxConsistent
  obtain ⟨hCol, hBdry, hSys, hOut⟩ :=
    fullHPSSolve_global_exactness uniform2DDtNTreeLevel2 hwp hfc gRoot
  exact ⟨hCol, hBdry, hSys, hOut,
    leafRecomputationSolve_eq_fullHPSSolve uniform2DDtNTreeLevel2 batchOf gRoot,
    subtreeRecomputationSolve_eq_fullHPSSolve
      (subtreeCutAtTopDepth 1 uniform2DDtNTreeLevel2) gRoot⟩

/-- Global exactness, batched leaf recomputation, and depth-`1` complete-subtree recomputation
instantiated on the `16`-leaf uniform 2D ItI solver tree `uniform2DItITreeLevel2`. -/
theorem uniform2DItITreeLevel2_exactness_and_recomputation {BatchIdx : Type*}
    (batchOf : TreeLeafIdx uniform2DItITreeLevel2 → BatchIdx) (gRoot : Fin (4 * (2 * 2)) → ℂ) :
    (∀ l : TreeLeafIdx uniform2DItITreeLevel2,
      leafCollocationEval uniform2DItITreeLevel2 (fullHPSSolve uniform2DItITreeLevel2 gRoot) l =
        leafSourceVec uniform2DItITreeLevel2 l) ∧
    (∀ l : TreeLeafIdx uniform2DItITreeLevel2,
      leafBoundaryTrace uniform2DItITreeLevel2 (fullHPSSolve uniform2DItITreeLevel2 gRoot) l =
        leafInterpolatedBoundary uniform2DItITreeLevel2
          (propagatedLeafBoundary uniform2DItITreeLevel2 gRoot) l) ∧
    AllInternalMergeSystemsHold uniform2DItITreeLevel2 gRoot ∧
    treeOutgoingFlux uniform2DItITreeLevel2 gRoot =
      nodeT uniform2DItITreeLevel2 *ᵥ gRoot + nodeH uniform2DItITreeLevel2 ∧
    leafRecomputationSolve uniform2DItITreeLevel2 batchOf gRoot =
      fullHPSSolve uniform2DItITreeLevel2 gRoot ∧
    subtreeRecomputationSolve (subtreeCutAtTopDepth 1 uniform2DItITreeLevel2) gRoot =
      fullHPSSolve uniform2DItITreeLevel2 gRoot := by
  have ⟨hwp, hfc⟩ := uniform2DItITreeLevel2_wellPosed_and_fluxConsistent
  obtain ⟨hCol, hBdry, hSys, hOut⟩ :=
    fullHPSSolve_global_exactness uniform2DItITreeLevel2 hwp hfc gRoot
  exact ⟨hCol, hBdry, hSys, hOut,
    leafRecomputationSolve_eq_fullHPSSolve uniform2DItITreeLevel2 batchOf gRoot,
    subtreeRecomputationSolve_eq_fullHPSSolve
      (subtreeCutAtTopDepth 1 uniform2DItITreeLevel2) gRoot⟩

end Papers.arxiv_2503_17535
