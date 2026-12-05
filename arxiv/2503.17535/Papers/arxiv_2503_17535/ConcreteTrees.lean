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

public import Papers.arxiv_2503_17535.ConcreteTrees.TwoDimUniform
public import Papers.arxiv_2503_17535.HierarchicalMerge.DtN3D

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Multi-Level Three-Dimensional Uniform DtN HPS Solver Trees

Concrete multi-level 3D uniform Dirichlet-to-Neumann (DtN) Hierarchical Poincaré--Steklov (HPS)
solver trees instantiated on the `p = 3, q = 1` 3D Poisson operators from `arXiv:2503.17535`:

* **3D exterior boundary alignment**: `mergeExtEquiv3D` aligning `MergeExtIdx3D q` with
  `PanelIdx3D (2 * q)`, and physical subpanel coordinate coincidence `panelPoint3D_mergeExtEquiv3D`
  (with `q = 1` midpoint corollary).
* **Concrete 3D merge operator**: `dtn3DMergeOp` as an `HPSMergeOperator`, with
  `isFluxConsistent_dtn3DMergeOp` deduced from `dtn3DMerge_constraints_iff`.
* **Concrete 1-level (`8`-leaf) and 2-level (`64`-leaf) 3D Poisson DtN trees**:
  `poisson3DLeafDtNProb`, `uniform3DDtNTreeLevel1`, and `uniform3DDtNTreeLevel2`, together with
  well-posedness (`Matrix.IsStrictlyRowDiagDominant.isUnit` on the `48 × 48` level-2 matrix `D₂`
  via the `O_h`-symmetric `24 × 24` level-1 DtN matrix `1260 * T₁`), global exactness, and batched
  leaf and subtree recomputation equivalences (`subtreeCutAtTopDepth 1`).

## Source correspondence

* `appendix_3D_DtN_uniform.tex` (Appendix C.1–C.2).
* `hardware_acceleration.tex` (Sections 4.1–4.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Geometric 3D Exterior Boundary Alignment (`mergeExtEquiv3D`) -/

/-- Mapping between exterior child quadrant pairs `(o, b) : Fin 8 × Fin 3` and parent
`2 × 2`-subpanel face coordinates `Fin 6 × (Fin 2 × Fin 2)`. -/
def extQuadEquiv3D : Fin 8 × Fin 3 ≃ Fin 6 × (Fin 2 × Fin 2) where
  toFun ob :=
    match ob.1.val, ob.2.val with
    | 0, 0 => (0, (0, 0)) | 0, 1 => (2, (0, 0)) | 0, _ => (4, (0, 0))
    | 1, 0 => (1, (0, 0)) | 1, 1 => (2, (1, 0)) | 1, _ => (4, (1, 0))
    | 2, 0 => (1, (1, 0)) | 2, 1 => (3, (1, 0)) | 2, _ => (4, (1, 1))
    | 3, 0 => (0, (1, 0)) | 3, 1 => (3, (0, 0)) | 3, _ => (4, (0, 1))
    | 4, 0 => (0, (0, 1)) | 4, 1 => (2, (0, 1)) | 4, _ => (5, (0, 0))
    | 5, 0 => (1, (0, 1)) | 5, 1 => (2, (1, 1)) | 5, _ => (5, (1, 0))
    | 6, 0 => (1, (1, 1)) | 6, 1 => (3, (1, 1)) | 6, _ => (5, (1, 1))
    | _, 0 => (0, (1, 1)) | _, 1 => (3, (0, 1)) | _, _ => (5, (0, 1))
  invFun fbuv :=
    match fbuv.1.val, fbuv.2.1.val, fbuv.2.2.val with
    | 0, 0, 0 => (0, 0) | 0, 1, 0 => (3, 0) | 0, 0, 1 => (4, 0) | 0, _, _ => (7, 0)
    | 1, 0, 0 => (1, 0) | 1, 1, 0 => (2, 0) | 1, 0, 1 => (5, 0) | 1, _, _ => (6, 0)
    | 2, 0, 0 => (0, 1) | 2, 1, 0 => (1, 1) | 2, 0, 1 => (4, 1) | 2, _, _ => (5, 1)
    | 3, 0, 0 => (3, 1) | 3, 1, 0 => (2, 1) | 3, 0, 1 => (7, 1) | 3, _, _ => (6, 1)
    | 4, 0, 0 => (0, 2) | 4, 1, 0 => (1, 2) | 4, 0, 1 => (3, 2) | 4, _, _ => (2, 2)
    | _, 0, 0 => (4, 2) | _, 1, 0 => (5, 2) | _, 0, 1 => (7, 2) | _, _, _ => (6, 2)
  left_inv := by decide
  right_inv := by decide

/-- Bijection matching the `8 * (3 * q ^ 2)` child exterior boundary indices `MergeExtIdx3D q` to
the `6 * (2 * q) ^ 2` parent exterior subpanel indices `PanelIdx3D (2 * q)`. -/
def mergeExtEquiv3D (q : ℕ) : MergeExtIdx3D q ≃ PanelIdx3D (2 * q) where
  toFun oj :=
    let bk := extPanelEquiv3D q oj.2
    let kuv := facePairEquiv q bk.2
    let fbuv := extQuadEquiv3D (oj.1, bk.1)
    (fbuv.1, (finProdFinEquiv (fbuv.2.1, kuv.1), finProdFinEquiv (fbuv.2.2, kuv.2)))
  invFun fuv :=
    let bu := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.1
    let bv := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.2
    let ob := extQuadEquiv3D.symm (fuv.1, (bu.1, bv.1))
    (ob.1, (extPanelEquiv3D q).symm (ob.2, (facePairEquiv q).symm (bu.2, bv.2)))
  left_inv oj := by
    rcases oj with ⟨o, j⟩
    rcases (extPanelEquiv3D q).symm.surjective j with ⟨⟨b, k⟩, rfl⟩
    rcases (facePairEquiv q).symm.surjective k with ⟨⟨ku, kv⟩, rfl⟩
    dsimp only
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, extQuadEquiv3D.symm_apply_apply]
  right_inv fuv := by
    rcases fuv with ⟨f, u, v⟩
    rcases (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).surjective u with ⟨⟨bu, ku⟩, rfl⟩
    rcases (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).surjective v with ⟨⟨bv, kv⟩, rfl⟩
    dsimp only
    simp only [Equiv.symm_apply_apply, extQuadEquiv3D.apply_symm_apply, Equiv.apply_symm_apply]

theorem mergeExtEquiv3D_def (q : ℕ) :
    ⇑(mergeExtEquiv3D q) = fun oj ↦
      let bk := extPanelEquiv3D q oj.2; let kuv := facePairEquiv q bk.2
      let fbuv := extQuadEquiv3D (oj.1, bk.1)
      (fbuv.1, (finProdFinEquiv (fbuv.2.1, kuv.1), finProdFinEquiv (fbuv.2.2, kuv.2))) := rfl

@[simp, grind =] theorem mergeExtEquiv3D_apply (q : ℕ) (oj : MergeExtIdx3D q) :
    mergeExtEquiv3D q oj =
      let bk := extPanelEquiv3D q oj.2; let kuv := facePairEquiv q bk.2
      let fbuv := extQuadEquiv3D (oj.1, bk.1)
      (fbuv.1, (finProdFinEquiv (fbuv.2.1, kuv.1), finProdFinEquiv (fbuv.2.2, kuv.2))) := rfl

@[simp, grind =] theorem mergeExtEquiv3D_symm_apply (q : ℕ) (fuv : PanelIdx3D (2 * q)) :
    (mergeExtEquiv3D q).symm fuv =
      let bu := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.1
      let bv := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.2
      let ob := extQuadEquiv3D.symm (fuv.1, (bu.1, bv.1))
      (ob.1, (extPanelEquiv3D q).symm (ob.2, (facePairEquiv q).symm (bu.2, bv.2))) := rfl

/-- Physical 3D Gauss--Legendre coordinate on the two-by-two subpanel faces of
`[x₀, x₁] × [y₀, y₁] × [z₀, z₁]` split at `(xₘ, yₘ, zₘ)`. -/
noncomputable def compositePanelPoint3D (q : ℕ) (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ)
    (fuv : PanelIdx3D (2 * q)) : ℝ × ℝ × ℝ :=
  let bu := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.1
  let bv := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.2
  let x := fun (b : Fin 2) (k : Fin q) ↦
    affineNode (if b = 0 then x₀ else xₘ) (if b = 0 then xₘ else x₁) (glNode q k)
  let y := fun (b : Fin 2) (k : Fin q) ↦
    affineNode (if b = 0 then y₀ else yₘ) (if b = 0 then yₘ else y₁) (glNode q k)
  let z := fun (b : Fin 2) (k : Fin q) ↦
    affineNode (if b = 0 then z₀ else zₘ) (if b = 0 then zₘ else z₁) (glNode q k)
  match fuv.1.val with
  | 0 => (x₀, y bu.1 bu.2, z bv.1 bv.2)
  | 1 => (x₁, y bu.1 bu.2, z bv.1 bv.2)
  | 2 => (x bu.1 bu.2, y₀, z bv.1 bv.2)
  | 3 => (x bu.1 bu.2, y₁, z bv.1 bv.2)
  | 4 => (x bu.1 bu.2, y bv.1 bv.2, z₀)
  | _ => (x bu.1 bu.2, y bv.1 bv.2, z₁)

theorem compositePanelPoint3D_def (q : ℕ) (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ)
    (fuv : PanelIdx3D (2 * q)) :
    compositePanelPoint3D q x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ fuv =
      let bu := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.1
      let bv := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.2
      let x := fun (b : Fin 2) (k : Fin q) ↦
        affineNode (if b = 0 then x₀ else xₘ) (if b = 0 then xₘ else x₁) (glNode q k)
      let y := fun (b : Fin 2) (k : Fin q) ↦
        affineNode (if b = 0 then y₀ else yₘ) (if b = 0 then yₘ else y₁) (glNode q k)
      let z := fun (b : Fin 2) (k : Fin q) ↦
        affineNode (if b = 0 then z₀ else zₘ) (if b = 0 then zₘ else z₁) (glNode q k)
      match fuv.1.val with
      | 0 => (x₀, y bu.1 bu.2, z bv.1 bv.2) | 1 => (x₁, y bu.1 bu.2, z bv.1 bv.2)
      | 2 => (x bu.1 bu.2, y₀, z bv.1 bv.2) | 3 => (x bu.1 bu.2, y₁, z bv.1 bv.2)
      | 4 => (x bu.1 bu.2, y bv.1 bv.2, z₀) | _ => (x bu.1 bu.2, y bv.1 bv.2, z₁) := rfl

@[simp, grind =] theorem compositePanelPoint3D_apply (q : ℕ) (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ)
    (fuv : PanelIdx3D (2 * q)) :
    compositePanelPoint3D q x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ fuv =
      let bu := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.1
      let bv := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm fuv.2.2
      let x := fun (b : Fin 2) (k : Fin q) ↦
        affineNode (if b = 0 then x₀ else xₘ) (if b = 0 then xₘ else x₁) (glNode q k)
      let y := fun (b : Fin 2) (k : Fin q) ↦
        affineNode (if b = 0 then y₀ else yₘ) (if b = 0 then yₘ else y₁) (glNode q k)
      let z := fun (b : Fin 2) (k : Fin q) ↦
        affineNode (if b = 0 then z₀ else zₘ) (if b = 0 then zₘ else z₁) (glNode q k)
      match fuv.1.val with
      | 0 => (x₀, y bu.1 bu.2, z bv.1 bv.2) | 1 => (x₁, y bu.1 bu.2, z bv.1 bv.2)
      | 2 => (x bu.1 bu.2, y₀, z bv.1 bv.2) | 3 => (x bu.1 bu.2, y₁, z bv.1 bv.2)
      | 4 => (x bu.1 bu.2, y bv.1 bv.2, z₀) | _ => (x bu.1 bu.2, y bv.1 bv.2, z₁) := rfl

private lemma octantBounds3D_eq (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ) (o : Fin 8) :
    octantBounds3D x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ o =
      match o.val with
      | 0 => ((x₀, xₘ), (y₀, yₘ), (z₀, zₘ)) | 1 => ((xₘ, x₁), (y₀, yₘ), (z₀, zₘ))
      | 2 => ((xₘ, x₁), (yₘ, y₁), (z₀, zₘ)) | 3 => ((x₀, xₘ), (yₘ, y₁), (z₀, zₘ))
      | 4 => ((x₀, xₘ), (y₀, yₘ), (zₘ, z₁)) | 5 => ((xₘ, x₁), (y₀, yₘ), (zₘ, z₁))
      | 6 => ((xₘ, x₁), (yₘ, y₁), (zₘ, z₁)) | _ => ((x₀, xₘ), (yₘ, y₁), (zₘ, z₁)) := rfl

/-- Physical 3D Gauss--Legendre node coincidence across `mergeExtEquiv3D` for every `q`. -/
theorem panelPoint3D_mergeExtEquiv3D (q : ℕ) (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ)
    (o : Fin 8) (j : Fin (3 * q ^ 2)) :
    let box := octantBounds3D x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ o
    panelPoint3D q box.1.1 box.1.2 box.2.1.1 box.2.1.2 box.2.2.1 box.2.2.2
        (childExtIdx3D q o j) =
      compositePanelPoint3D q x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ (mergeExtEquiv3D q (o, j)) := by
  rcases hj : extPanelEquiv3D q j with ⟨b, k⟩
  fin_cases o <;> fin_cases b <;>
    simp [octantBounds3D_eq, childExtIdx3D_apply, childExtFace3D_apply, mergeExtEquiv3D_apply,
      compositePanelPoint3D_apply, panelPoint3D_apply, extQuadEquiv3D, hj]

/-- Explicit `q = 1` midpoint coordinate verification for `panelPoint3D_mergeExtEquiv3D`. -/
theorem panelPoint3D_mergeExtEquiv3D_one (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) (o : Fin 8) (j : Fin (3 * 1 ^ 2)) :
    let xₘ := (x₀ + x₁) / 2; let yₘ := (y₀ + y₁) / 2; let zₘ := (z₀ + z₁) / 2
    let box := octantBounds3D x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ o
    panelPoint3D 1 box.1.1 box.1.2 box.2.1.1 box.2.1.2 box.2.2.1 box.2.2.2
        (childExtIdx3D 1 o j) =
      let fuv := mergeExtEquiv3D 1 (o, j)
      let x := fun u : Fin 2 ↦ if u = 0 then (3 * x₀ + x₁) / 4 else (x₀ + 3 * x₁) / 4
      let y := fun u : Fin 2 ↦ if u = 0 then (3 * y₀ + y₁) / 4 else (y₀ + 3 * y₁) / 4
      let z := fun u : Fin 2 ↦ if u = 0 then (3 * z₀ + z₁) / 4 else (z₀ + 3 * z₁) / 4
      match fuv.1.val with
      | 0 => (x₀, y fuv.2.1, z fuv.2.2) | 1 => (x₁, y fuv.2.1, z fuv.2.2)
      | 2 => (x fuv.2.1, y₀, z fuv.2.2) | 3 => (x fuv.2.1, y₁, z fuv.2.2)
      | 4 => (x fuv.2.1, y fuv.2.2, z₀) | _ => (x fuv.2.1, y fuv.2.2, z₁) := by
  dsimp only
  rw [panelPoint3D_mergeExtEquiv3D]
  generalize mergeExtEquiv3D 1 (o, j) = fuv
  rcases fuv with ⟨f, u, v⟩
  have hgl0 : Quadrature.gaussLegendreUnitNodes 0 0 = 1 / 2 :=
    Quadrature.gaussLegendreUnitNodes_zero_zero
  have h01 : ∀ x : Fin (2 * 1),
      (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin (2 * 1)).symm x =
        if x.val = 0 then (0, 0) else (1, 0) := by decide
  fin_cases f <;> fin_cases u <;> fin_cases v <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [compositePanelPoint3D_apply, affineNode_apply, glNode_apply, hgl0, h01] <;> ring

/-! ### Section 2: Concrete 3D DtN `HPSMergeOperator` (`dtn3DMergeOp`) -/

/-- Exterior index equivalence combining `mergeExtEquiv3D` and `panelEquiv3D`. -/
def mergeExtFinEquiv3D (q : ℕ) : MergeExtIdx3D q ≃ Fin (6 * (2 * q) ^ 2) :=
  (mergeExtEquiv3D q).trans (panelEquiv3D (2 * q))

theorem mergeExtFinEquiv3D_def (q : ℕ) :
    mergeExtFinEquiv3D q = (mergeExtEquiv3D q).trans (panelEquiv3D (2 * q)) := rfl

@[simp, grind =] theorem mergeExtFinEquiv3D_apply (q : ℕ) (oj : MergeExtIdx3D q) :
    mergeExtFinEquiv3D q oj = panelEquiv3D (2 * q) (mergeExtEquiv3D q oj) := rfl

/-- Outward normal-flux jump summed across the `12` interior interfaces `9..20` of a 3D DtN
octree merge. -/
def dtnJump3D {𝕜 : Type*} [CommRing 𝕜] (q : ℕ) (uChild : Fin 8 → Fin (6 * q ^ 2) → 𝕜)
    (i : Fin (12 * q ^ 2)) : 𝕜 :=
  let sk := (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2)).symm i
  uChild (ifaceFirstChild sk.1) (panelEquiv3D q (ifaceFirstIdx3D q sk.1 sk.2)) +
    uChild (ifaceSecondChild sk.1) (panelEquiv3D q (ifaceSecondIdx3D q sk.1 sk.2))

theorem dtnJump3D_def {𝕜 : Type*} [CommRing 𝕜] (q : ℕ) (uChild : Fin 8 → Fin (6 * q ^ 2) → 𝕜)
    (i : Fin (12 * q ^ 2)) :
    dtnJump3D q uChild i =
      let sk := (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2)).symm i
      uChild (ifaceFirstChild sk.1) (panelEquiv3D q (ifaceFirstIdx3D q sk.1 sk.2)) +
        uChild (ifaceSecondChild sk.1) (panelEquiv3D q (ifaceSecondIdx3D q sk.1 sk.2)) := rfl

@[simp, grind =] theorem dtnJump3D_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (uChild : Fin 8 → Fin (6 * q ^ 2) → 𝕜) (i : Fin (12 * q ^ 2)) :
    dtnJump3D q uChild i =
      let sk := (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2)).symm i
      uChild (ifaceFirstChild sk.1) (panelEquiv3D q (ifaceFirstIdx3D q sk.1 sk.2)) +
        uChild (ifaceSecondChild sk.1) (panelEquiv3D q (ifaceSecondIdx3D q sk.1 sk.2)) := rfl

/-- Concrete 3D DtN 8-to-1 `HPSMergeOperator` built from `dtn3DMergeA/B/C/D/HExt/HInt` and
`dtn3DChildG`. -/
def dtn3DMergeOp {𝕜 : Type*} [CommRing 𝕜] (q : ℕ) :
    HPSMergeOperator 𝕜 (6 * (2 * q) ^ 2) (12 * q ^ 2) (Fin 8) (fun _ ↦ 6 * q ^ 2) where
  assembleA T := Matrix.reindex (mergeExtFinEquiv3D q) (mergeExtFinEquiv3D q)
    (dtn3DMergeA fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
  assembleB T := Matrix.reindex (mergeExtFinEquiv3D q) finProdFinEquiv
    (dtn3DMergeB fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
  assembleC T := Matrix.reindex finProdFinEquiv (mergeExtFinEquiv3D q)
    (dtn3DMergeC fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
  assembleD T := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (dtn3DMergeD fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
  assembleHExt h := dtn3DMergeHExt (fun o p ↦ h o (panelEquiv3D q p)) ∘
    (mergeExtFinEquiv3D q).symm
  assembleHInt h := dtn3DMergeHInt (fun o p ↦ h o (panelEquiv3D q p)) ∘ finProdFinEquiv.symm
  childBoundary gExt gInt o j :=
    dtn3DChildG (gExt ∘ mergeExtFinEquiv3D q) (gInt ∘ finProdFinEquiv) o ((panelEquiv3D q).symm j)
  extractUExt uChild j :=
    let oj := (mergeExtFinEquiv3D q).symm j
    uChild oj.1 (panelEquiv3D q (childExtIdx3D q oj.1 oj.2))
  interfaceJump _ := dtnJump3D q

@[simp, grind =] theorem dtn3DMergeOp_assembleA_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (T : Fin 8 → Matrix (Fin (6 * q ^ 2)) (Fin (6 * q ^ 2)) 𝕜)
    (r c : Fin (6 * (2 * q) ^ 2)) :
    (dtn3DMergeOp q).assembleA T r c =
      dtn3DMergeA (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
        ((mergeExtFinEquiv3D q).symm r) ((mergeExtFinEquiv3D q).symm c) := rfl

@[simp, grind =] theorem dtn3DMergeOp_assembleB_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (T : Fin 8 → Matrix (Fin (6 * q ^ 2)) (Fin (6 * q ^ 2)) 𝕜)
    (r : Fin (6 * (2 * q) ^ 2)) (c : Fin (12 * q ^ 2)) :
    (dtn3DMergeOp q).assembleB T r c =
      dtn3DMergeB (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
        ((mergeExtFinEquiv3D q).symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem dtn3DMergeOp_assembleC_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (T : Fin 8 → Matrix (Fin (6 * q ^ 2)) (Fin (6 * q ^ 2)) 𝕜)
    (r : Fin (12 * q ^ 2)) (c : Fin (6 * (2 * q) ^ 2)) :
    (dtn3DMergeOp q).assembleC T r c =
      dtn3DMergeC (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
        (finProdFinEquiv.symm r) ((mergeExtFinEquiv3D q).symm c) := rfl

@[simp, grind =] theorem dtn3DMergeOp_assembleD_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (T : Fin 8 → Matrix (Fin (6 * q ^ 2)) (Fin (6 * q ^ 2)) 𝕜) (r c : Fin (12 * q ^ 2)) :
    (dtn3DMergeOp q).assembleD T r c =
      dtn3DMergeD (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q))
        (finProdFinEquiv.symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem dtn3DMergeOp_assembleHExt_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (h : Fin 8 → Fin (6 * q ^ 2) → 𝕜) (j : Fin (6 * (2 * q) ^ 2)) :
    (dtn3DMergeOp q).assembleHExt h j =
      dtn3DMergeHExt (fun o p ↦ h o (panelEquiv3D q p)) ((mergeExtFinEquiv3D q).symm j) := rfl

@[simp, grind =] theorem dtn3DMergeOp_assembleHInt_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (h : Fin 8 → Fin (6 * q ^ 2) → 𝕜) (i : Fin (12 * q ^ 2)) :
    (dtn3DMergeOp q).assembleHInt h i =
      dtn3DMergeHInt (fun o p ↦ h o (panelEquiv3D q p)) (finProdFinEquiv.symm i) := rfl

@[simp, grind =] theorem dtn3DMergeOp_childBoundary_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (gExt : Fin (6 * (2 * q) ^ 2) → 𝕜) (gInt : Fin (12 * q ^ 2) → 𝕜) (o : Fin 8)
    (j : Fin (6 * q ^ 2)) :
    (dtn3DMergeOp q).childBoundary gExt gInt o j =
      dtn3DChildG (gExt ∘ mergeExtFinEquiv3D q) (gInt ∘ finProdFinEquiv) o
        ((panelEquiv3D q).symm j) := rfl

@[simp, grind =] theorem dtn3DMergeOp_extractUExt_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (uChild : Fin 8 → Fin (6 * q ^ 2) → 𝕜) (j : Fin (6 * (2 * q) ^ 2)) :
    (dtn3DMergeOp q).extractUExt uChild j =
      let oj := (mergeExtFinEquiv3D q).symm j
      uChild oj.1 (panelEquiv3D q (childExtIdx3D q oj.1 oj.2)) := rfl

@[simp, grind =] theorem dtn3DMergeOp_interfaceJump_apply {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (gInt : Fin (12 * q ^ 2) → 𝕜) (uChild : Fin 8 → Fin (6 * q ^ 2) → 𝕜)
    (i : Fin (12 * q ^ 2)) :
    (dtn3DMergeOp q).interfaceJump gInt uChild i = dtnJump3D q uChild i := rfl

private lemma submatrix_mulVec_equiv3D {𝕜 α β γ δ : Type*} [CommRing 𝕜] [Fintype β] [Fintype δ]
    (e1 : α ≃ γ) (e2 : β ≃ δ) (M : Matrix γ δ 𝕜) (v : β → 𝕜) :
    M.submatrix e1 e2 *ᵥ v = (M *ᵥ (v ∘ e2.symm)) ∘ e1 := by
  ext r; simp [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e2]

private lemma dtn3D_assemble_mulVec_ext {𝕜 : Type*} [CommRing 𝕜] {q : ℕ}
    (T : Fin 8 → Matrix (Fin (6 * q ^ 2)) (Fin (6 * q ^ 2)) 𝕜)
    (gExt : Fin (6 * (2 * q) ^ 2) → 𝕜) (gInt : Fin (12 * q ^ 2) → 𝕜)
    (j : Fin (6 * (2 * q) ^ 2)) :
    ((dtn3DMergeOp q).assembleA T *ᵥ gExt + (dtn3DMergeOp q).assembleB T *ᵥ gInt) j =
      (dtn3DMergeA (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q)) *ᵥ
        (gExt ∘ mergeExtFinEquiv3D q) +
        dtn3DMergeB (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q)) *ᵥ
          (gInt ∘ finProdFinEquiv)) ((mergeExtFinEquiv3D q).symm j) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (mergeExtFinEquiv3D q),
    ← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2))]
  simp only [dtn3DMergeOp_assembleA_apply, dtn3DMergeOp_assembleB_apply,
    Equiv.symm_apply_apply, Function.comp_apply]

private lemma dtn3D_assemble_mulVec_int {𝕜 : Type*} [CommRing 𝕜] {q : ℕ}
    (T : Fin 8 → Matrix (Fin (6 * q ^ 2)) (Fin (6 * q ^ 2)) 𝕜)
    (gExt : Fin (6 * (2 * q) ^ 2) → 𝕜) (gInt : Fin (12 * q ^ 2) → 𝕜)
    (i : Fin (12 * q ^ 2)) :
    ((dtn3DMergeOp q).assembleC T *ᵥ gExt + (dtn3DMergeOp q).assembleD T *ᵥ gInt) i =
      (dtn3DMergeC (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q)) *ᵥ
        (gExt ∘ mergeExtFinEquiv3D q) +
        dtn3DMergeD (fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q)) *ᵥ
          (gInt ∘ finProdFinEquiv)) (finProdFinEquiv.symm i) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (mergeExtFinEquiv3D q),
    ← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2))]
  simp only [dtn3DMergeOp_assembleC_apply, dtn3DMergeOp_assembleD_apply,
    Equiv.symm_apply_apply, Function.comp_apply]

private lemma isInr_childBdryEquiv3D_ifaceFirst (q : ℕ) (s : Fin 12) (k : Fin (q ^ 2)) :
    ∃ x, (childBdryEquiv3D q (ifaceFirstChild s)).symm (ifaceFirstIdx3D q s k) = .inr x := by
  fin_cases s <;>
    first
    | exact ⟨.inl k, by rw [Equiv.symm_apply_eq]; rfl⟩
    | exact ⟨.inr (.inl k), by rw [Equiv.symm_apply_eq]; rfl⟩
    | exact ⟨.inr (.inr k), by rw [Equiv.symm_apply_eq]; rfl⟩

private lemma isInr_childBdryEquiv3D_ifaceSecond (q : ℕ) (s : Fin 12) (k : Fin (q ^ 2)) :
    ∃ x, (childBdryEquiv3D q (ifaceSecondChild s)).symm (ifaceSecondIdx3D q s k) = .inr x := by
  fin_cases s <;>
    first
    | exact ⟨.inl k, by rw [Equiv.symm_apply_eq]; rfl⟩
    | exact ⟨.inr (.inl k), by rw [Equiv.symm_apply_eq]; rfl⟩
    | exact ⟨.inr (.inr k), by rw [Equiv.symm_apply_eq]; rfl⟩

/-- Flux consistency of `dtn3DMergeOp` for every `q`, deduced from
`dtn3DMerge_constraints_iff`. -/
theorem isFluxConsistent_dtn3DMergeOp {𝕜 : Type*} [CommRing 𝕜] (q : ℕ)
    (children : ∀ _ : Fin 8, HPSSolverTree 𝕜 (6 * q ^ 2))
    (hch : ∀ o, IsFluxConsistentTree (children o)) :
    IsFluxConsistentTree (.merge (dtn3DMergeOp q) children) := by
  rw [isFluxConsistentTree_merge]
  refine ⟨fun T h gExt gInt ↦ ?_, hch⟩
  let Tp : Fin 8 → Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜 :=
    fun o ↦ (T o).submatrix (panelEquiv3D q) (panelEquiv3D q)
  let hp : Fin 8 → PanelIdx3D q → 𝕜 := fun o p ↦ h o (panelEquiv3D q p)
  let uChild : ∀ o : Fin 8, Fin (6 * q ^ 2) → 𝕜 :=
    fun o ↦ T o *ᵥ (dtn3DMergeOp q).childBoundary gExt gInt o + h o
  let u : Fin 8 → PanelIdx3D q → 𝕜 := fun o p ↦ uChild o (panelEquiv3D q p)
  have hu : ∀ o : Fin 8,
      u o = Tp o *ᵥ dtn3DChildG (gExt ∘ mergeExtFinEquiv3D q) (gInt ∘ finProdFinEquiv) o +
        hp o := fun o ↦ by
    ext p; dsimp only [u, uChild, Tp, hp]
    rw [Pi.add_apply, Pi.add_apply, submatrix_mulVec_equiv3D]
    rfl
  let h0 : Fin 8 → PanelIdx3D q → 𝕜 := fun o p ↦
    match (childBdryEquiv3D q o).symm p with
    | .inl _ => hp o p
    | .inr _ => hp o p - u o p
  let u0 : Fin 8 → PanelIdx3D q → 𝕜 := fun o ↦
    Tp o *ᵥ dtn3DChildG (gExt ∘ mergeExtFinEquiv3D q) (gInt ∘ finProdFinEquiv) o + h0 o
  have hu0Ext : ∀ (o : Fin 8) (j : Fin (3 * q ^ 2)),
      u o (childExtIdx3D q o j) = u0 o (childExtIdx3D q o j) := fun o j ↦ by
    have hsy : (childBdryEquiv3D q o).symm (childExtIdx3D q o j) = .inl j :=
      (childBdryEquiv3D q o).symm_apply_apply (.inl j)
    have hu_o := congrFun (hu o) (childExtIdx3D q o j)
    dsimp only [u0, Pi.add_apply, h0]; rw [hsy]; exact hu_o
  have hu0First : ∀ (s : Fin 12) (k : Fin (q ^ 2)),
      u0 (ifaceFirstChild s) (ifaceFirstIdx3D q s k) = 0 := fun s k ↦ by
    rcases isInr_childBdryEquiv3D_ifaceFirst q s k with ⟨x, hx⟩
    have hdiff := congrFun (hu (ifaceFirstChild s)) (ifaceFirstIdx3D q s k)
    dsimp only [u0, Pi.add_apply, h0] at hdiff ⊢; rw [hx]; dsimp only; linear_combination -hdiff
  have hu0Second : ∀ (s : Fin 12) (k : Fin (q ^ 2)),
      u0 (ifaceSecondChild s) (ifaceSecondIdx3D q s k) = 0 := fun s k ↦ by
    rcases isInr_childBdryEquiv3D_ifaceSecond q s k with ⟨x, hx⟩
    have hdiff := congrFun (hu (ifaceSecondChild s)) (ifaceSecondIdx3D q s k)
    dsimp only [u0, Pi.add_apply, h0] at hdiff ⊢; rw [hx]; dsimp only; linear_combination -hdiff
  obtain ⟨hSysE, hSysI⟩ := (dtn3DMerge_constraints_iff Tp h0 u0
    (gExt ∘ mergeExtFinEquiv3D q) (fun oj ↦ u oj.1 (childExtIdx3D q oj.1 oj.2))
    (gInt ∘ finProdFinEquiv) (fun _ ↦ rfl)).mp
    ⟨hu0Ext, fun s k ↦ by rw [hu0First s k, hu0Second s k, add_zero]⟩
  have hExt0 : dtn3DMergeHExt h0 = dtn3DMergeHExt hp := by
    ext ⟨o, j⟩
    have hsy : (childBdryEquiv3D q o).symm (childExtIdx3D q o j) = .inl j :=
      (childBdryEquiv3D q o).symm_apply_apply (.inl j)
    dsimp only [dtn3DMergeHExt_apply, h0]; rw [hsy]
  have hInt0 : ∀ sk : MergeIntIdx3D q,
      dtn3DMergeHInt h0 sk = dtn3DMergeHInt hp sk -
        (dtn3DMergeOp q).interfaceJump gInt uChild (finProdFinEquiv sk) := by
    intro ⟨s, k⟩
    rcases isInr_childBdryEquiv3D_ifaceFirst q s k with ⟨x₁, hx₁⟩
    rcases isInr_childBdryEquiv3D_ifaceSecond q s k with ⟨x₂, hx₂⟩
    rw [dtn3DMergeOp_interfaceJump_apply]; dsimp only [dtnJump3D]
    rw [Equiv.symm_apply_apply]
    dsimp only [dtn3DMergeHInt_apply, h0]
    rw [hx₁, hx₂]; dsimp only [u]; ring
  refine ⟨?_, ?_⟩
  · ext j
    have he := congrFun hSysE ((mergeExtFinEquiv3D q).symm j)
    rw [hExt0] at he
    conv_rhs => rw [Pi.add_apply, dtn3D_assemble_mulVec_ext, dtn3DMergeOp_assembleHExt_apply]
    rw [dtn3DMergeOp_extractUExt_apply]
    change u _ _ = _
    simp only [Pi.sub_apply] at he
    linear_combination -he
  · ext i
    rcases hi : (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2)).symm i with ⟨s, k⟩
    have happ : (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2)) (s, k) = i :=
      hi ▸ finProdFinEquiv.apply_symm_apply i
    have hi' := congrFun hSysI (s, k)
    simp only [Pi.neg_apply] at hi'
    rw [hInt0 (s, k), happ] at hi'
    conv_rhs => rw [Pi.add_apply, dtn3D_assemble_mulVec_int, dtn3DMergeOp_assembleHInt_apply]
    rw [hi]
    linear_combination -hi'

/-! ### Section 3: Concrete `p = 3, q = 1` 3D Leaf Problem and Multi-Level Trees -/

/-- Concrete `p = 3, q = 1` 3D Poisson DtN leaf problem. -/
noncomputable def poisson3DLeafDtNProb (fI : Fin ((3 - 2) ^ 3) → ℝ) :
    HPSLeafProblem ℝ (3 ^ 3) (3 ^ 3 - (3 - 2) ^ 3) ((3 - 2) ^ 3) (6 * 1 ^ 2) :=
  .dtn (splitEquiv3D (p := 3) (by omega)) (laplacian3D 3) (dtnInterpP3D 3 1) (dtnDiffQ3D 3 1) fI

/-- Local Poincaré--Steklov matrix of `poisson3DLeafDtNProb fI` equals reindexed
`poisson3DLeafDtN`. -/
@[simp, grind =] theorem poisson3DLeafDtNProb_localT (fI : Fin ((3 - 2) ^ 3) → ℝ) :
    (poisson3DLeafDtNProb fI).localT =
      poisson3DLeafDtN.submatrix (panelEquiv3D 1).symm (panelEquiv3D 1).symm := by
  ext r c
  rw [poisson3DLeafDtNProb, HPSLeafProblem.localT_dtn, Matrix.submatrix_apply,
    poisson3DLeafDtN_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Local well-posedness of `poisson3DLeafDtNProb fI`. -/
theorem poisson3DLeafDtNProb_isWellPosed (fI : Fin ((3 - 2) ^ 3) → ℝ) :
    (poisson3DLeafDtNProb fI).IsWellPosed := by
  rw [poisson3DLeafDtNProb, HPSLeafProblem.isWellPosed_dtn]
  exact poisson3D_three_interior_submatrix.2

/-- Level-1 (`8`-leaf) uniform 3D DtN HPS solver tree. -/
noncomputable def uniform3DDtNTreeLevel1 (fI : Fin 8 → Fin ((3 - 2) ^ 3) → ℝ) :
    HPSSolverTree ℝ (6 * (2 * 1) ^ 2) :=
  .merge (dtn3DMergeOp 1) fun o ↦ .leaf (poisson3DLeafDtNProb (fI o))

/-- Bijection between leaf indices of `uniform3DDtNTreeLevel1 fI` and `Fin 8`. -/
noncomputable def uniform3DDtNTreeLevel1LeafEquiv (fI : Fin 8 → Fin ((3 - 2) ^ 3) → ℝ) :
    TreeLeafIdx (uniform3DDtNTreeLevel1 fI) ≃ Fin 8 where
  toFun l := by
    dsimp only [uniform3DDtNTreeLevel1] at l
    exact match l with | .child o₂ _ => o₂
  invFun o₂ := TreeLeafIdx.child o₂ TreeLeafIdx.here
  left_inv l := by
    dsimp only [uniform3DDtNTreeLevel1] at l
    cases l with | child o₂ l' => cases l'; rfl
  right_inv _ := rfl

/-- Level-2 (`64`-leaf) uniform 3D DtN HPS solver tree with distinct nonzero leaf sources. -/
noncomputable def uniform3DDtNTreeLevel2 : HPSSolverTree ℝ (6 * (2 * 2) ^ 2) :=
  .merge (dtn3DMergeOp 2) fun o₁ ↦
    uniform3DDtNTreeLevel1 fun o₂ _ ↦ (o₁.val : ℝ) + 8 * (o₂.val : ℝ) + 1

private lemma submatrix_leafDtN3D (fI : Fin 8 → Fin ((3 - 2) ^ 3) → ℝ) (o : Fin 8) :
    (nodeT (.leaf (poisson3DLeafDtNProb (fI o)))).submatrix
        (panelEquiv3D 1) (panelEquiv3D 1) = poisson3DLeafDtN := by
  ext p q; simp [nodeT_leaf, poisson3DLeafDtNProb_localT]

/-- Level-1 (`8`-leaf) 3D DtN tree well-posedness and flux consistency. -/
theorem uniform3DDtNTreeLevel1_wellPosed_and_fluxConsistent
    (fI : Fin 8 → Fin ((3 - 2) ^ 3) → ℝ) :
    IsWellPosedTree (uniform3DDtNTreeLevel1 fI) ∧
      IsFluxConsistentTree (uniform3DDtNTreeLevel1 fI) := by
  refine ⟨?_, isFluxConsistent_dtn3DMergeOp 1 _ fun _ ↦ trivial⟩
  rw [uniform3DDtNTreeLevel1, isWellPosedTree_merge]
  refine ⟨?_, fun o ↦ poisson3DLeafDtNProb_isWellPosed (fI o)⟩
  have hD : (dtn3DMergeOp 1).assembleD
      (fun o ↦ nodeT (.leaf (poisson3DLeafDtNProb (fI o)))) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (dtn3DMergeD (fun _ : Fin 8 ↦ poisson3DLeafDtN)) := by
    ext r c; rw [dtn3DMergeOp_assembleD_apply]; simp_rw [submatrix_leafDtN3D]; rfl
  rw [hD, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact poisson3D_three_dtn3DMergeD_isUnit.2.1

/-! ### Section 4: Exact Level-1 `T₁` (`1260 * T₁`) and Level-2 `D₂` Invertibility -/

private def dtn3DT0Int6 : Matrix (PanelIdx3D 1) (PanelIdx3D 1) ℤ :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then 7 else if r.1.val / 2 = c.1.val / 2 then 1 else -2

private def dtn3DD1InvInt315 : Matrix (MergeIntIdx3D 1) (MergeIntIdx3D 1) ℤ :=
  fun r c ↦ (!![
    151, 28, 10, 28, 10, 7, 4, 7, 28, 28, 7, 7;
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
    7, 7, 28, 28, 7, 7, 28, 28, 10, 4, 10, 151] : Matrix (Fin 12) (Fin 12) ℤ) r.1 c.1

/-- Integer center coordinate and face index of subpanel `r : Fin 24` on `[-2, 2]^3` under
`O_h` symmetry. -/
def subpanelCenter3D (r : Fin 24) : (ℤ × ℤ × ℤ) × Fin 6 :=
  let f : Fin 6 := ⟨r.val / 4, by omega⟩
  let u : ℤ := if (r.val % 4) / 2 = 0 then -1 else 1
  let v : ℤ := if r.val % 2 = 0 then -1 else 1
  match f.val with
  | 0 => ((-2, u, v), f)
  | 1 => ((2, u, v), f)
  | 2 => ((u, -2, v), f)
  | 3 => ((u, 2, v), f)
  | 4 => ((u, v, -2), f)
  | _ => ((u, v, 2), f)

/-- Exact integer-scaled `24 × 24` level-1 DtN matrix `1260 * T₁` via `O_h` subpanel symmetry. -/
def dtn3DT1Int1260 : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun r c ↦
    let pf1 := subpanelCenter3D r; let pf2 := subpanelCenter3D c
    let d2 := (pf1.1.1 - pf2.1.1) ^ 2 + (pf1.1.2.1 - pf2.1.2.1) ^ 2 +
      (pf1.1.2.2 - pf2.1.2.2) ^ 2
    if pf1.2 = pf2.2 then
      match d2 with | 0 => 1319 | 4 => -82 | _ => -28
    else if pf1.2.val / 2 = pf2.2.val / 2 then
      match d2 with | 16 => -7 | 20 => 2 | _ => -4
    else
      match d2 with | 2 => -448 | 6 => -79 | 10 => 8 | 14 => -13 | 18 => -16 | _ => -7

theorem dtn3DT1Int1260_def :
    dtn3DT1Int1260 = Matrix.of fun r c ↦
      let pf1 := subpanelCenter3D r; let pf2 := subpanelCenter3D c
      let d2 := (pf1.1.1 - pf2.1.1) ^ 2 + (pf1.1.2.1 - pf2.1.2.1) ^ 2 +
        (pf1.1.2.2 - pf2.1.2.2) ^ 2
      if pf1.2 = pf2.2 then
        match d2 with | 0 => 1319 | 4 => -82 | _ => -28
      else if pf1.2.val / 2 = pf2.2.val / 2 then
        match d2 with | 16 => -7 | 20 => 2 | _ => -4
      else
        match d2 with | 2 => -448 | 6 => -79 | 10 => 8 | 14 => -13 | 18 => -16 | _ => -7 := rfl

@[simp, grind =] theorem dtn3DT1Int1260_apply (r c : Fin 24) :
    dtn3DT1Int1260 r c =
      let pf1 := subpanelCenter3D r; let pf2 := subpanelCenter3D c
      let d2 := (pf1.1.1 - pf2.1.1) ^ 2 + (pf1.1.2.1 - pf2.1.2.1) ^ 2 +
        (pf1.1.2.2 - pf2.1.2.2) ^ 2
      if pf1.2 = pf2.2 then
        match d2 with | 0 => 1319 | 4 => -82 | _ => -28
      else if pf1.2.val / 2 = pf2.2.val / 2 then
        match d2 with | 16 => -7 | 20 => 2 | _ => -4
      else
        match d2 with | 2 => -448 | 6 => -79 | 10 => 8 | 14 => -13 | 18 => -16 | _ => -7 := rfl

private lemma fin_one_sq_eq_zero (k : Fin (1 ^ 2)) : k = 0 := by
  have hk := k.isLt; change k.val < 1 at hk; exact Fin.ext (by omega)

private lemma iface_mem_childSec3D' (o : Fin 8) (s : Fin 12) :
    (o = ifaceFirstChild s ∨ o = ifaceSecondChild s) ↔
      s = childFstSec3D o ∨ s = childSndSec3D o ∨ s = childThdSec3D o := by
  revert o s; decide

private lemma childSec3D_ne' (o : Fin 8) :
    childFstSec3D o ≠ childSndSec3D o ∧ childFstSec3D o ≠ childThdSec3D o ∧
      childSndSec3D o ≠ childThdSec3D o := by
  revert o; decide

private lemma dtn3DD1_int_inv (r c : MergeIntIdx3D 1) :
    (dtn3DMergeD (fun _ : Fin 8 ↦ dtn3DT0Int6) * dtn3DD1InvInt315) r c =
      if r = c then 1890 else 0 := by
  rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
  have hr0 : hr = 0 := fin_one_sq_eq_zero hr
  have hc0 : hc = 0 := fin_one_sq_eq_zero hc
  subst hr0 hc0
  fin_cases r <;> fin_cases c <;> decide

private lemma sum_fin12_eq_three {α : Type*} [AddCommMonoid α]
    (s₁ s₂ s₃ : Fin 12) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (f : Fin 12 → α) (hf : ∀ s, s ≠ s₁ → s ≠ s₂ → s ≠ s₃ → f s = 0) :
    (∑ s : Fin 12, f s) = f s₁ + f s₂ + f s₃ := by
  have hs : ∀ s : Fin 12, f s =
      (if s = s₁ then f s₁ else 0) + (if s = s₂ then f s₂ else 0) +
        (if s = s₃ then f s₃ else 0) := fun s ↦ by
    by_cases h1 : s = s₁
    · subst h1; simp [h12, h13]
    · by_cases h2 : s = s₂
      · subst h2; simp [h1, h23]
      · by_cases h3 : s = s₃
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3, hf s h1 h2 h3]
  calc (∑ s : Fin 12, f s) = ∑ s : Fin 12,
      ((if s = s₁ then f s₁ else 0) + (if s = s₂ then f s₂ else 0) +
        (if s = s₃ then f s₃ else 0)) := Finset.sum_congr rfl fun s _ ↦ hs s
    _ = f s₁ + f s₂ + f s₃ := by simp [Finset.sum_add_distrib]

private lemma dtn3DB1_sparse_mul (T0 : Matrix (Fin (6 * 1 ^ 2)) (Fin (6 * 1 ^ 2)) ℤ)
    (Dinv : Matrix (MergeIntIdx3D 1) (MergeIntIdx3D 1) ℤ)
    (r : Fin 24) (c : Fin (12 * 1 ^ 2)) :
    ((dtn3DMergeOp 1).assembleB (fun _ ↦ T0) *
      Matrix.reindex finProdFinEquiv finProdFinEquiv Dinv) r c =
      let o := ((mergeExtFinEquiv3D 1).symm r).1
      let s₁ := childFstSec3D o; let s₂ := childSndSec3D o; let s₃ := childThdSec3D o
      let c' := (finProdFinEquiv (m := 12) (n := 1 ^ 2)).symm c
      (dtn3DMergeOp 1).assembleB (fun _ ↦ T0) r
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₁, 0)) * Dinv (s₁, 0) c' +
        (dtn3DMergeOp 1).assembleB (fun _ ↦ T0) r
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₂, 0)) * Dinv (s₂, 0) c' +
        (dtn3DMergeOp 1).assembleB (fun _ ↦ T0) r
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₃, 0)) * Dinv (s₃, 0) c' := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx3D 1 ≃ Fin (12 * 1 ^ 2))]
  rw [Fintype.sum_prod_type]
  have hzero : ∀ s : Fin 12,
      (∑ k : Fin (1 ^ 2),
        (dtn3DMergeOp 1).assembleB (fun _ ↦ T0) r
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, k)) *
          Matrix.reindex finProdFinEquiv finProdFinEquiv Dinv
            (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, k)) c) =
      (dtn3DMergeOp 1).assembleB (fun _ ↦ T0) r
        (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv Dinv
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) c :=
    fun s ↦ Finset.sum_eq_single 0 (fun b _ hb ↦ False.elim (hb (fin_one_sq_eq_zero b)))
      (fun h ↦ False.elim (h (Finset.mem_univ 0)))
  simp_rw [hzero]
  set o := ((mergeExtFinEquiv3D 1).symm r).1
  have hmem : ∀ s : Fin 12, (o = ifaceFirstChild s ∨ o = ifaceSecondChild s) ↔
      s = childFstSec3D o ∨ s = childSndSec3D o ∨ s = childThdSec3D o :=
    iface_mem_childSec3D' o
  have hne := childSec3D_ne' o
  have hf : ∀ s : Fin 12, s ≠ childFstSec3D o → s ≠ childSndSec3D o → s ≠ childThdSec3D o →
      (dtn3DMergeOp 1).assembleB (fun _ ↦ T0) r
        (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv Dinv
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) c = 0 := by
    intro s h1 h2 h3
    have hnot : ¬ (o = ifaceFirstChild s ∨ o = ifaceSecondChild s) := by
      rw [hmem s]; exact fun h ↦ h.elim h1 (fun h' ↦ h'.elim h2 h3)
    push Not at hnot
    rw [dtn3DMergeOp_assembleB_apply, Equiv.symm_apply_apply,
      dtn3DMergeB_eq_zero_of_ne _ hnot.1 hnot.2, zero_mul]
  rw [sum_fin12_eq_three (childFstSec3D o) (childSndSec3D o) (childThdSec3D o) hne.1 hne.2.1 hne.2.2
    _ hf]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]

private lemma dtn3DBD_C1_sparse_mul (M : Matrix (Fin 24) (Fin (12 * 1 ^ 2)) ℤ)
    (T0 : Matrix (Fin (6 * 1 ^ 2)) (Fin (6 * 1 ^ 2)) ℤ) (r c : Fin 24) :
    (M * (dtn3DMergeOp 1).assembleC (fun _ ↦ T0)) r c =
      let o := ((mergeExtFinEquiv3D 1).symm c).1
      let s₁ := childFstSec3D o; let s₂ := childSndSec3D o; let s₃ := childThdSec3D o
      M r (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₁, 0)) *
          (dtn3DMergeOp 1).assembleC (fun _ ↦ T0)
            (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₁, 0)) c +
        M r (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₂, 0)) *
          (dtn3DMergeOp 1).assembleC (fun _ ↦ T0)
            (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₂, 0)) c +
        M r (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₃, 0)) *
          (dtn3DMergeOp 1).assembleC (fun _ ↦ T0)
            (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s₃, 0)) c := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx3D 1 ≃ Fin (12 * 1 ^ 2))]
  rw [Fintype.sum_prod_type]
  have hzero : ∀ s : Fin 12,
      (∑ k : Fin (1 ^ 2), M r (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, k)) *
        (dtn3DMergeOp 1).assembleC (fun _ ↦ T0)
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, k)) c) =
      M r (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) *
        (dtn3DMergeOp 1).assembleC (fun _ ↦ T0)
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) c :=
    fun s ↦ Finset.sum_eq_single 0 (fun b _ hb ↦ False.elim (hb (fin_one_sq_eq_zero b)))
      (fun h ↦ False.elim (h (Finset.mem_univ 0)))
  simp_rw [hzero]
  set o := ((mergeExtFinEquiv3D 1).symm c).1
  have hmem : ∀ s : Fin 12, (o = ifaceFirstChild s ∨ o = ifaceSecondChild s) ↔
      s = childFstSec3D o ∨ s = childSndSec3D o ∨ s = childThdSec3D o :=
    iface_mem_childSec3D' o
  have hne := childSec3D_ne' o
  have hf : ∀ s : Fin 12, s ≠ childFstSec3D o → s ≠ childSndSec3D o → s ≠ childThdSec3D o →
      M r (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) *
        (dtn3DMergeOp 1).assembleC (fun _ ↦ T0)
          (finProdFinEquiv (m := 12) (n := 1 ^ 2) (s, 0)) c = 0 := by
    intro s h1 h2 h3
    have hnot : ¬ (o = ifaceFirstChild s ∨ o = ifaceSecondChild s) := by
      rw [hmem s]; exact fun h ↦ h.elim h1 (fun h' ↦ h'.elim h2 h3)
    push Not at hnot
    rw [dtn3DMergeOp_assembleC_apply, Equiv.symm_apply_apply,
      dtn3DMergeC_eq_zero_of_ne _ hnot.1 hnot.2, mul_zero]
  exact sum_fin12_eq_three (childFstSec3D o) (childSndSec3D o) (childThdSec3D o)
    hne.1 hne.2.1 hne.2.2 _ hf

private lemma dtn3DT1_int_id (r c : Fin 24) :
    let T0Z : Matrix (Fin (6 * 1 ^ 2)) (Fin (6 * 1 ^ 2)) ℤ :=
      dtn3DT0Int6.submatrix (panelEquiv3D 1).symm (panelEquiv3D 1).symm
    (((1890 : ℤ) • (dtn3DMergeOp 1).assembleA (fun _ ↦ T0Z) -
      (dtn3DMergeOp 1).assembleB (fun _ ↦ T0Z) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv dtn3DD1InvInt315 *
        (dtn3DMergeOp 1).assembleC (fun _ ↦ T0Z) : Matrix (Fin 24) (Fin 24) ℤ) r c) =
      ((9 : ℤ) • dtn3DT1Int1260) r c := by
  intro T0Z
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
  rw [dtn3DBD_C1_sparse_mul _ T0Z r c]
  simp_rw [dtn3DB1_sparse_mul T0Z dtn3DD1InvInt315 r]
  have hfin : ∀ a b : Fin 24,
      (1890 * (dtn3DMergeOp 1).assembleA (fun _ ↦ T0Z) a b -
        (let o₁ := ((mergeExtFinEquiv3D 1).symm a).1
         let o₂ := ((mergeExtFinEquiv3D 1).symm b).1
         let bd := fun k ↦
           (dtn3DMergeOp 1).assembleB (fun _ ↦ T0Z) a
               (finProdFinEquiv (m := 12) (n := 1 ^ 2) (childFstSec3D o₁, 0)) *
               dtn3DD1InvInt315 (childFstSec3D o₁, 0) (k, 0) +
             (dtn3DMergeOp 1).assembleB (fun _ ↦ T0Z) a
               (finProdFinEquiv (m := 12) (n := 1 ^ 2) (childSndSec3D o₁, 0)) *
               dtn3DD1InvInt315 (childSndSec3D o₁, 0) (k, 0) +
             (dtn3DMergeOp 1).assembleB (fun _ ↦ T0Z) a
               (finProdFinEquiv (m := 12) (n := 1 ^ 2) (childThdSec3D o₁, 0)) *
               dtn3DD1InvInt315 (childThdSec3D o₁, 0) (k, 0)
         bd (childFstSec3D o₂) * (dtn3DMergeOp 1).assembleC (fun _ ↦ T0Z)
             (finProdFinEquiv (m := 12) (n := 1 ^ 2) (childFstSec3D o₂, 0)) b +
           bd (childSndSec3D o₂) * (dtn3DMergeOp 1).assembleC (fun _ ↦ T0Z)
             (finProdFinEquiv (m := 12) (n := 1 ^ 2) (childSndSec3D o₂, 0)) b +
           bd (childThdSec3D o₂) * (dtn3DMergeOp 1).assembleC (fun _ ↦ T0Z)
             (finProdFinEquiv (m := 12) (n := 1 ^ 2) (childThdSec3D o₂, 0)) b)) =
        9 * dtn3DT1Int1260 a b := by
    decide
  simp only [Equiv.symm_apply_apply]
  exact_mod_cast hfin r c

private lemma dtn3DLeaf_entry_int (r c : PanelIdx3D 1) :
    poisson3DLeafDtN r c = (dtn3DT0Int6 r c : ℝ) / 6 := by
  rw [poisson3DLeafDtN_eq]; rcases r with ⟨r, _⟩; rcases c with ⟨c, _⟩
  fin_cases r <;> fin_cases c <;> simp [dtn3DT0Int6] <;> norm_num

/-- Exact `24 × 24` evaluation of `nodeT (uniform3DDtNTreeLevel1 fI)`: `1260 * T₁` equals
`dtn3DT1Int1260`. -/
theorem nodeT_uniform3DDtNTreeLevel1_eq (fI : Fin 8 → Fin ((3 - 2) ^ 3) → ℝ) (r c : Fin 24) :
    nodeT (uniform3DDtNTreeLevel1 fI) r c = (dtn3DT1Int1260 r c : ℝ) / 1260 := by
  let T0Z : Matrix (Fin (6 * 1 ^ 2)) (Fin (6 * 1 ^ 2)) ℤ :=
    dtn3DT0Int6.submatrix (panelEquiv3D 1).symm (panelEquiv3D 1).symm
  have hTleaf : ∀ o' : Fin 8, nodeT (.leaf (poisson3DLeafDtNProb (fI o'))) =
      ((6 : ℝ)⁻¹) • T0Z.map (Int.castRingHom ℝ) := fun o' ↦ by
    ext x y
    rw [nodeT_leaf, poisson3DLeafDtNProb_localT, Matrix.submatrix_apply, dtn3DLeaf_entry_int]
    simp [T0Z, div_eq_inv_mul]
  have hTfn : (fun o' ↦ nodeT (.leaf (poisson3DLeafDtNProb (fI o')))) =
      fun _ ↦ ((6 : ℝ)⁻¹) • T0Z.map (Int.castRingHom ℝ) := funext hTleaf
  have hAsmA : (dtn3DMergeOp 1).assembleA (fun o' ↦ nodeT (.leaf (poisson3DLeafDtNProb (fI o')))) =
      ((6 : ℝ)⁻¹) • ((dtn3DMergeOp 1).assembleA (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn3DMergeOp_assembleA_apply, dtn3DMergeA_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split_ifs <;> simp
  have hAsmB : (dtn3DMergeOp 1).assembleB (fun o' ↦ nodeT (.leaf (poisson3DLeafDtNProb (fI o')))) =
      ((6 : ℝ)⁻¹) • ((dtn3DMergeOp 1).assembleB (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn3DMergeOp_assembleB_apply, dtn3DMergeB_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split_ifs <;> simp
  have hAsmC : (dtn3DMergeOp 1).assembleC (fun o' ↦ nodeT (.leaf (poisson3DLeafDtNProb (fI o')))) =
      ((6 : ℝ)⁻¹) • ((dtn3DMergeOp 1).assembleC (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn3DMergeOp_assembleC_apply, dtn3DMergeC_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split_ifs <;> simp
  have hAsmD : (dtn3DMergeOp 1).assembleD (fun o' ↦ nodeT (.leaf (poisson3DLeafDtNProb (fI o')))) =
      ((6 : ℝ)⁻¹) • ((dtn3DMergeOp 1).assembleD (fun _ ↦ T0Z)).map (Int.castRingHom ℝ) := by
    rw [hTfn]; ext x y
    simp only [dtn3DMergeOp_assembleD_apply, dtn3DMergeD_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul, eq_intCast]
    split_ifs <;> simp <;> ring
  have hDinv : ((dtn3DMergeOp 1).assembleD
      (fun o' ↦ nodeT (.leaf (poisson3DLeafDtNProb (fI o')))))⁻¹ =
      ((315 : ℝ)⁻¹) • (Matrix.reindex finProdFinEquiv finProdFinEquiv dtn3DD1InvInt315).map
        (Int.castRingHom ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hAsmD, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul]
    ext x y
    have hD1 : ((dtn3DMergeOp 1).assembleD (fun _ ↦ T0Z) *
        Matrix.reindex finProdFinEquiv finProdFinEquiv dtn3DD1InvInt315) x y =
        (dtn3DMergeD (fun _ : Fin 8 ↦ dtn3DT0Int6) * dtn3DD1InvInt315)
          (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) := by
      simp only [Matrix.mul_apply, dtn3DMergeOp_assembleD_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv : MergeIntIdx3D 1 ≃ Fin (12 * 1 ^ 2))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      congr 1; congr 1; ext a b; simp [T0Z]
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hD1, dtn3DD1_int_inv,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul]
    simp only [(finProdFinEquiv : MergeIntIdx3D 1 ≃ Fin (12 * 1 ^ 2)).symm.injective.eq_iff]
    split_ifs <;> norm_num
  rw [uniform3DDtNTreeLevel1, nodeT_merge, mergeT_apply, Matrix.sub_apply, hAsmA, hAsmB, hAsmC,
    hDinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, eq_intCast]
  have hid := congrArg (fun z : ℤ ↦ (z : ℝ) / 11340) (dtn3DT1_int_id r c)
  simp only [Matrix.sub_apply, Matrix.smul_apply] at hid
  simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hid
  dsimp only [T0Z]
  linear_combination hid

private def dtn3DD2Int1260 : Matrix (Fin 48) (Fin 48) ℤ :=
  (dtn3DMergeOp 2).assembleD fun _ ↦ dtn3DT1Int1260

private lemma dtn3DD2_int_diagDom (i : Fin 48) :
    (∑ j ∈ Finset.univ.erase i, (dtn3DD2Int1260 i j).natAbs) < (dtn3DD2Int1260 i i).natAbs := by
  fin_cases i <;> decide

private lemma isStrictlyRowDiagDominant_of_int_div3D {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (d : ℝ) (hd : 0 < d) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = (M i j : ℝ) / d)
    (hdom : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, (M i j).natAbs) < (M i i).natAbs) :
    A.IsStrictlyRowDiagDominant := by
  intro i
  have hnorm : ∀ r c : Fin n, ‖A r c‖ = ((M r c).natAbs : ℝ) / d := fun r c ↦ by
    rw [hA, Real.norm_eq_abs, abs_div, abs_of_pos hd, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [Matrix.offDiagRowSum_def, hnorm i i]
  simp_rw [hnorm, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hdom i)) hd

/-- Level-2 (`64`-leaf) 3D DtN tree well-posedness and flux consistency
(`min margin = 31 / 630`). -/
theorem uniform3DDtNTreeLevel2_wellPosed_and_fluxConsistent :
    IsWellPosedTree uniform3DDtNTreeLevel2 ∧
      IsFluxConsistentTree uniform3DDtNTreeLevel2 := by
  refine ⟨?_, isFluxConsistent_dtn3DMergeOp 2 _ fun _ ↦
    (uniform3DDtNTreeLevel1_wellPosed_and_fluxConsistent _).2⟩
  rw [uniform3DDtNTreeLevel2, isWellPosedTree_merge]
  refine ⟨?_, fun o ↦ (uniform3DDtNTreeLevel1_wellPosed_and_fluxConsistent _).1⟩
  have hD2 : ∀ i j : Fin 48,
      (dtn3DMergeOp 2).assembleD
        (fun o₁ ↦ nodeT (uniform3DDtNTreeLevel1 fun o₂ _ ↦ (o₁.val : ℝ) + 8 * (o₂.val : ℝ) + 1))
        i j = (dtn3DD2Int1260 i j : ℝ) / 1260 := fun i j ↦ by
    have hT1 : (fun o₁ : Fin 8 ↦ nodeT (uniform3DDtNTreeLevel1 fun o₂ _ ↦
        (o₁.val : ℝ) + 8 * (o₂.val : ℝ) + 1)) =
        fun _ ↦ ((1260 : ℝ)⁻¹) • dtn3DT1Int1260.map (Int.castRingHom ℝ) :=
      funext fun o₁ ↦ by ext x y; simp [nodeT_uniform3DDtNTreeLevel1_eq, div_eq_inv_mul]
    rw [hT1, dtn3DMergeOp_assembleD_apply, dtn3DD2Int1260, dtn3DMergeOp_assembleD_apply]
    simp only [dtn3DMergeD_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, eq_intCast]
    split_ifs <;> push_cast <;> ring
  exact (isStrictlyRowDiagDominant_of_int_div3D dtn3DD2Int1260 1260 (by norm_num) _ hD2
    dtn3DD2_int_diagDom).isUnit

/-! ### Section 5: Global Exactness & Recomputation Instantiations (`L = 2`, 64 Leaves) -/

/-- Global exactness, batched leaf recomputation, and depth-`1` complete-subtree recomputation
instantiated on the `64`-leaf uniform 3D DtN solver tree `uniform3DDtNTreeLevel2`. -/
theorem uniform3DDtNTreeLevel2_exactness_and_recomputation {BatchIdx : Type*}
    (batchOf : TreeLeafIdx uniform3DDtNTreeLevel2 → BatchIdx)
    (gRoot : Fin (6 * (2 * 2) ^ 2) → ℝ) :
    (∀ l : TreeLeafIdx uniform3DDtNTreeLevel2,
      leafCollocationEval uniform3DDtNTreeLevel2 (fullHPSSolve uniform3DDtNTreeLevel2 gRoot) l =
        leafSourceVec uniform3DDtNTreeLevel2 l) ∧
    (∀ l : TreeLeafIdx uniform3DDtNTreeLevel2,
      leafBoundaryTrace uniform3DDtNTreeLevel2 (fullHPSSolve uniform3DDtNTreeLevel2 gRoot) l =
        leafInterpolatedBoundary uniform3DDtNTreeLevel2
          (propagatedLeafBoundary uniform3DDtNTreeLevel2 gRoot) l) ∧
    AllInternalMergeSystemsHold uniform3DDtNTreeLevel2 gRoot ∧
    treeOutgoingFlux uniform3DDtNTreeLevel2 gRoot =
      nodeT uniform3DDtNTreeLevel2 *ᵥ gRoot + nodeH uniform3DDtNTreeLevel2 ∧
    leafRecomputationSolve uniform3DDtNTreeLevel2 batchOf gRoot =
      fullHPSSolve uniform3DDtNTreeLevel2 gRoot ∧
    subtreeRecomputationSolve (subtreeCutAtTopDepth 1 uniform3DDtNTreeLevel2) gRoot =
      fullHPSSolve uniform3DDtNTreeLevel2 gRoot := by
  have ⟨hwp, hfc⟩ := uniform3DDtNTreeLevel2_wellPosed_and_fluxConsistent
  obtain ⟨hCol, hBdry, hSys, hOut⟩ :=
    fullHPSSolve_global_exactness uniform3DDtNTreeLevel2 hwp hfc gRoot
  exact ⟨hCol, hBdry, hSys, hOut,
    leafRecomputationSolve_eq_fullHPSSolve uniform3DDtNTreeLevel2 batchOf gRoot,
    subtreeRecomputationSolve_eq_fullHPSSolve
      (subtreeCutAtTopDepth 1 uniform3DDtNTreeLevel2) gRoot⟩

end Papers.arxiv_2503_17535
