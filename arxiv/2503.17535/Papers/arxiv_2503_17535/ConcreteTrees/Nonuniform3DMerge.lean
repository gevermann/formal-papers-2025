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

public import Papers.arxiv_2503_17535.ConcreteTrees
public import Papers.arxiv_2503_17535.AdaptiveOctree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonuniform 3D Adaptive Octree 4-to-1 Projected Merge Operator

Geometric octant alignment, coarse-fine Gauss--Legendre prolongation/projection, and exact
`HPSMergeOperator` construction for a 2:1-restricted 3D octree merge with one refined child octant
(`o_dtn = 4 ↔ o_adapt = 1`) and seven coarse siblings:

* **Octant alignment & fine-face splitting**: `dtnOctantToAdaptiveOctant`,
  `octantBounds3D_eq_octantSubbox`, `fineFaceSplitEquiv`, and `compositePanelPoint3D_fineFaceSplit`.
* **4-to-1 projected merge operator**: `NonuniformExtIdx3D`, `NonuniformFineIntIdx3D`,
  `nonuniformProlong3D`, `nonuniformProject3D`, `nonuniformProject3D_mul_prolong`,
  `nonuniform3DProjectedMergeOp` (with `projectedMergeB/C/D/HInt` and downward-pass
  `prolongCoarseInterface`), `isFluxConsistent_nonuniform3DProjectedMergeOp`, and
  `nonuniform3DProjectedMerge_iff_schurOutputs`.

## Source correspondence

* `hardware_acceleration.tex` (Section 4.2, `eq:merge_lin_system`).
* `appendix_3D_DtN_uniform.tex` (Appendix C.2, `fig:3D_merges`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Octant Alignment (`dtnOctantToAdaptiveOctant`) and Fine-Face Splitting -/

/-- Equivalence aligning `octantBounds3D` indexing `0..7` (`a..h`) with `octantSubbox` bit-order
`octantEquiv` (`o_dtn = 4 ↦ o_adapt = 1`, the refined child of `nonuniformTwoToOneOctree`). -/
def dtnOctantToAdaptiveOctant : Fin 8 ≃ Fin 8 where
  toFun o := match o.val with
    | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 2 | 4 => 1 | 5 => 5 | 6 => 7 | _ => 3
  invFun o := match o.val with
    | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 7 | 4 => 1 | 5 => 5 | 6 => 2 | _ => 6
  left_inv := by decide
  right_inv := by decide

theorem dtnOctantToAdaptiveOctant_def :
    ⇑dtnOctantToAdaptiveOctant = fun o : Fin 8 ↦ match o.val with
      | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 2 | 4 => 1 | 5 => 5 | 6 => 7 | _ => 3 := rfl

@[simp, grind =] theorem dtnOctantToAdaptiveOctant_apply (o : Fin 8) :
    dtnOctantToAdaptiveOctant o = match o.val with
      | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 2 | 4 => 1 | 5 => 5 | 6 => 7 | _ => 3 := rfl

private lemma octantSubbox_eq_aux (oct : Fin 8) (b : Box3D) :
    octantSubbox oct b =
      { x₀ := halfIntervalLo b.x₀ b.x₁ (octantEquiv.symm oct).1.1
        x₁ := halfIntervalHi b.x₀ b.x₁ (octantEquiv.symm oct).1.1
        y₀ := halfIntervalLo b.y₀ b.y₁ (octantEquiv.symm oct).1.2
        y₁ := halfIntervalHi b.y₀ b.y₁ (octantEquiv.symm oct).1.2
        z₀ := halfIntervalLo b.z₀ b.z₁ (octantEquiv.symm oct).2
        z₁ := halfIntervalHi b.z₀ b.z₁ (octantEquiv.symm oct).2 } := rfl

private lemma octantBounds3D_eq_aux (x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ : ℝ) (o : Fin 8) :
    octantBounds3D x₀ xₘ x₁ y₀ yₘ y₁ z₀ zₘ z₁ o =
      match o.val with
      | 0 => ((x₀, xₘ), (y₀, yₘ), (z₀, zₘ)) | 1 => ((xₘ, x₁), (y₀, yₘ), (z₀, zₘ))
      | 2 => ((xₘ, x₁), (yₘ, y₁), (z₀, zₘ)) | 3 => ((x₀, xₘ), (yₘ, y₁), (z₀, zₘ))
      | 4 => ((x₀, xₘ), (y₀, yₘ), (zₘ, z₁)) | 5 => ((xₘ, x₁), (y₀, yₘ), (zₘ, z₁))
      | 6 => ((xₘ, x₁), (yₘ, y₁), (zₘ, z₁)) | _ => ((x₀, xₘ), (yₘ, y₁), (zₘ, z₁)) := rfl

private lemma octantEquiv_symm_table :
    octantEquiv.symm 0 = ((false, false), false) ∧
    octantEquiv.symm 1 = ((false, false), true) ∧
    octantEquiv.symm 2 = ((false, true), false) ∧
    octantEquiv.symm 3 = ((false, true), true) ∧
    octantEquiv.symm 4 = ((true, false), false) ∧
    octantEquiv.symm 5 = ((true, false), true) ∧
    octantEquiv.symm 6 = ((true, true), false) ∧
    octantEquiv.symm 7 = ((true, true), true) := by decide

/-- Exact coordinate box identity between `octantSubbox` and `octantBounds3D` under
`dtnOctantToAdaptiveOctant`. -/
theorem octantBounds3D_eq_octantSubbox (b : Box3D) (o : Fin 8) :
    let xₘ := (b.x₀ + b.x₁) / 2; let yₘ := (b.y₀ + b.y₁) / 2; let zₘ := (b.z₀ + b.z₁) / 2
    let sb := octantSubbox (dtnOctantToAdaptiveOctant o) b
    ((sb.x₀, sb.x₁), (sb.y₀, sb.y₁), (sb.z₀, sb.z₁)) =
      octantBounds3D b.x₀ xₘ b.x₁ b.y₀ yₘ b.y₁ b.z₀ zₘ b.z₁ o := by
  fin_cases o <;>
    simp [octantSubbox_eq_aux, octantBounds3D_eq_aux, dtnOctantToAdaptiveOctant_apply,
      octantEquiv_symm_table, halfIntervalLo_apply, halfIntervalHi_apply]

/-- Equivalence splitting a `2q × 2q` fine face grid into `4` child quadrants and `q ^ 2` local
panel nodes, matching `glPanelProlong1To4_2D` / `glPanelProject4To1_2D`. -/
def fineFaceSplitEquiv (q : ℕ) : Fin 4 × Fin (q ^ 2) ≃ Fin (2 * q) × Fin (2 * q) where
  toFun qm :=
    let bb := quadrantEquiv.symm qm.1
    let kuv := facePairEquiv q qm.2
    (finProdFinEquiv (boolEquivFin2 bb.1, kuv.1), finProdFinEquiv (boolEquivFin2 bb.2, kuv.2))
  invFun uv :=
    let bu := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm uv.1
    let bv := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm uv.2
    (quadrantEquiv (boolEquivFin2.symm bu.1, boolEquivFin2.symm bv.1),
      (facePairEquiv q).symm (bu.2, bv.2))
  left_inv qm := by
    rcases qm with ⟨quad, m⟩
    rcases quadrantEquiv.surjective quad with ⟨⟨b₁, b₂⟩, rfl⟩
    rcases (facePairEquiv q).symm.surjective m with ⟨⟨ku, kv⟩, rfl⟩
    dsimp only
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv uv := by
    rcases uv with ⟨u, v⟩
    rcases (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).surjective u with ⟨⟨bu, ku⟩, rfl⟩
    rcases (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).surjective v with ⟨⟨bv, kv⟩, rfl⟩
    dsimp only
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem fineFaceSplitEquiv_def (q : ℕ) :
    ⇑(fineFaceSplitEquiv q) = fun qm ↦
      let bb := quadrantEquiv.symm qm.1; let kuv := facePairEquiv q qm.2
      (finProdFinEquiv (boolEquivFin2 bb.1, kuv.1),
        finProdFinEquiv (boolEquivFin2 bb.2, kuv.2)) := rfl

@[simp, grind =] theorem fineFaceSplitEquiv_apply (q : ℕ) (qm : Fin 4 × Fin (q ^ 2)) :
    fineFaceSplitEquiv q qm =
      let bb := quadrantEquiv.symm qm.1; let kuv := facePairEquiv q qm.2
      (finProdFinEquiv (boolEquivFin2 bb.1, kuv.1),
        finProdFinEquiv (boolEquivFin2 bb.2, kuv.2)) := rfl

@[simp, grind =] theorem fineFaceSplitEquiv_symm_apply (q : ℕ) (uv : Fin (2 * q) × Fin (2 * q)) :
    (fineFaceSplitEquiv q).symm uv =
      let bu := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm uv.1
      let bv := (finProdFinEquiv : Fin 2 × Fin q ≃ Fin (2 * q)).symm uv.2
      (quadrantEquiv (boolEquivFin2.symm bu.1, boolEquivFin2.symm bv.1),
        (facePairEquiv q).symm (bu.2, bv.2)) := rfl

/-- Physical subpanel coordinate coincidence on the three coarse-fine interior faces `1, 3, 4` of
refined octant `4`: `compositePanelPoint3D` on
`(childIntFace3D 4 t, fineFaceSplitEquiv q (quad, m))` places `(u, v)` at the `glHalfNode`
subpanel affine coordinates of the coarse interface. -/
theorem compositePanelPoint3D_fineFaceSplit (q : ℕ) (x₀ xₘ y₀ yₘ zₘ z₁ : ℝ)
    (t : Fin 3) (quad : Fin 4) (m : Fin (q ^ 2)) :
    let b1 := (quadrantEquiv.symm quad).1
    let b2 := (quadrantEquiv.symm quad).2
    let x := affineNode x₀ xₘ (glHalfNode q b1 (facePairEquiv q m).1)
    let y₁₂ := affineNode y₀ yₘ (glHalfNode q b1 (facePairEquiv q m).1)
    let y₃ := affineNode y₀ yₘ (glHalfNode q b2 (facePairEquiv q m).2)
    let z := affineNode zₘ z₁ (glHalfNode q b2 (facePairEquiv q m).2)
    compositePanelPoint3D q x₀ ((x₀ + xₘ) / 2) xₘ y₀ ((y₀ + yₘ) / 2) yₘ zₘ ((zₘ + z₁) / 2) z₁
        (childIntFace3D 4 t, fineFaceSplitEquiv q (quad, m)) =
      match t.val with
      | 0 => (xₘ, y₁₂, z)
      | 1 => (x, yₘ, z)
      | _ => (x, y₃, zₘ) := by
  rcases hq : quadrantEquiv.symm quad with ⟨b1, b2⟩
  fin_cases t <;> cases b1 <;> cases b2 <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [compositePanelPoint3D_apply, childIntFace3D_apply, fineFaceSplitEquiv_apply, hq,
      boolEquivFin2_apply, glHalfNode_apply, halfIntervalLo_apply, halfIntervalHi_apply,
      affineNode_apply, glNode_apply] <;>
    ring

/-! ### Section 2: Nonuniform Index Sets and 4-to-1 Prolongation/Projection -/

/-- Boundary panel dimension per child octant in the nonuniform 1-refined-octant merge
(`o = 4` refined to `6 * (2 * q) ^ 2`; all `o ≠ 4` unrefined at `6 * q ^ 2`). -/
def nChildB_nonuniform3D (q : ℕ) (o : Fin 8) : ℕ :=
  if o = 4 then 6 * (2 * q) ^ 2 else 6 * q ^ 2

theorem nChildB_nonuniform3D_def (q : ℕ) (o : Fin 8) :
    nChildB_nonuniform3D q o = if o = 4 then 6 * (2 * q) ^ 2 else 6 * q ^ 2 := rfl

@[simp, grind =] theorem nChildB_nonuniform3D_apply (q : ℕ) (o : Fin 8) :
    nChildB_nonuniform3D q o = if o = 4 then 6 * (2 * q) ^ 2 else 6 * q ^ 2 := rfl

/-- Exterior boundary index set of the 7 coarse octants (`o ≠ 4`) and 1 fine octant (`o = 4`). -/
abbrev NonuniformExtIdx3D (q : ℕ) : Type := (Fin 7 × Fin (3 * q ^ 2)) ⊕ Fin (3 * (2 * q) ^ 2)

/-- Fine interior interface index set splitting the 3 coarse-fine interfaces (`4, 7, 8`) at
resolution `Fin 4 × Fin (q ^ 2)` and the 9 coarse-coarse interfaces at resolution `Fin (q ^ 2)`. -/
abbrev NonuniformFineIntIdx3D (q : ℕ) : Type :=
  (Fin 3 × (Fin 4 × Fin (q ^ 2))) ⊕ (Fin 9 × Fin (q ^ 2))

/-- Bijection between `Fin 7` and the 7 coarse octants `{o : Fin 8 // o ≠ 4}`. -/
def coarseOctantEquiv3D : Fin 7 ≃ { o : Fin 8 // o ≠ 4 } where
  toFun i := match i.val with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩
    | 4 => ⟨5, by decide⟩ | 5 => ⟨6, by decide⟩ | _ => ⟨7, by decide⟩
  invFun o := match o.1.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 5 => 4 | 6 => 5 | _ => 6
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨o, ho⟩; fin_cases o <;> first | exact absurd rfl ho | rfl

/-- Total exterior index flattening
`NonuniformExtIdx3D q ≃ Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2)`. -/
def nonuniformExtFinEquiv3D (q : ℕ) :
    NonuniformExtIdx3D q ≃ Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- Partition of the `12` interior interfaces `Fin 12` into the `3` coarse-fine interfaces
(`0↦4`, `1↦7`, `2↦8`) touching octant `4`, and the `9` coarse-coarse interfaces. -/
def nonuniformIfaceSplitEquiv : Fin 3 ⊕ Fin 9 ≃ Fin 12 where
  toFun := Sum.elim (fun t ↦ match t.val with | 0 => 4 | 1 => 7 | _ => 8)
    (fun j ↦ match j.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 6 | 6 => 9 | 7 => 10 | _ => 11)
  invFun s := match s.val with
    | 4 => .inl 0 | 7 => .inl 1 | 8 => .inl 2
    | 0 => .inr 0 | 1 => .inr 1 | 2 => .inr 2 | 3 => .inr 3 | 5 => .inr 4
    | 6 => .inr 5 | 9 => .inr 6 | 10 => .inr 7 | _ => .inr 8
  left_inv := by decide
  right_inv := by decide

/-- Coarse-fine interface `s ∈ {4, 7, 8}` indexed by `t : Fin 3`. -/
def fineIfaceIdx (t : Fin 3) : Fin 12 := nonuniformIfaceSplitEquiv (.inl t)
@[simp, grind =] theorem fineIfaceIdx_apply (t : Fin 3) :
    fineIfaceIdx t = nonuniformIfaceSplitEquiv (.inl t) := rfl

/-- Coarse neighbor octant `(5, 7, 0)` across coarse-fine interface `t : Fin 3`. -/
def coarseSideOct (t : Fin 3) : Fin 8 := match t.val with | 0 => 5 | 1 => 7 | _ => 0
@[simp, grind =] theorem coarseSideOct_apply (t : Fin 3) :
    coarseSideOct t = match t.val with | 0 => 5 | 1 => 7 | _ => 0 := rfl

/-- Coarse neighbor local face `(0, 2, 5)` across coarse-fine interface `t : Fin 3`. -/
def coarseSideFace (t : Fin 3) : Fin 6 := match t.val with | 0 => 0 | 1 => 2 | _ => 5
@[simp, grind =] theorem coarseSideFace_apply (t : Fin 3) :
    coarseSideFace t = match t.val with | 0 => 0 | 1 => 2 | _ => 5 := rfl

theorem coarseSideOct_ne_four (t : Fin 3) : coarseSideOct t ≠ 4 := by revert t; decide

private lemma nonuniformIfaceSplit_inr_ne_four (j : Fin 9) :
    ifaceFirstChild (nonuniformIfaceSplitEquiv (.inr j)) ≠ 4 ∧
      ifaceSecondChild (nonuniformIfaceSplitEquiv (.inr j)) ≠ 4 := by
  revert j; decide

/-- Partition of the `6` faces of fine octant `4` into `3` exterior faces (`0, 2, 5`) and `3`
interior faces (`1, 3, 4`). -/
def fineFaceEquiv4 : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun := Sum.elim (childExtFace3D 4) (childIntFace3D 4)
  invFun f := match f.val with
    | 0 => .inl 0 | 2 => .inl 1 | 5 => .inl 2
    | 1 => .inr 0 | 3 => .inr 1 | _ => .inr 2
  left_inv := by decide
  right_inv := by decide

/-- Equivalence splitting `PanelIdx3D (2 * q)` of fine octant `4` into its `3 * (2 * q) ^ 2`
exterior nodes and `3 * (4 * q ^ 2)` interior coarse-fine interface nodes. -/
def fineBdryEquiv4 (q : ℕ) :
    Fin (3 * (2 * q) ^ 2) ⊕ (Fin 3 × (Fin 4 × Fin (q ^ 2))) ≃ PanelIdx3D (2 * q) where
  toFun := Sum.elim (childExtIdx3D (2 * q) 4)
    (fun tqm ↦ (childIntFace3D 4 tqm.1, fineFaceSplitEquiv q tqm.2))
  invFun fuv :=
    match fineFaceEquiv4.symm fuv.1 with
    | .inl b => .inl ((extPanelEquiv3D (2 * q)).symm (b, (facePairEquiv (2 * q)).symm fuv.2))
    | .inr t => .inr (t, (fineFaceSplitEquiv q).symm fuv.2)
  left_inv x := by
    rcases x with j | ⟨t, qm⟩
    · dsimp only [Sum.elim_inl, childExtIdx3D_apply]
      rw [show childExtFace3D 4 (extPanelEquiv3D (2 * q) j).1 =
        fineFaceEquiv4 (.inl (extPanelEquiv3D (2 * q) j).1) from rfl,
        fineFaceEquiv4.symm_apply_apply]
      simp only [Equiv.symm_apply_apply, Prod.mk.eta]
    · dsimp only [Sum.elim_inr]
      rw [show childIntFace3D 4 t = fineFaceEquiv4 (.inr t) from rfl,
        fineFaceEquiv4.symm_apply_apply]
      simp only [Equiv.symm_apply_apply]
  right_inv fuv := by
    rcases fuv with ⟨f, uv⟩
    have hf := fineFaceEquiv4.apply_symm_apply f
    dsimp only
    rcases h : fineFaceEquiv4.symm f with b | t <;> rw [h] at hf
    · simp only [Sum.elim_inl, childExtIdx3D_apply, Equiv.apply_symm_apply]
      exact Prod.ext hf rfl
    · simp only [Sum.elim_inr, Equiv.apply_symm_apply]
      exact Prod.ext hf rfl

@[simp, grind =] theorem fineBdryEquiv4_inl (q : ℕ) (j : Fin (3 * (2 * q) ^ 2)) :
    fineBdryEquiv4 q (.inl j) = childExtIdx3D (2 * q) 4 j := rfl

@[simp, grind =] theorem fineBdryEquiv4_inr (q : ℕ) (t : Fin 3) (qi : Fin 4 × Fin (q ^ 2)) :
    fineBdryEquiv4 q (.inr (t, qi)) = (childIntFace3D 4 t, fineFaceSplitEquiv q qi) := rfl

/-- Equivalence aligning the coarse split `(Fin 3 × Fin (q ^ 2)) ⊕ (Fin 9 × Fin (q ^ 2))` with
`MergeIntIdx3D q`. -/
def nonuniformFineToCoarseEquiv (q : ℕ) :
    (Fin 3 × Fin (q ^ 2)) ⊕ (Fin 9 × Fin (q ^ 2)) ≃ MergeIntIdx3D q :=
  (Equiv.sumProdDistrib (Fin 3) (Fin 9) (Fin (q ^ 2))).symm.trans
    (nonuniformIfaceSplitEquiv.prodCongr (Equiv.refl _))

@[simp, grind =] theorem nonuniformFineToCoarseEquiv_inl (q : ℕ) (t : Fin 3) (k : Fin (q ^ 2)) :
    nonuniformFineToCoarseEquiv q (.inl (t, k)) = (fineIfaceIdx t, k) := rfl

@[simp, grind =] theorem nonuniformFineToCoarseEquiv_inr (q : ℕ) (j : Fin 9) (k : Fin (q ^ 2)) :
    nonuniformFineToCoarseEquiv q (.inr (j, k)) = (nonuniformIfaceSplitEquiv (.inr j), k) := rfl

/-- Block form of `nonuniformProlong3D` in the `(3 coarse-fine) ⊕ (9 coarse-coarse)` split. -/
noncomputable def nonuniformProlongBlk (q : ℕ) :
    Matrix (NonuniformFineIntIdx3D q) ((Fin 3 × Fin (q ^ 2)) ⊕ (Fin 9 × Fin (q ^ 2))) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (r : Fin 3 × (Fin 4 × Fin (q ^ 2))) (c : Fin 3 × Fin (q ^ 2)) ↦
      if r.1 = c.1 then glPanelProlong1To4_2D q r.2 c.2 else 0)
    0 0 1

/-- Block form of `nonuniformProject3D` in the `(3 coarse-fine) ⊕ (9 coarse-coarse)` split. -/
noncomputable def nonuniformProjectBlk (q : ℕ) :
    Matrix ((Fin 3 × Fin (q ^ 2)) ⊕ (Fin 9 × Fin (q ^ 2))) (NonuniformFineIntIdx3D q) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (r : Fin 3 × Fin (q ^ 2)) (c : Fin 3 × (Fin 4 × Fin (q ^ 2))) ↦
      if r.1 = c.1 then glPanelProject4To1_2D q r.2 c.2 else 0)
    0 0 1

/-- Global fine-to-coarse prolongation matrix `P_{1→4}` on `MergeIntIdx3D q` applying
`glPanelProlong1To4_2D q` on interfaces `4, 7, 8` and the identity on the `9` coarse-coarse
interfaces. -/
noncomputable def nonuniformProlong3D (q : ℕ) :
    Matrix (NonuniformFineIntIdx3D q) (MergeIntIdx3D q) ℝ :=
  Matrix.reindex (Equiv.refl _) (nonuniformFineToCoarseEquiv q) (nonuniformProlongBlk q)

/-- Global fine-to-coarse `L^2`-projection matrix `P_{4→1}` on `NonuniformFineIntIdx3D q` applying
`glPanelProject4To1_2D q` on interfaces `4, 7, 8` and the identity on the `9` coarse-coarse
interfaces. -/
noncomputable def nonuniformProject3D (q : ℕ) :
    Matrix (MergeIntIdx3D q) (NonuniformFineIntIdx3D q) ℝ :=
  Matrix.reindex (nonuniformFineToCoarseEquiv q) (Equiv.refl _) (nonuniformProjectBlk q)

/-- **Global Nonuniform 4-to-1 Left-Inverse & Constant Reproduction (`1 ≤ q`)**:
1. `nonuniformProject3D q * nonuniformProlong3D q = 1`;
2. `nonuniformProlong3D q *ᵥ 1 = 1`;
3. `nonuniformProject3D q *ᵥ (nonuniformProlong3D q *ᵥ g) = g`. -/
theorem nonuniformProject3D_mul_prolong {q : ℕ} (hq : 1 ≤ q) :
    nonuniformProject3D q * nonuniformProlong3D q = 1 ∧
      nonuniformProlong3D q *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      ∀ g : MergeIntIdx3D q → ℝ, nonuniformProject3D q *ᵥ (nonuniformProlong3D q *ᵥ g) = g := by
  obtain ⟨hInv2D, hConst2D, _⟩ := glPanelProject4To1_2D_mul_prolong hq
  have hBlkMul :
      (Matrix.of fun (r : Fin 3 × Fin (q ^ 2)) (c : Fin 3 × (Fin 4 × Fin (q ^ 2))) ↦
        if r.1 = c.1 then glPanelProject4To1_2D q r.2 c.2 else 0) *
      (Matrix.of fun (r : Fin 3 × (Fin 4 × Fin (q ^ 2))) (c : Fin 3 × Fin (q ^ 2)) ↦
        if r.1 = c.1 then glPanelProlong1To4_2D q r.2 c.2 else 0) = 1 := by
    ext ⟨t₁, k₁⟩ ⟨t₂, k₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply]
    have hterm : ∀ t : Fin 3,
        (∑ qi : Fin 4 × Fin (q ^ 2),
          (if t₁ = t then glPanelProject4To1_2D q k₁ qi else 0) *
            (if t = t₂ then glPanelProlong1To4_2D q qi k₂ else 0)) =
          if t = t₁ then if t₁ = t₂ then (1 : Matrix (Fin (q ^ 2)) (Fin (q ^ 2)) ℝ) k₁ k₂ else 0
          else 0 := fun t ↦ by
      by_cases ht1 : t = t₁
      · subst ht1; by_cases ht2 : t = t₂
        · subst ht2; simp only [↓reduceIte, ← hInv2D, Matrix.mul_apply]
        · simp [ht2]
      · simp [Ne.symm ht1, ht1]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, Prod.ext_iff]
    by_cases ht : t₁ = t₂ <;> simp [ht]
  have hFullBlk : nonuniformProjectBlk q * nonuniformProlongBlk q = 1 := by
    dsimp only [nonuniformProjectBlk, nonuniformProlongBlk]
    rw [Matrix.fromBlocks_multiply, hBlkMul, ← Matrix.fromBlocks_one]
    simp
  have hLeftInv : nonuniformProject3D q * nonuniformProlong3D q = 1 := by
    ext r c
    have hm : (nonuniformProjectBlk q * nonuniformProlongBlk q)
        ((nonuniformFineToCoarseEquiv q).symm r) ((nonuniformFineToCoarseEquiv q).symm c) =
        (1 : Matrix _ _ ℝ)
          ((nonuniformFineToCoarseEquiv q).symm r) ((nonuniformFineToCoarseEquiv q).symm c) :=
      congrFun (congrFun hFullBlk _) _
    simp only [nonuniformProject3D, nonuniformProlong3D, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply,
      (nonuniformFineToCoarseEquiv q).symm.injective.eq_iff] at hm ⊢
    exact hm
  have hConst : nonuniformProlong3D q *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    ext x
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (nonuniformFineToCoarseEquiv q)]
    simp only [nonuniformProlong3D, nonuniformProlongBlk, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, mul_one,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    rcases x with ⟨t, qi⟩ | ⟨j, k⟩
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Finset.sum_const_zero, add_zero, Matrix.of_apply]
      have htsum : ∀ t' : Fin 3, (∑ k : Fin (q ^ 2),
          if t = t' then glPanelProlong1To4_2D q qi k else 0) =
          if t' = t then ∑ k : Fin (q ^ 2), glPanelProlong1To4_2D q qi k else 0 := fun t' ↦ by
        by_cases h : t' = t
        · subst h; simp only [↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [htsum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hq' := congrFun hConst2D qi
      simp only [Matrix.mulVec, dotProduct, mul_one] at hq' ⊢
      exact hq'
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, Prod.ext_iff]
      have hjsum : ∀ j' : Fin 9, (∑ k' : Fin (q ^ 2), if j = j' ∧ k = k' then (1 : ℝ) else 0) =
          if j' = j then 1 else 0 := fun j' ↦ by
        by_cases h : j' = j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hjsum]; simp
  exact ⟨hLeftInv, hConst, fun g ↦ by rw [Matrix.mulVec_mulVec, hLeftInv, Matrix.one_mulVec]⟩

/-! ### Section 3: Nonuniform Projected Merge Operator (`nonuniform3DProjectedMergeOp`) -/

section ProjectedMergeOp

/-- Extracts child-`4` boundary vector on `PanelIdx3D (2 * q)`. -/
def fineChildVec {𝕜 : Type*} (q : ℕ)
    (v : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → 𝕜) : PanelIdx3D (2 * q) → 𝕜 :=
  fun p ↦ v 4 (Fin.cast (by simp [nChildB_nonuniform3D]) (panelEquiv3D (2 * q) p))

/-- Extracts child-`4` local DtN matrix on `PanelIdx3D (2 * q)`. -/
def fineChildMat {𝕜 : Type*} (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) 𝕜) :
    Matrix (PanelIdx3D (2 * q)) (PanelIdx3D (2 * q)) 𝕜 :=
  Matrix.of fun r c ↦ T 4 (Fin.cast (by simp [nChildB_nonuniform3D]) (panelEquiv3D (2 * q) r))
    (Fin.cast (by simp [nChildB_nonuniform3D]) (panelEquiv3D (2 * q) c))

/-- Extracts coarse sibling `ic : Fin 7`'s boundary vector on `PanelIdx3D q`. -/
def coarseChildVec {𝕜 : Type*} (q : ℕ)
    (v : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → 𝕜) (ic : Fin 7) : PanelIdx3D q → 𝕜 :=
  let o := coarseOctantEquiv3D ic
  fun p ↦ v o.1 (Fin.cast (by simp [nChildB_nonuniform3D, o.2]) (panelEquiv3D q p))

/-- Extracts coarse sibling `ic : Fin 7`'s local DtN matrix on `PanelIdx3D q`. -/
def coarseChildMat {𝕜 : Type*} (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) 𝕜) (ic : Fin 7) :
    Matrix (PanelIdx3D q) (PanelIdx3D q) 𝕜 :=
  let o := coarseOctantEquiv3D ic
  Matrix.of fun r c ↦ T o.1 (Fin.cast (by simp [nChildB_nonuniform3D, o.2]) (panelEquiv3D q r))
    (Fin.cast (by simp [nChildB_nonuniform3D, o.2]) (panelEquiv3D q c))

private lemma fineChildVec_mulVec (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (w : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ) :
    fineChildVec q (fun o ↦ T o *ᵥ w o) = fineChildMat q T *ᵥ fineChildVec q w := by
  ext p
  simp only [fineChildVec, fineChildMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  let e4 : PanelIdx3D (2 * q) ≃ Fin (nChildB_nonuniform3D q 4) :=
    (panelEquiv3D (2 * q)).trans (finCongr (by simp [nChildB_nonuniform3D]))
  change (∑ c, T 4 (e4 p) c * w 4 c) = ∑ i, T 4 (e4 p) (e4 i) * w 4 (e4 i)
  exact (Equiv.sum_comp e4 (fun c ↦ T 4 (e4 p) c * w 4 c)).symm

private lemma coarseChildVec_mulVec (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (w : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ) (ic : Fin 7) :
    coarseChildVec q (fun o ↦ T o *ᵥ w o) ic =
      coarseChildMat q T ic *ᵥ coarseChildVec q w ic := by
  ext p
  simp only [coarseChildVec, coarseChildMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  let eo : PanelIdx3D q ≃ Fin (nChildB_nonuniform3D q (coarseOctantEquiv3D ic).1) :=
    (panelEquiv3D q).trans
      (finCongr (by simp [nChildB_nonuniform3D, (coarseOctantEquiv3D ic).2]))
  change (∑ c, T (coarseOctantEquiv3D ic).1 (eo p) c * w (coarseOctantEquiv3D ic).1 c) =
    ∑ i, T (coarseOctantEquiv3D ic).1 (eo p) (eo i) * w (coarseOctantEquiv3D ic).1 (eo i)
  exact (Equiv.sum_comp eo (fun c ↦
    T (coarseOctantEquiv3D ic).1 (eo p) c * w (coarseOctantEquiv3D ic).1 c)).symm

/-- Maps an octant's 3 local interior interface slots to global `MergeIntIdx3D q`. -/
def childIntGlobal {q : ℕ} (o : Fin 8) :
    Fin (q ^ 2) ⊕ Fin (q ^ 2) ⊕ Fin (q ^ 2) → MergeIntIdx3D q
  | .inl k => (childFstSec3D o, k)
  | .inr (.inl k) => (childSndSec3D o, k)
  | .inr (.inr k) => (childThdSec3D o, k)

/-- Extraction selector mapping child-`4` boundary vector to `NonuniformExtIdx3D q`. -/
def fineOutExt4 (q : ℕ) : Matrix (NonuniformExtIdx3D q) (PanelIdx3D (2 * q)) ℝ :=
  Matrix.of fun r c ↦ match r, (fineBdryEquiv4 q).symm c with
    | .inr j, .inl j' => if j = j' then 1 else 0
    | _, _ => 0

/-- Extraction selector mapping child-`4` boundary vector to `NonuniformFineIntIdx3D q`. -/
def fineOutInt4 (q : ℕ) : Matrix (NonuniformFineIntIdx3D q) (PanelIdx3D (2 * q)) ℝ :=
  Matrix.of fun r c ↦ match r, (fineBdryEquiv4 q).symm c with
    | .inl (t, qi), .inr (t', qi') => if t = t' ∧ qi = qi' then 1 else 0
    | _, _ => 0

/-- Restriction selector distributing `NonuniformExtIdx3D q` to child `4`. -/
def fineInExt4 (q : ℕ) : Matrix (PanelIdx3D (2 * q)) (NonuniformExtIdx3D q) ℝ :=
  (fineOutExt4 q)ᵀ

/-- Restriction selector distributing `NonuniformFineIntIdx3D q` to child `4`. -/
def fineInInt4 (q : ℕ) : Matrix (PanelIdx3D (2 * q)) (NonuniformFineIntIdx3D q) ℝ :=
  (fineOutInt4 q)ᵀ

/-- Extraction selector mapping coarse sibling `ic` boundary vector to `NonuniformExtIdx3D q`. -/
def coarseOutExt (q : ℕ) (ic : Fin 7) :
    Matrix (NonuniformExtIdx3D q) (PanelIdx3D q) ℝ :=
  Matrix.of fun r c ↦ match r, (childBdryEquiv3D q (coarseOctantEquiv3D ic).1).symm c with
    | .inl (ic', j'), .inl j => if ic' = ic ∧ j' = j then 1 else 0
    | _, _ => 0

/-- Restriction selector distributing `NonuniformExtIdx3D q` to coarse sibling `ic`. -/
def coarseInExt (q : ℕ) (ic : Fin 7) :
    Matrix (PanelIdx3D q) (NonuniformExtIdx3D q) ℝ :=
  (coarseOutExt q ic)ᵀ

/-- Extraction selector prolonging coarse sibling `ic` interior fluxes to
`NonuniformFineIntIdx3D q`. -/
noncomputable def coarseOutInt (q : ℕ) (ic : Fin 7) :
    Matrix (NonuniformFineIntIdx3D q) (PanelIdx3D q) ℝ :=
  Matrix.of fun r c ↦
    match (childBdryEquiv3D q (coarseOctantEquiv3D ic).1).symm c with
    | .inl _ => 0
    | .inr x =>
      let sk := childIntGlobal (coarseOctantEquiv3D ic).1 x
      match nonuniformIfaceSplitEquiv.symm sk.1, r with
      | .inl t, .inl (t', qi) => if t = t' then glPanelProlong1To4_2D q qi sk.2 else 0
      | .inr j, .inr (j', k') => if j = j' ∧ sk.2 = k' then 1 else 0
      | _, _ => 0

/-- Restriction selector projecting `NonuniformFineIntIdx3D q` to coarse sibling `ic` interior
data. -/
noncomputable def coarseInInt (q : ℕ) (ic : Fin 7) :
    Matrix (PanelIdx3D q) (NonuniformFineIntIdx3D q) ℝ :=
  Matrix.of fun r c ↦
    match (childBdryEquiv3D q (coarseOctantEquiv3D ic).1).symm r with
    | .inl _ => 0
    | .inr x =>
      let sk := childIntGlobal (coarseOctantEquiv3D ic).1 x
      match nonuniformIfaceSplitEquiv.symm sk.1, c with
      | .inl t, .inl (t', qi) => if t = t' then glPanelProject4To1_2D q sk.2 qi else 0
      | .inr j, .inr (j', k') => if j = j' ∧ sk.2 = k' then 1 else 0
      | _, _ => 0

/-- Unprojected exterior-to-exterior nonuniform merge block `A`. -/
noncomputable def nonuniformFineA (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ) :
    Matrix (NonuniformExtIdx3D q) (NonuniformExtIdx3D q) ℝ :=
  fineOutExt4 q * fineChildMat q T * fineInExt4 q +
    ∑ ic : Fin 7, coarseOutExt q ic * coarseChildMat q T ic * coarseInExt q ic

/-- Unprojected fine-interface-to-exterior nonuniform merge block `B_fine`. -/
noncomputable def nonuniformFineB (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ) :
    Matrix (NonuniformExtIdx3D q) (NonuniformFineIntIdx3D q) ℝ :=
  fineOutExt4 q * fineChildMat q T * fineInInt4 q +
    ∑ ic : Fin 7, coarseOutExt q ic * coarseChildMat q T ic * coarseInInt q ic

/-- Unprojected exterior-to-fine-interface nonuniform merge block `C_fine`. -/
noncomputable def nonuniformFineC (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ) :
    Matrix (NonuniformFineIntIdx3D q) (NonuniformExtIdx3D q) ℝ :=
  fineOutInt4 q * fineChildMat q T * fineInExt4 q +
    ∑ ic : Fin 7, coarseOutInt q ic * coarseChildMat q T ic * coarseInExt q ic

/-- Unprojected fine-interface-to-fine-interface nonuniform merge block `D_fine`. -/
noncomputable def nonuniformFineD (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ) :
    Matrix (NonuniformFineIntIdx3D q) (NonuniformFineIntIdx3D q) ℝ :=
  fineOutInt4 q * fineChildMat q T * fineInInt4 q +
    ∑ ic : Fin 7, coarseOutInt q ic * coarseChildMat q T ic * coarseInInt q ic

/-- Unprojected exterior particular outgoing data `h_ext^{(child)}`. -/
noncomputable def nonuniformFineHExt (q : ℕ)
    (h : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ) :
    NonuniformExtIdx3D q → ℝ :=
  fineOutExt4 q *ᵥ fineChildVec q h +
    ∑ ic : Fin 7, coarseOutExt q ic *ᵥ coarseChildVec q h ic

/-- Unprojected fine-interface particular normal-flux jump `h_int^{(child)}`. -/
noncomputable def nonuniformFineHInt (q : ℕ)
    (h : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ) :
    NonuniformFineIntIdx3D q → ℝ :=
  fineOutInt4 q *ᵥ fineChildVec q h +
    ∑ ic : Fin 7, coarseOutInt q ic *ᵥ coarseChildVec q h ic

/-- Downward-pass restriction mapping `(gExt, gCoarse)` into child octant `o`, applying
`prolongCoarseInterface (glPanelProlong1To4_2D q)` on the 3 interior faces `1, 3, 4` of the
refined child `o = 4` (`hardware_acceleration.tex:360`). -/
noncomputable def nonuniformChildG (q : ℕ) (gExt : NonuniformExtIdx3D q → ℝ)
    (gCoarse : MergeIntIdx3D q → ℝ) (o : Fin 8) :
    Fin (nChildB_nonuniform3D q o) → ℝ :=
  if ho : o = 4 then
    fun j ↦
      let p := (panelEquiv3D (2 * q)).symm (Fin.cast (by simp [nChildB_nonuniform3D, ho]) j)
      match (fineBdryEquiv4 q).symm p with
      | .inl e => gExt (.inr e)
      | .inr (t, qi) =>
        prolongCoarseInterface (glPanelProlong1To4_2D q) (fun k ↦ gCoarse (fineIfaceIdx t, k)) qi
  else
    fun j ↦
      let p := (panelEquiv3D q).symm (Fin.cast (by simp [nChildB_nonuniform3D, ho]) j)
      match (childBdryEquiv3D q o).symm p with
      | .inl j' => gExt (.inl (coarseOctantEquiv3D.symm ⟨o, ho⟩, j'))
      | .inr x => gCoarse (childIntGlobal o x)

/-- Concrete 8-to-1 coarse-projected nonuniform 3D DtN `HPSMergeOperator` whose assembled blocks
`B_proj, C_proj, D_proj, h_{int, proj}` are `projectedMergeB`, `projectedMergeC`, `projectedMergeD`,
and `projectedMergeHInt`, and whose downward pass applies `prolongCoarseInterface` on faces
`1, 3, 4` of octant `4`. -/
noncomputable def nonuniform3DProjectedMergeOp (q : ℕ) :
    HPSMergeOperator ℝ (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2) (12 * q ^ 2) (Fin 8)
      (nChildB_nonuniform3D q) where
  assembleA T :=
    Matrix.reindex (nonuniformExtFinEquiv3D q) (nonuniformExtFinEquiv3D q) (nonuniformFineA q T)
  assembleB T :=
    Matrix.reindex (nonuniformExtFinEquiv3D q) finProdFinEquiv
      (projectedMergeB (nonuniformFineB q T) (nonuniformProlong3D q))
  assembleC T :=
    Matrix.reindex finProdFinEquiv (nonuniformExtFinEquiv3D q)
      (projectedMergeC (nonuniformProject3D q) (nonuniformFineC q T))
  assembleD T :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T) (nonuniformProlong3D q))
  assembleHExt h := nonuniformFineHExt q h ∘ (nonuniformExtFinEquiv3D q).symm
  assembleHInt h :=
    projectedMergeHInt (nonuniformProject3D q) (nonuniformFineHInt q h) ∘ finProdFinEquiv.symm
  childBoundary gExt gInt :=
    nonuniformChildG q (gExt ∘ nonuniformExtFinEquiv3D q) (gInt ∘ finProdFinEquiv)
  extractUExt uChild j :=
    nonuniformFineHExt q uChild ((nonuniformExtFinEquiv3D q).symm j)
  interfaceJump _ uChild i :=
    projectedMergeHInt (nonuniformProject3D q) (nonuniformFineHInt q uChild)
      (finProdFinEquiv.symm i)

@[simp, grind =] theorem nonuniform3DProjectedMergeOp_assembleA_apply (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (r c : Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2)) :
    (nonuniform3DProjectedMergeOp q).assembleA T r c =
      nonuniformFineA q T ((nonuniformExtFinEquiv3D q).symm r)
        ((nonuniformExtFinEquiv3D q).symm c) := rfl

@[simp, grind =] theorem nonuniform3DProjectedMergeOp_assembleB_apply (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (r : Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2)) (c : Fin (12 * q ^ 2)) :
    (nonuniform3DProjectedMergeOp q).assembleB T r c =
      projectedMergeB (nonuniformFineB q T) (nonuniformProlong3D q)
        ((nonuniformExtFinEquiv3D q).symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem nonuniform3DProjectedMergeOp_assembleC_apply (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (r : Fin (12 * q ^ 2)) (c : Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2)) :
    (nonuniform3DProjectedMergeOp q).assembleC T r c =
      projectedMergeC (nonuniformProject3D q) (nonuniformFineC q T)
        (finProdFinEquiv.symm r) ((nonuniformExtFinEquiv3D q).symm c) := rfl

@[simp, grind =] theorem nonuniform3DProjectedMergeOp_assembleD_apply (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ) (r c : Fin (12 * q ^ 2)) :
    (nonuniform3DProjectedMergeOp q).assembleD T r c =
      projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T) (nonuniformProlong3D q)
        (finProdFinEquiv.symm r) (finProdFinEquiv.symm c) := rfl

@[simp, grind =] theorem nonuniform3DProjectedMergeOp_assembleHExt_apply (q : ℕ)
    (h : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ)
    (j : Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2)) :
    (nonuniform3DProjectedMergeOp q).assembleHExt h j =
      nonuniformFineHExt q h ((nonuniformExtFinEquiv3D q).symm j) := rfl

@[simp, grind =] theorem nonuniform3DProjectedMergeOp_assembleHInt_apply (q : ℕ)
    (h : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ) (i : Fin (12 * q ^ 2)) :
    (nonuniform3DProjectedMergeOp q).assembleHInt h i =
      projectedMergeHInt (nonuniformProject3D q) (nonuniformFineHInt q h)
        (finProdFinEquiv.symm i) := rfl

@[simp, grind =] theorem nonuniform3DProjectedMergeOp_childBoundary_apply (q : ℕ)
    (gExt : Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2) → ℝ) (gInt : Fin (12 * q ^ 2) → ℝ)
    (o : Fin 8) :
    (nonuniform3DProjectedMergeOp q).childBoundary gExt gInt o =
      nonuniformChildG q (gExt ∘ nonuniformExtFinEquiv3D q) (gInt ∘ finProdFinEquiv) o := rfl

theorem nonuniformProlongBlk_def (q : ℕ) :
    nonuniformProlongBlk q =
      Matrix.fromBlocks
        (Matrix.of fun (r : Fin 3 × (Fin 4 × Fin (q ^ 2))) (c : Fin 3 × Fin (q ^ 2)) ↦
          if r.1 = c.1 then glPanelProlong1To4_2D q r.2 c.2 else 0)
        0 0 1 := rfl

theorem nonuniformProjectBlk_def (q : ℕ) :
    nonuniformProjectBlk q =
      Matrix.fromBlocks
        (Matrix.of fun (r : Fin 3 × Fin (q ^ 2)) (c : Fin 3 × (Fin 4 × Fin (q ^ 2))) ↦
          if r.1 = c.1 then glPanelProject4To1_2D q r.2 c.2 else 0)
        0 0 1 := rfl

theorem nonuniformProlong3D_apply (q : ℕ) (r : NonuniformFineIntIdx3D q) (c : MergeIntIdx3D q) :
    nonuniformProlong3D q r c =
      nonuniformProlongBlk q r ((nonuniformFineToCoarseEquiv q).symm c) := rfl

theorem nonuniformProject3D_apply (q : ℕ) (r : MergeIntIdx3D q) (c : NonuniformFineIntIdx3D q) :
    nonuniformProject3D q r c =
      nonuniformProjectBlk q ((nonuniformFineToCoarseEquiv q).symm r) c := rfl

theorem fineChildMat_apply {𝕜 : Type*} (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) 𝕜)
    (r c : PanelIdx3D (2 * q)) :
    fineChildMat q T r c =
      T 4 (Fin.cast (by simp) (panelEquiv3D (2 * q) r))
        (Fin.cast (by simp) (panelEquiv3D (2 * q) c)) := rfl

theorem coarseChildMat_apply {𝕜 : Type*} (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) 𝕜)
    (ic : Fin 7) (r c : PanelIdx3D q) :
    coarseChildMat q T ic r c =
      let o := coarseOctantEquiv3D ic
      T o.1 (Fin.cast (by simp [o.2]) (panelEquiv3D q r))
        (Fin.cast (by simp [o.2]) (panelEquiv3D q c)) := rfl

theorem childIntGlobal_inl {q : ℕ} (o : Fin 8) (k : Fin (q ^ 2)) :
    childIntGlobal o (.inl k) = (childFstSec3D o, k) := rfl

theorem childIntGlobal_inr_inl {q : ℕ} (o : Fin 8) (k : Fin (q ^ 2)) :
    childIntGlobal o (.inr (.inl k)) = (childSndSec3D o, k) := rfl

theorem childIntGlobal_inr_inr {q : ℕ} (o : Fin 8) (k : Fin (q ^ 2)) :
    childIntGlobal o (.inr (.inr k)) = (childThdSec3D o, k) := rfl

theorem fineOutInt4_apply (q : ℕ) (r : NonuniformFineIntIdx3D q) (c : PanelIdx3D (2 * q)) :
    fineOutInt4 q r c = match r, (fineBdryEquiv4 q).symm c with
      | .inl (t, qi), .inr (t', qi') => if t = t' ∧ qi = qi' then 1 else 0
      | _, _ => 0 := rfl

theorem fineInInt4_apply (q : ℕ) (r : PanelIdx3D (2 * q)) (c : NonuniformFineIntIdx3D q) :
    fineInInt4 q r c = fineOutInt4 q c r := rfl

theorem coarseOutInt_apply (q : ℕ) (ic : Fin 7) (r : NonuniformFineIntIdx3D q)
    (c : PanelIdx3D q) :
    coarseOutInt q ic r c =
      match (childBdryEquiv3D q (coarseOctantEquiv3D ic).1).symm c with
      | .inl _ => 0
      | .inr x =>
        let sk := childIntGlobal (coarseOctantEquiv3D ic).1 x
        match nonuniformIfaceSplitEquiv.symm sk.1, r with
        | .inl t, .inl (t', qi) => if t = t' then glPanelProlong1To4_2D q qi sk.2 else 0
        | .inr j, .inr (j', k') => if j = j' ∧ sk.2 = k' then 1 else 0
        | _, _ => 0 := rfl

theorem coarseInInt_apply (q : ℕ) (ic : Fin 7) (r : PanelIdx3D q)
    (c : NonuniformFineIntIdx3D q) :
    coarseInInt q ic r c =
      match (childBdryEquiv3D q (coarseOctantEquiv3D ic).1).symm r with
      | .inl _ => 0
      | .inr x =>
        let sk := childIntGlobal (coarseOctantEquiv3D ic).1 x
        match nonuniformIfaceSplitEquiv.symm sk.1, c with
        | .inl t, .inl (t', qi) => if t = t' then glPanelProject4To1_2D q sk.2 qi else 0
        | .inr j, .inr (j', k') => if j = j' ∧ sk.2 = k' then 1 else 0
        | _, _ => 0 := rfl

theorem nonuniformFineD_def (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ) :
    nonuniformFineD q T = fineOutInt4 q * fineChildMat q T * fineInInt4 q +
      ∑ ic : Fin 7, coarseOutInt q ic * coarseChildMat q T ic * coarseInInt q ic := rfl

theorem nonuniformChildG_four_apply (q : ℕ) (gExt : NonuniformExtIdx3D q → ℝ)
    (gCoarse : MergeIntIdx3D q → ℝ) (j : Fin (nChildB_nonuniform3D q 4)) :
    nonuniformChildG q gExt gCoarse 4 j =
      let p := (panelEquiv3D (2 * q)).symm (Fin.cast (by simp) j)
      match (fineBdryEquiv4 q).symm p with
      | .inl e => gExt (.inr e)
      | .inr (t, qi) =>
        prolongCoarseInterface (glPanelProlong1To4_2D q)
          (fun k ↦ gCoarse (fineIfaceIdx t, k)) qi := by
  simp [nonuniformChildG]

private lemma fineChildVec_childBoundary_four (q : ℕ)
    (gExt : NonuniformExtIdx3D q → ℝ) (gCoarse : MergeIntIdx3D q → ℝ) :
    fineChildVec q (nonuniformChildG q gExt gCoarse) =
      fineInExt4 q *ᵥ gExt + fineInInt4 q *ᵥ (nonuniformProlong3D q *ᵥ gCoarse) := by
  ext p
  simp only [fineChildVec, nonuniformChildG, ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self,
    Equiv.symm_apply_apply]
  have hExt : (fineInExt4 q *ᵥ gExt) p =
      match (fineBdryEquiv4 q).symm p with | .inl e => gExt (.inr e) | .inr _ => 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [fineInExt4, Matrix.transpose_apply, fineOutExt4, Matrix.of_apply]
    rcases (fineBdryEquiv4 q).symm p with e | ⟨t, qi⟩
    · rw [Finset.sum_eq_single e (fun b _ hb ↦ by simp [hb])
        (fun h ↦ (h (Finset.mem_univ e)).elim)]
      simp
    · simp
  have hInt : (fineInInt4 q *ᵥ (nonuniformProlong3D q *ᵥ gCoarse)) p =
      match (fineBdryEquiv4 q).symm p with
      | .inl _ => 0
      | .inr (t, qi) => (nonuniformProlong3D q *ᵥ gCoarse) (.inl (t, qi)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [fineInInt4, Matrix.transpose_apply, fineOutInt4, Matrix.of_apply]
    rcases (fineBdryEquiv4 q).symm p with e | ⟨t, qi⟩
    · simp
    · have htsum : ∀ t' : Fin 3, (∑ qi' : Fin 4 × Fin (q ^ 2),
          (if t' = t ∧ qi' = qi then (1 : ℝ) else 0) *
            (nonuniformProlong3D q *ᵥ gCoarse) (.inl (t', qi'))) =
          if t' = t then (nonuniformProlong3D q *ᵥ gCoarse) (.inl (t, qi)) else 0 := fun t' ↦ by
        by_cases h : t' = t
        · subst h; simp
        · simp [h]
      simp_rw [htsum]; simp
  have hProlong : ∀ (t : Fin 3) (qi : Fin 4 × Fin (q ^ 2)),
      (nonuniformProlong3D q *ᵥ gCoarse) (.inl (t, qi)) =
        prolongCoarseInterface (glPanelProlong1To4_2D q)
          (fun k ↦ gCoarse (fineIfaceIdx t, k)) qi := fun t qi ↦ by
    rw [prolongCoarseInterface_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp (nonuniformFineToCoarseEquiv q)]
    simp only [nonuniformProlong3D, nonuniformProlongBlk, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.of_apply]
    have htsum : ∀ t' : Fin 3, (∑ k : Fin (q ^ 2),
        (if t = t' then glPanelProlong1To4_2D q qi k else 0) *
          gCoarse (nonuniformFineToCoarseEquiv q (.inl (t', k)))) =
        if t' = t then ∑ k : Fin (q ^ 2),
          glPanelProlong1To4_2D q qi k * gCoarse (fineIfaceIdx t, k) else 0 := fun t' ↦ by
      by_cases h : t' = t
      · subst h; simp [nonuniformFineToCoarseEquiv_inl]
      · simp [h, Ne.symm h]
    simp_rw [htsum]; simp
  rw [Pi.add_apply, hExt, hInt]
  rcases (fineBdryEquiv4 q).symm p with e | ⟨t, qi⟩
  · simp
  · simp [hProlong t qi]

private lemma coarseChildVec_childBoundary_coarse {q : ℕ} (hq : 1 ≤ q) (ic : Fin 7)
    (gExt : NonuniformExtIdx3D q → ℝ) (gCoarse : MergeIntIdx3D q → ℝ) :
    coarseChildVec q (nonuniformChildG q gExt gCoarse) ic =
      coarseInExt q ic *ᵥ gExt +
        coarseInInt q ic *ᵥ (nonuniformProlong3D q *ᵥ gCoarse) := by
  obtain ⟨_, _, hRound2D⟩ := glPanelProject4To1_2D_mul_prolong hq
  ext p
  dsimp only [coarseChildVec, nonuniformChildG]
  split_ifs with h4
  · exact absurd h4 (coarseOctantEquiv3D ic).2
  · simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    set o := (coarseOctantEquiv3D ic).1
    have hExt : (coarseInExt q ic *ᵥ gExt) p =
        match (childBdryEquiv3D q o).symm p with
        | .inl j => gExt (.inl (ic, j))
        | .inr _ => 0 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [coarseInExt, Matrix.transpose_apply, coarseOutExt, Matrix.of_apply, o]
      rcases (childBdryEquiv3D q o).symm p with j | x
      · have hicsum : ∀ ic' : Fin 7, (∑ j' : Fin (3 * q ^ 2),
            (if ic' = ic ∧ j' = j then (1 : ℝ) else 0) * gExt (.inl (ic', j'))) =
            if ic' = ic then gExt (.inl (ic, j)) else 0 := fun ic' ↦ by
          by_cases h : ic' = ic
          · subst h; simp
          · simp [h]
        simp_rw [hicsum]; simp
      · simp
    have hProlongInl : ∀ (t : Fin 3) (qi : Fin 4 × Fin (q ^ 2)),
        (nonuniformProlong3D q *ᵥ gCoarse) (.inl (t, qi)) =
          (glPanelProlong1To4_2D q *ᵥ fun k ↦ gCoarse (fineIfaceIdx t, k)) qi := fun t qi ↦ by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
        ← Equiv.sum_comp (nonuniformFineToCoarseEquiv q)]
      simp only [nonuniformProlong3D, nonuniformProlongBlk, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.of_apply]
      have htsum : ∀ t' : Fin 3, (∑ k : Fin (q ^ 2),
          (if t = t' then glPanelProlong1To4_2D q qi k else 0) *
            gCoarse (nonuniformFineToCoarseEquiv q (.inl (t', k)))) =
          if t' = t then ∑ k : Fin (q ^ 2),
            glPanelProlong1To4_2D q qi k * gCoarse (fineIfaceIdx t, k) else 0 := fun t' ↦ by
        by_cases h : t' = t
        · subst h; simp [nonuniformFineToCoarseEquiv_inl]
        · simp [h, Ne.symm h]
      simp_rw [htsum]; simp
    have hProlongInr : ∀ (j : Fin 9) (k : Fin (q ^ 2)),
        (nonuniformProlong3D q *ᵥ gCoarse) (.inr (j, k)) =
          gCoarse (nonuniformIfaceSplitEquiv (.inr j), k) := fun j k ↦ by
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (nonuniformFineToCoarseEquiv q)]
      simp only [nonuniformProlong3D, nonuniformProlongBlk, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Matrix.one_apply, Prod.ext_iff]
      have hjsum : ∀ j' : Fin 9, (∑ k' : Fin (q ^ 2),
          (if j = j' ∧ k = k' then (1 : ℝ) else 0) *
            gCoarse (nonuniformFineToCoarseEquiv q (.inr (j', k')))) =
          if j' = j then gCoarse (nonuniformIfaceSplitEquiv (.inr j), k) else 0 := fun j' ↦ by
        by_cases h : j' = j
        · subst h; simp [nonuniformFineToCoarseEquiv_inr]
        · simp [h, Ne.symm h]
      simp_rw [hjsum]; simp
    have hInt : (coarseInInt q ic *ᵥ (nonuniformProlong3D q *ᵥ gCoarse)) p =
        match (childBdryEquiv3D q o).symm p with
        | .inl _ => 0
        | .inr x => gCoarse (childIntGlobal o x) := by
      rw [Matrix.mulVec, dotProduct]
      simp only [coarseInInt, Matrix.of_apply]
      rcases (childBdryEquiv3D q o).symm p with j | x
      · simp
      · dsimp only
        set sk := childIntGlobal (coarseOctantEquiv3D ic).1 x
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rcases hs : nonuniformIfaceSplitEquiv.symm sk.1 with t | j
        · simp only [zero_mul, Finset.sum_const_zero, add_zero]
          have htsum : ∀ t' : Fin 3, (∑ qi : Fin 4 × Fin (q ^ 2),
              (if t = t' then glPanelProject4To1_2D q sk.2 qi else 0) *
                (nonuniformProlong3D q *ᵥ gCoarse) (.inl (t', qi))) =
              if t' = t then ∑ qi : Fin 4 × Fin (q ^ 2),
                glPanelProject4To1_2D q sk.2 qi *
                  (glPanelProlong1To4_2D q *ᵥ fun k' ↦ gCoarse (fineIfaceIdx t, k')) qi
              else 0 := fun t' ↦ by
            by_cases h : t' = t
            · subst h; simp only [↓reduceIte, hProlongInl]
            · simp only [h, Ne.symm h, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          simp_rw [htsum]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          have hrec := congrFun (hRound2D fun k' ↦ gCoarse (fineIfaceIdx t, k')) sk.2
          rw [Matrix.mulVec, dotProduct] at hrec
          rw [hrec]
          have heq : fineIfaceIdx t = sk.1 := by
            rw [fineIfaceIdx, ← hs, nonuniformIfaceSplitEquiv.apply_symm_apply]
          rw [heq]
        · simp only [zero_mul, Finset.sum_const_zero, zero_add]
          have hjsum : ∀ j' : Fin 9, (∑ k' : Fin (q ^ 2),
              (if j = j' ∧ sk.2 = k' then (1 : ℝ) else 0) *
                (nonuniformProlong3D q *ᵥ gCoarse) (.inr (j', k'))) =
              if j' = j then gCoarse (nonuniformIfaceSplitEquiv (.inr j), sk.2)
              else 0 := fun j' ↦ by
            by_cases h : j' = j
            · subst h; simp [hProlongInr]
            · simp [h, Ne.symm h]
          simp_rw [hjsum]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          have heq : nonuniformIfaceSplitEquiv (.inr j) = sk.1 := by
            rw [← hs, nonuniformIfaceSplitEquiv.apply_symm_apply]
          rw [heq]
    rw [Pi.add_apply, hExt, hInt]
    rcases (childBdryEquiv3D q o).symm p with j | x
    · simp [coarseOctantEquiv3D.symm_apply_apply]
    · dsimp only [o]; simp

private lemma nonuniform_linear_ext_eq (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (gExt : NonuniformExtIdx3D q → ℝ) (gFine : NonuniformFineIntIdx3D q → ℝ)
    (w : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ)
    (hw4 : fineChildVec q w = fineInExt4 q *ᵥ gExt + fineInInt4 q *ᵥ gFine)
    (hwc : ∀ ic : Fin 7,
      coarseChildVec q w ic = coarseInExt q ic *ᵥ gExt + coarseInInt q ic *ᵥ gFine)
    (h : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ) :
    nonuniformFineHExt q (fun o ↦ T o *ᵥ w o + h o) =
      nonuniformFineA q T *ᵥ gExt + nonuniformFineB q T *ᵥ gFine + nonuniformFineHExt q h := by
  have h4 : fineChildVec q (fun o ↦ T o *ᵥ w o + h o) =
      fineChildMat q T *ᵥ (fineInExt4 q *ᵥ gExt + fineInInt4 q *ᵥ gFine) +
        fineChildVec q h := by
    calc fineChildVec q (fun o ↦ T o *ᵥ w o + h o)
        = fineChildVec q (fun o ↦ T o *ᵥ w o) + fineChildVec q h := rfl
      _ = fineChildMat q T *ᵥ (fineInExt4 q *ᵥ gExt + fineInInt4 q *ᵥ gFine) +
            fineChildVec q h := by rw [fineChildVec_mulVec, hw4]
  have hc : ∀ ic : Fin 7, coarseChildVec q (fun o ↦ T o *ᵥ w o + h o) ic =
      coarseChildMat q T ic *ᵥ (coarseInExt q ic *ᵥ gExt + coarseInInt q ic *ᵥ gFine) +
        coarseChildVec q h ic := fun ic ↦ by
    calc coarseChildVec q (fun o ↦ T o *ᵥ w o + h o) ic
        = coarseChildVec q (fun o ↦ T o *ᵥ w o) ic + coarseChildVec q h ic := rfl
      _ = coarseChildMat q T ic *ᵥ (coarseInExt q ic *ᵥ gExt + coarseInInt q ic *ᵥ gFine) +
            coarseChildVec q h ic := by rw [coarseChildVec_mulVec, hwc ic]
  unfold nonuniformFineHExt nonuniformFineA nonuniformFineB
  rw [h4]
  simp_rw [hc, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Finset.sum_add_distrib, Matrix.add_mulVec, Matrix.sum_mulVec]
  ext e; simp only [Pi.add_apply, Finset.sum_apply]; ring

private lemma nonuniform_linear_int_eq (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (gExt : NonuniformExtIdx3D q → ℝ) (gFine : NonuniformFineIntIdx3D q → ℝ)
    (w : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ)
    (hw4 : fineChildVec q w = fineInExt4 q *ᵥ gExt + fineInInt4 q *ᵥ gFine)
    (hwc : ∀ ic : Fin 7,
      coarseChildVec q w ic = coarseInExt q ic *ᵥ gExt + coarseInInt q ic *ᵥ gFine)
    (h : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ) :
    nonuniformFineHInt q (fun o ↦ T o *ᵥ w o + h o) =
      nonuniformFineC q T *ᵥ gExt + nonuniformFineD q T *ᵥ gFine + nonuniformFineHInt q h := by
  have h4 : fineChildVec q (fun o ↦ T o *ᵥ w o + h o) =
      fineChildMat q T *ᵥ (fineInExt4 q *ᵥ gExt + fineInInt4 q *ᵥ gFine) +
        fineChildVec q h := by
    calc fineChildVec q (fun o ↦ T o *ᵥ w o + h o)
        = fineChildVec q (fun o ↦ T o *ᵥ w o) + fineChildVec q h := rfl
      _ = fineChildMat q T *ᵥ (fineInExt4 q *ᵥ gExt + fineInInt4 q *ᵥ gFine) +
            fineChildVec q h := by rw [fineChildVec_mulVec, hw4]
  have hc : ∀ ic : Fin 7, coarseChildVec q (fun o ↦ T o *ᵥ w o + h o) ic =
      coarseChildMat q T ic *ᵥ (coarseInExt q ic *ᵥ gExt + coarseInInt q ic *ᵥ gFine) +
        coarseChildVec q h ic := fun ic ↦ by
    calc coarseChildVec q (fun o ↦ T o *ᵥ w o + h o) ic
        = coarseChildVec q (fun o ↦ T o *ᵥ w o) ic + coarseChildVec q h ic := rfl
      _ = coarseChildMat q T ic *ᵥ (coarseInExt q ic *ᵥ gExt + coarseInInt q ic *ᵥ gFine) +
            coarseChildVec q h ic := by rw [coarseChildVec_mulVec, hwc ic]
  unfold nonuniformFineHInt nonuniformFineC nonuniformFineD
  rw [h4]
  simp_rw [hc, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Finset.sum_add_distrib, Matrix.add_mulVec, Matrix.sum_mulVec]
  ext i; simp only [Pi.add_apply, Finset.sum_apply]; ring

private lemma reindex_mulVec {α β : Type*} {n m : ℕ} [Fintype β]
    (e₁ : α ≃ Fin n) (e₂ : β ≃ Fin m) (M : Matrix α β ℝ) (v : Fin m → ℝ) :
    Matrix.reindex e₁ e₂ M *ᵥ v = (M *ᵥ (v ∘ e₂)) ∘ e₁.symm := by
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e₂]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]

/-- **Flux Consistency of `nonuniform3DProjectedMergeOp` for every `1 ≤ q`**:
Uses the exact 4-to-1 Gauss--Legendre left inverse `glPanelProject4To1_2D_mul_prolong hq` to show
that projected `extractUExt` and `interfaceJump` agree identically with `(A, B_proj, C_proj,
D_proj, h_ext, h_{int, proj})`. -/
theorem isFluxConsistent_nonuniform3DProjectedMergeOp {q : ℕ} (hq : 1 ≤ q)
    (children : ∀ o : Fin 8, HPSSolverTree ℝ (nChildB_nonuniform3D q o))
    (hch : ∀ o, IsFluxConsistentTree (children o)) :
    IsFluxConsistentTree (.merge (nonuniform3DProjectedMergeOp q) children) := by
  rw [isFluxConsistentTree_merge]
  refine ⟨fun T h gExt gInt ↦ ?_, hch⟩
  let gExt' := gExt ∘ nonuniformExtFinEquiv3D q
  let gInt' := gInt ∘ finProdFinEquiv
  let gFine := nonuniformProlong3D q *ᵥ gInt'
  have hw4 : fineChildVec q (nonuniformChildG q gExt' gInt') =
      fineInExt4 q *ᵥ gExt' + fineInInt4 q *ᵥ gFine :=
    fineChildVec_childBoundary_four q gExt' gInt'
  have hwc : ∀ ic : Fin 7,
      coarseChildVec q (nonuniformChildG q gExt' gInt') ic =
        coarseInExt q ic *ᵥ gExt' + coarseInInt q ic *ᵥ gFine := fun ic ↦
    coarseChildVec_childBoundary_coarse hq ic gExt' gInt'
  have hExt :
      (nonuniform3DProjectedMergeOp q).extractUExt (fun c ↦
          T c *ᵥ (nonuniform3DProjectedMergeOp q).childBoundary gExt gInt c + h c) =
        (nonuniform3DProjectedMergeOp q).assembleA T *ᵥ gExt +
          (nonuniform3DProjectedMergeOp q).assembleB T *ᵥ gInt +
          (nonuniform3DProjectedMergeOp q).assembleHExt h := by
    have hlin := nonuniform_linear_ext_eq q T gExt' gFine _ hw4 hwc h
    ext j
    change nonuniformFineHExt q (fun c ↦ T c *ᵥ nonuniformChildG q gExt' gInt' c + h c)
        ((nonuniformExtFinEquiv3D q).symm j) = _
    rw [hlin]
    dsimp only [nonuniform3DProjectedMergeOp]
    rw [reindex_mulVec, reindex_mulVec]
    dsimp only [gExt', gInt', gFine]
    simp only [Pi.add_apply, Function.comp_apply, projectedMergeB_def, ← Matrix.mulVec_mulVec]
  have hJump :
      (nonuniform3DProjectedMergeOp q).interfaceJump gInt (fun c ↦
          T c *ᵥ (nonuniform3DProjectedMergeOp q).childBoundary gExt gInt c + h c) =
        (nonuniform3DProjectedMergeOp q).assembleC T *ᵥ gExt +
          (nonuniform3DProjectedMergeOp q).assembleD T *ᵥ gInt +
          (nonuniform3DProjectedMergeOp q).assembleHInt h := by
    have hlin := nonuniform_linear_int_eq q T gExt' gFine _ hw4 hwc h
    ext i
    change projectedMergeHInt (nonuniformProject3D q)
        (nonuniformFineHInt q (fun c ↦ T c *ᵥ nonuniformChildG q gExt' gInt' c + h c))
        (finProdFinEquiv.symm i) = _
    rw [hlin]
    dsimp only [nonuniform3DProjectedMergeOp]
    rw [reindex_mulVec, reindex_mulVec]
    dsimp only [gExt', gInt', gFine]
    simp only [Pi.add_apply, Function.comp_apply, projectedMergeHInt_apply, projectedMergeC_def,
      projectedMergeD_def, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  exact ⟨hExt, hJump⟩

/-- Connection between `nonuniform3DProjectedMergeOp` and `projectedMergeSystem_iff_schurOutputs`
from `AdaptiveOctree.lean`: when `IsUnit (projectedMergeD ...)`, the projected nonuniform system
with fine prolongation `gFine = prolongCoarseInterface (nonuniformProlong3D q) gInt` is equivalent
to the Schur-complement relations for `(assembleA, assembleB, assembleC, assembleD, assembleHExt,
assembleHInt)`. -/
theorem nonuniform3DProjectedMerge_iff_schurOutputs (q : ℕ)
    (T : ∀ o : Fin 8, Matrix (Fin (nChildB_nonuniform3D q o))
      (Fin (nChildB_nonuniform3D q o)) ℝ)
    (h : ∀ o : Fin 8, Fin (nChildB_nonuniform3D q o) → ℝ)
    (hD : IsUnit ((nonuniform3DProjectedMergeOp q).assembleD T))
    (gExt uExt : Fin (7 * (3 * q ^ 2) + 3 * (2 * q) ^ 2) → ℝ)
    (gInt : Fin (12 * q ^ 2) → ℝ) :
    let A := nonuniformFineA q T
    let B := nonuniformFineB q T
    let C := nonuniformFineC q T
    let D := nonuniformFineD q T
    let P := nonuniformProlong3D q
    let R := nonuniformProject3D q
    let gExt' := gExt ∘ nonuniformExtFinEquiv3D q
    let uExt' := uExt ∘ nonuniformExtFinEquiv3D q
    let gInt' := gInt ∘ finProdFinEquiv
    (A *ᵥ gExt' + B *ᵥ prolongCoarseInterface P gInt' = uExt' - nonuniformFineHExt q h ∧
      R *ᵥ (C *ᵥ gExt' + D *ᵥ prolongCoarseInterface P gInt') =
        -projectedMergeHInt R (nonuniformFineHInt q h)) ↔
      (uExt = mergeT ((nonuniform3DProjectedMergeOp q).assembleA T)
          ((nonuniform3DProjectedMergeOp q).assembleB T)
          ((nonuniform3DProjectedMergeOp q).assembleC T)
          ((nonuniform3DProjectedMergeOp q).assembleD T) *ᵥ gExt +
          mergeH ((nonuniform3DProjectedMergeOp q).assembleB T)
            ((nonuniform3DProjectedMergeOp q).assembleD T)
            ((nonuniform3DProjectedMergeOp q).assembleHExt h)
            ((nonuniform3DProjectedMergeOp q).assembleHInt h) ∧
        gInt = mergeS ((nonuniform3DProjectedMergeOp q).assembleC T)
            ((nonuniform3DProjectedMergeOp q).assembleD T) *ᵥ gExt +
          mergeGTilde ((nonuniform3DProjectedMergeOp q).assembleD T)
            ((nonuniform3DProjectedMergeOp q).assembleHInt h)) := by
  have hD' : IsUnit (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T)
      (nonuniformProlong3D q)) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hD ⊢
    change IsUnit (Matrix.reindex (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2))
      finProdFinEquiv (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T)
        (nonuniformProlong3D q))).det at hD
    simpa [Matrix.det_reindex_self] using hD
  have hSchur := projectedMergeSystem_iff_schurOutputs (nonuniformFineA q T) (nonuniformFineB q T)
    (nonuniformFineC q T) (nonuniformFineD q T) (nonuniformProlong3D q) (nonuniformProject3D q)
    hD' (nonuniformFineHExt q h) (nonuniformFineHInt q h)
    (gExt ∘ nonuniformExtFinEquiv3D q) (uExt ∘ nonuniformExtFinEquiv3D q) (gInt ∘ finProdFinEquiv)
  dsimp only
  rw [hSchur]
  have hReindex :
      mergeT ((nonuniform3DProjectedMergeOp q).assembleA T)
          ((nonuniform3DProjectedMergeOp q).assembleB T)
          ((nonuniform3DProjectedMergeOp q).assembleC T)
          ((nonuniform3DProjectedMergeOp q).assembleD T) *ᵥ gExt +
        mergeH ((nonuniform3DProjectedMergeOp q).assembleB T)
          ((nonuniform3DProjectedMergeOp q).assembleD T)
          ((nonuniform3DProjectedMergeOp q).assembleHExt h)
          ((nonuniform3DProjectedMergeOp q).assembleHInt h) =
        (mergeT (nonuniformFineA q T)
            (projectedMergeB (nonuniformFineB q T) (nonuniformProlong3D q))
            (projectedMergeC (nonuniformProject3D q) (nonuniformFineC q T))
            (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T)
              (nonuniformProlong3D q)) *ᵥ (gExt ∘ nonuniformExtFinEquiv3D q) +
          mergeH (projectedMergeB (nonuniformFineB q T) (nonuniformProlong3D q))
            (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T)
              (nonuniformProlong3D q))
            (nonuniformFineHExt q h)
            (projectedMergeHInt (nonuniformProject3D q) (nonuniformFineHInt q h))) ∘
          (nonuniformExtFinEquiv3D q).symm ∧
      mergeS ((nonuniform3DProjectedMergeOp q).assembleC T)
          ((nonuniform3DProjectedMergeOp q).assembleD T) *ᵥ gExt +
        mergeGTilde ((nonuniform3DProjectedMergeOp q).assembleD T)
          ((nonuniform3DProjectedMergeOp q).assembleHInt h) =
        (mergeS (projectedMergeC (nonuniformProject3D q) (nonuniformFineC q T))
            (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T)
              (nonuniformProlong3D q)) *ᵥ (gExt ∘ nonuniformExtFinEquiv3D q) +
          mergeGTilde (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T)
              (nonuniformProlong3D q))
            (projectedMergeHInt (nonuniformProject3D q) (nonuniformFineHInt q h))) ∘
          (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2)).symm := by
    have hDInv : ((nonuniform3DProjectedMergeOp q).assembleD T)⁻¹ =
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (projectedMergeD (nonuniformProject3D q) (nonuniformFineD q T)
            (nonuniformProlong3D q))⁻¹ := by
      change (Matrix.reindex (finProdFinEquiv : MergeIntIdx3D q ≃ Fin (12 * q ^ 2))
          finProdFinEquiv _)⁻¹ = _
      exact Matrix.inv_reindex _ _ _
    constructor
    · simp only [mergeT_def, mergeH_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
      rw [hDInv]
      dsimp only [nonuniform3DProjectedMergeOp]
      simp only [reindex_mulVec, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    · simp only [mergeS_def, mergeGTilde_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      rw [hDInv]
      dsimp only [nonuniform3DProjectedMergeOp]
      simp only [reindex_mulVec, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      ext i; simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply]
  constructor
  · rintro ⟨hu, hg⟩
    refine ⟨?_, ?_⟩
    · ext j; have := congrFun hu ((nonuniformExtFinEquiv3D q).symm j)
      rw [hReindex.1]
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
    · ext i; have := congrFun hg (finProdFinEquiv.symm i)
      rw [hReindex.2]
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
  · rintro ⟨hu, hg⟩
    refine ⟨?_, ?_⟩
    · ext j; have := congrFun hu (nonuniformExtFinEquiv3D q j)
      rw [hReindex.1] at this
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this
    · ext i; have := congrFun hg (finProdFinEquiv i)
      rw [hReindex.2] at this
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this

end ProjectedMergeOp

end Papers.arxiv_2503_17535
