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

public import Papers.arxiv_2503_17535.ConcreteTrees.Nonuniform3DMerge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End 15-Leaf Nonuniform 3D Adaptive Octree HPS Solver Tree

Concrete end-to-end 15-leaf nonuniform 2:1-restricted 3D Dirichlet-to-Neumann (DtN) Hierarchical
Poincaré--Steklov (HPS) solver tree over `nonuniformTwoToOneOctree` (`7` coarse depth-1 leaves
`o ≠ 4` plus the `8`-leaf refined `uniform3DDtNTreeLevel1` subtree on `o_dtn = 4 ↔ o_adapt = 1`):

* **Solver tree & leaf count**: `nonuniform3DChild`, `nonuniform3DDtNTree`, and
  `nonuniform3DDtNTreeLeafEquiv` (`card = 15 = nonuniformTwoToOneOctree.leafCount`).
* **Coarse-projected invertibility & well-posedness**: `nonuniform3D_projectedMergeD_isUnit`
  (strict row diagonal dominance on `180 * D_proj`, minimum margin `19 / 20`) and
  `nonuniform3DDtNTree_wellPosed_and_fluxConsistent`.
* **Exactness, subtree recomputation & downward prolongation**:
  `nonuniform3DDtNTree_exactness_and_recomputation` verifying global collocation/trace/merge
  exactness, batched leaf recomputation, depth-`1` subtree recomputation separating the refined
  octant-4 subtree from the `7` coarse leaves, and downward-pass `prolongCoarseInterface`
  prolongation on coarse-fine interfaces `4, 7, 8`.

## Source correspondence

* `hardware_acceleration.tex` (Section 4.2, `eq:merge_lin_system`).
* `appendix_3D_DtN_uniform.tex` (Appendix C.2, `fig:3D_merges`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 4: End-to-End 15-Leaf Nonuniform 3D Solver Tree (`nonuniform3DDtNTree`) -/

/-- Child solver trees for `nonuniform3DDtNTree`: `8`-leaf refined `uniform3DDtNTreeLevel1` on
octant `4`, and coarse `p = 3, q = 1` leaves on `o ≠ 4`. -/
noncomputable def nonuniform3DChild (o : Fin 8) :
    HPSSolverTree ℝ (nChildB_nonuniform3D 1 o) :=
  if ho : o = 4 then
    (by simp [ho] : 6 * (2 * 1) ^ 2 = nChildB_nonuniform3D 1 o) ▸
      uniform3DDtNTreeLevel1 (fun o₂ _ ↦ (o₂.val : ℝ) + 1)
  else
    (by simp [ho] : 6 * 1 ^ 2 = nChildB_nonuniform3D 1 o) ▸
      .leaf (poisson3DLeafDtNProb (fun _ ↦ (o.val : ℝ) + 1))

/-- End-to-end 15-leaf nonuniform 3D DtN HPS solver tree over `nonuniformTwoToOneOctree`:
7 coarse `p = 3, q = 1` leaves on `o ≠ 4` plus the 8-leaf refined `uniform3DDtNTreeLevel1` subtree
on `o = 4` (`o_adapt = 1`), with nonzero leaf sources. -/
noncomputable def nonuniform3DDtNTree : HPSSolverTree ℝ (7 * (3 * 1 ^ 2) + 3 * (2 * 1) ^ 2) :=
  .merge (nonuniform3DProjectedMergeOp 1) nonuniform3DChild

private lemma isWellPosedTree_cast {n m : ℕ} (h : n = m) (t : HPSSolverTree.{0, 0} ℝ n) :
    IsWellPosedTree (h ▸ t) ↔ IsWellPosedTree t := by
  subst h; rfl

private lemma isFluxConsistentTree_cast {n m : ℕ} (h : n = m) (t : HPSSolverTree.{0, 0} ℝ n) :
    IsFluxConsistentTree (h ▸ t) ↔ IsFluxConsistentTree t := by
  subst h; rfl

/-- Exact leaf-count match: `TreeLeafIdx nonuniform3DDtNTree` is in bijection with `Fin 15`,
matching `nonuniformTwoToOneOctree.leafCount = 15`. -/
noncomputable def nonuniform3DDtNTreeLeafEquiv : TreeLeafIdx nonuniform3DDtNTree ≃ Fin 15 :=
  let treeLeafIdxCast {n m : ℕ} (h : n = m) (t : HPSSolverTree.{0, 0} ℝ n) :
      TreeLeafIdx (h ▸ t) ≃ TreeLeafIdx t := by
    subst h; exact Equiv.refl _
  let t₄ := uniform3DDtNTreeLevel1 (fun o₂ _ ↦ (o₂.val : ℝ) + 1)
  let hn₄ : 6 * (2 * 1) ^ 2 = nChildB_nonuniform3D 1 4 := by simp
  have h₄ : nonuniform3DChild 4 = hn₄ ▸ t₄ := by
    dsimp only [nonuniform3DChild]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  let e₄ : TreeLeafIdx (nonuniform3DChild 4) ≃ Fin 8 :=
    ((Equiv.cast (congrArg TreeLeafIdx h₄)).trans (treeLeafIdxCast hn₄ t₄)).trans
      (uniform3DDtNTreeLevel1LeafEquiv _)
  let hnc (ic : Fin 7) : 6 * 1 ^ 2 = nChildB_nonuniform3D 1 (coarseOctantEquiv3D ic).1 := by
    simp [(coarseOctantEquiv3D ic).2]
  have hc : ∀ ic : Fin 7, nonuniform3DChild (coarseOctantEquiv3D ic).1 =
      hnc ic ▸
        .leaf (poisson3DLeafDtNProb (fun _ ↦ ((coarseOctantEquiv3D ic).1.val : ℝ) + 1)) := by
    intro ic; dsimp only [nonuniform3DChild]
    split_ifs with h
    · exact absurd h (coarseOctantEquiv3D ic).2
    · rfl
  let eC (ic : Fin 7) : TreeLeafIdx (nonuniform3DChild (coarseOctantEquiv3D ic).1) ≃ Unit :=
    ((Equiv.cast (congrArg TreeLeafIdx (hc ic))).trans (treeLeafIdxCast (hnc ic) _)).trans
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ TreeLeafIdx.here
        left_inv := fun l ↦ by cases l; rfl
        right_inv := fun _ ↦ rfl }
  let eRoot : TreeLeafIdx nonuniform3DDtNTree ≃ Σ o : Fin 8, TreeLeafIdx (nonuniform3DChild o) :=
    { toFun := fun l ↦ by
        dsimp only [nonuniform3DDtNTree] at l
        exact match l with | .child o l' => ⟨o, l'⟩
      invFun := fun p ↦ TreeLeafIdx.child p.1 p.2
      left_inv := fun l ↦ by
        dsimp only [nonuniform3DDtNTree] at l
        cases l; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsub : ∀ {o₁ o₂ : Fin 8} (he : o₁ = o₂) (h1 : o₁ ≠ 4)
      (x : TreeLeafIdx (nonuniform3DChild o₁)) (y : TreeLeafIdx (nonuniform3DChild o₂)),
      HEq x y := by
    rintro o₁ _ rfl h1 x y
    fin_cases o₁
    · exact heq_of_eq ((eC 0).injective (Subsingleton.elim _ _))
    · exact heq_of_eq ((eC 1).injective (Subsingleton.elim _ _))
    · exact heq_of_eq ((eC 2).injective (Subsingleton.elim _ _))
    · exact heq_of_eq ((eC 3).injective (Subsingleton.elim _ _))
    · exact absurd rfl h1
    · exact heq_of_eq ((eC 4).injective (Subsingleton.elim _ _))
    · exact heq_of_eq ((eC 5).injective (Subsingleton.elim _ _))
    · exact heq_of_eq ((eC 6).injective (Subsingleton.elim _ _))
  let eSigma : (Σ o : Fin 8, TreeLeafIdx (nonuniform3DChild o)) ≃ Fin 7 ⊕ Fin 8 :=
    { toFun := fun ⟨o, l⟩ ↦
        if ho : o = 4 then .inr (e₄ (ho ▸ l)) else .inl (coarseOctantEquiv3D.symm ⟨o, ho⟩)
      invFun := Sum.elim
        (fun ic ↦ ⟨(coarseOctantEquiv3D ic).1, (eC ic).symm ()⟩)
        (fun o₂ ↦ ⟨4, e₄.symm o₂⟩)
      left_inv := fun ⟨o, l⟩ ↦ by
        by_cases ho : o = 4
        · subst ho; simp only [↓reduceDIte, Sum.elim_inr, Equiv.symm_apply_apply]
        · simp only [ho, ↓reduceDIte, Sum.elim_inl]
          have hco : (coarseOctantEquiv3D (coarseOctantEquiv3D.symm ⟨o, ho⟩)).1 = o :=
            congrArg Subtype.val (coarseOctantEquiv3D.apply_symm_apply ⟨o, ho⟩)
          exact Sigma.ext hco (hsub hco (coarseOctantEquiv3D _).2 _ l)
      right_inv := fun x ↦ by
        rcases x with ic | o₂
        · simp only [Sum.elim_inl, (coarseOctantEquiv3D ic).2, ↓reduceDIte,
            Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [Sum.elim_inr, ↓reduceDIte, Equiv.apply_symm_apply] }
  (eRoot.trans eSigma).trans (finSumFinEquiv.trans (finCongr (by decide)))

private def dtn3DT0Int6' : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r c ↦ if r = c then 7 else if r.val / 2 = c.val / 2 then 1 else -2

private def nonuniform3DDInt180 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun r c ↦
    (30 : ℤ) *
      ((if ifaceFirstChild r ≠ 4 then
          if ifaceFirstChild r = ifaceFirstChild c then
            dtn3DT0Int6' (ifaceFirstFace r) (ifaceFirstFace c)
          else if ifaceFirstChild r = ifaceSecondChild c then
            dtn3DT0Int6' (ifaceFirstFace r) (ifaceSecondFace c)
          else 0
        else 0) +
       (if ifaceSecondChild r ≠ 4 then
          if ifaceSecondChild r = ifaceFirstChild c then
            dtn3DT0Int6' (ifaceSecondFace r) (ifaceFirstFace c)
          else if ifaceSecondChild r = ifaceSecondChild c then
            dtn3DT0Int6' (ifaceSecondFace r) (ifaceSecondFace c)
          else 0
        else 0)) +
    (if (r.val = 4 ∨ r.val = 7 ∨ r.val = 8) ∧ (c.val = 4 ∨ c.val = 7 ∨ c.val = 8) then
       if r = c then 161 else -40
     else 0)

private lemma nonuniform3DDInt180_diagDom (i : Fin 12) :
    (∑ j ∈ Finset.univ.erase i, (nonuniform3DDInt180 i j).natAbs) <
      (nonuniform3DDInt180 i i).natAbs := by
  fin_cases i <;> decide

private lemma fin_one_sq_eq_zero (k : Fin (1 ^ 2)) : k = 0 :=
  Fin.ext (by have := k.isLt; change k.val < 1 at this; omega)

private lemma finProdFinEquiv_symm_12_1 (r : Fin (12 * 1 ^ 2)) :
    (finProdFinEquiv : MergeIntIdx3D 1 ≃ Fin (12 * 1 ^ 2)).symm r =
      (Fin.cast (by decide) r, 0) := by
  revert r; decide

private lemma glPanelProlong1To4_2D_one_eq (qi : Fin 4 × Fin (1 ^ 2)) (col : Fin (1 ^ 2)) :
    glPanelProlong1To4_2D 1 qi col = 1 := by
  have hc : col = 0 := fin_one_sq_eq_zero col
  subst hc
  have hOne := congrFun (glPanelProject4To1_2D_mul_prolong (q := 1) (by omega)).2.1 qi
  simpa [Matrix.mulVec, dotProduct] using hOne

private lemma glPanelProject4To1_2D_one_eq (row : Fin (1 ^ 2)) (qi : Fin 4 × Fin (1 ^ 2)) :
    glPanelProject4To1_2D 1 row qi = (1 / 4 : ℝ) := by
  have hr : row = 0 := fin_one_sq_eq_zero row
  have hqi : qi.2 = 0 := fin_one_sq_eq_zero qi.2
  rcases qi with ⟨quad, m⟩; dsimp only at hqi; subst hr; subst hqi
  have hHalf1D : ∀ half : Bool, glHalfInterp1D 1 half 0 0 = 1 := fun half ↦ by
    have hp := congrFun (glHalfInterp1D_mulVec_eval_poly (q := 1) (by omega) half
      (poly := 1) (by rw [Polynomial.natDegree_one]; omega)) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Polynomial.eval_one, mul_one] at hp
    exact hp
  have hPos : 0 < glUnitWeight 1 0 := Quadrature.isPositive_gaussLegendreUnitRule 0 0
  have hProj1D : ∀ half : Bool, glHalfProject1D 1 half 0 0 = (1 / 2 : ℝ) := fun half ↦ by
    rw [glHalfProject1D_apply, hHalf1D half, mul_one]
    have hne : glUnitWeight 1 0 ≠ 0 := ne_of_gt hPos
    field_simp
  have h00 : (gridEquiv2D 1).symm (0 : Fin (1 ^ 2)) = (0, 0) := by decide
  rw [glPanelProject4To1_2D_apply, Matrix.reindex_apply, Matrix.submatrix_apply, h00,
    Matrix.kroneckerMap_apply, hProj1D, hProj1D]
  norm_num

private lemma dtn3DT1_four_quad_block_sum (t₁ t₂ : Fin 3) :
    (∑ quad₁ : Fin 4, ∑ quad₂ : Fin 4,
      dtn3DT1Int1260
        (panelEquiv3D 2 (childIntFace3D 4 t₁, fineFaceSplitEquiv 1 (quad₁, 0)))
        (panelEquiv3D 2 (childIntFace3D 4 t₂, fineFaceSplitEquiv 1 (quad₂, 0)))) =
      28 * (if t₁ = t₂ then 161 else -40) := by
  revert t₁ t₂; decide

private lemma dtn3DT0_leaf_entry_eq (r c : PanelIdx3D 1) :
    poisson3DLeafDtN r c = (dtn3DT0Int6' r.1 c.1 : ℝ) / 6 := by
  rw [poisson3DLeafDtN_eq]
  rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩
  fin_cases r <;> fin_cases c <;> simp [dtn3DT0Int6'] <;> norm_num

private lemma nonuniformFineToCoarseEquiv_symm_eq (q : ℕ) (sk : MergeIntIdx3D q) :
    (nonuniformFineToCoarseEquiv q).symm sk =
      match nonuniformIfaceSplitEquiv.symm sk.1 with
      | .inl t => .inl (t, sk.2)
      | .inr j => .inr (j, sk.2) := by
  rcases hs : nonuniformIfaceSplitEquiv.symm sk.1 with t | j
  · rw [Equiv.symm_apply_eq]; simp [nonuniformFineToCoarseEquiv_inl,
      ← hs, nonuniformIfaceSplitEquiv.apply_symm_apply]
  · rw [Equiv.symm_apply_eq]; simp [nonuniformFineToCoarseEquiv_inr,
      ← hs, nonuniformIfaceSplitEquiv.apply_symm_apply]

private lemma nonuniformProject3D_mul_fineOutInt4 (r' : MergeIntIdx3D 1) (p : PanelIdx3D 2) :
    (nonuniformProject3D 1 * fineOutInt4 1) r' p =
      match (fineBdryEquiv4 1).symm p, nonuniformIfaceSplitEquiv.symm r'.1 with
      | .inr (t, _), .inl t' => if t' = t then (1 / 4 : ℝ) else 0
      | _, _ => 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [fineOutInt4_apply]
  rcases (fineBdryEquiv4 1).symm p with e | ⟨t, qi⟩
  · simp
  · simp only [Finset.sum_const_zero, mul_zero, add_zero]
    have htsum : ∀ t'' : Fin 3, (∑ qi'' : Fin 4 × Fin (1 ^ 2),
        nonuniformProject3D 1 r' (.inl (t'', qi'')) *
          (if t'' = t ∧ qi'' = qi then (1 : ℝ) else 0)) =
        if t'' = t then nonuniformProject3D 1 r' (.inl (t, qi)) else 0 := fun t'' ↦ by
      by_cases ht : t'' = t
      · subst ht; simp [Finset.sum_ite_eq']
      · simp [ht]
    simp_rw [htsum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [nonuniformProject3D_apply, nonuniformProjectBlk_def,
      nonuniformFineToCoarseEquiv_symm_eq]
    rcases nonuniformIfaceSplitEquiv.symm r'.1 with t' | j'
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      split_ifs with h
      · exact glPanelProject4To1_2D_one_eq r'.2 qi
      · rfl
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma fineInInt4_mul_nonuniformProlong3D (p : PanelIdx3D 2) (c' : MergeIntIdx3D 1) :
    (fineInInt4 1 * nonuniformProlong3D 1) p c' =
      match (fineBdryEquiv4 1).symm p, nonuniformIfaceSplitEquiv.symm c'.1 with
      | .inr (t, _), .inl t' => if t = t' then (1 : ℝ) else 0
      | _, _ => 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [fineInInt4_apply, fineOutInt4_apply]
  rcases (fineBdryEquiv4 1).symm p with e | ⟨t, qi⟩
  · simp
  · simp only [Finset.sum_const_zero, zero_mul, add_zero]
    have htsum : ∀ t'' : Fin 3, (∑ qi'' : Fin 4 × Fin (1 ^ 2),
        (if t'' = t ∧ qi'' = qi then (1 : ℝ) else 0) *
          nonuniformProlong3D 1 (.inl (t'', qi'')) c') =
        if t'' = t then nonuniformProlong3D 1 (.inl (t, qi)) c' else 0 := fun t'' ↦ by
      by_cases ht : t'' = t
      · subst ht; simp [Finset.sum_ite_eq']
      · simp [ht]
    simp_rw [htsum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [nonuniformProlong3D_apply, nonuniformProlongBlk_def,
      nonuniformFineToCoarseEquiv_symm_eq]
    rcases nonuniformIfaceSplitEquiv.symm c'.1 with t' | j'
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      split_ifs with h
      · exact glPanelProlong1To4_2D_one_eq qi c'.2
      · rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

private lemma nonuniformProject3D_mul_coarseOutInt (ic : Fin 7) (r' : MergeIntIdx3D 1)
    (p : PanelIdx3D 1) :
    (nonuniformProject3D 1 * coarseOutInt 1 ic) r' p =
      match (childBdryEquiv3D 1 (coarseOctantEquiv3D ic).1).symm p with
      | .inl _ => 0
      | .inr x => if r' = childIntGlobal (coarseOctantEquiv3D ic).1 x then 1 else 0 := by
  obtain ⟨hInv, _, _⟩ := glPanelProject4To1_2D_mul_prolong (q := 1) (by omega)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [coarseOutInt_apply]
  rcases (childBdryEquiv3D 1 (coarseOctantEquiv3D ic).1).symm p with j | x
  · simp
  · dsimp only
    set sk := childIntGlobal (coarseOctantEquiv3D ic).1 x
    have hr' := nonuniformFineToCoarseEquiv_symm_eq 1 r'
    rcases hs : nonuniformIfaceSplitEquiv.symm sk.1 with t | j
    · simp only [mul_zero, Finset.sum_const_zero, add_zero]
      have htsum : ∀ t' : Fin 3, (∑ qi : Fin 4 × Fin (1 ^ 2),
          nonuniformProject3D 1 r' (.inl (t', qi)) *
            (if t = t' then glPanelProlong1To4_2D 1 qi sk.2 else 0)) =
          if t' = t then ∑ qi : Fin 4 × Fin (1 ^ 2),
            nonuniformProject3D 1 r' (.inl (t, qi)) * glPanelProlong1To4_2D 1 qi sk.2
          else 0 := fun t' ↦ by
        by_cases h : t' = t
        · subst h; simp only [↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      simp_rw [htsum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [nonuniformProject3D_apply, nonuniformProjectBlk_def, hr']
      rcases hr : nonuniformIfaceSplitEquiv.symm r'.1 with t_r | j_r
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        by_cases ht : t_r = t
        · subst ht
          simp only [↓reduceIte, ← Matrix.mul_apply, hInv, Matrix.one_apply]
          have h1 : r'.1 = sk.1 := by
            apply nonuniformIfaceSplitEquiv.symm.injective; rw [hr, hs]
          rcases r' with ⟨sr, kr⟩; rcases sk with ⟨ss, ks⟩
          dsimp only at h1 ⊢
          by_cases hk : kr = ks <;> simp [Prod.ext_iff, h1, hk]
        · have hne : r' ≠ sk := fun h ↦ ht (by
            have := congrArg (fun z : MergeIntIdx3D 1 ↦ nonuniformIfaceSplitEquiv.symm z.1) h
            rw [hr, hs] at this; injection this)
          simp [ht, hne]
      · have hne : r' ≠ sk := fun h ↦ by
          have := congrArg (fun z : MergeIntIdx3D 1 ↦ nonuniformIfaceSplitEquiv.symm z.1) h
          rw [hr, hs] at this; cases this
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hne, ↓reduceIte, zero_mul,
          Finset.sum_const_zero]
    · simp only [mul_zero, Finset.sum_const_zero, zero_add]
      have hjsum : ∀ j' : Fin 9, (∑ k' : Fin (1 ^ 2),
          nonuniformProject3D 1 r' (.inr (j', k')) *
            (if j = j' ∧ sk.2 = k' then (1 : ℝ) else 0)) =
          if j' = j then nonuniformProject3D 1 r' (.inr (j, sk.2)) else 0 := fun j' ↦ by
        by_cases hj : j' = j
        · subst hj
          have hksum : ∀ k' : Fin (1 ^ 2),
              nonuniformProject3D 1 r' (.inr (j', k')) *
                (if j' = j' ∧ sk.2 = k' then (1 : ℝ) else 0) =
              if k' = sk.2 then nonuniformProject3D 1 r' (.inr (j', sk.2)) else 0 := fun k' ↦ by
            by_cases hk : k' = sk.2
            · subst hk; simp
            · simp [hk, Ne.symm hk]
          rw [Finset.sum_congr rfl fun k' _ ↦ hksum k', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        · simp [hj, Ne.symm hj]
      simp_rw [hjsum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [nonuniformProject3D_apply, nonuniformProjectBlk_def, hr']
      rcases hr : nonuniformIfaceSplitEquiv.symm r'.1 with t_r | j_r
      · have hne : r' ≠ sk := fun h ↦ by
          have := congrArg (fun z : MergeIntIdx3D 1 ↦ nonuniformIfaceSplitEquiv.symm z.1) h
          rw [hr, hs] at this; cases this
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hne, ↓reduceIte]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Prod.ext_iff]
        have h1 : (r'.1 = sk.1) ↔ (j_r = j) := by
          constructor
          · intro h; have := congrArg nonuniformIfaceSplitEquiv.symm h
            rw [hr, hs] at this; injection this
          · intro h; apply nonuniformIfaceSplitEquiv.symm.injective; rw [hr, hs, h]
        rcases r' with ⟨sr, kr⟩; rcases sk with ⟨ss, ks⟩
        dsimp only at h1 ⊢
        by_cases hj : j_r = j <;> by_cases hk : kr = ks <;> simp [h1, hj, hk]

private lemma coarseInInt_mul_nonuniformProlong3D (ic : Fin 7) (p : PanelIdx3D 1)
    (c' : MergeIntIdx3D 1) :
    (coarseInInt 1 ic * nonuniformProlong3D 1) p c' =
      match (childBdryEquiv3D 1 (coarseOctantEquiv3D ic).1).symm p with
      | .inl _ => 0
      | .inr x => if childIntGlobal (coarseOctantEquiv3D ic).1 x = c' then 1 else 0 := by
  obtain ⟨hInv, _, _⟩ := glPanelProject4To1_2D_mul_prolong (q := 1) (by omega)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [coarseInInt_apply]
  rcases (childBdryEquiv3D 1 (coarseOctantEquiv3D ic).1).symm p with j | x
  · simp
  · dsimp only
    set sk := childIntGlobal (coarseOctantEquiv3D ic).1 x
    have hc' := nonuniformFineToCoarseEquiv_symm_eq 1 c'
    rcases hs : nonuniformIfaceSplitEquiv.symm sk.1 with t | j
    · simp only [zero_mul, Finset.sum_const_zero, add_zero]
      have htsum : ∀ t' : Fin 3, (∑ qi : Fin 4 × Fin (1 ^ 2),
          (if t = t' then glPanelProject4To1_2D 1 sk.2 qi else 0) *
            nonuniformProlong3D 1 (.inl (t', qi)) c') =
          if t' = t then ∑ qi : Fin 4 × Fin (1 ^ 2),
            glPanelProject4To1_2D 1 sk.2 qi * nonuniformProlong3D 1 (.inl (t, qi)) c'
          else 0 := fun t' ↦ by
        by_cases h : t' = t
        · subst h; simp only [↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      simp_rw [htsum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [nonuniformProlong3D_apply, nonuniformProlongBlk_def, hc']
      rcases hc : nonuniformIfaceSplitEquiv.symm c'.1 with t_c | j_c
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        by_cases ht : t = t_c
        · subst ht
          simp only [↓reduceIte, ← Matrix.mul_apply, hInv, Matrix.one_apply]
          have h1 : sk.1 = c'.1 := by
            apply nonuniformIfaceSplitEquiv.symm.injective; rw [hs, hc]
          rcases sk with ⟨ss, ks⟩; rcases c' with ⟨sc, kc⟩
          dsimp only at h1 ⊢
          by_cases hk : ks = kc <;> simp [Prod.ext_iff, h1, hk]
        · have hne : sk ≠ c' := fun h ↦ ht (by
            have := congrArg (fun z : MergeIntIdx3D 1 ↦ nonuniformIfaceSplitEquiv.symm z.1) h
            rw [hs, hc] at this; injection this)
          simp [ht, hne]
      · have hne : sk ≠ c' := fun h ↦ by
          have := congrArg (fun z : MergeIntIdx3D 1 ↦ nonuniformIfaceSplitEquiv.symm z.1) h
          rw [hs, hc] at this; cases this
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hne, ↓reduceIte, mul_zero,
          Finset.sum_const_zero]
    · simp only [Finset.sum_const_zero, zero_mul, zero_add]
      have hjsum : ∀ j' : Fin 9, (∑ k' : Fin (1 ^ 2),
          (if j = j' ∧ sk.2 = k' then (1 : ℝ) else 0) *
            nonuniformProlong3D 1 (.inr (j', k')) c') =
          if j' = j then nonuniformProlong3D 1 (.inr (j, sk.2)) c' else 0 := fun j' ↦ by
        by_cases hj : j' = j
        · subst hj
          have hksum : ∀ k' : Fin (1 ^ 2),
              (if j' = j' ∧ sk.2 = k' then (1 : ℝ) else 0) *
                nonuniformProlong3D 1 (.inr (j', k')) c' =
              if k' = sk.2 then nonuniformProlong3D 1 (.inr (j', sk.2)) c' else 0 := fun k' ↦ by
            by_cases hk : k' = sk.2
            · subst hk; simp
            · simp [hk, Ne.symm hk]
          rw [Finset.sum_congr rfl fun k' _ ↦ hksum k', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        · simp [hj, Ne.symm hj]
      simp_rw [hjsum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [nonuniformProlong3D_apply, nonuniformProlongBlk_def, hc']
      rcases hc : nonuniformIfaceSplitEquiv.symm c'.1 with t_c | j_c
      · have hne : sk ≠ c' := fun h ↦ by
          have := congrArg (fun z : MergeIntIdx3D 1 ↦ nonuniformIfaceSplitEquiv.symm z.1) h
          rw [hs, hc] at this; cases this
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hne, ↓reduceIte]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Prod.ext_iff]
        have h1 : (sk.1 = c'.1) ↔ (j = j_c) := by
          constructor
          · intro h; have := congrArg nonuniformIfaceSplitEquiv.symm h
            rw [hs, hc] at this; injection this
          · intro h; apply nonuniformIfaceSplitEquiv.symm.injective; rw [hs, hc, h]
        rcases sk with ⟨ss, ks⟩; rcases c' with ⟨sc, kc⟩
        dsimp only at h1 ⊢
        by_cases hj : j = j_c <;> by_cases hk : ks = kc <;> simp [h1, hj, hk]

private def xPos1 : Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2) → Fin 3
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2

private def childSecPos (o : Fin 8) : Fin 3 → Fin 12
  | 0 => childFstSec3D o | 1 => childSndSec3D o | _ => childThdSec3D o

private lemma childIntGlobal_one_eq (o : Fin 8)
    (x : Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2)) :
    childIntGlobal o x = (childSecPos o (xPos1 x), 0) := by
  rcases x with k | (k | k)
  · simp [childIntGlobal_inl (q := 1), xPos1, childSecPos, fin_one_sq_eq_zero]
  · simp [childIntGlobal_inr_inl (q := 1), xPos1, childSecPos, fin_one_sq_eq_zero]
  · simp [childIntGlobal_inr_inr (q := 1), xPos1, childSecPos, fin_one_sq_eq_zero]

private lemma childBdryEquiv3D_inr_fst (o : Fin 8)
    (x : Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2)) :
    (childBdryEquiv3D 1 o (.inr x)).1 = childIntFace3D o (xPos1 x) := by
  rcases x with k | (k | k) <;> rfl

private def coarseDInt6 (sr sc : Fin 12) : ℤ :=
  ∑ ic : Fin 7, ∑ px : Fin 3, ∑ py : Fin 3,
    let o := (coarseOctantEquiv3D ic).1
    if childSecPos o px = sr ∧ childSecPos o py = sc then
      dtn3DT0Int6' (childIntFace3D o px) (childIntFace3D o py)
    else 0

private lemma fineMatch_eq_if (sr sc : Fin 12) :
    (match nonuniformIfaceSplitEquiv.symm sr, nonuniformIfaceSplitEquiv.symm sc with
     | .inl tr, .inl tc => if tr = tc then (161 : ℤ) else -40
     | _, _ => 0) =
    if (sr.val = 4 ∨ sr.val = 7 ∨ sr.val = 8) ∧
        (sc.val = 4 ∨ sc.val = 7 ∨ sc.val = 8) then
      if sr = sc then (161 : ℤ) else -40
    else 0 := by
  fin_cases sr <;> fin_cases sc <;> decide

private lemma coarseDInt6_eq_nonuniform (sr sc : Fin 12) :
    30 * coarseDInt6 sr sc +
      (if (sr.val = 4 ∨ sr.val = 7 ∨ sr.val = 8) ∧
          (sc.val = 4 ∨ sc.val = 7 ∨ sc.val = 8) then
        if sr = sc then (161 : ℤ) else -40
      else 0) =
      nonuniform3DDInt180 sr sc := by
  fin_cases sr <;> fin_cases sc <;> decide

private lemma nodeT_nonuniform3DChild_four (h₁ h₂ : 6 * (2 * 1) ^ 2 = nChildB_nonuniform3D 1 4)
    (r c : Fin (6 * (2 * 1) ^ 2)) :
    nodeT (nonuniform3DChild 4) (Fin.cast h₁ r) (Fin.cast h₂ c) =
      nodeT (uniform3DDtNTreeLevel1 (fun o₂ _ ↦ (o₂.val : ℝ) + 1)) r c := by
  let p₁ : 6 * (2 * 1) ^ 2 = nChildB_nonuniform3D 1 4 := by simp
  have h : nonuniform3DChild 4 =
      p₁ ▸ uniform3DDtNTreeLevel1 (fun o₂ _ ↦ (o₂.val : ℝ) + 1) := by
    dsimp only [nonuniform3DChild]
    split_ifs with h4
    · rfl
    · exact absurd rfl h4
  have hc : ∀ {m : ℕ} (q₁ q₂ q₃ : 6 * (2 * 1) ^ 2 = m)
      (t : HPSSolverTree.{0, 0} ℝ (6 * (2 * 1) ^ 2)),
      nodeT (q₁ ▸ t) (Fin.cast q₂ r) (Fin.cast q₃ c) = nodeT t r c := by
    intro m q₁ _ _ _; subst q₁; rfl
  rw [h]
  exact hc p₁ h₁ h₂ _

private lemma nodeT_nonuniform3DChild_coarse (o : { o : Fin 8 // o ≠ 4 })
    (h₁ h₂ : 6 * 1 ^ 2 = nChildB_nonuniform3D 1 o.1) (r c : Fin (6 * 1 ^ 2)) :
    nodeT (nonuniform3DChild o.1) (Fin.cast h₁ r) (Fin.cast h₂ c) =
      nodeT (HPSSolverTree.leaf.{0, 0}
        (poisson3DLeafDtNProb (fun _ ↦ (o.1.val : ℝ) + 1))) r c := by
  let p₁ : 6 * 1 ^ 2 = nChildB_nonuniform3D 1 o.1 := by simp [o.2]
  have hco : nonuniform3DChild o.1 =
      p₁ ▸ HPSSolverTree.leaf.{0, 0} (poisson3DLeafDtNProb (fun _ ↦ (o.1.val : ℝ) + 1)) := by
    simp only [nonuniform3DChild, o.2, ↓reduceDIte]
  have hc : ∀ {m : ℕ} (q₁ q₂ q₃ : 6 * 1 ^ 2 = m) (t : HPSSolverTree.{0, 0} ℝ (6 * 1 ^ 2)),
      nodeT (q₁ ▸ t) (Fin.cast q₂ r) (Fin.cast q₃ c) = nodeT t r c := by
    intro m q₁ _ _ _; subst q₁; rfl
  rw [hco]
  exact hc p₁ h₁ h₂ _

/-- Invertibility of the `12 × 12` coarse-projected interface matrix `D_proj` for
`nonuniform3DDtNTree` via strict row diagonal dominance on `180 * D_proj`
(`min margin = 171 / 180 = 19 / 20`). -/
theorem nonuniform3D_projectedMergeD_isUnit :
    IsUnit ((nonuniform3DProjectedMergeOp 1).assembleD (fun o ↦ nodeT (nonuniform3DChild o))) := by
  have hEntry : ∀ r c : Fin (12 * 1 ^ 2),
      (nonuniform3DProjectedMergeOp 1).assembleD (fun o ↦ nodeT (nonuniform3DChild o)) r c =
        (nonuniform3DDInt180 (Fin.cast (by decide) r) (Fin.cast (by decide) c) : ℝ) / 180 := by
    intro r c
    set T := fun o ↦ nodeT (nonuniform3DChild o)
    set sr : Fin 12 := Fin.cast (by decide) r
    set sc : Fin 12 := Fin.cast (by decide) c
    have hr' : (finProdFinEquiv : MergeIntIdx3D 1 ≃ Fin (12 * 1 ^ 2)).symm r = (sr, 0) :=
      finProdFinEquiv_symm_12_1 r
    have hc' : (finProdFinEquiv : MergeIntIdx3D 1 ≃ Fin (12 * 1 ^ 2)).symm c = (sc, 0) :=
      finProdFinEquiv_symm_12_1 c
    rw [nonuniform3DProjectedMergeOp_assembleD_apply, hr', hc', projectedMergeD_def,
      nonuniformFineD_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.add_apply, Matrix.sum_apply, ← Matrix.mul_assoc]
    have h4entry : ∀ t₁ t₂ : Fin 3, ∀ quad₁ quad₂ : Fin 4,
        fineChildMat 1 T (fineBdryEquiv4 1 (.inr (t₁, (quad₁, 0))))
          (fineBdryEquiv4 1 (.inr (t₂, (quad₂, 0)))) =
          (dtn3DT1Int1260
            (panelEquiv3D 2 (childIntFace3D 4 t₁, fineFaceSplitEquiv 1 (quad₁, 0)))
            (panelEquiv3D 2 (childIntFace3D 4 t₂, fineFaceSplitEquiv 1 (quad₂, 0))) : ℝ) /
            1260 := fun t₁ t₂ quad₁ quad₂ ↦ by
      dsimp only [T]
      rw [fineChildMat_apply, nodeT_nonuniform3DChild_four, nodeT_uniform3DDtNTreeLevel1_eq]
      rfl
    have hFineTerm :
        (nonuniformProject3D 1 * fineOutInt4 1 * fineChildMat 1 T * fineInInt4 1 *
          nonuniformProlong3D 1) (sr, 0) (sc, 0) =
          ((match nonuniformIfaceSplitEquiv.symm sr, nonuniformIfaceSplitEquiv.symm sc with
            | .inl tr, .inl tc => if tr = tc then (161 : ℤ) else -40
            | _, _ => 0 : ℤ) : ℝ) / 180 := by
      rw [Matrix.mul_assoc (nonuniformProject3D 1 * fineOutInt4 1 * fineChildMat 1 T),
        Matrix.mul_apply, ← Equiv.sum_comp (fineBdryEquiv4 1)]
      simp_rw [Matrix.mul_apply (M := nonuniformProject3D 1 * fineOutInt4 1)
          (N := fineChildMat 1 T),
        nonuniformProject3D_mul_fineOutInt4, fineInInt4_mul_nonuniformProlong3D,
        ← Equiv.sum_comp (fineBdryEquiv4 1)]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
      rcases nonuniformIfaceSplitEquiv.symm sr with tr | jr <;>
        rcases nonuniformIfaceSplitEquiv.symm sc with tc | jc
      · dsimp only
        have hsum1 : ∀ f : Fin (1 ^ 2) → ℝ, (∑ k : Fin (1 ^ 2), f k) = f 0 := fun f ↦
          Finset.sum_eq_single 0 (fun b _ hb ↦ absurd (fin_one_sq_eq_zero b) hb)
            (fun h ↦ (h (Finset.mem_univ 0)).elim)
        have h1 : ∀ t₁ : Fin 3, ∀ x₂ : Fin 4, ∀ x₃ : Fin (1 ^ 2),
            (∑ x : Fin 4, ∑ x_1 : Fin (1 ^ 2),
              (if tr = t₁ then (1 / 4 : ℝ) else 0) *
                fineChildMat 1 T (fineBdryEquiv4 1 (.inr (t₁, (x, x_1))))
                  (fineBdryEquiv4 1 (.inr (tc, (x₂, x₃))))) =
            if t₁ = tr then (1 / 4 : ℝ) * ∑ quad₁ : Fin 4,
              fineChildMat 1 T (fineBdryEquiv4 1 (.inr (tr, (quad₁, 0))))
                (fineBdryEquiv4 1 (.inr (tc, (x₂, x₃)))) else 0 := fun t₁ x₂ x₃ ↦ by
          by_cases h : t₁ = tr
          · subst h; simp only [↓reduceIte, ← Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun quad₁ _ ↦ hsum1 _
          · simp [h, Ne.symm h]
        have h2 : ∀ t₂ : Fin 3, (∑ x₂ : Fin 4, ∑ x₃ : Fin (1 ^ 2),
            (∑ t₁ : Fin 3, ∑ x : Fin 4, ∑ x_1 : Fin (1 ^ 2),
              (if tr = t₁ then (1 / 4 : ℝ) else 0) *
                fineChildMat 1 T (fineBdryEquiv4 1 (.inr (t₁, (x, x_1))))
                  (fineBdryEquiv4 1 (.inr (t₂, (x₂, x₃))))) *
              (if t₂ = tc then (1 : ℝ) else 0)) =
            if t₂ = tc then (1 / 4 : ℝ) * ∑ quad₂ : Fin 4, ∑ quad₁ : Fin 4,
              fineChildMat 1 T (fineBdryEquiv4 1 (.inr (tr, (quad₁, 0))))
                (fineBdryEquiv4 1 (.inr (tc, (quad₂, 0)))) else 0 := fun t₂ ↦ by
          by_cases h : t₂ = tc
          · subst h; simp only [↓reduceIte, mul_one]
            have hinner : ∀ quad₂ : Fin 4, ∀ x₃ : Fin (1 ^ 2),
                (∑ t₁ : Fin 3, ∑ x : Fin 4, ∑ x_1 : Fin (1 ^ 2),
                  (if tr = t₁ then (1 / 4 : ℝ) else 0) *
                    fineChildMat 1 T (fineBdryEquiv4 1 (.inr (t₁, (x, x_1))))
                      (fineBdryEquiv4 1 (.inr (t₂, (quad₂, x₃))))) =
                (1 / 4 : ℝ) * ∑ quad₁ : Fin 4,
                  fineChildMat 1 T (fineBdryEquiv4 1 (.inr (tr, (quad₁, 0))))
                    (fineBdryEquiv4 1 (.inr (t₂, (quad₂, x₃)))) := fun quad₂ x₃ ↦ by
              rw [Finset.sum_congr rfl fun t₁ _ ↦ h1 t₁ quad₂ x₃, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            rw [Finset.sum_congr rfl fun quad₂ _ ↦
              (Finset.sum_congr rfl fun x₃ _ ↦ hinner quad₂ x₃).trans (hsum1 _), ← Finset.mul_sum]
          · simp [h]
        rw [Finset.sum_congr rfl fun t₂ _ ↦ h2 t₂, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_comm]
        simp_rw [h4entry, ← Finset.sum_div]
        have hblock := congrArg (fun z : ℤ ↦ (z : ℝ)) (dtn3DT1_four_quad_block_sum tr tc)
        push_cast at hblock ⊢
        rw [hblock]
        split_ifs <;> ring
      all_goals simp
    have hCoarseEntry : ∀ (ic : Fin 7) (p₁ p₂ : PanelIdx3D 1),
        coarseChildMat 1 T ic p₁ p₂ = (dtn3DT0Int6' p₁.1 p₂.1 : ℝ) / 6 := fun ic p₁ p₂ ↦ by
      dsimp only [T]
      rw [coarseChildMat_apply]
      dsimp only
      rw [nodeT_nonuniform3DChild_coarse (coarseOctantEquiv3D ic), nodeT_leaf,
        poisson3DLeafDtNProb_localT, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, dtn3DT0_leaf_entry_eq]
    have hCoarseTerm : ∀ ic : Fin 7,
        (nonuniformProject3D 1 * coarseOutInt 1 ic * coarseChildMat 1 T ic * coarseInInt 1 ic *
          nonuniformProlong3D 1) (sr, 0) (sc, 0) =
          (∑ px : Fin 3, ∑ py : Fin 3,
            let o := (coarseOctantEquiv3D ic).1
            if childSecPos o px = sr ∧ childSecPos o py = sc then
              (dtn3DT0Int6' (childIntFace3D o px) (childIntFace3D o py) : ℝ)
            else 0) / 6 := fun ic ↦ by
      rw [Matrix.mul_assoc (nonuniformProject3D 1 * coarseOutInt 1 ic * coarseChildMat 1 T ic),
        Matrix.mul_apply, ← Equiv.sum_comp (childBdryEquiv3D 1 (coarseOctantEquiv3D ic).1)]
      simp_rw [Matrix.mul_apply (M := nonuniformProject3D 1 * coarseOutInt 1 ic)
          (N := coarseChildMat 1 T ic),
        nonuniformProject3D_mul_coarseOutInt, coarseInInt_mul_nonuniformProlong3D,
        ← Equiv.sum_comp (childBdryEquiv3D 1 (coarseOctantEquiv3D ic).1)]
      simp_rw [Equiv.symm_apply_apply]
      set o := (coarseOctantEquiv3D ic).1
      let splitB :
          ∀ f : (Fin (3 * 1 ^ 2) ⊕ (Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2))) → ℝ,
            (∑ z, f z) = (∑ j, f (.inl j)) + (∑ x, f (.inr x)) :=
        fun f ↦ Fintype.sum_sum_type f
      rw [splitB]
      dsimp only
      simp only [mul_zero, Finset.sum_const_zero, zero_add]
      have hInSum : ∀ y : Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2),
          (∑ z : Fin (3 * 1 ^ 2) ⊕ (Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2)),
            (match z with
              | .inl _ => (0 : ℝ)
              | .inr x => if (sr, 0) = childIntGlobal o x then 1 else 0) *
              coarseChildMat 1 T ic (childBdryEquiv3D 1 o z) (childBdryEquiv3D 1 o (.inr y))) =
          ∑ x : Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2),
            (if (sr, 0) = childIntGlobal o x then (1 : ℝ) else 0) *
              coarseChildMat 1 T ic (childBdryEquiv3D 1 o (.inr x))
                (childBdryEquiv3D 1 o (.inr y)) := fun y ↦ by
        rw [splitB]; simp
      rw [Finset.sum_congr rfl fun y _ ↦
        congrArg (· * if childIntGlobal o y = (sc, 0) then (1 : ℝ) else 0) (hInSum y)]
      let hXEquiv : (Fin (1 ^ 2) ⊕ Fin (1 ^ 2) ⊕ Fin (1 ^ 2)) ≃ Fin 3 :=
        { toFun := xPos1
          invFun := fun p ↦ match p.val with | 0 => .inl 0 | 1 => .inr (.inl 0) | _ => .inr (.inr 0)
          left_inv := fun x ↦ by rcases x with k | (k | k) <;> simp [xPos1, fin_one_sq_eq_zero]
          right_inv := fun p ↦ by fin_cases p <;> rfl }
      rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
      rw [← Equiv.sum_comp hXEquiv.symm, Finset.sum_div]
      refine Finset.sum_congr rfl fun px _ ↦ ?_
      have hxp : xPos1 (hXEquiv.symm px) = px := hXEquiv.apply_symm_apply px
      rw [← Equiv.sum_comp hXEquiv.symm, Finset.sum_div]
      refine Finset.sum_congr rfl fun py _ ↦ ?_
      have hyp : xPos1 (hXEquiv.symm py) = py := hXEquiv.apply_symm_apply py
      rw [childIntGlobal_one_eq, childIntGlobal_one_eq, hxp, hyp, hCoarseEntry,
        childBdryEquiv3D_inr_fst, childBdryEquiv3D_inr_fst, hxp, hyp]
      simp only [Prod.ext_iff, and_true]
      by_cases hx : sr = childSecPos o px
      · by_cases hy : childSecPos o py = sc <;> simp [hx, hy]
      · simp [hx, Ne.symm hx]
    simp_rw [hCoarseTerm, hFineTerm, fineMatch_eq_if, ← Finset.sum_div]
    have hZ := congrArg (fun z : ℤ ↦ (z : ℝ) / 180) (coarseDInt6_eq_nonuniform sr sc)
    push_cast [coarseDInt6] at hZ ⊢
    linear_combination hZ
  have hDom : ∀ i : Fin (12 * 1 ^ 2),
      (∑ j ∈ Finset.univ.erase i,
        (nonuniform3DDInt180 (Fin.cast (by decide) i) (Fin.cast (by decide) j)).natAbs) <
      (nonuniform3DDInt180 (Fin.cast (by decide) i) (Fin.cast (by decide) i)).natAbs := by
    intro i
    have hi := nonuniform3DDInt180_diagDom (Fin.cast (by decide) i)
    have hsum : (∑ j ∈ Finset.univ.erase i,
        (nonuniform3DDInt180 (Fin.cast (by decide) i) (Fin.cast (by decide) j)).natAbs) =
        ∑ j ∈ Finset.univ.erase (Fin.cast (by decide : 12 * 1 ^ 2 = 12) i),
          (nonuniform3DDInt180 (Fin.cast (by decide) i) j).natAbs := by
      refine Finset.sum_bij (fun j _ ↦ Fin.cast (by decide) j)
        (fun j hj ↦ ?_) (fun a _ b _ h ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · refine ⟨Fin.cast (by decide) b, ?_, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
        exact fun h ↦ hb (Fin.ext (by simpa using congrArg Fin.val h))
    rw [hsum]; exact hi
  have hStrict : ((nonuniform3DProjectedMergeOp 1).assembleD
      (fun o ↦ nodeT (nonuniform3DChild o))).IsStrictlyRowDiagDominant := by
    intro i
    have hnorm : ∀ r c : Fin (12 * 1 ^ 2),
        ‖(nonuniform3DProjectedMergeOp 1).assembleD
            (fun o ↦ nodeT (nonuniform3DChild o)) r c‖ =
          ((nonuniform3DDInt180 (Fin.cast (by decide) r) (Fin.cast (by decide) c)).natAbs : ℝ) /
            180 := fun r c ↦ by
      rw [hEntry r c, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180),
        ← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [Matrix.offDiagRowSum_def, hnorm i i]
    simp_rw [hnorm, ← Finset.sum_div, ← Nat.cast_sum]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hDom i)) (by norm_num)
  exact hStrict.isUnit

/-- Well-posedness and flux consistency of the 15-leaf nonuniform 3D solver tree
`nonuniform3DDtNTree`. -/
theorem nonuniform3DDtNTree_wellPosed_and_fluxConsistent :
    IsWellPosedTree nonuniform3DDtNTree ∧ IsFluxConsistentTree nonuniform3DDtNTree := by
  have hChild : ∀ o : Fin 8,
      IsWellPosedTree (nonuniform3DChild o) ∧ IsFluxConsistentTree (nonuniform3DChild o) := by
    intro o; dsimp only [nonuniform3DChild]
    split_ifs with ho
    · rw [isWellPosedTree_cast, isFluxConsistentTree_cast]
      exact uniform3DDtNTreeLevel1_wellPosed_and_fluxConsistent _
    · rw [isWellPosedTree_cast, isFluxConsistentTree_cast]
      exact ⟨poisson3DLeafDtNProb_isWellPosed _, trivial⟩
  exact ⟨⟨nonuniform3D_projectedMergeD_isUnit, fun o ↦ (hChild o).1⟩,
    isFluxConsistent_nonuniform3DProjectedMergeOp (by omega) _ fun o ↦ (hChild o).2⟩

/-- Global exactness, batched leaf recomputation, and depth-`1` subtree recomputation (separating
the `8`-leaf refined octant-4 subtree from the `7` coarse leaves) on `nonuniform3DDtNTree`,
together with downward-pass `prolongCoarseInterface` coarse-fine projection verification on
interfaces `4, 7, 8`. -/
theorem nonuniform3DDtNTree_exactness_and_recomputation {BatchIdx : Type*}
    (batchOf : TreeLeafIdx nonuniform3DDtNTree → BatchIdx)
    (gRoot : Fin (7 * (3 * 1 ^ 2) + 3 * (2 * 1) ^ 2) → ℝ) :
    (∀ l : TreeLeafIdx nonuniform3DDtNTree,
      leafCollocationEval nonuniform3DDtNTree (fullHPSSolve nonuniform3DDtNTree gRoot) l =
        leafSourceVec nonuniform3DDtNTree l) ∧
    (∀ l : TreeLeafIdx nonuniform3DDtNTree,
      leafBoundaryTrace nonuniform3DDtNTree (fullHPSSolve nonuniform3DDtNTree gRoot) l =
        leafInterpolatedBoundary nonuniform3DDtNTree
          (propagatedLeafBoundary nonuniform3DDtNTree gRoot) l) ∧
    AllInternalMergeSystemsHold nonuniform3DDtNTree gRoot ∧
    treeOutgoingFlux nonuniform3DDtNTree gRoot =
      nodeT nonuniform3DDtNTree *ᵥ gRoot + nodeH nonuniform3DDtNTree ∧
    leafRecomputationSolve nonuniform3DDtNTree batchOf gRoot =
      fullHPSSolve nonuniform3DDtNTree gRoot ∧
    subtreeRecomputationSolve (subtreeCutAtTopDepth 1 nonuniform3DDtNTree) gRoot =
      fullHPSSolve nonuniform3DDtNTree gRoot ∧
    (∀ (t : Fin 3) (quad : Fin 4),
      let childT := fun c ↦ nodeT (nonuniform3DChild c)
      let childH := fun c ↦ nodeH (nonuniform3DChild c)
      let gInt := mergeS ((nonuniform3DProjectedMergeOp 1).assembleC childT)
          ((nonuniform3DProjectedMergeOp 1).assembleD childT) *ᵥ gRoot +
        mergeGTilde ((nonuniform3DProjectedMergeOp 1).assembleD childT)
          ((nonuniform3DProjectedMergeOp 1).assembleHInt childH)
      (nonuniform3DProjectedMergeOp 1).childBoundary gRoot gInt 4
          (Fin.cast (by simp)
            (panelEquiv3D 2 (childIntFace3D 4 t, fineFaceSplitEquiv 1 (quad, 0)))) =
        prolongCoarseInterface (glPanelProlong1To4_2D 1)
          (fun k ↦ gInt (finProdFinEquiv (fineIfaceIdx t, k))) (quad, 0)) := by
  have ⟨hwp, hfc⟩ := nonuniform3DDtNTree_wellPosed_and_fluxConsistent
  obtain ⟨hCol, hBdry, hSys, hOut⟩ :=
    fullHPSSolve_global_exactness nonuniform3DDtNTree hwp hfc gRoot
  refine ⟨hCol, hBdry, hSys, hOut,
    leafRecomputationSolve_eq_fullHPSSolve nonuniform3DDtNTree batchOf gRoot,
    subtreeRecomputationSolve_eq_fullHPSSolve (subtreeCutAtTopDepth 1 nonuniform3DDtNTree) gRoot,
    fun t quad ↦ ?_⟩
  dsimp only
  rw [nonuniform3DProjectedMergeOp_childBoundary_apply, nonuniformChildG_four_apply]
  dsimp only
  simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  rw [show (childIntFace3D 4 t, fineFaceSplitEquiv 1 (quad, 0)) =
    fineBdryEquiv4 1 (.inr (t, (quad, 0))) from rfl, (fineBdryEquiv4 1).symm_apply_apply]
  rfl

end Papers.arxiv_2503_17535
