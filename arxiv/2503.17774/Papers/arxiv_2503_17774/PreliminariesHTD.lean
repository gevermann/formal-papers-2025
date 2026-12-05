module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2503_17774.Preliminaries

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hierarchical Tucker Decomposition (HTD) and HTD-Based HPDS Representation

This module develops the binary dimension tree, recursive HTD factor matrices, optimal
hierarchical Tucker rank existence
(`exists_exactHTD_optimalRanks`), bottom-up HTD vector contractions and HPDS drift
representation, and HTD storage complexity bounds
(`\mathcal{O}(k n r_{\max} + k r_{\max}^3)`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17774.HTDTree`, `Papers.arxiv_2503_17774.HTDTree.IsValid`,
  `Papers.arxiv_2503_17774.HTDPath`, `Papers.arxiv_2503_17774.HTDFactors`,
  `Papers.arxiv_2503_17774.HTDFactors.basisMat`, `Papers.arxiv_2503_17774.ExactHTD`:
  binary dimension trees, hierarchical Tucker factor bases, and exact HTD decompositions.
* `Papers.arxiv_2503_17774.nodeMatricize`, `Papers.arxiv_2503_17774.optimalHTDRanks`,
  `Papers.arxiv_2503_17774.exists_exactHTD_optimalRanks`: node matricizations and optimal
  hierarchical-rank HTD existence for every tensor over every valid dimension tree.
* `Papers.arxiv_2503_17774.htdBasisContract`, `Papers.arxiv_2503_17774.htdMultilinearEval`,
  `Papers.arxiv_2503_17774.htdHpdsDrift`, `Papers.arxiv_2503_17774.htdHpdsDrift_eq_hpdsDrift`,
  `Papers.arxiv_2503_17774.htdStorageCount_le`,
  `Papers.arxiv_2503_17774.htdStorageCount_le_clog`: HTD-based HPDS representation, drift
  equivalence, and storage bounds.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`), Section 2.5 and Section 3.2
(`\label{eq:htdhpds}` and
Remark 3.4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17774

private lemma fin_cast_dep_apply' {α : Type*} {n : α → ℕ} {a b : α} (hab : a = b)
    (f : (x : α) → Fin (n x)) : Fin.cast (congr_arg n hab) (f a) = f b := by
  subst hab; rfl

/-- Binary dimension tree `HTDTree k` partitioning a set of mode indices `Fin k`:
* `leaf p`: singleton mode `{p} ⊆ Fin k`,
* `branch l r`: internal node combining disjoint child mode sets `l` and `r`. -/
inductive HTDTree (k : ℕ) : Type
  | leaf : Fin k → HTDTree k
  | branch : HTDTree k → HTDTree k → HTDTree k
  deriving DecidableEq

/-- Ordered list of mode indices contained in an `HTDTree k` node. -/
def HTDTree.modes {k : ℕ} : HTDTree k → List (Fin k)
  | .leaf p => [p]
  | .branch l r => l.modes ++ r.modes

@[simp, grind =]
theorem HTDTree.modes_leaf {k : ℕ} (p : Fin k) : (HTDTree.leaf p).modes = [p] := rfl

@[simp, grind =]
theorem HTDTree.modes_branch {k : ℕ} (l r : HTDTree k) :
    (HTDTree.branch l r).modes = l.modes ++ r.modes := rfl

/-- Total number of nodes (leaves plus internal vertices) in an `HTDTree`. -/
def HTDTree.nodeCount {k : ℕ} : HTDTree k → ℕ
  | .leaf _ => 1
  | .branch l r => 1 + l.nodeCount + r.nodeCount

/-- Total number of leaf nodes in an `HTDTree`. -/
def HTDTree.leafCount {k : ℕ} : HTDTree k → ℕ
  | .leaf _ => 1
  | .branch l r => l.leafCount + r.leafCount

/-- Total number of internal (branch) nodes in an `HTDTree`. -/
def HTDTree.branchCount {k : ℕ} : HTDTree k → ℕ
  | .leaf _ => 0
  | .branch l r => 1 + l.branchCount + r.branchCount

/-- In any full binary dimension tree `t`, `t.nodeCount + 1 = 2 * t.leafCount`. -/
theorem HTDTree.nodeCount_add_one_eq_two_mul_leafCount {k : ℕ} (t : HTDTree k) :
    t.nodeCount + 1 = 2 * t.leafCount := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr => simp [HTDTree.nodeCount, HTDTree.leafCount] at *; omega

/-- In any full binary dimension tree `t`, `t.branchCount + 1 = t.leafCount`. -/
theorem HTDTree.branchCount_add_one_eq_leafCount {k : ℕ} (t : HTDTree k) :
    t.branchCount + 1 = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr => simp [HTDTree.branchCount, HTDTree.leafCount] at *; omega

/-- Length of `t.modes` equals `t.leafCount`. -/
theorem HTDTree.length_modes_eq_leafCount {k : ℕ} (t : HTDTree k) :
    t.modes.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr => simp [HTDTree.modes, HTDTree.leafCount, ihl, ihr]

/-- Valid dimension tree covering `Fin k` without duplicate modes: `t.modes` has no duplicates and
contains every mode `p : Fin k` (so `t.leafCount = k`). -/
def HTDTree.IsValid {k : ℕ} (t : HTDTree k) : Prop :=
  t.modes.Nodup ∧ ∀ p : Fin k, p ∈ t.modes

/-- Definitional expansion of `HTDTree.IsValid`. -/
theorem HTDTree.isValid_def {k : ℕ} (t : HTDTree k) :
    t.IsValid ↔ t.modes.Nodup ∧ ∀ p : Fin k, p ∈ t.modes := Iff.rfl

/-- Every valid dimension tree `t : HTDTree k` has `t.leafCount = k`. -/
theorem HTDTree.IsValid.leafCount_eq {k : ℕ} {t : HTDTree k} (ht : t.IsValid) :
    t.leafCount = k := by
  rw [← t.length_modes_eq_leafCount]
  have hperm : t.modes.Perm (List.finRange k) :=
    (List.perm_ext_iff_of_nodup ht.1 (List.nodup_finRange k)).mpr fun p ↦
      ⟨fun _ ↦ List.mem_finRange p, fun _ ↦ ht.2 p⟩
  simpa using hperm.length_eq

/-- For every valid dimension tree `t : HTDTree k`, `t.branchCount + 1 = k`. -/
theorem HTDTree.IsValid.branchCount_add_one_eq {k : ℕ} {t : HTDTree k} (ht : t.IsValid) :
    t.branchCount + 1 = k := by
  rw [t.branchCount_add_one_eq_leafCount, ht.leafCount_eq]

/-- HTD node path addressing subtrees inside `HTDTree k`. -/
inductive HTDPath (k : ℕ) : HTDTree k → Type
  | here {t : HTDTree k} : HTDPath k t
  | left {l r : HTDTree k} : HTDPath k l → HTDPath k (.branch l r)
  | right {l r : HTDTree k} : HTDPath k r → HTDPath k (.branch l r)
  deriving DecidableEq

/-- Subtree of `t` at path `w : HTDPath k t`. -/
def HTDTree.subtree {k : ℕ} : {t : HTDTree k} → HTDPath k t → HTDTree k
  | t, .here => t
  | _, .left w => HTDTree.subtree w
  | _, .right w => HTDTree.subtree w

/-- Node rank assignment on an `HTDTree k`. -/
abbrev HTDRanks {k : ℕ} (t : HTDTree k) : Type :=
  (w : HTDPath k t) → ℕ

/-- Basis matrix family on all nodes of `t`:
* leaf basis `U^{(p)} ∈ ℝ^{n_p × r_leaf}`,
* branch basis `U^{(t)} = (U^{(l)} ⊗ U^{(r)}) B^{(t)}` constructed recursively from child bases and
  the reshaped transfer matrix `B^{(t)} ∈ ℝ^{(r_l ⋅ r_r) × r_t}`. -/
inductive HTDFactors (k : ℕ) (n : Fin k → ℕ) : (t : HTDTree k) → HTDRanks t → Type
  | leaf (p : Fin k) (r : HTDRanks (.leaf p))
      (U : Matrix (Fin (n p)) (Fin (r .here)) ℝ) :
      HTDFactors k n (.leaf p) r
  | branch {l r : HTDTree k} (ranks : HTDRanks (.branch l r))
      (left : HTDFactors k n l (fun w ↦ ranks (.left w)))
      (right : HTDFactors k n r (fun w ↦ ranks (.right w)))
      (transfer : Matrix (Fin (ranks (.left .here) * ranks (.right .here)))
        (Fin (ranks .here)) ℝ) :
      HTDFactors k n (.branch l r) ranks

/-- Product of physical mode dimensions along a list of mode indices `Fin k`. -/
def listProdDim {k : ℕ} (n : Fin k → ℕ) : List (Fin k) → ℕ
  | [] => 1
  | p :: ps => n p * listProdDim n ps

@[simp, grind =]
theorem listProdDim_nil {k : ℕ} (n : Fin k → ℕ) : listProdDim n [] = 1 := rfl

@[simp, grind =]
theorem listProdDim_cons {k : ℕ} (n : Fin k → ℕ) (p : Fin k) (ps : List (Fin k)) :
    listProdDim n (p :: ps) = n p * listProdDim n ps := rfl

/-- Multiplicativity of `listProdDim` across list concatenation `xs ++ ys`. -/
theorem listProdDim_append {k : ℕ} (n : Fin k → ℕ) (xs ys : List (Fin k)) :
    listProdDim n (xs ++ ys) = listProdDim n xs * listProdDim n ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

/-- Dimension of the tree-flattened coordinate space for an `HTDTree k`. -/
def htdBasisDim {k : ℕ} (n : Fin k → ℕ) (t : HTDTree k) : ℕ :=
  listProdDim n t.modes

@[simp, grind =]
theorem htdBasisDim_leaf {k : ℕ} (n : Fin k → ℕ) (p : Fin k) :
    htdBasisDim n (.leaf p) = n p := by
  simp [htdBasisDim]

@[simp, grind =]
theorem htdBasisDim_branch {k : ℕ} (n : Fin k → ℕ) (l r : HTDTree k) :
    htdBasisDim n (.branch l r) = htdBasisDim n l * htdBasisDim n r := by
  simp [htdBasisDim, listProdDim_append]

/-- Recursively assembled node basis matrix `U^{(t)} ∈ ℝ^{htdBasisDim n t × r_t}` from
`HTDFactors`: `U^{(leaf p)} = U` and `U^{(branch l r)} = (U^{(l)} ⊗ U^{(r)}) * B^{(t)}`. -/
def HTDFactors.basisMat {k : ℕ} {n : Fin k → ℕ} :
    {t : HTDTree k} → {ranks : HTDRanks t} → HTDFactors k n t ranks →
      Matrix (Fin (htdBasisDim n t)) (Fin (ranks .here)) ℝ
  | .leaf p, _, .leaf _ _ U =>
      U.submatrix (finCongr (htdBasisDim_leaf n p)) id
  | .branch l r, _, .branch _ fL fR B =>
      (kroneckerMat fL.basisMat fR.basisMat).submatrix
        (finCongr (htdBasisDim_branch n l r)) id * B

@[simp, grind =]
theorem HTDFactors.basisMat_leaf {k : ℕ} {n : Fin k → ℕ} (p : Fin k)
    (ranks : HTDRanks (.leaf p)) (U : Matrix (Fin (n p)) (Fin (ranks .here)) ℝ) :
    (HTDFactors.leaf p ranks U).basisMat = U.submatrix (finCongr (htdBasisDim_leaf n p)) id := rfl

@[simp, grind =]
theorem HTDFactors.basisMat_branch {k : ℕ} {n : Fin k → ℕ} {l r : HTDTree k}
    (ranks : HTDRanks (.branch l r))
    (fL : HTDFactors k n l (fun w ↦ ranks (.left w)))
    (fR : HTDFactors k n r (fun w ↦ ranks (.right w)))
    (B : Matrix (Fin (ranks (.left .here) * ranks (.right .here))) (Fin (ranks .here)) ℝ) :
    (HTDFactors.branch ranks fL fR B).basisMat =
      (kroneckerMat fL.basisMat fR.basisMat).submatrix
        (finCongr (htdBasisDim_branch n l r)) id * B := rfl

/-- Mode-splitting equivalence along a branch `l.branch r` of an `HTDTree`. -/
def branchSplitEquiv {k : ℕ} (n : Fin k → ℕ) (l r : HTDTree k) :
    ((p : Fin (HTDTree.branch l r).modes.length) →
      Fin (n ((HTDTree.branch l r).modes[p]))) ≃
      ((p : Fin l.modes.length) → Fin (n (l.modes[p]))) ×
      ((q : Fin r.modes.length) → Fin (n (r.modes[q]))) :=
  let lenL := l.modes.length
  let lenR := r.modes.length
  { toFun := fun f ↦
      (fun p ↦ Fin.cast (by simp [List.getElem_append_left p.2])
        (f ⟨p.1, by simp; omega⟩),
       fun q ↦ Fin.cast
        (by simp [lenL, List.getElem_append_right (by omega : lenL ≤ lenL + q.1)])
        (f ⟨lenL + q.1, by simp [lenL]⟩))
    invFun := fun ⟨fL, fR⟩ ⟨m, hm⟩ ↦
      if h : m < lenL then
        Fin.cast (by simp [List.getElem_append_left h]) (fL ⟨m, h⟩)
      else
        Fin.cast (by
          have hmR : m - lenL < lenR := by simp at hm; omega
          simp [lenL, List.getElem_append_right (by omega : lenL ≤ m)])
          (fR ⟨m - lenL, by simp at hm; omega⟩)
    left_inv := fun f ↦ by
      funext ⟨m, hm⟩
      by_cases h : m < lenL
      · simp only [h, ↓reduceDIte]
        apply Fin.ext
        simp only [Fin.val_cast]
      · simp only [h, ↓reduceDIte]
        have hidx : (⟨lenL + (m - lenL), by simp [lenL] at hm ⊢; omega⟩ :
            Fin (HTDTree.branch l r).modes.length) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        apply Fin.ext
        simp only [Fin.val_cast]
        change (f ⟨lenL + (m - lenL), _⟩ : ℕ) = (f ⟨m, hm⟩ : ℕ)
        rw [hidx]
    right_inv := fun ⟨fL, fR⟩ ↦ by
      refine Prod.ext (funext fun p ↦ ?_) (funext fun q ↦ ?_)
      · apply Fin.ext
        have hp : p.1 < lenL := p.2
        simp [hp]
        rfl
      · have hnot : ¬ (lenL + q.1 < lenL) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨lenL + q.1 - lenL, by omega⟩ : Fin lenR) = q :=
          Fin.ext (Nat.add_sub_cancel_left lenL q.1)
        apply Fin.ext
        simp only [Fin.val_cast]
        rw [hsub] }

/-- Bijection between node-ordered mode multi-indices
`((p : Fin t.modes.length) → Fin (n (t.modes[p])))` and `Fin (htdBasisDim n t)` using
`finMulEquiv` recursively along the binary tree `t`. -/
def treeFlattenEquiv {k : ℕ} (n : Fin k → ℕ) :
    (t : HTDTree k) → ((p : Fin t.modes.length) → Fin (n (t.modes[p]))) ≃
      Fin (htdBasisDim n t)
  | .leaf p =>
      { toFun := fun f ↦ Fin.cast (htdBasisDim_leaf n p).symm (f ⟨0, by simp⟩)
        invFun := fun u ⟨q, hq⟩ ↦
          Fin.cast (by
            have hq0 : q = 0 := by simp at hq; omega
            subst hq0; exact (htdBasisDim_leaf n p)) u
        left_inv := fun f ↦ funext fun ⟨q, hq⟩ ↦ by
          have hq0 : q = 0 := by simp at hq; omega
          subst hq0
          apply Fin.ext
          change (f ⟨0, by simp⟩ : ℕ) = (f ⟨0, hq⟩ : ℕ)
          rfl
        right_inv := fun u ↦ by apply Fin.ext; rfl }
  | .branch l r =>
      (branchSplitEquiv n l r).trans
        ((Equiv.prodCongr (treeFlattenEquiv n l) (treeFlattenEquiv n r)).trans
          ((finMulEquiv (htdBasisDim n l) (htdBasisDim n r)).trans
            (finCongr (htdBasisDim_branch n l r).symm)))

/-- Leaf coordinate lookup along `(treeFlattenEquiv n (.leaf p)).symm`. -/
theorem treeFlattenEquiv_leaf_symm {k : ℕ} (n : Fin k → ℕ) (p : Fin k)
    (i : Fin (n p)) (q : Fin (HTDTree.leaf p).modes.length) :
    ((treeFlattenEquiv n (.leaf p)).symm ((finCongr (htdBasisDim_leaf n p)).symm i) q : ℕ) = i :=
  rfl

/-- Left child coordinate lookup along `(treeFlattenEquiv n (.branch l r)).symm`. -/
theorem treeFlattenEquiv_branch_symm_left {k : ℕ} (n : Fin k → ℕ) (l r : HTDTree k)
    (uL : Fin (htdBasisDim n l)) (uR : Fin (htdBasisDim n r))
    (qL : Fin l.modes.length) (q : Fin (HTDTree.branch l r).modes.length)
    (hq : q.1 = qL.1) :
    (((treeFlattenEquiv n (.branch l r)).symm
        ((finCongr (htdBasisDim_branch n l r)).symm
          (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR))) q : Fin _) : ℕ) =
      ((treeFlattenEquiv n l).symm uL qL : ℕ) := by
  have hq' : q = ⟨qL.1, by simp [List.length_append]; omega⟩ := Fin.ext hq
  rw [hq']
  dsimp only [treeFlattenEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, finCongr_symm, finCongr_apply,
    Equiv.symm_apply_apply, branchSplitEquiv, Equiv.coe_fn_symm_mk]
  simp [qL.2]
  rfl

/-- Right child coordinate lookup along `(treeFlattenEquiv n (.branch l r)).symm`. -/
theorem treeFlattenEquiv_branch_symm_right {k : ℕ} (n : Fin k → ℕ) (l r : HTDTree k)
    (uL : Fin (htdBasisDim n l)) (uR : Fin (htdBasisDim n r))
    (qR : Fin r.modes.length) (q : Fin (HTDTree.branch l r).modes.length)
    (hq : q.1 = l.modes.length + qR.1) :
    (((treeFlattenEquiv n (.branch l r)).symm
        ((finCongr (htdBasisDim_branch n l r)).symm
          (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR))) q : Fin _) : ℕ) =
      ((treeFlattenEquiv n r).symm uR qR : ℕ) := by
  have hq' : q = ⟨l.modes.length + qR.1, by simp [List.length_append]⟩ := Fin.ext hq
  rw [hq']
  dsimp only [treeFlattenEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, finCongr_symm, finCongr_apply,
    Equiv.symm_apply_apply, branchSplitEquiv, Equiv.coe_fn_symm_mk]
  have hnot : ¬ (l.modes.length + qR.1 < l.modes.length) := by omega
  simp only [hnot, ↓reduceDIte, Fin.val_cast]
  have hsub : (⟨l.modes.length + qR.1 - l.modes.length, by omega⟩ : Fin r.modes.length) = qR :=
    Fin.ext (Nat.add_sub_cancel_left l.modes.length qR.1)
  have hfin : (finCongr (htdBasisDim_branch n l r))
      ((finCongr (htdBasisDim_branch n l r).symm)
        (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR))) =
      finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR) := by simp
  change ((Prod.map ((treeFlattenEquiv n l).symm) ((treeFlattenEquiv n r).symm)
    ((finMulEquiv (htdBasisDim n l) (htdBasisDim n r)).symm
      ((finCongr (htdBasisDim_branch n l r))
        ((finCongr (htdBasisDim_branch n l r).symm)
          (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR)))))).2
      ⟨l.modes.length + qR.1 - l.modes.length, _⟩ : ℕ) = _
  rw [hfin, Equiv.symm_apply_apply]
  change ((treeFlattenEquiv n r).symm uR ⟨l.modes.length + qR.1 - l.modes.length, _⟩ : ℕ) = _
  rw [hsub]

/-- Bijection `Fin t.modes.length ≃ {p : Fin k // p ∈ t.modes}` for a duplicate-free subtree
`t : HTDTree k`. -/
noncomputable def subtreeModeEquiv {k : ℕ} (t : HTDTree k) (ht : t.modes.Nodup) :
    Fin t.modes.length ≃ {p : Fin k // p ∈ t.modes} := by
  classical
  have hmem : ∀ p : {p : Fin k // p ∈ t.modes}, ∃ q : Fin t.modes.length, t.modes[q] = p.1 :=
    fun p ↦ List.mem_iff_getElem.mp p.2 |> fun ⟨q, hq, h⟩ ↦ ⟨⟨q, hq⟩, h⟩
  exact
    { toFun := fun q ↦ ⟨t.modes[q], List.getElem_mem q.2⟩
      invFun := fun p ↦ (hmem p).choose
      left_inv := fun q ↦ by
        have hspec := (hmem ⟨t.modes[q], List.getElem_mem q.2⟩).choose_spec
        exact Fin.ext (ht.getElem_inj_iff.mp hspec)
      right_inv := fun p ↦ Subtype.ext (hmem p).choose_spec }

/-- Mode-reordering bijection between full tensor multi-indices `(p : Fin k) → Fin (n p)` and
tree-flattened coordinates `Fin (htdBasisDim n t)` for any valid `t : HTDTree k`. -/
noncomputable def validTreeFlattenEquiv {k : ℕ} (n : Fin k → ℕ) {t : HTDTree k}
    (ht : t.IsValid) :
    ((p : Fin k) → Fin (n p)) ≃ Fin (htdBasisDim n t) := by
  let subEq := subtreeModeEquiv t ht.1
  let allEq : Fin t.modes.length ≃ Fin k :=
    subEq.trans
      { toFun := fun p ↦ p.1
        invFun := fun p ↦ ⟨p, ht.2 p⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let reindex :
      ((p : Fin k) → Fin (n p)) ≃ ((q : Fin t.modes.length) → Fin (n (t.modes[q]))) :=
    { toFun := fun idx q ↦ idx (allEq q)
      invFun := fun f p ↦
        Fin.cast (congr_arg n (allEq.apply_symm_apply p)) (f (allEq.symm p))
      left_inv := fun idx ↦ funext fun p ↦ by
        have hp : allEq (allEq.symm p) = p := allEq.apply_symm_apply p
        exact fin_cast_dep_apply' hp idx
      right_inv := fun f ↦ funext fun q ↦ by
        have hq : allEq.symm (allEq q) = q := allEq.symm_apply_apply q
        exact fin_cast_dep_apply' (a := allEq.symm (allEq q)) (b := q)
          (n := fun x ↦ n (t.modes[x])) hq f }
  exact reindex.trans (treeFlattenEquiv n t)

/-- Hierarchical Tucker decomposition (`HTD`) of a `k`-th order tensor `𝒜` over a valid binary
dimension tree `t : HTDTree k` with root rank `ranks .here = 1`, leaf bases and internal transfer
tensors `factors : HTDFactors k n t ranks`, reconstructing `𝒜` via `factors.basisMat`. -/
structure ExactHTD {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) where
  /-- Binary dimension tree covering `Fin k`. -/
  tree : HTDTree k
  /-- Proof that `tree` covers every mode `0, …, k - 1` exactly once. -/
  valid_tree : tree.IsValid
  /-- Hierarchical rank assignment across all nodes of `tree`. -/
  ranks : HTDRanks tree
  /-- Root rank condition `r_{root} = 1`. -/
  root_rank_one : ranks .here = 1
  /-- Leaf bases and internal transfer matrices. -/
  factors : HTDFactors k n tree ranks
  /-- Exact reconstruction of `𝒜` from the root basis column `factors.basisMat _ 0`. -/
  eval_eq : ∀ idx : (p : Fin k) → Fin (n p),
    factors.basisMat (validTreeFlattenEquiv n valid_tree idx) ⟨0, by rw [root_rank_one]; omega⟩ =
      𝒜 idx

/-- Bijection between tree-flattened coordinates `Fin (htdBasisDim n tSub)` and assignments on
modes inside `tSub.modes`. -/
noncomputable def subtreeRowEquiv {k : ℕ} (n : Fin k → ℕ) (tSub : HTDTree k)
    (hSub : tSub.modes.Nodup) :
    Fin (htdBasisDim n tSub) ≃ ((p : {p : Fin k // p ∈ tSub.modes}) → Fin (n p.1)) :=
  let subEq := subtreeModeEquiv tSub hSub
  let rowEquiv : ((q : Fin tSub.modes.length) → Fin (n (tSub.modes[q]))) ≃
      ((p : {p : Fin k // p ∈ tSub.modes}) → Fin (n p.1)) :=
    { toFun := fun jr p ↦
        Fin.cast (congr_arg n (congr_arg Subtype.val (subEq.apply_symm_apply p)))
          (jr (subEq.symm p))
      invFun := fun jr' q ↦ jr' (subEq q)
      left_inv := fun jr ↦ funext fun q ↦ by
        have hq : subEq.symm (subEq q) = q := subEq.symm_apply_apply q
        exact fin_cast_dep_apply' (a := subEq.symm (subEq q)) (b := q)
          (n := fun x ↦ n (tSub.modes[x])) hq jr
      right_inv := fun jr' ↦ funext fun p ↦ by
        have hp : subEq (subEq.symm p) = p := subEq.apply_symm_apply p
        exact fin_cast_dep_apply' (a := subEq (subEq.symm p)) (b := p)
          (n := fun x : {p : Fin k // p ∈ tSub.modes} ↦ n x.1) hp jr' }
  (treeFlattenEquiv n tSub).symm.trans rowEquiv

/-- Bijection between flattened complementary-mode indices and assignments on modes outside
`tSub.modes`. -/
noncomputable def subtreeColEquiv {k : ℕ} (n : Fin k → ℕ) (tSub : HTDTree k) :
    Fin (∏ q : {p : Fin k // p ∉ tSub.modes}, n q.1) ≃
      ((q : {p : Fin k // p ∉ tSub.modes}) → Fin (n q.1)) :=
  let remCount := Fintype.card {p : Fin k // p ∉ tSub.modes}
  let remEq := Fintype.equivFin {p : Fin k // p ∉ tSub.modes}
  let cProdEq : (∏ q : {p : Fin k // p ∉ tSub.modes}, n q.1) =
      ∏ r : Fin remCount, n (remEq.symm r).1 :=
    (Fintype.prod_equiv remEq.symm (fun r ↦ n (remEq.symm r).1) (fun q ↦ n q.1)
      (fun r ↦ rfl)).symm
  let cIdxEq := (finCongr cProdEq).trans
    (Matrix.colMajorEquiv (fun r : Fin remCount ↦ n (remEq.symm r).1)).symm
  cIdxEq.trans
    { toFun := fun f q ↦
        Fin.cast (congr_arg n (congr_arg Subtype.val (remEq.symm_apply_apply q)))
          (f (remEq q))
      invFun := fun g r ↦ g (remEq.symm r)
      left_inv := fun f ↦ funext fun r ↦ by
        have hr : remEq (remEq.symm r) = r := remEq.apply_symm_apply r
        exact fin_cast_dep_apply' (a := remEq (remEq.symm r)) (b := r)
          (n := fun x : Fin remCount ↦ n (remEq.symm x).1) hr f
      right_inv := fun g ↦ funext fun q ↦ by
        have hq : remEq.symm (remEq q) = q := remEq.symm_apply_apply q
        exact fin_cast_dep_apply' (a := remEq.symm (remEq q)) (b := q)
          (n := fun x : {p : Fin k // p ∉ tSub.modes} ↦ n x.1) hq g }

/-- Mode-splitting bijection assembling coordinates inside `tSub.modes` (`rIdx`) and outside
`tSub.modes` (`cIdx`) into a full multi-index on `Fin k`. -/
noncomputable def subtreeSplitEquiv {k : ℕ} (n : Fin k → ℕ) (tSub : HTDTree k)
    (hSub : tSub.modes.Nodup) :
    (Fin (htdBasisDim n tSub) × Fin (∏ q : {p : Fin k // p ∉ tSub.modes}, n q.1)) ≃
      ((p : Fin k) → Fin (n p)) := by
  classical
  let partEquiv : (((p : {p : Fin k // p ∈ tSub.modes}) → Fin (n p.1)) ×
      ((q : {p : Fin k // p ∉ tSub.modes}) → Fin (n q.1))) ≃ ((p : Fin k) → Fin (n p)) :=
    { toFun := fun ⟨jr', jc'⟩ p ↦ if hp : p ∈ tSub.modes then jr' ⟨p, hp⟩ else jc' ⟨p, hp⟩
      invFun := fun j ↦ (fun p ↦ j p.1, fun q ↦ j q.1)
      left_inv := fun ⟨jr', jc'⟩ ↦ Prod.ext
        (funext fun ⟨p, hp⟩ ↦ by simp [hp]) (funext fun ⟨q, hq⟩ ↦ by simp [hq])
      right_inv := fun j ↦ funext fun p ↦ by by_cases hp : p ∈ tSub.modes <;> simp [hp] }
  exact (Equiv.prodCongr (subtreeRowEquiv n tSub hSub) (subtreeColEquiv n tSub)).trans partEquiv

/-- Evaluating the multi-index `subtreeSplitEquiv n tSub hSub (rIdx, cIdx)` on any mode
`tSub.modes[q]` recovers the tree-flattened coordinate `(treeFlattenEquiv n tSub).symm rIdx q`. -/
theorem subtreeSplitEquiv_apply_mode {k : ℕ} (n : Fin k → ℕ) (tSub : HTDTree k)
    (hSub : tSub.modes.Nodup) (rIdx : Fin (htdBasisDim n tSub))
    (cIdx : Fin (∏ q : {p : Fin k // p ∉ tSub.modes}, n q.1))
    (q : Fin tSub.modes.length) :
    subtreeSplitEquiv n tSub hSub (rIdx, cIdx) (tSub.modes[q]) =
      (treeFlattenEquiv n tSub).symm rIdx q := by
  classical
  have hmem : tSub.modes[q] ∈ tSub.modes := List.getElem_mem q.2
  dsimp only [subtreeSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  change (if hp : tSub.modes[q] ∈ tSub.modes then _ else _) = _
  rw [dite_eq_left hmem]
  let subEq := subtreeModeEquiv tSub hSub
  have hs : subEq q = ⟨tSub.modes[q], hmem⟩ := rfl
  have hsymm : subEq.symm ⟨tSub.modes[q], hmem⟩ = q := by
    rw [← hs, subEq.symm_apply_apply]
  dsimp only [subtreeRowEquiv, Equiv.trans_apply]
  apply Fin.ext
  have hcast := Fin.val_cast
    (congr_arg n (congr_arg Subtype.val (subEq.apply_symm_apply ⟨tSub.modes[q], hmem⟩)))
    ((treeFlattenEquiv n tSub).symm rIdx (subEq.symm ⟨tSub.modes[q], hmem⟩))
  have hleft : ((treeFlattenEquiv n tSub).symm rIdx (subEq.symm ⟨tSub.modes[q], hmem⟩) : ℕ) =
      ((treeFlattenEquiv n tSub).symm rIdx q : ℕ) := by
    rw [hsymm]
  exact hcast.trans hleft

/-- Evaluating `subtreeSplitEquiv n tSub hSub (rIdx, cIdx)` on any mode `p ∉ tSub.modes` depends
only on `cIdx` (and not on `rIdx`). -/
theorem subtreeSplitEquiv_apply_not_mem {k : ℕ} (n : Fin k → ℕ) (tSub : HTDTree k)
    (hSub : tSub.modes.Nodup) (rIdx₁ rIdx₂ : Fin (htdBasisDim n tSub))
    (cIdx : Fin (∏ q : {p : Fin k // p ∉ tSub.modes}, n q.1))
    {p : Fin k} (hp : p ∉ tSub.modes) :
    subtreeSplitEquiv n tSub hSub (rIdx₁, cIdx) p =
      subtreeSplitEquiv n tSub hSub (rIdx₂, cIdx) p := by
  classical
  dsimp only [subtreeSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  change (if h : p ∈ tSub.modes then _ else _) = (if h : p ∈ tSub.modes then _ else _)
  rw [dite_eq_right hp, dite_eq_right hp]
  rfl

/-- When `t` is valid (`t.IsValid`), `subtreeSplitEquiv` agrees with `validTreeFlattenEquiv.symm`
on the row index (and the column dimension is `1`, since no mode lies outside `t.modes`). -/
theorem subtreeSplitEquiv_valid_eq {k : ℕ} (n : Fin k → ℕ) {t : HTDTree k} (ht : t.IsValid)
    (idx : (p : Fin k) → Fin (n p))
    (c : Fin (∏ q : {p : Fin k // p ∉ t.modes}, n q.1)) :
    subtreeSplitEquiv n t ht.1 (validTreeFlattenEquiv n ht idx, c) = idx := by
  funext p
  have hmem : p ∈ t.modes := ht.2 p
  obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hmem
  let qFin : Fin t.modes.length := ⟨q, hq_lt⟩
  have hp_eq : t.modes[qFin] = p := hq_eq
  rw [← hp_eq]
  rw [subtreeSplitEquiv_apply_mode]
  dsimp only [validTreeFlattenEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Node matricization `A_{(tSub)} ∈ ℝ^{(∏_{p ∈ tSub} n_p) × (∏_{p ∉ tSub} n_p)}` associated with
any duplicate-free subtree `tSub : HTDTree k`. -/
noncomputable def nodeMatricize {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (tSub : HTDTree k) (hSub : tSub.modes.Nodup) :
    Matrix (Fin (htdBasisDim n tSub))
      (Fin (∏ q : {p : Fin k // p ∉ tSub.modes}, n q.1)) ℝ :=
  Matrix.of fun rIdx cIdx ↦ 𝒜 (subtreeSplitEquiv n tSub hSub (rIdx, cIdx))

@[simp, grind =]
theorem nodeMatricize_apply {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    (tSub : HTDTree k) (hSub : tSub.modes.Nodup)
    (rIdx : Fin (htdBasisDim n tSub))
    (cIdx : Fin (∏ q : {p : Fin k // p ∉ tSub.modes}, n q.1)) :
    nodeMatricize 𝒜 tSub hSub rIdx cIdx = 𝒜 (subtreeSplitEquiv n tSub hSub (rIdx, cIdx)) := rfl

/-- Optimal hierarchical Tucker rank assignment `r_w = rank(A_{(t_w)})` on every subtree `w` of
`t`, with `r_{root} = 1` at the root. -/
noncomputable def optimalHTDRanks {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) :
    (t : HTDTree k) → HTDRanks t
  | .leaf _ => fun _ ↦ 1
  | .branch l r => fun
      | .here => 1
      | .left w =>
          let sub := l.subtree w
          if hnd : sub.modes.Nodup then (nodeMatricize 𝒜 sub hnd).rank else 0
      | .right w =>
          let sub := r.subtree w
          if hnd : sub.modes.Nodup then (nodeMatricize 𝒜 sub hnd).rank else 0

@[simp, grind =]
theorem optimalHTDRanks_root {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n) (t : HTDTree k) :
    optimalHTDRanks 𝒜 t .here = 1 := by
  cases t <;> rfl

/-- For any real matrix `U : Matrix (Fin m) (Fin r) ℝ`, there exists a matrix
`Q : Matrix (Fin r) (Fin m) ℝ` such that `U * Q * U = U`. -/
private lemma exists_left_proj_factor {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    ∃ Q : Matrix (Fin r) (Fin m) ℝ, U * Q * U = U := by
  classical
  let L := U.mulVecLin
  let S := LinearMap.range L
  have hsec : ∃ g : S →ₗ[ℝ] (Fin r → ℝ), ∀ y : S, L (g y) = y.1 := by
    let b := Module.Basis.ofVectorSpace ℝ S
    have hpick : ∀ i : Module.Basis.ofVectorSpaceIndex ℝ S, ∃ x : Fin r → ℝ, L x = (b i).1 :=
      fun i ↦ (b i).2
    choose xfun hxfun using hpick
    refine ⟨b.constr ℝ xfun, fun y ↦ ?_⟩
    have hy : Finsupp.linearCombination ℝ b (b.repr y) = y := b.linearCombination_repr y
    conv_rhs => rw [← hy]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
    have hconstr : (b.constr ℝ xfun) y = ∑ i ∈ (b.repr y).support, (b.repr y) i • xfun i := by
      rw [Module.Basis.constr_apply_fintype, ← Finset.sum_subset (Finset.subset_univ _)]
      · rfl
      · intro i _ hi
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hconstr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, SetLike.val_smul, hxfun i]
  obtain ⟨g, hg⟩ := hsec
  have hp_exists : ∃ π : (Fin m → ℝ) →ₗ[ℝ] S, π ∘ₗ S.subtype = LinearMap.id :=
    S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  obtain ⟨π, hπ⟩ := hp_exists
  let Qlin : (Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ) := g.comp π
  let Q : Matrix (Fin r) (Fin m) ℝ := Matrix.of fun i j ↦ Qlin (Pi.single j 1) i
  have hQ_mulVec : ∀ w : Fin m → ℝ, Matrix.mulVec Q w = Qlin w := by
    intro w
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : ℝ) := by
      ext j'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Q, Matrix.of_apply,
      mul_comm]
  refine ⟨Q, ?_⟩
  ext i j
  have hcol : (fun a ↦ U a j) = L (Pi.single j 1) := by
    ext a
    simp [L, Matrix.mulVec_single]
  have hmul : (U * Q * U) i j = (L (Matrix.mulVec Q (L (Pi.single j 1)))) i := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    exact congr_fun hcol c
  rw [hmul, hQ_mulVec, LinearMap.comp_apply]
  have hpi : π (S.subtype ⟨L (Pi.single j 1), LinearMap.mem_range_self L (Pi.single j 1)⟩) =
      ⟨L (Pi.single j 1), LinearMap.mem_range_self L (Pi.single j 1)⟩ :=
    LinearMap.congr_fun hπ ⟨L (Pi.single j 1), LinearMap.mem_range_self L (Pi.single j 1)⟩
  have hLpi : L (g (π (S.subtype ⟨L (Pi.single j 1),
      LinearMap.mem_range_self L (Pi.single j 1)⟩))) = L (Pi.single j 1) := by
    rw [hpi, hg]
  exact (congr_fun hLpi i).trans (congr_fun hcol.symm i)

/-- Helper: decomposing a `branch l r` multi-index on `l`-modes against `subtreeSplitEquiv`. -/
private lemma subtreeSplitEquiv_branch_proj_l {k : ℕ} (n : Fin k → ℕ)
    (l r : HTDTree k) (ht : (HTDTree.branch l r).modes.Nodup)
    (uL : Fin (htdBasisDim n l)) (uR : Fin (htdBasisDim n r))
    (c : Fin (∏ q : {p : Fin k // p ∉ (HTDTree.branch l r).modes}, n q.1)) :
    let u := finCongr (htdBasisDim_branch n l r).symm
      (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR))
    let j := subtreeSplitEquiv n (.branch l r) ht (u, c)
    ∀ q : Fin l.modes.length, j (l.modes[q]) = (treeFlattenEquiv n l).symm uL q := by
  intro u j q
  let q' : Fin (HTDTree.branch l r).modes.length :=
    ⟨q.1, by simp [List.length_append]; omega⟩
  have hmodes_q : (HTDTree.branch l r).modes[q'] = l.modes[q] := by
    simp [q', List.getElem_append_left q.2]
  have h0 := subtreeSplitEquiv_apply_mode n (.branch l r) ht u c q'
  have hj_eq : Fin.cast (congr_arg n hmodes_q) (j ((HTDTree.branch l r).modes[q'])) =
      j (l.modes[q]) := fin_cast_dep_apply' hmodes_q j
  apply Fin.ext
  have hval0 := congr_arg Fin.val hj_eq
  have hval1 := congr_arg Fin.val h0
  have hval2 := treeFlattenEquiv_branch_symm_left n l r uL uR q q' rfl
  simp only [Fin.val_cast] at hval0 hval1
  exact hval0.symm.trans (hval1.trans hval2)

private lemma subtreeSplitEquiv_branch_proj_r {k : ℕ} (n : Fin k → ℕ)
    (l r : HTDTree k) (ht : (HTDTree.branch l r).modes.Nodup)
    (uL : Fin (htdBasisDim n l)) (uR : Fin (htdBasisDim n r))
    (c : Fin (∏ q : {p : Fin k // p ∉ (HTDTree.branch l r).modes}, n q.1)) :
    let u := finCongr (htdBasisDim_branch n l r).symm
      (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR))
    let j := subtreeSplitEquiv n (.branch l r) ht (u, c)
    ∀ q : Fin r.modes.length, j (r.modes[q]) = (treeFlattenEquiv n r).symm uR q := by
  intro u j q
  let lenL := l.modes.length
  let q' : Fin (HTDTree.branch l r).modes.length :=
    ⟨lenL + q.1, by simp [lenL, List.length_append]⟩
  have hmodes_q : (HTDTree.branch l r).modes[q'] = r.modes[q] := by
    simp [q', lenL, List.getElem_append_right (by omega : lenL ≤ lenL + q.1)]
  have h0 := subtreeSplitEquiv_apply_mode n (.branch l r) ht u c q'
  have hj_eq : Fin.cast (congr_arg n hmodes_q) (j ((HTDTree.branch l r).modes[q'])) =
      j (r.modes[q]) := fin_cast_dep_apply' hmodes_q j
  apply Fin.ext
  have hval0 := congr_arg Fin.val hj_eq
  have hval1 := congr_arg Fin.val h0
  have hval2 := treeFlattenEquiv_branch_symm_right n l r uL uR q q' rfl
  simp only [Fin.val_cast] at hval0 hval1
  exact hval0.symm.trans (hval1.trans hval2)

/-- Lifting a branch multi-index `(vL, uR, c)` to a child subtree split `(vL, cL)` where `cL`
depends only on `uR` and `c` (and not on `vL`). -/
private lemma subtreeSplitEquiv_branch_indep_l {k : ℕ} (n : Fin k → ℕ)
    (l r : HTDTree k) (ht : (HTDTree.branch l r).modes.Nodup)
    (uR : Fin (htdBasisDim n r))
    (c : Fin (∏ q : {p : Fin k // p ∉ (HTDTree.branch l r).modes}, n q.1))
    (uL : Fin (htdBasisDim n l)) :
    ∃ cL : Fin (∏ q : {p : Fin k // p ∉ l.modes}, n q.1),
      ∀ vL : Fin (htdBasisDim n l),
        subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (vL, uR)), c) =
        subtreeSplitEquiv n l (List.nodup_append.mp ht).1 (vL, cL) := by
  classical
  have hl_nd := (List.nodup_append.mp ht).1
  let j0 := subtreeSplitEquiv n (.branch l r) ht
    (finCongr (htdBasisDim_branch n l r).symm
      (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR)), c)
  let cL := ((subtreeSplitEquiv n l hl_nd).symm j0).2
  refine ⟨cL, fun vL ↦ ?_⟩
  funext p
  by_cases hpL : p ∈ l.modes
  · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpL
    let qFin : Fin l.modes.length := ⟨q, hq_lt⟩
    have hL1 := subtreeSplitEquiv_branch_proj_l n l r ht vL uR c qFin
    have hL2 := subtreeSplitEquiv_apply_mode n l hl_nd vL cL qFin
    have hq_eq' : l.modes[qFin] = p := hq_eq
    have hp_cast : Fin.cast (congr_arg n hq_eq')
        (subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (vL, uR)), c) (l.modes[qFin])) =
        subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (vL, uR)), c) p :=
      fin_cast_dep_apply' hq_eq' _
    have hp_cast2 : Fin.cast (congr_arg n hq_eq')
        (subtreeSplitEquiv n l hl_nd (vL, cL) (l.modes[qFin])) =
        subtreeSplitEquiv n l hl_nd (vL, cL) p :=
      fin_cast_dep_apply' hq_eq' _
    rw [← hp_cast, ← hp_cast2]
    congr 1
    exact hL1.trans hL2.symm
  · have hj_eq :
        subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (vL, uR)), c) p = j0 p := by
      by_cases hpR : p ∈ r.modes
      · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpR
        let qFin : Fin r.modes.length := ⟨q, hq_lt⟩
        have h1 := subtreeSplitEquiv_branch_proj_r n l r ht vL uR c qFin
        have h2 := subtreeSplitEquiv_branch_proj_r n l r ht uL uR c qFin
        have hq_eq' : r.modes[qFin] = p := hq_eq
        have hc1 : Fin.cast (congr_arg n hq_eq')
            (subtreeSplitEquiv n (.branch l r) ht
              (finCongr (htdBasisDim_branch n l r).symm
                (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (vL, uR)), c) (r.modes[qFin])) =
            subtreeSplitEquiv n (.branch l r) ht
              (finCongr (htdBasisDim_branch n l r).symm
                (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (vL, uR)), c) p :=
          fin_cast_dep_apply' hq_eq' _
        have hc2 : Fin.cast (congr_arg n hq_eq') (j0 (r.modes[qFin])) = j0 p :=
          fin_cast_dep_apply' hq_eq' j0
        rw [← hc1, ← hc2]
        congr 1
        exact h1.trans h2.symm
      · have hpnot : p ∉ (HTDTree.branch l r).modes := by
          simp [HTDTree.modes, hpL, hpR]
        exact subtreeSplitEquiv_apply_not_mem n (.branch l r) ht _ _ c hpnot
    have h0 := congr_fun ((subtreeSplitEquiv n l hl_nd).apply_symm_apply j0) p
    have h2 : subtreeSplitEquiv n l hl_nd ((subtreeSplitEquiv n l hl_nd).symm j0) p =
        subtreeSplitEquiv n l hl_nd (vL, cL) p :=
      subtreeSplitEquiv_apply_not_mem n l hl_nd _ vL cL hpL
    exact hj_eq.trans (h0.symm.trans h2)

private lemma subtreeSplitEquiv_branch_indep_r {k : ℕ} (n : Fin k → ℕ)
    (l r : HTDTree k) (ht : (HTDTree.branch l r).modes.Nodup)
    (uL : Fin (htdBasisDim n l))
    (c : Fin (∏ q : {p : Fin k // p ∉ (HTDTree.branch l r).modes}, n q.1))
    (uR : Fin (htdBasisDim n r)) :
    ∃ cR : Fin (∏ q : {p : Fin k // p ∉ r.modes}, n q.1),
      ∀ vR : Fin (htdBasisDim n r),
        subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, vR)), c) =
        subtreeSplitEquiv n r (List.nodup_append.mp ht).2.1 (vR, cR) := by
  classical
  have hr_nd := (List.nodup_append.mp ht).2.1
  let j0 := subtreeSplitEquiv n (.branch l r) ht
    (finCongr (htdBasisDim_branch n l r).symm
      (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, uR)), c)
  let cR := ((subtreeSplitEquiv n r hr_nd).symm j0).2
  refine ⟨cR, fun vR ↦ ?_⟩
  funext p
  by_cases hpR : p ∈ r.modes
  · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpR
    let qFin : Fin r.modes.length := ⟨q, hq_lt⟩
    have hR1 := subtreeSplitEquiv_branch_proj_r n l r ht uL vR c qFin
    have hR2 := subtreeSplitEquiv_apply_mode n r hr_nd vR cR qFin
    have hq_eq' : r.modes[qFin] = p := hq_eq
    have hc1 : Fin.cast (congr_arg n hq_eq')
        (subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, vR)), c) (r.modes[qFin])) =
        subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, vR)), c) p :=
      fin_cast_dep_apply' hq_eq' _
    have hc2 : Fin.cast (congr_arg n hq_eq')
        (subtreeSplitEquiv n r hr_nd (vR, cR) (r.modes[qFin])) =
        subtreeSplitEquiv n r hr_nd (vR, cR) p :=
      fin_cast_dep_apply' hq_eq' _
    rw [← hc1, ← hc2]
    congr 1
    exact hR1.trans hR2.symm
  · have hj_eq :
        subtreeSplitEquiv n (.branch l r) ht
          (finCongr (htdBasisDim_branch n l r).symm
            (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, vR)), c) p = j0 p := by
      by_cases hpL : p ∈ l.modes
      · obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hpL
        let qFin : Fin l.modes.length := ⟨q, hq_lt⟩
        have h1 := subtreeSplitEquiv_branch_proj_l n l r ht uL vR c qFin
        have h2 := subtreeSplitEquiv_branch_proj_l n l r ht uL uR c qFin
        have hq_eq' : l.modes[qFin] = p := hq_eq
        have hc1 : Fin.cast (congr_arg n hq_eq')
            (subtreeSplitEquiv n (.branch l r) ht
              (finCongr (htdBasisDim_branch n l r).symm
                (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, vR)), c) (l.modes[qFin])) =
            subtreeSplitEquiv n (.branch l r) ht
              (finCongr (htdBasisDim_branch n l r).symm
                (finMulEquiv (htdBasisDim n l) (htdBasisDim n r) (uL, vR)), c) p :=
          fin_cast_dep_apply' hq_eq' _
        have hc2 : Fin.cast (congr_arg n hq_eq') (j0 (l.modes[qFin])) = j0 p :=
          fin_cast_dep_apply' hq_eq' j0
        rw [← hc1, ← hc2]
        congr 1
        exact h1.trans h2.symm
      · have hpnot : p ∉ (HTDTree.branch l r).modes := by
          simp [HTDTree.modes, hpL, hpR]
        exact subtreeSplitEquiv_apply_not_mem n (.branch l r) ht _ _ c hpnot
    have h0 := congr_fun ((subtreeSplitEquiv n r hr_nd).apply_symm_apply j0) p
    have h2 : subtreeSplitEquiv n r hr_nd ((subtreeSplitEquiv n r hr_nd).symm j0) p =
        subtreeSplitEquiv n r hr_nd (vR, cR) p :=
      subtreeSplitEquiv_apply_not_mem n r hr_nd _ vR cR hpR
    exact hj_eq.trans (h0.symm.trans h2)

private lemma nodeMatricize_branch_exists_transfer {k : ℕ} {n : Fin k → ℕ}
    (𝒜 : OrderTensor k n) (l r : HTDTree k) (ht : (HTDTree.branch l r).modes.Nodup)
    {rL rR rT : ℕ}
    (UL : Matrix (Fin (htdBasisDim n l)) (Fin rL) ℝ)
    (RL : Matrix (Fin rL) (Fin (∏ q : {p : Fin k // p ∉ l.modes}, n q.1)) ℝ)
    (hL : UL * RL = nodeMatricize 𝒜 l (List.nodup_append.mp ht).1)
    (UR : Matrix (Fin (htdBasisDim n r)) (Fin rR) ℝ)
    (RR : Matrix (Fin rR) (Fin (∏ q : {p : Fin k // p ∉ r.modes}, n q.1)) ℝ)
    (hR : UR * RR = nodeMatricize 𝒜 r (List.nodup_append.mp ht).2.1)
    (hrank : (nodeMatricize 𝒜 (.branch l r) ht).rank ≤ rT) :
    ∃ (B : Matrix (Fin (rL * rR)) (Fin rT) ℝ)
      (RT : Matrix (Fin rT)
        (Fin (∏ q : {p : Fin k // p ∉ (HTDTree.branch l r).modes}, n q.1)) ℝ),
      ((kroneckerMat UL UR).submatrix (finCongr (htdBasisDim_branch n l r)) id * B) * RT =
        nodeMatricize 𝒜 (.branch l r) ht := by
  classical
  obtain ⟨QL, hQL⟩ := exists_left_proj_factor UL
  obtain ⟨QR, hQR⟩ := exists_left_proj_factor UR
  let PL := UL * QL
  let PR := UR * QR
  have hPL_mul : PL * nodeMatricize 𝒜 l (List.nodup_append.mp ht).1 =
      nodeMatricize 𝒜 l (List.nodup_append.mp ht).1 := by
    rw [← hL, ← Matrix.mul_assoc, hQL]
  have hPR_mul : PR * nodeMatricize 𝒜 r (List.nodup_append.mp ht).2.1 =
      nodeMatricize 𝒜 r (List.nodup_append.mp ht).2.1 := by
    rw [← hR, ← Matrix.mul_assoc, hQR]
  let A := nodeMatricize 𝒜 (.branch l r) ht
  let K := (kroneckerMat UL UR).submatrix (finCongr (htdBasisDim_branch n l r)) id
  let QK := (kroneckerMat QL QR).submatrix id (finCongr (htdBasisDim_branch n l r))
  have hK_QK : K * QK =
      (kroneckerMat PL PR).submatrix (finCongr (htdBasisDim_branch n l r))
        (finCongr (htdBasisDim_branch n l r)) := by
    ext u v
    simp only [K, QK, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, PL, PR,
      ← kroneckerMat_mul]
  have hPK_A : (K * QK) * A = A := by
    rw [hK_QK]
    ext u c
    obtain ⟨u', rfl⟩ := (finCongr (htdBasisDim_branch n l r)).symm.surjective u
    obtain ⟨⟨uL, uR⟩, rfl⟩ := (finMulEquiv (htdBasisDim n l) (htdBasisDim n r)).surjective u'
    rw [Matrix.mul_apply, ← (finCongr (htdBasisDim_branch n l r)).symm.sum_comp,
      ← (finMulEquiv (htdBasisDim n l) (htdBasisDim n r)).sum_comp, Fintype.sum_prod_type]
    have hstep1 : ∀ vL : Fin (htdBasisDim n l),
        (∑ vR : Fin (htdBasisDim n r),
          (kroneckerMat PL PR).submatrix (finCongr (htdBasisDim_branch n l r))
            (finCongr (htdBasisDim_branch n l r))
            ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (uL, uR)))
            ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (vL, vR))) *
          A ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (vL, vR))) c) =
        PL uL vL *
          A ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (vL, uR))) c := by
      intro vL
      have hsub : ∀ vR : Fin (htdBasisDim n r),
          (kroneckerMat PL PR).submatrix (finCongr (htdBasisDim_branch n l r))
            (finCongr (htdBasisDim_branch n l r))
            ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (uL, uR)))
            ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (vL, vR))) =
          PL uL vL * PR uR vR := fun vR ↦ by
        simp [kroneckerMat_finMulEquiv]
      simp_rw [hsub, mul_assoc, ← Finset.mul_sum]
      congr 1
      obtain ⟨cR, hcR⟩ := subtreeSplitEquiv_branch_indep_r n l r ht vL c uR
      have hcol : ∀ vR : Fin (htdBasisDim n r),
          A ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (vL, vR))) c =
            nodeMatricize 𝒜 r (List.nodup_append.mp ht).2.1 vR cR := fun vR ↦ by
        simp only [A, nodeMatricize, Matrix.of_apply]
        exact congr_arg 𝒜 (hcR vR)
      simp_rw [hcol]
      have hmul := congr_fun (congr_fun hPR_mul uR) cR
      rw [Matrix.mul_apply] at hmul
      exact hmul
    simp_rw [hstep1]
    obtain ⟨cL, hcL⟩ := subtreeSplitEquiv_branch_indep_l n l r ht uR c uL
    have hcolL : ∀ vL : Fin (htdBasisDim n l),
        A ((finCongr (htdBasisDim_branch n l r)).symm (finMulEquiv _ _ (vL, uR))) c =
          nodeMatricize 𝒜 l (List.nodup_append.mp ht).1 vL cL := fun vL ↦ by
      simp only [A, nodeMatricize, Matrix.of_apply]
      exact congr_arg 𝒜 (hcL vL)
    simp_rw [hcolL]
    have hmul := congr_fun (congr_fun hPL_mul uL) cL
    rw [Matrix.mul_apply] at hmul
    exact hmul
  obtain ⟨L_A, R_A, hA_fac⟩ := Matrix.exists_eq_mul_of_rank_le A hrank
  refine ⟨QK * L_A, R_A, ?_⟩
  calc K * (QK * L_A) * R_A = (K * QK) * (L_A * R_A) := by simp only [Matrix.mul_assoc]
    _ = (K * QK) * A := by rw [← hA_fac]
    _ = A := hPK_A

private lemma nodeMatricize_subtree_exists_basis {k : ℕ} {n : Fin k → ℕ}
    (𝒜 : OrderTensor k n) (t : HTDTree k) (ht : t.modes.Nodup)
    (ranks : HTDRanks t)
    (hr : ∀ w : HTDPath k t, w ≠ .here →
      ∀ hnd : (t.subtree w).modes.Nodup,
        (nodeMatricize 𝒜 (t.subtree w) hnd).rank ≤ ranks w)
    (hroot :
      ∀ hnd : t.modes.Nodup, (nodeMatricize 𝒜 t hnd).rank ≤ ranks .here) :
    ∃ (f : HTDFactors k n t ranks)
      (R : Matrix (Fin (ranks .here))
          (Fin (∏ q : {p : Fin k // p ∉ t.modes}, n q.1)) ℝ),
      f.basisMat * R = nodeMatricize 𝒜 t ht := by
  induction t with
  | leaf p =>
    have hp_rank : (nodeMatricize 𝒜 (.leaf p) ht).rank ≤ ranks .here := hroot ht
    obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le (nodeMatricize 𝒜 (.leaf p) ht) hp_rank
    let U : Matrix (Fin (n p)) (Fin (ranks .here)) ℝ :=
      L.submatrix (finCongr (htdBasisDim_leaf n p).symm) id
    refine ⟨HTDFactors.leaf p ranks U, R, ?_⟩
    rw [hLR]
    ext i α
    simp [U]
    rfl
  | branch l r ihl ihr =>
    have ht_app : (l.modes ++ r.modes).Nodup := ht
    obtain ⟨hl_nd, hr_nd, _⟩ := List.nodup_append.mp ht_app
    have hl_rec := ihl hl_nd (fun w ↦ ranks (.left w))
      (fun w _ hnd ↦ hr (.left w) (by simp) hnd)
      (fun hnd ↦ hr (.left .here) (by simp) hnd)
    have hr_rec := ihr hr_nd (fun w ↦ ranks (.right w))
      (fun w _ hnd ↦ hr (.right w) (by simp) hnd)
      (fun hnd ↦ hr (.right .here) (by simp) hnd)
    obtain ⟨fL, RL, hL⟩ := hl_rec
    obtain ⟨fR, RR, hR⟩ := hr_rec
    obtain ⟨B, RT, hBRT⟩ := nodeMatricize_branch_exists_transfer 𝒜 l r ht
      fL.basisMat RL hL fR.basisMat RR hR (hroot ht)
    exact ⟨HTDFactors.branch ranks fL fR B, RT, hBRT⟩

/-- Scale the root factor of an `HTDFactors` tree by a scalar `c : ℝ`. -/
def HTDFactors.smulRoot {k : ℕ} {n : Fin k → ℕ} (c : ℝ) :
    {t : HTDTree k} → {ranks : HTDRanks t} → HTDFactors k n t ranks → HTDFactors k n t ranks
  | .leaf p, ranks, .leaf _ _ U => .leaf p ranks (c • U)
  | .branch _ _, ranks, .branch _ fL fR B => .branch ranks fL fR (c • B)

@[simp, grind =]
theorem HTDFactors.basisMat_smulRoot {k : ℕ} {n : Fin k → ℕ} (c : ℝ) :
    ∀ {t : HTDTree k} {ranks : HTDRanks t} (f : HTDFactors k n t ranks),
      (f.smulRoot c).basisMat = c • f.basisMat
  | .leaf p, _, .leaf _ _ U => by ext i α; simp [HTDFactors.smulRoot]
  | .branch l r, _, .branch _ fL fR B => by
      simp [HTDFactors.smulRoot, Matrix.mul_smul]

/-- Every `k`-th order tensor `𝒜` admits an exact hierarchical Tucker decomposition over any valid
dimension tree `t : HTDTree k` with optimal ranks `optimalHTDRanks 𝒜 t`. -/
theorem exists_exactHTD_optimalRanks {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    {t : HTDTree k} (ht : t.IsValid) :
    ∃ (f : HTDFactors k n t (optimalHTDRanks 𝒜 t)),
      ∀ idx : (p : Fin k) → Fin (n p),
        f.basisMat (validTreeFlattenEquiv n ht idx)
          ⟨0, by rw [optimalHTDRanks_root]; omega⟩ = 𝒜 idx := by
  classical
  have hcard : (∏ q : {p : Fin k // p ∉ t.modes}, n q.1) = 1 :=
    Fintype.prod_eq_one _ fun ⟨q, hq⟩ ↦ absurd (ht.2 q) hq
  have hroot_rank : ∀ hnd : t.modes.Nodup,
      (nodeMatricize 𝒜 t hnd).rank ≤ optimalHTDRanks 𝒜 t .here := fun hnd ↦ by
    rw [optimalHTDRanks_root]
    exact (Matrix.rank_le_card_width _).trans (by rw [Fintype.card_fin, hcard])
  have hsub_rank : ∀ w : HTDPath k t, w ≠ .here →
      ∀ hnd : (t.subtree w).modes.Nodup,
        (nodeMatricize 𝒜 (t.subtree w) hnd).rank ≤ optimalHTDRanks 𝒜 t w := by
    intro w hw hnd
    cases t with
    | leaf p => cases w with | here => exact absurd rfl hw
    | branch l r =>
      cases w with
      | here => exact absurd rfl hw
      | left w' =>
        have hnd' : (l.subtree w').modes.Nodup := hnd
        change (nodeMatricize 𝒜 (l.subtree w') hnd').rank ≤
          if h : (l.subtree w').modes.Nodup then
            (nodeMatricize 𝒜 (l.subtree w') h).rank else 0
        rw [dite_eq_left hnd']
      | right w' =>
        have hnd' : (r.subtree w').modes.Nodup := hnd
        change (nodeMatricize 𝒜 (r.subtree w') hnd').rank ≤
          if h : (r.subtree w').modes.Nodup then
            (nodeMatricize 𝒜 (r.subtree w') h).rank else 0
        rw [dite_eq_left hnd']
  obtain ⟨f, R, hfR⟩ := nodeMatricize_subtree_exists_basis 𝒜 t ht.1 (optimalHTDRanks 𝒜 t)
    hsub_rank hroot_rank
  let c0 : Fin (∏ q : {p : Fin k // p ∉ t.modes}, n q.1) := ⟨0, by rw [hcard]; omega⟩
  let α0 : Fin (optimalHTDRanks 𝒜 t .here) := ⟨0, by rw [optimalHTDRanks_root]; omega⟩
  refine ⟨f.smulRoot (R α0 c0), fun idx ↦ ?_⟩
  rw [HTDFactors.basisMat_smulRoot, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hentry := congr_fun (congr_fun hfR (validTreeFlattenEquiv n ht idx)) c0
  rw [Matrix.mul_apply, Finset.sum_eq_single α0] at hentry
  · simp only [nodeMatricize, Matrix.of_apply, subtreeSplitEquiv_valid_eq] at hentry
    exact hentry
  · intro β _ hβ
    have h1 : optimalHTDRanks 𝒜 t .here = 1 := optimalHTDRanks_root 𝒜 t
    exact absurd (Fin.ext (by have := β.2; omega) : β = α0) hβ
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Packaged `ExactHTD` witness for `exists_exactHTD_optimalRanks`. -/
noncomputable def optimalExactHTD {k : ℕ} {n : Fin k → ℕ} (𝒜 : OrderTensor k n)
    {t : HTDTree k} (ht : t.IsValid) : ExactHTD 𝒜 where
  tree := t
  valid_tree := ht
  ranks := optimalHTDRanks 𝒜 t
  root_rank_one := optimalHTDRanks_root 𝒜 t
  factors := (exists_exactHTD_optimalRanks 𝒜 ht).choose
  eval_eq := (exists_exactHTD_optimalRanks 𝒜 ht).choose_spec

/-- Bottom-up HTD vector contraction: contracts each leaf basis matrix `(U^{(p)})ᵀ v_p` and
propagates upward along internal transfer matrices `B^{(t)}`. -/
def htdBasisContract {k : ℕ} {n : Fin k → ℕ} :
    {t : HTDTree k} → {ranks : HTDRanks t} → HTDFactors k n t ranks →
      ((p : Fin k) → Fin (n p) → ℝ) → Fin (ranks .here) → ℝ
  | .leaf p, _, .leaf _ _ U, v, α => ∑ i : Fin (n p), U i α * v p i
  | .branch _ _, ranks, .branch _ fL fR B, v, α =>
      ∑ β : Fin (ranks (.left .here) * ranks (.right .here)),
        kroneckerVec (htdBasisContract fL v) (htdBasisContract fR v) β * B β α

private lemma val_fin_apply_eq {k : ℕ} {n : Fin k → ℕ} (v : (p : Fin k) → Fin (n p) → ℝ)
    {p₁ p₂ : Fin k} (hp : p₁ = p₂) {i₁ : Fin (n p₁)} {i₂ : Fin (n p₂)}
    (hi : (i₁ : ℕ) = (i₂ : ℕ)) : v p₁ i₁ = v p₂ i₂ := by
  subst hp
  congr 1
  exact Fin.ext hi

private lemma sum_four_swap {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [Fintype I₂]
    [Fintype J₁] [Fintype J₂] (a : J₁ → I₁ → ℝ) (b : J₂ → I₂ → ℝ)
    (g₁ : J₁ → ℝ) (g₂ : J₂ → ℝ) (c : I₁ → I₂ → ℝ) :
    (∑ β₁ : I₁, ∑ β₂ : I₂,
      (∑ uL : J₁, a uL β₁ * g₁ uL) * (∑ uR : J₂, b uR β₂ * g₂ uR) * c β₁ β₂) =
    ∑ uL : J₁, ∑ uR : J₂,
      (∑ β₁ : I₁, ∑ β₂ : I₂, a uL β₁ * b uR β₂ * c β₁ β₂) * (g₁ uL * g₂ uR) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 :
      (∑ x : I₂, ∑ y : I₁, ∑ z : J₁, (∑ w : J₂, a z y * g₁ z * (b w x * g₂ w)) * c y x) =
      ∑ x : I₂, ∑ y : I₁, ∑ z : J₁, ∑ w : J₂, (a z y * b w x * c y x) * (g₁ z * g₂ w) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [h1]
  have h2 :
      (∑ x : I₂, ∑ y : I₁, ∑ z : J₁, ∑ w : J₂, (a z y * b w x * c y x) * (g₁ z * g₂ w)) =
      ∑ z : J₁, ∑ w : J₂, ∑ y : I₁, ∑ x : I₂, (a z y * b w x * c y x) * (g₁ z * g₂ w) := by
    calc (∑ x : I₂, ∑ y : I₁, ∑ z : J₁, ∑ w : J₂, (a z y * b w x * c y x) * (g₁ z * g₂ w))
        = ∑ x : I₂, ∑ z : J₁, ∑ y : I₁, ∑ w : J₂, _ :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ z : J₁, ∑ x : I₂, ∑ y : I₁, ∑ w : J₂, _ := Finset.sum_comm
      _ = ∑ z : J₁, ∑ y : I₁, ∑ x : I₂, ∑ w : J₂, _ :=
            Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
      _ = ∑ z : J₁, ∑ y : I₁, ∑ w : J₂, ∑ x : I₂, _ :=
            Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
  exact h2.trans (Finset.sum_congr rfl fun uL _ ↦ Finset.sum_congr rfl fun uR _ ↦ by
    simp only [← Finset.sum_mul])

/-- Algebraic bottom-up evaluation theorem for `htdBasisContract`: contracting the root basis
matrix `factors.basisMat` against the tree-flattened multi-vector outer product equals
`htdBasisContract factors v`. -/
theorem htdBasisContract_eq_transpose_mulVec {k : ℕ} {n : Fin k → ℕ} :
    ∀ {t : HTDTree k} {ranks : HTDRanks t} (factors : HTDFactors k n t ranks)
      (v : (p : Fin k) → Fin (n p) → ℝ) (α : Fin (ranks .here)),
      htdBasisContract factors v α =
        ∑ rIdx : Fin (htdBasisDim n t),
          factors.basisMat rIdx α *
            ∏ q : Fin t.modes.length, v (t.modes[q]) (((treeFlattenEquiv n t).symm rIdx) q)
  | .leaf p, _, .leaf _ _ U, v, α => by
    simp only [htdBasisContract, HTDFactors.basisMat, Matrix.submatrix_apply, id_eq]
    rw [← (finCongr (htdBasisDim_leaf n p)).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let q0 : Fin (HTDTree.leaf p).modes.length := ⟨0, by simp⟩
    have hprod_eq :
        (∏ q : Fin (HTDTree.leaf p).modes.length,
          v ((HTDTree.leaf p).modes[q])
            (((treeFlattenEquiv n (.leaf p)).symm ((finCongr (htdBasisDim_leaf n p)).symm i)) q)) =
          v p i := by
      rw [Finset.prod_eq_single q0]
      · refine val_fin_apply_eq v rfl (treeFlattenEquiv_leaf_symm n p i q0)
      · intro q _ hq
        have hql : q.1 < 1 := q.2
        exact absurd (Fin.ext (by change q.1 = 0; omega) : q = q0) hq
      · intro h; exact absurd (Finset.mem_univ q0) h
    rw [hprod_eq]
    rfl
  | .branch l r, ranks, .branch _ fL fR B, v, α => by
    rw [htdBasisContract,
      ← (finMulEquiv (ranks (.left .here)) (ranks (.right .here))).sum_comp,
      Fintype.sum_prod_type]
    simp_rw [kroneckerVec_finMulEquiv,
      htdBasisContract_eq_transpose_mulVec fL v,
      htdBasisContract_eq_transpose_mulVec fR v]
    let a := fun (uL : Fin (htdBasisDim n l)) (β₁ : Fin (ranks (.left .here))) ↦
      fL.basisMat uL β₁
    let b := fun (uR : Fin (htdBasisDim n r)) (β₂ : Fin (ranks (.right .here))) ↦
      fR.basisMat uR β₂
    let g₁ := fun (uL : Fin (htdBasisDim n l)) ↦
      ∏ q : Fin l.modes.length, v l.modes[q] ((treeFlattenEquiv n l).symm uL q)
    let g₂ := fun (uR : Fin (htdBasisDim n r)) ↦
      ∏ q : Fin r.modes.length, v r.modes[q] ((treeFlattenEquiv n r).symm uR q)
    let c := fun (β₁ : Fin (ranks (.left .here))) (β₂ : Fin (ranks (.right .here))) ↦
      B ((finMulEquiv (ranks (.left .here)) (ranks (.right .here))) (β₁, β₂)) α
    change (∑ β₁, ∑ β₂, (∑ uL, a uL β₁ * g₁ uL) * (∑ uR, b uR β₂ * g₂ uR) * c β₁ β₂) = _
    rw [sum_four_swap a b g₁ g₂ c]
    symm
    rw [← (finCongr (htdBasisDim_branch n l r)).symm.sum_comp,
      ← (finMulEquiv (htdBasisDim n l) (htdBasisDim n r)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun uL _ ↦ Finset.sum_congr rfl fun uR _ ↦ ?_
    congr 1
    · simp only [HTDFactors.basisMat, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
        Equiv.apply_symm_apply]
      rw [← (finMulEquiv (ranks (.left .here)) (ranks (.right .here))).sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ by
        simp [a, b, c]
    · have hlen : (HTDTree.branch l r).modes.length = l.modes.length + r.modes.length := by simp
      let g : Fin (l.modes.length + r.modes.length) → ℝ := fun q ↦
        v ((HTDTree.branch l r).modes[(finCongr hlen).symm q])
          (((treeFlattenEquiv n (.branch l r)).symm
            ((finCongr (htdBasisDim_branch n l r)).symm
              (finMulEquiv _ _ (uL, uR)))) ((finCongr hlen).symm q))
      have heqv := Fintype.prod_equiv (finCongr hlen).symm g
        (fun q : Fin (HTDTree.branch l r).modes.length ↦
          v ((HTDTree.branch l r).modes[q])
            (((treeFlattenEquiv n (.branch l r)).symm
              ((finCongr (htdBasisDim_branch n l r)).symm
                (finMulEquiv _ _ (uL, uR)))) q))
        (fun q ↦ rfl)
      rw [← heqv, Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun qL _ ↦ ?_
        have hmode : (HTDTree.branch l r).modes[(finCongr hlen).symm
            (Fin.castAdd r.modes.length qL)] = l.modes[qL] := by
          change (l.modes ++ r.modes)[qL.1] = l.modes[qL.1]
          exact List.getElem_append_left qL.2
        exact val_fin_apply_eq v hmode
          (treeFlattenEquiv_branch_symm_left n l r uL uR qL _ rfl)
      · refine Finset.prod_congr rfl fun qR _ ↦ ?_
        have hmode : (HTDTree.branch l r).modes[(finCongr hlen).symm
            (Fin.natAdd l.modes.length qR)] = r.modes[qR] := by
          change (l.modes ++ r.modes)[l.modes.length + qR.1] = r.modes[qR.1]
          rw [List.getElem_append_right (Nat.le_add_right l.modes.length qR.1)]
          simp only [Nat.add_sub_cancel_left]
        exact val_fin_apply_eq v hmode
          (treeFlattenEquiv_branch_symm_right n l r uL uR qR _ rfl)

/-- HTD-based multilinear HPDS evaluation: given an `ExactHTD 𝒜` for a `(d + 1)`-th order cubical
tensor `𝒜`, plugging `v : Fin d → Fin n → ℝ` into the first `d` modes and pairing with the `i`-th
standard basis vector `e_i` at mode `Fin.last d` yields `hpdsMultilinear 𝒜 v i`. -/
noncomputable def htdMultilinearEval {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD 𝒜) (v : Fin d → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    let vFull : Fin (d + 1) → Fin n → ℝ :=
      Fin.snoc v (Pi.single i (1 : ℝ))
    htdBasisContract H.factors vFull ⟨0, by rw [H.root_rank_one]; omega⟩

/-- Equivalence of `htdMultilinearEval H v` with `hpdsMultilinear 𝒜 v`. -/
theorem htdMultilinearEval_eq_hpdsMultilinear {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD 𝒜) (v : Fin d → Fin n → ℝ) :
    htdMultilinearEval H v = hpdsMultilinear 𝒜 v := by
  ext i
  dsimp only [htdMultilinearEval]
  rw [htdBasisContract_eq_transpose_mulVec,
    ← (validTreeFlattenEquiv (fun _ ↦ n) H.valid_tree).sum_comp, hpdsMultilinear_apply]
  let snocEquiv : (Fin d → Fin n) × Fin n ≃ (Fin (d + 1) → Fin n) :=
    { toFun := fun ⟨idx, j⟩ ↦ Fin.snoc idx j
      invFun := fun f ↦ (fun p ↦ f p.castSucc, f (Fin.last d))
      left_inv := fun ⟨idx, j⟩ ↦ Prod.ext (funext fun p ↦ by simp) (by simp)
      right_inv := fun f ↦ funext fun q ↦ Fin.lastCases (by simp) (fun p ↦ by simp) q }
  rw [← snocEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hcoeff :
        H.factors.basisMat (validTreeFlattenEquiv (fun _ ↦ n) H.valid_tree (snocEquiv (idx, i)))
          ⟨0, by rw [H.root_rank_one]; omega⟩ = 𝒜 (Fin.snoc idx i) :=
      H.eval_eq (Fin.snoc idx i)
    rw [hcoeff]
    congr 1
    let subEq := subtreeModeEquiv H.tree H.valid_tree.1
    let allEq : Fin H.tree.modes.length ≃ Fin (d + 1) :=
      subEq.trans
        { toFun := fun p ↦ p.1
          invFun := fun p ↦ ⟨p, H.valid_tree.2 p⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    let g : Fin (d + 1) → ℝ := fun p ↦
      Fin.snoc (α := fun _ ↦ Fin n → ℝ) v (Pi.single i (1 : ℝ)) p
        (Fin.snoc (α := fun _ ↦ Fin n) idx i p)
    have hprod_reind :
        (∏ q : Fin H.tree.modes.length,
          Fin.snoc (α := fun _ ↦ Fin n → ℝ) v (Pi.single i (1 : ℝ)) (H.tree.modes[q])
            (((treeFlattenEquiv (fun _ ↦ n) H.tree).symm
              (validTreeFlattenEquiv (fun _ ↦ n) H.valid_tree (snocEquiv (idx, i)))) q)) =
        ∏ p : Fin (d + 1), g p := by
      rw [← Fintype.prod_equiv allEq _ g]
      intro q
      change Fin.snoc (α := fun _ ↦ Fin n → ℝ) v (Pi.single i (1 : ℝ)) (allEq q)
        (((treeFlattenEquiv (fun _ ↦ n) H.tree).symm
          (validTreeFlattenEquiv (fun _ ↦ n) H.valid_tree (Fin.snoc idx i))) q) = g (allEq q)
      dsimp only [validTreeFlattenEquiv, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hprod_reind, Fin.prod_univ_castSucc]
    simp only [g, Fin.snoc_castSucc, Fin.snoc_last, Pi.single_apply, ite_true, mul_one]
  · intro j _ hj
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    let subEq := subtreeModeEquiv H.tree H.valid_tree.1
    let allEq : Fin H.tree.modes.length ≃ Fin (d + 1) :=
      subEq.trans
        { toFun := fun p ↦ p.1
          invFun := fun p ↦ ⟨p, H.valid_tree.2 p⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    let g : Fin (d + 1) → ℝ := fun p ↦
      Fin.snoc (α := fun _ ↦ Fin n → ℝ) v (Pi.single i (1 : ℝ)) p
        (Fin.snoc (α := fun _ ↦ Fin n) idx j p)
    have hprod_reind :
        (∏ q : Fin H.tree.modes.length,
          Fin.snoc (α := fun _ ↦ Fin n → ℝ) v (Pi.single i (1 : ℝ)) (H.tree.modes[q])
            (((treeFlattenEquiv (fun _ ↦ n) H.tree).symm
              (validTreeFlattenEquiv (fun _ ↦ n) H.valid_tree (snocEquiv (idx, j)))) q)) =
        ∏ p : Fin (d + 1), g p := by
      rw [← Fintype.prod_equiv allEq _ g]
      intro q
      change Fin.snoc (α := fun _ ↦ Fin n → ℝ) v (Pi.single i (1 : ℝ)) (allEq q)
        (((treeFlattenEquiv (fun _ ↦ n) H.tree).symm
          (validTreeFlattenEquiv (fun _ ↦ n) H.valid_tree (Fin.snoc idx j))) q) = g (allEq q)
      dsimp only [validTreeFlattenEquiv, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hprod_reind, Fin.prod_univ_castSucc]
    simp [g, hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- HTD-based HPDS drift representation: evaluates `𝒜 x^d` via `htdMultilinearEval H (fun _ ↦ x)`.
-/
noncomputable def htdHpdsDrift {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD 𝒜) (x : Fin n → ℝ) : Fin n → ℝ :=
  htdMultilinearEval H (fun _ ↦ x)

/-- Exact equivalence between the HTD-based HPDS drift and the full tensor HPDS drift. -/
theorem htdHpdsDrift_eq_hpdsDrift {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD 𝒜) (x : Fin n → ℝ) :
    htdHpdsDrift H x = hpdsDrift 𝒜 x := by
  rw [htdHpdsDrift, htdMultilinearEval_eq_hpdsMultilinear, hpdsDrift_def]

/-- Total scalar parameter count of an `HTDFactors` tree representation: sum of leaf basis sizes
`n_p * r_p` and internal transfer matrix sizes `r_l * r_r * r_t`. -/
def htdStorageCount {k : ℕ} {n : Fin k → ℕ} :
    {t : HTDTree k} → (ranks : HTDRanks t) → ℕ
  | .leaf p, ranks => n p * ranks .here
  | .branch l r, ranks =>
      ranks (.left .here) * ranks (.right .here) * ranks .here +
        htdStorageCount (n := n) (t := l) (fun w ↦ ranks (.left w)) +
        htdStorageCount (n := n) (t := r) (fun w ↦ ranks (.right w))

/-- Storage complexity bound for HTD-based HPDSs (`\mathcal{O}(k n r_{\max} + k r_{\max}^3)`):
when all node ranks of a valid dimension tree `t : HTDTree k` are at most `rMax`, the total
parameter count satisfies `htdStorageCount (n := fun _ ↦ n) ranks ≤ k * n * rMax + k * rMax ^ 3`. -/
theorem htdStorageCount_le {k n rMax : ℕ} {t : HTDTree k} (ht : t.IsValid)
    {ranks : HTDRanks t} (hr : ∀ w : HTDPath k t, ranks w ≤ rMax) :
    htdStorageCount (n := fun _ ↦ n) ranks ≤ k * n * rMax + k * rMax ^ 3 := by
  have hgen : ∀ {t' : HTDTree k} {ranks' : HTDRanks t'},
      (∀ w : HTDPath k t', ranks' w ≤ rMax) →
      htdStorageCount (n := fun _ ↦ n) ranks' ≤
        t'.leafCount * n * rMax + t'.branchCount * rMax ^ 3 := by
    intro t'
    induction t' with
    | leaf p =>
      intro ranks' hr'
      simp only [htdStorageCount, HTDTree.leafCount, HTDTree.branchCount, one_mul, zero_mul,
        add_zero]
      exact Nat.mul_le_mul_left n (hr' .here)
    | branch l r ihl ihr =>
      intro ranks' hr'
      have hL := ihl (fun w ↦ hr' (.left w))
      have hR := ihr (fun w ↦ hr' (.right w))
      have hB : ranks' (.left .here) * ranks' (.right .here) * ranks' .here ≤ rMax ^ 3 := by
        calc ranks' (.left .here) * ranks' (.right .here) * ranks' .here
            ≤ rMax * rMax * rMax :=
              Nat.mul_le_mul (Nat.mul_le_mul (hr' (.left .here)) (hr' (.right .here))) (hr' .here)
          _ = rMax ^ 3 := by ring
      simp only [htdStorageCount, HTDTree.leafCount, HTDTree.branchCount]
      nlinarith
  have hbound := hgen hr
  have hleaf : t.leafCount = k := ht.leafCount_eq
  have hbranch : t.branchCount ≤ k := by have := ht.branchCount_add_one_eq; omega
  calc htdStorageCount (n := fun _ ↦ n) ranks
      ≤ t.leafCount * n * rMax + t.branchCount * rMax ^ 3 := hbound
    _ ≤ k * n * rMax + k * rMax ^ 3 := by
        rw [hleaf]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbranch) _

/-- Storage count for balanced HTD trees of depth `Nat.clog 2 k`
(`\mathcal{O}(k n r_{\max} + k r_{\max}^3)`): expresses the branch bound explicitly as
`2 ^ Nat.clog 2 k * rMax ^ 3`. -/
theorem htdStorageCount_le_clog {k n rMax : ℕ} {t : HTDTree k} (ht : t.IsValid)
    {ranks : HTDRanks t} (hr : ∀ w : HTDPath k t, ranks w ≤ rMax) :
    htdStorageCount (n := fun _ ↦ n) ranks ≤ k * n * rMax + 2 ^ Nat.clog 2 k * rMax ^ 3 := by
  refine (htdStorageCount_le ht hr).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two k)) _

/-- Non-degenerate intended-domain witness: for a 3-mode tensor on `Fin 2`, constructing a valid
balanced binary dimension tree `t`, obtaining `optimalExactHTD`, and verifying exact HPDS drift
equality `htdHpdsDrift H x = hpdsDrift 𝒜 x`. -/
theorem exists_exactHTD_hpdsDrift_witness_fin_two :
    ∃ (𝒜 : CubicOrderTensor 3 2) (H : ExactHTD 𝒜),
      (∀ x : Fin 2 → ℝ, htdHpdsDrift H x = hpdsDrift 𝒜 x) := by
  let 𝒜 : CubicOrderTensor 3 2 := fun j ↦
    if j 2 = 0 then (if j 0 = 0 ∧ j 1 = 0 then 1 else 0)
    else (if j 0 = j 1 then 1 else 0)
  let t : HTDTree 3 := .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)
  have ht : t.IsValid := by
    refine ⟨by decide, fun p ↦ by fin_cases p <;> simp [t]⟩
  exact ⟨𝒜, optimalExactHTD 𝒜 ht, fun x ↦ htdHpdsDrift_eq_hpdsDrift _ x⟩

end Papers.arxiv_2503_17774
