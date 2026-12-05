/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17641.ApproxHessianSparsity
public import Papers.arxiv_2508_17641.SMOT

import Mathlib.Algebra.Order.Star.Real

/-!
# SMOT Dual Hessian Block Sparsity, Gauge Invertibility, and Sparsification

Formalizes Section 5 (`\label{sec: SMOT}` lines 501–557: exact block formulas of $\nabla^2 g$ and
$\nabla^2_{\mathbf{h}} g$, $O(n)$ nonzero count and exact $1/n$ sparsity bound of
$\nabla^2_{\mathbf{h}} g$, gauge kernel $v_0 = (\mathbf{1}, -\mathbf{1}, 0)$ and gauge-fixed
invertibility of $\nabla^2 g$, `Sparisfy(∇²g, ρ)` with exact $\ell_1$ reduction, and unconditional
quadratic-form domination and positive definiteness of `sparsifySmotGaugeHessian`) of
Tang–Shavlovsky–Rahmanian–Xiao–Ying (`arXiv:2508.17641`,
`main.tex`), under standard Lean axioms in
`namespace Papers.arxiv_2508_17641`.

## Formalization Notes
See `README.md#formalization-notes` (Section 2): `\label{alg: SNS augmented SMOT}` (line 570) writes
`-H⁻¹ ∇g` on
the unreduced dual vector, which is singular at `ρ ≥ 1` (`not_isUnit_smotDualHessian`); the
gauge-reduced `smotGaugeHessian` and `sparsifySmotGaugeHessian` repair invertibility.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Full SMOT Dual Hessian, Exact Block Formulas, and `O(n)` Sparsity of `∇²_h g` -/
section FullHessianAndBlocks
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)

/-- Full Hessian `∇² g(x, y, A)` of the unconstrained Fang SMOT dual. -/
noncomputable def smotDualHessian (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    Matrix (SmotCons ι κ δ) (SmotCons ι κ δ) ℝ :=
  LinearProgramming.entropicLpDualHessian (smotConstraintMatrix V) (smotCost C) η
    (packSmotDual (x, y, A))
/-- Definitional unfolding of `smotDualHessian`. -/
theorem smotDualHessian_def (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualHessian C V η x y A = LinearProgramming.entropicLpDualHessian (smotConstraintMatrix V)
      (smotCost C) η (packSmotDual (x, y, A)) := by rfl
/-- Entrywise expansion of `smotDualHessian`. -/
@[simp, grind =] theorem smotDualHessian_apply (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ)
    (r₁ r₂ : SmotCons ι κ δ) : smotDualHessian C V η x y A r₁ r₂ =
      -(η * ∑ v : SmotVar ι κ δ, smotConstraintMatrix V r₁ v *
        LinearProgramming.entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η
          (packSmotDual (x, y, A)) v * smotConstraintMatrix V r₂ v) := by
  rw [smotDualHessian_def, LinearProgramming.entropicLpDualHessian_apply]

/-- Symmetry (`Matrix.IsSymm`) of `smotDualHessian`. -/
theorem smotDualHessian_symmetric (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    (smotDualHessian C V η x y A).IsSymm := by
  ext r₁ r₂; simp only [Matrix.transpose_apply, smotDualHessian_apply]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact Fréchet Derivative of `∇g`**: `packSmotDual ∘ smotDualGrad ∘ unpackSmotDual` has
Fréchet derivative `Matrix.mulVecLin (smotDualHessian C V η x y A)`. -/
theorem hasFDerivAt_smotDualGrad (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    HasFDerivAt (fun lam : SmotCons ι κ δ → ℝ ↦
        let d := unpackSmotDual lam; packSmotDual (smotDualGrad C V W r c η d.1 d.2.1 d.2.2))
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (smotDualHessian C V η x y A)))
      (packSmotDual (x, y, A)) := by
  have hfun : (fun lam : SmotCons ι κ δ → ℝ ↦
      let d := unpackSmotDual lam; packSmotDual (smotDualGrad C V W r c η d.1 d.2.1 d.2.2)) =
      LinearProgramming.entropicLpDualGrad (smotConstraintMatrix V) (smotRhs r c W)
        (smotCost C) η := by
    ext lam row; rcases hunp : unpackSmotDual lam with ⟨x', y', A'⟩
    rw [packSmotDual_smotDualGrad, ← packSmotDual_unpackSmotDual lam, hunp]
  rw [hfun, smotDualHessian_def]
  exact LinearProgramming.hasFDerivAt_entropicLpDualGrad (smotConstraintMatrix V)
    (smotRhs r c W) (smotCost C) η (packSmotDual (x, y, A))

/-- Unconditional negative semidefiniteness of `smotDualHessian` when `0 ≤ η`. -/
theorem posSemidef_neg_smotDualHessian {η : ℝ} (hη : 0 ≤ η) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) : (-smotDualHessian C V η x y A).PosSemidef := by
  rw [smotDualHessian_def]
  exact LinearProgramming.posSemidef_neg_entropicLpDualHessian (smotConstraintMatrix V)
    (smotCost C) hη (packSmotDual (x, y, A))

/-- `smotDualHessianH` equals the `SmotHCons` principal submatrix of `smotDualHessian`. -/
theorem smotDualHessianH_eq_smotDualHessian_submatrix (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) : smotDualHessianH C V η x y A = (smotDualHessian C V η x y A).submatrix
      (fun h ↦ smotConsEquivH.symm (Sum.inl h)) (fun h ↦ smotConsEquivH.symm (Sum.inl h)) := by
  rw [smotDualHessianH_eq_submatrix, smotDualHessian_def]

omit [Fintype ι] [Fintype κ] [Fintype δ] in
private lemma smotConstraintMatrix_entry [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]
    (row : SmotCons ι κ δ) (col : SmotVar ι κ δ) :
    smotConstraintMatrix (ι := ι) V row col = match row, col with
      | Sum.inl i, Sum.inl (i', _) => if i' = i then 1 else 0
      | Sum.inr (Sum.inl j), Sum.inl (_, j') => if j' = j then 1 else 0
      | Sum.inr (Sum.inr (i, k)), Sum.inl (i', j') => if i' = i then V j' k else 0
      | Sum.inr (Sum.inr p), Sum.inr p' => if p' = p then -1 else 0
      | _, _ => 0 := by
  have hite {p : Prop} {d₁ d₂ : Decidable p} (a b : ℝ) : @ite ℝ p d₁ a b = @ite ℝ p d₂ a b := by
    cases d₁ <;> cases d₂ <;> first | rfl | contradiction
  rw [@smotConstraintMatrix_apply ι κ δ (Classical.decEq ι) (Classical.decEq κ) (Classical.decEq δ)]
  rcases row with i | j | ⟨i, k⟩ <;> rcases col with ⟨i', j'⟩ | p' <;> first | rfl | exact hite _ _

private lemma entropicLpGibbs_smot_eq (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    LinearProgramming.entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η
        (packSmotDual (x, y, A)) = packSmotVar (smotGibbsPlan C V η x y A, smotGibbsS η A) := by
  rw [← unpackSmotVar_entropicLpGibbs, packSmotVar_unpackSmotVar]

private lemma sum_smotVar_hess (f : SmotVar ι κ δ → ℝ) : ∑ v : SmotVar ι κ δ, f v =
    (∑ i, ∑ j, f (Sum.inl (i, j))) + ∑ p, f (Sum.inr p) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma smot_sum_ite_row {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (i i' : α) (P : α → β → ℝ) (f₁ f₂ : β → ℝ) :
    ∑ a : α, ∑ b : β, (if a = i then f₁ b else 0) * P a b * (if a = i' then f₂ b else 0) =
      if i = i' then ∑ b : β, f₁ b * P i b * f₂ b else 0 := by
  rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; by_cases hii' : i = i' <;> simp [hii']

private lemma smot_sum_ite_col {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (j j' : β) (P : α → β → ℝ) :
    ∑ a : α, ∑ b : β, (if b = j then (1 : ℝ) else 0) * P a b * (if b = j' then (1 : ℝ) else 0) =
      if j = j' then ∑ a : α, P a j else 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single j
    (fun _ _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; by_cases hjj' : j = j' <;> simp [hjj']

private lemma smot_sum_ite_single {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (i : α) (j : β) (P : α → β → ℝ) (g : β → ℝ) :
    ∑ a : α, ∑ b : β, (if b = j then (1 : ℝ) else 0) * P a b * (if a = i then g b else 0) =
      g j * P i j := by
  rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
    (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single j (fun _ _ hb ↦ by simp [hb])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [mul_comm]

private lemma smot_sum_pair_ite {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (f : α → ℝ) :
    ∑ p : α, (if p = a then (-1 : ℝ) else 0) * f p * (if p = b then (-1 : ℝ) else 0) =
      if a = b then f a else 0 := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; ring
  · simp [hab, Ne.symm hab]

section BlockEntries
variable (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ)

/-- `(x, x)` diagonal block of `smotDualHessian`: `-η * diag(P *ᵥ 1)`. -/
theorem smotDualHessian_xx_apply [DecidableEq ι] (i i' : ι) :
    smotDualHessian C V η x y A (Sum.inl i) (Sum.inl i') =
      if i = i' then -(η * ∑ j, smotGibbsPlan C V η x y A i j) else 0 := by
  classical
  rw [smotDualHessian_apply, entropicLpGibbs_smot_eq, sum_smotVar_hess]
  simp only [smotConstraintMatrix_entry, packSmotVar_inl, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero,
    smot_sum_ite_row i i' (smotGibbsPlan C V η x y A) (fun _ ↦ 1) (fun _ ↦ 1)]
  by_cases h : i = i' <;> simp only [h, ↓reduceIte, one_mul, mul_one, mul_zero, neg_zero]

/-- `(y, y)` diagonal block of `smotDualHessian`: `-η * diag(Pᵀ *ᵥ 1)`. -/
theorem smotDualHessian_yy_apply [DecidableEq κ] (j j' : κ) :
    smotDualHessian C V η x y A (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) =
      if j = j' then -(η * ∑ i, smotGibbsPlan C V η x y A i j) else 0 := by
  classical
  rw [smotDualHessian_apply, entropicLpGibbs_smot_eq, sum_smotVar_hess]
  simp only [smotConstraintMatrix_entry, packSmotVar_inl, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, smot_sum_ite_col j j' (smotGibbsPlan C V η x y A)]
  by_cases h : j = j' <;> simp only [h, ↓reduceIte, mul_zero, neg_zero]

/-- `(x, A)` diagonal block of `smotDualHessian` (line 506): `-η * diag(P v_k)`. -/
theorem smotDualHessian_xA_apply [DecidableEq ι] (i i' : ι) (k : δ) :
    smotDualHessian C V η x y A (Sum.inl i) (Sum.inr (Sum.inr (i', k))) =
      if i = i' then -(η * (smotGibbsPlan C V η x y A * V) i k) else 0 := by
  classical
  rw [smotDualHessian_apply, entropicLpGibbs_smot_eq, sum_smotVar_hess]
  simp only [smotConstraintMatrix_entry, packSmotVar_inl, zero_mul, Finset.sum_const_zero,
    add_zero, smot_sum_ite_row i i' (smotGibbsPlan C V η x y A) (fun _ ↦ 1) (fun j ↦ V j k)]
  by_cases h : i = i' <;> simp only [h, ↓reduceIte, one_mul, Matrix.mul_apply, mul_zero, neg_zero]

/-- `(A, x)` diagonal block of `smotDualHessian` by symmetry. -/
theorem smotDualHessian_Ax_apply [DecidableEq ι] (i i' : ι) (k : δ) :
    smotDualHessian C V η x y A (Sum.inr (Sum.inr (i, k))) (Sum.inl i') =
      if i = i' then -(η * (smotGibbsPlan C V η x y A * V) i k) else 0 := by
  rw [← (smotDualHessian_symmetric C V η x y A).eq, Matrix.transpose_apply,
    smotDualHessian_xA_apply]
  by_cases h : i' = i
  · subst h; simp only [↓reduceIte]
  · simp only [h, ↓reduceIte, Ne.symm h]

/-- `(A, A)` block-diagonal formula of `smotDualHessian` (line 508, `0` if `i ≠ i'`). -/
theorem smotDualHessian_AA_apply [DecidableEq ι] [DecidableEq δ] (i i' : ι) (k k' : δ) :
    smotDualHessian C V η x y A (Sum.inr (Sum.inr (i, k))) (Sum.inr (Sum.inr (i', k'))) =
      if i = i' then -(η * ((∑ j, smotGibbsPlan C V η x y A i j * V j k * V j k') +
        if k = k' then smotGibbsS η A i k else 0)) else 0 := by
  classical
  rw [smotDualHessian_apply, entropicLpGibbs_smot_eq, sum_smotVar_hess]
  simp only [smotConstraintMatrix_entry, packSmotVar_inl, packSmotVar_inr,
    smot_sum_ite_row i i' (smotGibbsPlan C V η x y A) (fun j ↦ V j k) (fun j ↦ V j k'),
    smot_sum_pair_ite (i, k) (i', k') (fun p : ι × δ ↦ smotGibbsS η A p.1 p.2)]
  by_cases hii' : i = i'
  · subst hii'
    have hs : ∑ j, V j k * smotGibbsPlan C V η x y A i j * V j k' =
        ∑ j, smotGibbsPlan C V η x y A i j * V j k * V j k' :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    by_cases hkk' : k = k'
    · subst hkk'; simp only [↓reduceIte, hs]
    · simp only [↓reduceIte, hkk', Prod.mk.injEq, true_and, hs]
  · simp only [hii', ↓reduceIte, Prod.mk.injEq, false_and, add_zero, mul_zero, neg_zero]

/-- `(y, x)` cross-block of `smotDualHessian` (line 512): `-η * Pᵀ`. -/
theorem smotDualHessian_yx_apply (j : κ) (i : ι) :
    smotDualHessian C V η x y A (Sum.inr (Sum.inl j)) (Sum.inl i) =
      -(η * smotGibbsPlan C V η x y A i j) := by
  classical
  rw [smotDualHessian_apply, entropicLpGibbs_smot_eq, sum_smotVar_hess]
  simp only [smotConstraintMatrix_entry, packSmotVar_inl, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero,
    smot_sum_ite_single i j (smotGibbsPlan C V η x y A) (fun _ ↦ 1), one_mul]

/-- `(x, y)` cross-block of `smotDualHessian`: `-η * P`. -/
theorem smotDualHessian_xy_apply (i : ι) (j : κ) :
    smotDualHessian C V η x y A (Sum.inl i) (Sum.inr (Sum.inl j)) =
      -(η * smotGibbsPlan C V η x y A i j) := by
  rw [← (smotDualHessian_symmetric C V η x y A).eq, Matrix.transpose_apply,
    smotDualHessian_yx_apply]

/-- `(y, A)` cross-block of `smotDualHessian` (line 512): `-η * diag(v_k) Pᵀ`. -/
theorem smotDualHessian_yA_apply (j : κ) (i : ι) (k : δ) :
    smotDualHessian C V η x y A (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (i, k))) =
      -(η * V j k * smotGibbsPlan C V η x y A i j) := by
  classical
  rw [smotDualHessian_apply, entropicLpGibbs_smot_eq, sum_smotVar_hess]
  simp only [smotConstraintMatrix_entry, packSmotVar_inl, zero_mul, Finset.sum_const_zero,
    add_zero, smot_sum_ite_single i j (smotGibbsPlan C V η x y A) (fun j' ↦ V j' k)]; ring

/-- `(A, y)` cross-block of `smotDualHessian`. -/
theorem smotDualHessian_Ay_apply (i : ι) (k : δ) (j : κ) :
    smotDualHessian C V η x y A (Sum.inr (Sum.inr (i, k))) (Sum.inr (Sum.inl j)) =
      -(η * V j k * smotGibbsPlan C V η x y A i j) := by
  rw [← (smotDualHessian_symmetric C V η x y A).eq, Matrix.transpose_apply,
    smotDualHessian_yA_apply]

/-- `(x, x)` diagonal block of `smotDualHessianH`. -/
theorem smotDualHessianH_xx_apply [DecidableEq ι] (i i' : ι) :
    smotDualHessianH C V η x y A (Sum.inl i) (Sum.inl i') =
      if i = i' then -(η * ∑ j, smotGibbsPlan C V η x y A i j) else 0 := by
  rw [smotDualHessianH_eq_smotDualHessian_submatrix, Matrix.submatrix_apply,
    smotConsEquivH_symm_inl_inl, smotConsEquivH_symm_inl_inl, smotDualHessian_xx_apply]

/-- `(x, A)` diagonal block of `smotDualHessianH`: `-η * diag(P v_k)`. -/
theorem smotDualHessianH_xA_apply [DecidableEq ι] (i i' : ι) (k : δ) :
    smotDualHessianH C V η x y A (Sum.inl i) (Sum.inr (i', k)) =
      if i = i' then -(η * (smotGibbsPlan C V η x y A * V) i k) else 0 := by
  rw [smotDualHessianH_eq_smotDualHessian_submatrix, Matrix.submatrix_apply,
    smotConsEquivH_symm_inl_inl, smotConsEquivH_symm_inl_inr, smotDualHessian_xA_apply]

/-- `(A, x)` diagonal block of `smotDualHessianH`. -/
theorem smotDualHessianH_Ax_apply [DecidableEq ι] (i i' : ι) (k : δ) :
    smotDualHessianH C V η x y A (Sum.inr (i, k)) (Sum.inl i') =
      if i = i' then -(η * (smotGibbsPlan C V η x y A * V) i k) else 0 := by
  rw [smotDualHessianH_eq_smotDualHessian_submatrix, Matrix.submatrix_apply,
    smotConsEquivH_symm_inl_inr, smotConsEquivH_symm_inl_inl, smotDualHessian_Ax_apply]

/-- `(A, A)` block-diagonal formula of `smotDualHessianH`. -/
theorem smotDualHessianH_AA_apply [DecidableEq ι] [DecidableEq δ] (i i' : ι) (k k' : δ) :
    smotDualHessianH C V η x y A (Sum.inr (i, k)) (Sum.inr (i', k')) =
      if i = i' then -(η * ((∑ j, smotGibbsPlan C V η x y A i j * V j k * V j k') +
        if k = k' then smotGibbsS η A i k else 0)) else 0 := by
  rw [smotDualHessianH_eq_smotDualHessian_submatrix, Matrix.submatrix_apply,
    smotConsEquivH_symm_inl_inr, smotConsEquivH_symm_inl_inr, smotDualHessian_AA_apply]
end BlockEntries
end FullHessianAndBlocks

section HessianHSparsity
private lemma smot_card_image_univ_le {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    (Finset.univ.image f).card ≤ Fintype.card α :=
  Finset.card_image_le.trans (by rw [Finset.card_univ])

private lemma smot_eq_of_ite_ne_zero {α : Type*} [DecidableEq α] {a b : α} {v : ℝ}
    (h : (if a = b then v else 0) ≠ 0) : a = b := by
  by_contra hne; exact h (ite_eq_right_iff.mpr fun heq ↦ absurd heq hne)

/-- Explicit row-coupled support cover for `smotDualHessianH` covering `(i, i)`, `(i, (i, k))`,
`((i, k), i)`, and `((i, k), (i, k'))`. -/
noncomputable def hessianHSupportCover (ι δ : Type*) [Fintype ι] [Fintype δ] :
    Finset (SmotHCons ι δ × SmotHCons ι δ) := by
  classical
  let row (i : ι) : Finset (SmotHCons ι δ) :=
    {Sum.inl i} ∪ Finset.univ.image (fun k : δ ↦ Sum.inr (i, k))
  exact Finset.univ.biUnion fun i : ι ↦ row i ×ˢ row i

/-- Cardinality bound `(hessianHSupportCover ι δ).card ≤ (1 + 2d + d²)n`. -/
theorem hessianHSupportCover_card_le (ι δ : Type*) [Fintype ι] [Fintype δ] :
    (hessianHSupportCover ι δ).card ≤
      (1 + 2 * Fintype.card δ + Fintype.card δ ^ 2) * Fintype.card ι := by
  classical
  let d := Fintype.card δ
  have hrow (i : ι) : ({Sum.inl i} ∪ Finset.univ.image (fun k : δ ↦ Sum.inr (i, k)) :
      Finset (SmotHCons ι δ)).card ≤ 1 + d :=
    (Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_singleton _).le (smot_card_image_univ_le _))
  dsimp only [hessianHSupportCover]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ i : ι, _ ≤ ∑ _i : ι, (1 + 2 * d + d ^ 2) := Finset.sum_le_sum fun i _ ↦ ?_
    _ = (1 + 2 * d + d ^ 2) * Fintype.card ι := by simp [mul_comm]
  rw [Finset.card_product]; exact (Nat.mul_le_mul (hrow i) (hrow i)).trans (by nlinarith [sq d])

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ)

/-- Every nonzero entry of `smotDualHessianH` lies inside `hessianHSupportCover ι δ`. -/
theorem supportPattern_smotDualHessianH_subset :
    (smotDualHessianH C V η x y A).supportPattern ⊆ (hessianHSupportCover ι δ : Set _) := by
  classical
  rintro ⟨h₁, h₂⟩ hh; rw [Matrix.mem_supportPattern_iff] at hh; dsimp only at hh
  simp only [Finset.mem_coe, hessianHSupportCover, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
  rcases h₁ with i | ⟨i, k⟩ <;> rcases h₂ with i' | ⟨i', k'⟩
  · obtain rfl := smot_eq_of_ite_ne_zero (by rwa [smotDualHessianH_xx_apply] at hh)
    exact ⟨i, Or.inl rfl, Or.inl rfl⟩
  · obtain rfl := smot_eq_of_ite_ne_zero (by rwa [smotDualHessianH_xA_apply] at hh)
    exact ⟨i, Or.inl rfl, Or.inr ⟨k', rfl⟩⟩
  · obtain rfl := smot_eq_of_ite_ne_zero (by rwa [smotDualHessianH_Ax_apply] at hh)
    exact ⟨i, Or.inr ⟨k, rfl⟩, Or.inl rfl⟩
  · obtain rfl := smot_eq_of_ite_ne_zero (by rwa [smotDualHessianH_AA_apply] at hh)
    exact ⟨i, Or.inr ⟨k, rfl⟩, Or.inr ⟨k', rfl⟩⟩

/-- **`O(n)` Nonzero Count of `∇²_h g`**: `(smotDualHessianH ...).nnz ≤ (1 + 2d + d²)n`. -/
theorem smotDualHessianH_nnz_le :
    (smotDualHessianH C V η x y A).nnz ≤
      (1 + 2 * Fintype.card δ + Fintype.card δ ^ 2) * Fintype.card ι := by
  rw [Matrix.nnz_def]
  exact (Set.ncard_le_ncard (supportPattern_smotDualHessianH_subset C V η x y A)
    (Set.toFinite _)).trans ((Set.ncard_coe_finset _).trans_le (hessianHSupportCover_card_le ι δ))

/-- Explicit rational sparsity bound for `smotDualHessianH` and exact reduction to `1 / n`. -/
theorem smotDualHessianH_sparsity_le_explicit [Nonempty ι] :
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    matrixSparsity (smotDualHessianH C V η x y A) ≤
        ((1 + 2 * (d : ℝ) + (d : ℝ) ^ 2) * (n : ℝ)) / (((n : ℝ) + (n : ℝ) * (d : ℝ)) ^ 2) ∧
      ((1 + 2 * (d : ℝ) + (d : ℝ) ^ 2) * (n : ℝ)) / (((n : ℝ) + (n : ℝ) * (d : ℝ)) ^ 2) =
        1 / (n : ℝ) := by
  intro n d
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1d : (0 : ℝ) < 1 + (d : ℝ) := by positivity
  have hcard : Fintype.card (SmotHCons ι δ) = n + n * d := by
    change Fintype.card (ι ⊕ (ι × δ)) = n + n * d
    simp only [Fintype.card_sum, Fintype.card_prod, n, d]
  refine ⟨?_, ?_⟩
  · rw [matrixSparsity_def, hcard]; push_cast; rw [← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast smotDualHessianH_nnz_le C V η x y A
  · rw [show ((n : ℝ) + (n : ℝ) * (d : ℝ)) ^ 2 = (1 + (d : ℝ)) ^ 2 * (n : ℝ) ^ 2 by ring,
      show (1 + 2 * (d : ℝ) + (d : ℝ) ^ 2) * (n : ℝ) = (1 + (d : ℝ)) ^ 2 * (n : ℝ) by ring]
    field_simp [hn.ne', h1d.ne']

/-- **Exact `1 / n` Matrix Sparsity Density Bound of `∇²_h g`**: `τ(∇²_h g) ≤ 1 / |ι|`. -/
theorem smotDualHessianH_sparsity_le [Nonempty ι] :
    matrixSparsity (smotDualHessianH C V η x y A) ≤ (1 : ℝ) / (Fintype.card ι : ℝ) :=
  let ⟨hle, heq⟩ := smotDualHessianH_sparsity_le_explicit C V η x y A; hle.trans_eq heq
end HessianHSparsity

/-! ### 2. SMOT Gauge Kernel `v₀ = (1, -1, 0)` and Gauge-Fixed Invertibility -/
section GaugeKernelAndInvertibility
variable {ι κ δ : Type*}

/-- Gauge-shift null vector `v₀ = (1, -1, 0)` in `SmotDualTuple ι κ δ`. -/
def smotShiftNullVec : SmotDualTuple ι κ δ := (fun _ ↦ 1, fun _ ↦ -1, 0)
/-- Definitional unfolding of `smotShiftNullVec`. -/
theorem smotShiftNullVec_def :
    (smotShiftNullVec : SmotDualTuple ι κ δ) = (fun _ ↦ 1, fun _ ↦ -1, 0) := by rfl
/-- `x`-component of `smotShiftNullVec` (`1`). -/
@[simp, grind =] theorem smotShiftNullVec_fst_apply (i : ι) :
    (smotShiftNullVec : SmotDualTuple ι κ δ).1 i = 1 := by rfl
/-- `y`-component of `smotShiftNullVec` (`-1`). -/
@[simp, grind =] theorem smotShiftNullVec_snd_fst_apply (j : κ) :
    (smotShiftNullVec : SmotDualTuple ι κ δ).2.1 j = -1 := by rfl
/-- `A`-component of `smotShiftNullVec` (`0`). -/
@[simp, grind =] theorem smotShiftNullVec_snd_snd :
    (smotShiftNullVec : SmotDualTuple ι κ δ).2.2 = 0 := by rfl

private lemma smotConstraintMatrix_transpose_mulVec_apply [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (v : SmotCons ι κ δ → ℝ) (col : SmotVar ι κ δ) :
    ((smotConstraintMatrix V)ᵀ *ᵥ v) col = match col with
      | Sum.inl (i, j) =>
          v (Sum.inl i) + v (Sum.inr (Sum.inl j)) + ∑ k, v (Sum.inr (Sum.inr (i, k))) * V j k
      | Sum.inr (i, k) => -v (Sum.inr (Sum.inr (i, k))) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, smotConstraintMatrix_entry]
  rcases col with ⟨i, j⟩ | ⟨i, k⟩
  · simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, add_assoc]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp

/-- **Kernel Vector of the Full SMOT Dual Hessian**: `v₀ = (1, -1, 0)` lies in `ker (∇² g)`. -/
theorem smotDualHessian_mulVec_shiftNullVec [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualHessian C V η x y A *ᵥ packSmotDual smotShiftNullVec = 0 := by
  ext r₁; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum : ∑ r₂ : SmotCons ι κ δ,
      smotDualHessian C V η x y A r₁ r₂ * packSmotDual smotShiftNullVec r₂ =
      -η * ∑ v : SmotVar ι κ δ, smotConstraintMatrix V r₁ v *
        LinearProgramming.entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η
          (packSmotDual (x, y, A)) v *
        ∑ r₂ : SmotCons ι κ δ, smotConstraintMatrix V r₂ v * packSmotDual smotShiftNullVec r₂ := by
    simp only [smotDualHessian_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; refine mul_eq_zero_of_right (-η) (Finset.sum_eq_zero fun v _ ↦ ?_)
  have hv : ((smotConstraintMatrix (ι := ι) V)ᵀ *ᵥ packSmotDual smotShiftNullVec) v = 0 := by
    rw [smotConstraintMatrix_transpose_mulVec_apply]; rcases v with ⟨i, j⟩ | ⟨i, k⟩ <;> simp
  rw [Matrix.mulVec, dotProduct] at hv; simp only [Matrix.transpose_apply] at hv; rw [hv, mul_zero]

/-- Non-invertibility of the full unreduced Hessian `smotDualHessian` whenever `[Nonempty ι]`. -/
theorem not_isUnit_smotDualHessian [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq (SmotCons ι κ δ)] [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : ¬ IsUnit (smotDualHessian C V η x y A) := by
  intro hunit
  have hv := congrArg ((smotDualHessian C V η x y A)⁻¹ *ᵥ ·)
    (smotDualHessian_mulVec_shiftNullVec C V η x y A)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hv
  have h1 := congrFun hv (Sum.inl (Classical.arbitrary ι)); simp at h1

/-- **Range / Solvability Compatibility**: `v₀ ⬝ᵥ ∇g = ∑ r - ∑ c`. -/
theorem dotProduct_shiftNullVec_smotDualGrad [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    packSmotDual smotShiftNullVec ⬝ᵥ packSmotDual (smotDualGrad C V W r c η x y A) =
      (∑ i, r i) - (∑ j, c j) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [packSmotDual_inl, packSmotDual_inr_inl, packSmotDual_inr_inr,
    smotShiftNullVec_fst_apply, smotShiftNullVec_snd_fst_apply, smotShiftNullVec_snd_snd,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul, neg_one_mul,
    smotDualGrad_fst, smotDualGrad_snd_fst, smotDualGradX_apply, smotDualGradY_apply,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; ring

/-- Gauge-fixed SMOT constraint index type obtained by fixing one column multiplier `y_{j₀}`. -/
abbrev SmotConsNoY₀ (ι κ δ : Type*) (j₀ : κ) := ι ⊕ {j : κ // j ≠ j₀} ⊕ (ι × δ)

/-- Canonical embedding of gauge-fixed indices `SmotConsNoY₀ ι κ δ j₀` into `SmotCons ι κ δ`. -/
def smotGaugeEmb (j₀ : κ) : SmotConsNoY₀ ι κ δ j₀ → SmotCons ι κ δ
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j.1)
  | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr p)
/-- Definitional unfolding of `smotGaugeEmb`. -/
theorem smotGaugeEmb_def (j₀ : κ) : (smotGaugeEmb (ι := ι) (δ := δ) j₀) = fun
    | Sum.inl i => Sum.inl i
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j.1)
    | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr p) := by rfl
/-- Evaluation of `smotGaugeEmb` on `x`-indices. -/
@[simp, grind =] theorem smotGaugeEmb_inl (j₀ : κ) (i : ι) :
    smotGaugeEmb (δ := δ) j₀ (Sum.inl i) = Sum.inl i := by rfl
/-- Evaluation of `smotGaugeEmb` on non-`j₀` `y`-indices. -/
@[simp, grind =] theorem smotGaugeEmb_inr_inl (j₀ : κ) (j : {j : κ // j ≠ j₀}) :
    smotGaugeEmb (ι := ι) (δ := δ) j₀ (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl j.1) := by rfl
/-- Evaluation of `smotGaugeEmb` on `A`-indices. -/
@[simp, grind =] theorem smotGaugeEmb_inr_inr (j₀ : κ) (p : ι × δ) :
    smotGaugeEmb j₀ (Sum.inr (Sum.inr p)) = Sum.inr (Sum.inr p) := by rfl

/-- Injectivity of `smotGaugeEmb j₀`. -/
theorem smotGaugeEmb_injective (j₀ : κ) :
    Function.Injective (smotGaugeEmb (ι := ι) (δ := δ) j₀) := by
  rintro (i₁ | ⟨j₁, _⟩ | p₁) (i₂ | ⟨j₂, _⟩ | p₂) h <;> cases h <;> rfl

/-- Extend a gauge-fixed vector `v : SmotConsNoY₀ ι κ δ j₀ → ℝ` by `0` at `y_{j₀}`. -/
def smotExtendFromGauge [DecidableEq κ] (j₀ : κ) (v : SmotConsNoY₀ ι κ δ j₀ → ℝ) :
    SmotCons ι κ δ → ℝ
  | Sum.inl i => v (Sum.inl i)
  | Sum.inr (Sum.inl j) => if h : j = j₀ then 0 else v (Sum.inr (Sum.inl ⟨j, h⟩))
  | Sum.inr (Sum.inr p) => v (Sum.inr (Sum.inr p))
/-- Definitional unfolding of `smotExtendFromGauge`. -/
theorem smotExtendFromGauge_def [DecidableEq κ] (j₀ : κ) (v : SmotConsNoY₀ ι κ δ j₀ → ℝ) :
    smotExtendFromGauge j₀ v = fun
      | Sum.inl i => v (Sum.inl i)
      | Sum.inr (Sum.inl j) => if h : j = j₀ then 0 else v (Sum.inr (Sum.inl ⟨j, h⟩))
      | Sum.inr (Sum.inr p) => v (Sum.inr (Sum.inr p)) := by rfl
/-- `smotExtendFromGauge j₀ v` vanishes at `y_{j₀}`. -/
@[simp, grind =] theorem smotExtendFromGauge_y₀ [DecidableEq κ] (j₀ : κ)
    (v : SmotConsNoY₀ ι κ δ j₀ → ℝ) :
    smotExtendFromGauge j₀ v (Sum.inr (Sum.inl j₀)) = 0 := by rw [smotExtendFromGauge_def]; simp
/-- `smotExtendFromGauge j₀ v` recovers `v` along `smotGaugeEmb j₀`. -/
@[simp, grind =] theorem smotExtendFromGauge_smotGaugeEmb [DecidableEq κ] (j₀ : κ)
    (v : SmotConsNoY₀ ι κ δ j₀ → ℝ) (g : SmotConsNoY₀ ι κ δ j₀) :
    smotExtendFromGauge j₀ v (smotGaugeEmb j₀ g) = v g := by
  rw [smotExtendFromGauge_def]; rcases g with i | ⟨j, hj⟩ | p <;> first | rfl | simp [hj]

/-- Gauge-fixed constraint matrix removing the `y_{j₀}` row from `smotConstraintMatrix V`. -/
noncomputable def smotGaugeConstraintMatrix (V : Matrix κ δ ℝ) (j₀ : κ) :
    Matrix (SmotConsNoY₀ ι κ δ j₀) (SmotVar ι κ δ) ℝ :=
  (smotConstraintMatrix V).submatrix (smotGaugeEmb j₀) id
/-- Definitional unfolding of `smotGaugeConstraintMatrix`. -/
theorem smotGaugeConstraintMatrix_def (V : Matrix κ δ ℝ) (j₀ : κ) :
    smotGaugeConstraintMatrix (ι := ι) V j₀ =
      (smotConstraintMatrix V).submatrix (smotGaugeEmb j₀) id := by rfl
/-- Entrywise evaluation of `smotGaugeConstraintMatrix`. -/
@[simp, grind =] theorem smotGaugeConstraintMatrix_apply (V : Matrix κ δ ℝ) (j₀ : κ)
    (g : SmotConsNoY₀ ι κ δ j₀) (v : SmotVar ι κ δ) :
    smotGaugeConstraintMatrix V j₀ g v = smotConstraintMatrix V (smotGaugeEmb j₀ g) v := by
  rw [smotGaugeConstraintMatrix_def, Matrix.submatrix_apply, id_eq]

/-- Gauge-fixed SMOT dual Hessian removing the `y_{j₀}` row and column from `smotDualHessian`. -/
noncomputable def smotGaugeHessian [Fintype ι] [Fintype κ] [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    Matrix (SmotConsNoY₀ ι κ δ j₀) (SmotConsNoY₀ ι κ δ j₀) ℝ :=
  (smotDualHessian C V η x y A).submatrix (smotGaugeEmb j₀) (smotGaugeEmb j₀)
/-- Definitional unfolding of `smotGaugeHessian`. -/
theorem smotGaugeHessian_def [Fintype ι] [Fintype κ] [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotGaugeHessian C V η j₀ x y A =
      (smotDualHessian C V η x y A).submatrix (smotGaugeEmb j₀) (smotGaugeEmb j₀) := by rfl
/-- Entrywise evaluation of `smotGaugeHessian`. -/
@[simp, grind =] theorem smotGaugeHessian_apply [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (g₁ g₂ : SmotConsNoY₀ ι κ δ j₀) :
    smotGaugeHessian C V η j₀ x y A g₁ g₂ =
      smotDualHessian C V η x y A (smotGaugeEmb j₀ g₁) (smotGaugeEmb j₀ g₂) := by
  rw [smotGaugeHessian_def, Matrix.submatrix_apply]

private lemma sum_smotCons_eq_y₀_add_gauge [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq κ]
    (j₀ : κ) (f : SmotCons ι κ δ → ℝ) :
    ∑ row : SmotCons ι κ δ, f row =
      f (Sum.inr (Sum.inl j₀)) + ∑ g : SmotConsNoY₀ ι κ δ j₀, f (smotGaugeEmb j₀ g) := by
  have hκ : ∑ j : κ, f (Sum.inr (Sum.inl j)) =
      f (Sum.inr (Sum.inl j₀)) + ∑ j : {j : κ // j ≠ j₀}, f (Sum.inr (Sum.inl j.1)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : κ ↦ f (Sum.inr (Sum.inl j)))
        (Finset.mem_univ j₀),
      Finset.sum_subtype (p := fun j ↦ j ≠ j₀) (Finset.univ.erase j₀)
        (fun j ↦ by simp [Finset.mem_erase])]
  simp only [Fintype.sum_sum_type, smotGaugeEmb_inl, smotGaugeEmb_inr_inl,
    smotGaugeEmb_inr_inr, hκ]; ring

private lemma smotGaugeConstraintMatrix_transpose_mulVec [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] (V : Matrix κ δ ℝ) (j₀ : κ) (g : SmotConsNoY₀ ι κ δ j₀ → ℝ) :
    (smotGaugeConstraintMatrix (ι := ι) V j₀)ᵀ *ᵥ g =
      (smotConstraintMatrix (ι := ι) V)ᵀ *ᵥ smotExtendFromGauge j₀ g := by
  ext col
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_smotCons_eq_y₀_add_gauge j₀]
  simp only [Matrix.transpose_apply, smotGaugeConstraintMatrix_apply, smotExtendFromGauge_y₀,
    mul_zero, zero_add, smotExtendFromGauge_smotGaugeEmb]

/-- **Full Column Rank of `(smotGaugeConstraintMatrix V j₀)ᵀ`** whenever `[Nonempty ι]`. -/
theorem injective_vecMul_smotGaugeConstraintMatrix [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [Nonempty ι] (V : Matrix κ δ ℝ) (j₀ : κ) :
    Function.Injective (smotGaugeConstraintMatrix (ι := ι) V j₀).vecMul := by
  let i₀ : ι := Classical.arbitrary ι; intro g₁ g₂ h
  have hcol : ∀ col : SmotVar ι κ δ,
      ((smotConstraintMatrix V)ᵀ *ᵥ smotExtendFromGauge j₀ g₁) col =
        ((smotConstraintMatrix V)ᵀ *ᵥ smotExtendFromGauge j₀ g₂) col := fun col ↦ by
    rw [← smotGaugeConstraintMatrix_transpose_mulVec, ← smotGaugeConstraintMatrix_transpose_mulVec]
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      mul_comm] using congrFun h col
  have hA (i : ι) (k : δ) : g₁ (Sum.inr (Sum.inr (i, k))) = g₂ (Sum.inr (Sum.inr (i, k))) := by
    have hv := hcol (Sum.inr (i, k))
    simp only [smotConstraintMatrix_transpose_mulVec_apply, smotExtendFromGauge_def] at hv; linarith
  have hx (i : ι) : g₁ (Sum.inl i) = g₂ (Sum.inl i) := by
    have hv := hcol (Sum.inl (i, j₀))
    simp only [smotConstraintMatrix_transpose_mulVec_apply, smotExtendFromGauge_def, ↓reduceDIte,
      add_zero] at hv
    have hs : ∑ k, g₁ (Sum.inr (Sum.inr (i, k))) * V j₀ k =
        ∑ k, g₂ (Sum.inr (Sum.inr (i, k))) * V j₀ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hA i k]
    linarith
  have hy (j : {j : κ // j ≠ j₀}) : g₁ (Sum.inr (Sum.inl j)) = g₂ (Sum.inr (Sum.inl j)) := by
    have hv := hcol (Sum.inl (i₀, j.1))
    simp only [smotConstraintMatrix_transpose_mulVec_apply, smotExtendFromGauge_def] at hv
    split_ifs at hv with h'
    · exact absurd h' j.2
    · have hs : ∑ k, g₁ (Sum.inr (Sum.inr (i₀, k))) * V j.1 k =
          ∑ k, g₂ (Sum.inr (Sum.inr (i₀, k))) * V j.1 k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hA i₀ k]
      rw [Subtype.eta j h'] at hv; linarith [hx i₀]
  ext g; rcases g with i | j | ⟨i, k⟩; exacts [hx i, hy j, hA i k]

/-- **Strict Negative Definiteness of `smotGaugeHessian`** when `[Nonempty ι]` and `0 < η`. -/
theorem posDef_neg_smotGaugeHessian [Fintype ι] [Fintype κ] [Fintype δ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ) (x : ι → ℝ)
    (y : κ → ℝ) (A : Matrix ι δ ℝ) : (-smotGaugeHessian C V η j₀ x y A).PosDef := by
  classical
  let g := LinearProgramming.entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η
    (packSmotDual (x, y, A))
  have hdiag : (Matrix.diagonal fun v : SmotVar ι κ δ ↦ η * g v).PosDef :=
    Matrix.PosDef.diagonal fun v ↦ mul_pos hη (LinearProgramming.entropicLpGibbs_pos _ _ _ _ v)
  have heq : -smotGaugeHessian C V η j₀ x y A =
      smotGaugeConstraintMatrix V j₀ * Matrix.diagonal (fun v ↦ η * g v) *
        (smotGaugeConstraintMatrix V j₀)ᴴ := by
    ext g₁ g₂
    simp only [Matrix.neg_apply, smotGaugeHessian_apply, smotDualHessian_apply, neg_neg,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, star_trivial,
      smotGaugeConstraintMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]; exact hdiag.mul_mul_conjTranspose_same (injective_vecMul_smotGaugeConstraintMatrix V j₀)

/-- **Invertibility of `smotGaugeHessian`** when `[Nonempty ι]` and `0 < η`. -/
theorem isUnit_smotGaugeHessian [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    IsUnit (smotGaugeHessian C V η j₀ x y A) := by
  rw [← neg_neg (smotGaugeHessian C V η j₀ x y A)]
  exact (posDef_neg_smotGaugeHessian C V hη j₀ x y A).isUnit.neg

/-- **Full Unreduced SMOT Newton System Extension** (`[Nonempty ι]`, `0 < η`, `∑ r = ∑ c`). -/
theorem exists_smotDualHessian_mulVec_eq_neg_grad [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hmass : ∑ i, r i = ∑ j, c j) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    let grad := packSmotDual (smotDualGrad C V W r c η x y A)
    let Δz₀ := (smotGaugeHessian C V η j₀ x y A)⁻¹ *ᵥ (-(grad ∘ smotGaugeEmb j₀))
    smotDualHessian C V η x y A *ᵥ smotExtendFromGauge j₀ Δz₀ = -grad := by
  intro grad Δz₀; let H := smotDualHessian C V η x y A
  have hunit := isUnit_smotGaugeHessian C V hη j₀ x y A
  have hgauge (g : SmotConsNoY₀ ι κ δ j₀) :
      (H *ᵥ smotExtendFromGauge j₀ Δz₀) (smotGaugeEmb j₀ g) = (-grad) (smotGaugeEmb j₀ g) := by
    have hmul : (H *ᵥ smotExtendFromGauge j₀ Δz₀) (smotGaugeEmb j₀ g) =
        (smotGaugeHessian C V η j₀ x y A *ᵥ Δz₀) g := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_smotCons_eq_y₀_add_gauge j₀]
      simp [smotExtendFromGauge_y₀, smotExtendFromGauge_smotGaugeEmb, smotGaugeHessian_apply, H]
    rw [hmul, show smotGaugeHessian C V η j₀ x y A *ᵥ Δz₀ = -(grad ∘ smotGaugeEmb j₀) by
      dsimp only [Δz₀]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]]
    rfl
  have hdot_lhs : packSmotDual smotShiftNullVec ⬝ᵥ (H *ᵥ smotExtendFromGauge j₀ Δz₀) = 0 := by
    rw [show packSmotDual smotShiftNullVec ⬝ᵥ (H *ᵥ smotExtendFromGauge j₀ Δz₀) =
        (Hᵀ *ᵥ packSmotDual smotShiftNullVec) ⬝ᵥ smotExtendFromGauge j₀ Δz₀ by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      (smotDualHessian_symmetric C V η x y A).eq, smotDualHessian_mulVec_shiftNullVec,
      zero_dotProduct]
  have hdot_rhs : packSmotDual smotShiftNullVec ⬝ᵥ (-grad) = 0 := by
    rw [dotProduct_neg, dotProduct_shiftNullVec_smotDualGrad, hmass, sub_self, neg_zero]
  have hy₀ : (H *ᵥ smotExtendFromGauge j₀ Δz₀) (Sum.inr (Sum.inl j₀)) =
      (-grad) (Sum.inr (Sum.inl j₀)) := by
    have heq := hdot_lhs.trans hdot_rhs.symm
    rw [dotProduct, dotProduct, sum_smotCons_eq_y₀_add_gauge j₀,
      sum_smotCons_eq_y₀_add_gauge j₀] at heq
    have hsum_eq : ∑ g : SmotConsNoY₀ ι κ δ j₀,
          packSmotDual smotShiftNullVec (smotGaugeEmb j₀ g) *
            (H *ᵥ smotExtendFromGauge j₀ Δz₀) (smotGaugeEmb j₀ g) =
        ∑ g : SmotConsNoY₀ ι κ δ j₀,
          packSmotDual smotShiftNullVec (smotGaugeEmb j₀ g) * (-grad) (smotGaugeEmb j₀ g) :=
      Finset.sum_congr rfl fun g _ ↦ by rw [hgauge g]
    simp only [packSmotDual_inr_inl, smotShiftNullVec_snd_fst_apply, neg_one_mul] at heq; linarith
  ext row; rcases row with i | j | p
  · exact hgauge (Sum.inl i)
  · by_cases hj : j = j₀
    · subst hj; exact hy₀
    · exact hgauge (Sum.inr (Sum.inl ⟨j, hj⟩))
  · exact hgauge (Sum.inr (Sum.inr p))
end GaugeKernelAndInvertibility

/-! ### 3. SMOT Hessian Sparsification (`Sparisfy(∇²g, ρ)`) and Quadratic-Form Domination -/
section SmotHessianSparsification

/-- Entrywise dichotomy: every entry of `sparsifyPlan P ρ` is either `P i j` or `0`. -/
theorem sparsifyPlan_apply_eq_or_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℝ) (ρ : ℝ) (i : m) (j : n) :
    sparsifyPlan P ρ i j = P i j ∨ sparsifyPlan P ρ i j = 0 := by
  rw [sparsifyPlan_def, sparsifyTopK_def]; dsimp only [Matrix.of_apply]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)

/-- SMOT Hessian sparsification `Sparisfy(∇²g, ρ)` (Section 5 line 556) replacing
`P = smotGibbsPlan C V η x y A` with `sparsifyPlan P ρ` in `(y, x)`, `(x, y)`, `(y, A)`,
and `(A, y)`. -/
noncomputable def sparsifySmotHessian (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ)
    (ρ : ℝ) : Matrix (SmotCons ι κ δ) (SmotCons ι κ δ) ℝ :=
  let Ps := sparsifyPlan (smotGibbsPlan C V η x y A) ρ
  Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
    | Sum.inr (Sum.inl j), Sum.inl i => -(η * Ps i j)
    | Sum.inl i, Sum.inr (Sum.inl j) => -(η * Ps i j)
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (i, k)) => -(η * V j k * Ps i j)
    | Sum.inr (Sum.inr (i, k)), Sum.inr (Sum.inl j) => -(η * V j k * Ps i j)
    | r₁, r₂ => smotDualHessian C V η x y A r₁ r₂
/-- Definitional unfolding of `sparsifySmotHessian`. -/
theorem sparsifySmotHessian_def (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (ρ : ℝ) :
    sparsifySmotHessian C V η x y A ρ =
      let Ps := sparsifyPlan (smotGibbsPlan C V η x y A) ρ
      Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
        | Sum.inr (Sum.inl j), Sum.inl i => -(η * Ps i j)
        | Sum.inl i, Sum.inr (Sum.inl j) => -(η * Ps i j)
        | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (i, k)) => -(η * V j k * Ps i j)
        | Sum.inr (Sum.inr (i, k)), Sum.inr (Sum.inl j) => -(η * V j k * Ps i j)
        | r₁, r₂ => smotDualHessian C V η x y A r₁ r₂ := by rfl

section SparsifyProps
variable (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (ρ : ℝ)

/-- `(y, x)` cross-block of `sparsifySmotHessian`: `-η * P_sparseᵀ`. -/
theorem sparsifySmotHessian_yx_apply (j : κ) (i : ι) :
    sparsifySmotHessian C V η x y A ρ (Sum.inr (Sum.inl j)) (Sum.inl i) =
      -(η * sparsifyPlan (smotGibbsPlan C V η x y A) ρ i j) := by
  rw [sparsifySmotHessian_def]; rfl
/-- `(x, y)` cross-block of `sparsifySmotHessian`: `-η * P_sparse`. -/
theorem sparsifySmotHessian_xy_apply (i : ι) (j : κ) :
    sparsifySmotHessian C V η x y A ρ (Sum.inl i) (Sum.inr (Sum.inl j)) =
      -(η * sparsifyPlan (smotGibbsPlan C V η x y A) ρ i j) := by
  rw [sparsifySmotHessian_def]; rfl
/-- `(y, A)` cross-block of `sparsifySmotHessian`: `-η * diag(v_k) P_sparseᵀ`. -/
theorem sparsifySmotHessian_yA_apply (j : κ) (i : ι) (k : δ) :
    sparsifySmotHessian C V η x y A ρ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (i, k))) =
      -(η * V j k * sparsifyPlan (smotGibbsPlan C V η x y A) ρ i j) := by
  rw [sparsifySmotHessian_def]; rfl
/-- `(A, y)` cross-block of `sparsifySmotHessian`. -/
theorem sparsifySmotHessian_Ay_apply (i : ι) (k : δ) (j : κ) :
    sparsifySmotHessian C V η x y A ρ (Sum.inr (Sum.inr (i, k))) (Sum.inr (Sum.inl j)) =
      -(η * V j k * sparsifyPlan (smotGibbsPlan C V η x y A) ρ i j) := by
  rw [sparsifySmotHessian_def]; rfl
/-- `(y, y)` diagonal block of `sparsifySmotHessian` coincides with `smotDualHessian`. -/
theorem sparsifySmotHessian_yy_apply [DecidableEq κ] (j j' : κ) :
    sparsifySmotHessian C V η x y A ρ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) =
      if j = j' then -(η * ∑ i, smotGibbsPlan C V η x y A i j) else 0 := by
  rw [sparsifySmotHessian_def]; exact smotDualHessian_yy_apply C V η x y A j j'

/-- The `SmotHCons` principal submatrix of `sparsifySmotHessian` equals `smotDualHessianH`. -/
theorem sparsifySmotHessian_submatrix_H :
    (sparsifySmotHessian C V η x y A ρ).submatrix
        (fun h ↦ smotConsEquivH.symm (Sum.inl h)) (fun h ↦ smotConsEquivH.symm (Sum.inl h)) =
      smotDualHessianH C V η x y A := by
  rw [smotDualHessianH_eq_smotDualHessian_submatrix]; ext h₁ h₂
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  rcases h₁ with i₁ | ⟨i₁, k₁⟩ <;> rcases h₂ with i₂ | ⟨i₂, k₂⟩ <;>
    simp only [smotConsEquivH_symm_inl_inl, smotConsEquivH_symm_inl_inr,
      sparsifySmotHessian_def, Matrix.of_apply]

/-- Symmetry (`Matrix.IsSymm`) of `sparsifySmotHessian`. -/
theorem sparsifySmotHessian_symmetric : (sparsifySmotHessian C V η x y A ρ).IsSymm := by
  ext r₁ r₂; rw [Matrix.transpose_apply]
  have hsym := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁)
    (smotDualHessian_symmetric C V η x y A).eq
  rw [Matrix.transpose_apply] at hsym
  rcases r₁ with i₁ | j₁ | ⟨i₁, k₁⟩ <;> rcases r₂ with i₂ | j₂ | ⟨i₂, k₂⟩ <;>
    simp only [sparsifySmotHessian_def, Matrix.of_apply] <;> exact hsym.symm

/-- **Nonzero Bound for `sparsifySmotHessian`**:
`nnz(Sparisfy(∇²g, ρ)) ≤ (1 + 2d + d²)n + |κ| + 2(1 + d) * (sparsifyPlan P ρ).nnz`. -/
theorem sparsifySmotHessian_nnz_le :
    (sparsifySmotHessian C V η x y A ρ).nnz ≤
      (1 + 2 * Fintype.card δ + Fintype.card δ ^ 2) * Fintype.card ι + Fintype.card κ +
        2 * (1 + Fintype.card δ) * (sparsifyPlan (smotGibbsPlan C V η x y A) ρ).nnz := by
  classical
  let P := smotGibbsPlan C V η x y A; let Ps := sparsifyPlan P ρ
  let SP : Finset (ι × κ) := Finset.univ.filter fun p : ι × κ ↦ Ps p.1 p.2 ≠ 0
  have hSP_card : SP.card = Ps.nnz := by
    rw [Matrix.nnz_def, ← Set.ncard_coe_finset]
    exact congrArg Set.ncard (by ext ⟨i, j⟩; simp [SP, Matrix.mem_supportPattern_iff])
  let embH : SmotHCons ι δ → SmotCons ι κ δ := fun h ↦ smotConsEquivH.symm (Sum.inl h)
  let cross (p : ι × κ) : Finset (SmotCons ι κ δ × SmotCons ι κ δ) :=
    {(Sum.inr (Sum.inl p.2), Sum.inl p.1)} ∪ {(Sum.inl p.1, Sum.inr (Sum.inl p.2))} ∪
      Finset.univ.image (fun k : δ ↦ (Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr (p.1, k)))) ∪
      Finset.univ.image (fun k : δ ↦ (Sum.inr (Sum.inr (p.1, k)), Sum.inr (Sum.inl p.2)))
  let covH := (hessianHSupportCover ι δ).image (Prod.map embH embH)
  let covY : Finset (SmotCons ι κ δ × SmotCons ι κ δ) :=
    Finset.univ.image fun j : κ ↦ (Sum.inr (Sum.inl j), Sum.inr (Sum.inl j))
  let cov := covH ∪ covY ∪ SP.biUnion cross
  have hsub : (sparsifySmotHessian C V η x y A ρ).supportPattern ⊆ (cov : Set _) := by
    rintro ⟨r₁, r₂⟩ hr; rw [Matrix.mem_supportPattern_iff] at hr
    have hPs {i : ι} {j : κ} (h0 : -(η * Ps i j) ≠ 0) : (i, j) ∈ SP :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ h0 (by rw [h, mul_zero, neg_zero])⟩
    have hPsV {i : ι} {j : κ} {k : δ} (h0 : -(η * V j k * Ps i j) ≠ 0) : (i, j) ∈ SP :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ h0 (by rw [h, mul_zero, neg_zero])⟩
    simp only [Finset.mem_coe, cov, Finset.mem_union]
    rcases h1 : smotConsEquivH r₁ with h₁ | j₁ <;> rcases h2 : smotConsEquivH r₂ with h₂ | j₂
    · have hr₁ : r₁ = embH h₁ := by dsimp only [embH]; rw [← h1, smotConsEquivH.symm_apply_apply]
      have hr₂ : r₂ = embH h₂ := by dsimp only [embH]; rw [← h2, smotConsEquivH.symm_apply_apply]
      subst hr₁ hr₂
      have hh : (smotDualHessianH C V η x y A) h₁ h₂ ≠ 0 := by
        rwa [← sparsifySmotHessian_submatrix_H C V η x y A ρ, Matrix.submatrix_apply]
      exact Or.inl <| Or.inl <| Finset.mem_image.mpr ⟨(h₁, h₂),
        supportPattern_smotDualHessianH_subset C V η x y A
          ((Matrix.mem_supportPattern_iff ..).mpr hh), rfl⟩
    · have hr₁ : r₁ = embH h₁ := by dsimp only [embH]; rw [← h1, smotConsEquivH.symm_apply_apply]
      have hr₂ : r₂ = Sum.inr (Sum.inl j₂) := by simpa using congrArg smotConsEquivH.symm h2
      subst hr₁ hr₂; rcases h₁ with i | ⟨i, k⟩
      · simp only [embH, smotConsEquivH_symm_inl_inl, sparsifySmotHessian_xy_apply] at hr ⊢
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₂), hPs hr, by simp [cross]⟩)
      · simp only [embH, smotConsEquivH_symm_inl_inr, sparsifySmotHessian_Ay_apply] at hr ⊢
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₂), hPsV hr, by simp [cross]⟩)
    · have hr₁ : r₁ = Sum.inr (Sum.inl j₁) := by simpa using congrArg smotConsEquivH.symm h1
      have hr₂ : r₂ = embH h₂ := by dsimp only [embH]; rw [← h2, smotConsEquivH.symm_apply_apply]
      subst hr₁ hr₂; rcases h₂ with i | ⟨i, k⟩
      · simp only [embH, smotConsEquivH_symm_inl_inl, sparsifySmotHessian_yx_apply] at hr ⊢
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₁), hPs hr, by simp [cross]⟩)
      · simp only [embH, smotConsEquivH_symm_inl_inr, sparsifySmotHessian_yA_apply] at hr ⊢
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₁), hPsV hr, by simp [cross]⟩)
    · have hr₁ : r₁ = Sum.inr (Sum.inl j₁) := by simpa using congrArg smotConsEquivH.symm h1
      have hr₂ : r₂ = Sum.inr (Sum.inl j₂) := by simpa using congrArg smotConsEquivH.symm h2
      subst hr₁ hr₂; rw [sparsifySmotHessian_yy_apply] at hr
      obtain rfl := smot_eq_of_ite_ne_zero hr
      exact Or.inl <| Or.inr <| Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩
  have hcross (p : ι × κ) : (cross p).card ≤ 2 * (1 + Fintype.card δ) :=
    ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_singleton _).le
        (Finset.card_singleton _).le)) (smot_card_image_univ_le _)))
      (smot_card_image_univ_le _))).trans_eq (by omega)
  rw [Matrix.nnz_def]
  have hcov : cov.card ≤ covH.card + covY.card + (SP.biUnion cross).card := by
    dsimp only [cov]
    linarith [Finset.card_union_le (covH ∪ covY) (SP.biUnion cross), Finset.card_union_le covH covY]
  have hH : covH.card ≤ (1 + 2 * Fintype.card δ + Fintype.card δ ^ 2) * Fintype.card ι :=
    Finset.card_image_le.trans (hessianHSupportCover_card_le ι δ)
  have hY : covY.card ≤ Fintype.card κ := smot_card_image_univ_le _
  have hC : (SP.biUnion cross).card ≤ 2 * (1 + Fintype.card δ) * Ps.nnz := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun p _ ↦ hcross p).trans_eq ?_)
    simp only [Finset.sum_const, smul_eq_mul, hSP_card]; ring
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_coe_finset _).trans_le (by linarith))

/-- **Sparsity Density Bound for `sparsifySmotHessian`**. -/
theorem sparsifySmotHessian_sparsity_le [Nonempty ι] [Nonempty κ] :
    let n : ℕ := Fintype.card ι; let m : ℕ := Fintype.card κ; let d : ℕ := Fintype.card δ
    let P := smotGibbsPlan C V η x y A
    matrixSparsity (sparsifySmotHessian C V η x y A ρ) ≤
      ((1 + 2 * (d : ℝ) + (d : ℝ) ^ 2) * (n : ℝ) + (m : ℝ) +
        2 * (1 + (d : ℝ)) * ((sparsifyPlan P ρ).nnz : ℝ)) /
          (((n : ℝ) + (m : ℝ) + (n : ℝ) * (d : ℝ)) ^ 2) := by
  intro n m d P
  have hcard : Fintype.card (SmotCons ι κ δ) = n + m + n * d := by
    change Fintype.card (ι ⊕ κ ⊕ (ι × δ)) = n + m + n * d
    simp only [Fintype.card_sum, Fintype.card_prod, n, m, d]; ring
  rw [matrixSparsity_def, hcard]; push_cast; rw [← sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast sparsifySmotHessian_nnz_le C V η x y A ρ

omit C V η x y A ρ in
private lemma sum_smotCons_offDiag_H_y {F : SmotCons ι κ δ → SmotCons ι κ δ → ℝ}
    (hsym : ∀ r₁ r₂, F r₁ r₂ = F r₂ r₁)
    (hHH : ∀ h₁ h₂ : SmotHCons ι δ,
      F (smotConsEquivH.symm (Sum.inl h₁)) (smotConsEquivH.symm (Sum.inl h₂)) = 0)
    (hYY : ∀ j₁ j₂ : κ, F (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inl j₂)) = 0) :
    ∑ r₁ : SmotCons ι κ δ, ∑ r₂ : SmotCons ι κ δ, F r₁ r₂ =
      2 * ∑ i : ι, ∑ j : κ, (F (Sum.inl i) (Sum.inr (Sum.inl j)) +
        ∑ k : δ, F (Sum.inr (Sum.inr (i, k))) (Sum.inr (Sum.inl j))) := by
  have hsplit (f : SmotCons ι κ δ → ℝ) : ∑ row : SmotCons ι κ δ, f row =
      (∑ h : SmotHCons ι δ, f (smotConsEquivH.symm (Sum.inl h))) +
        ∑ j : κ, f (Sum.inr (Sum.inl j)) := by
    rw [Fintype.sum_equiv smotConsEquivH _ (fun p ↦ f (smotConsEquivH.symm p)) (fun _ ↦ by simp),
      Fintype.sum_sum_type]; simp only [smotConsEquivH_symm_inr]
  simp_rw [hsplit]
  have hHy : ∑ h : SmotHCons ι δ, ∑ j : κ,
      F (smotConsEquivH.symm (Sum.inl h)) (Sum.inr (Sum.inl j)) =
      ∑ i : ι, ∑ j : κ, (F (Sum.inl i) (Sum.inr (Sum.inl j)) +
        ∑ k : δ, F (Sum.inr (Sum.inr (i, k))) (Sum.inr (Sum.inl j))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [smotConsEquivH_symm_inl_inl, smotConsEquivH_symm_inl_inr, Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have hyH : ∑ j : κ, ∑ h : SmotHCons ι δ,
      F (Sum.inr (Sum.inl j)) (smotConsEquivH.symm (Sum.inl h)) =
      ∑ h : SmotHCons ι δ, ∑ j : κ, F (smotConsEquivH.symm (Sum.inl h)) (Sum.inr (Sum.inl j)) := by
    rw [Finset.sum_comm]; simp_rw [hsym (Sum.inr (Sum.inl _))]
  simp only [Finset.sum_add_distrib, hHH, hYY, Finset.sum_const_zero, zero_add, add_zero, hyH, hHy]
  ring

/-- **Exact `ℓ₁` SMOT Hessian Approximation Reduction** (Section 5 lines 512–514, 556):
`‖∇² g - Sparisfy(∇² g, ρ)‖₁ = 2 |η| ∑_{i,j} (1 + ∑_k |V_{jk}|) |(P - P_sparse)_{ij}|`. -/
theorem matrixL1Norm_smotDualHessian_sub_sparsifySmotHessian :
    matrixL1Norm (smotDualHessian C V η x y A - sparsifySmotHessian C V η x y A ρ) =
      2 * |η| * ∑ i : ι, ∑ j : κ, (1 + ∑ k : δ, |V j k|) *
        |(smotGibbsPlan C V η x y A - sparsifyPlan (smotGibbsPlan C V η x y A) ρ) i j| := by
  let P := smotGibbsPlan C V η x y A; let Ps := sparsifyPlan P ρ
  let D := smotDualHessian C V η x y A - sparsifySmotHessian C V η x y A ρ
  rw [matrixL1Norm_def, sum_smotCons_offDiag_H_y
    (fun r₁ r₂ ↦ by
      have h1 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁)
        (smotDualHessian_symmetric C V η x y A).eq
      have h2 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁)
        (sparsifySmotHessian_symmetric C V η x y A ρ).eq
      rw [Matrix.transpose_apply] at h1 h2; simp only [Matrix.sub_apply, h1, h2])
    (fun h₁ h₂ ↦ by
      have heq := congrArg (fun M : Matrix _ _ ℝ ↦ M h₁ h₂)
        (sparsifySmotHessian_submatrix_H C V η x y A ρ)
      rw [Matrix.submatrix_apply, smotDualHessianH_eq_smotDualHessian_submatrix,
        Matrix.submatrix_apply] at heq; simp [Matrix.sub_apply, heq])
    (fun _ _ ↦ by simp [Matrix.sub_apply, sparsifySmotHessian_def]), mul_assoc]
  refine congrArg (2 * ·) ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hxy : |D (Sum.inl i) (Sum.inr (Sum.inl j))| = |η| * |(P - Ps) i j| := by
    simp only [D, Matrix.sub_apply, smotDualHessian_xy_apply, sparsifySmotHessian_xy_apply, P, Ps]
    rw [show -(η * P i j) - -(η * Ps i j) = (-η) * (P i j - Ps i j) by ring, abs_mul, abs_neg]
  have hAy (k : δ) : |D (Sum.inr (Sum.inr (i, k))) (Sum.inr (Sum.inl j))| =
      |η| * |V j k| * |(P - Ps) i j| := by
    simp only [D, Matrix.sub_apply, smotDualHessian_Ay_apply, sparsifySmotHessian_Ay_apply, P, Ps]
    rw [show -(η * V j k * P i j) - -(η * V j k * Ps i j) = (-η) * V j k * (P i j - Ps i j) by
      ring, abs_mul, abs_mul, abs_neg]
  change |D (Sum.inl i) (Sum.inr (Sum.inl j))| +
    ∑ k : δ, |D (Sum.inr (Sum.inr (i, k))) (Sum.inr (Sum.inl j))| = _
  simp_rw [hxy, hAy, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- **Upper Bound on `‖∇² g - Sparisfy(∇² g, ρ)‖₁` via `‖V‖_∞` and `‖P - P_sparse‖₁`**. -/
theorem matrixL1Norm_smotDualHessian_sub_sparsifySmotHessian_le :
    matrixL1Norm (smotDualHessian C V η x y A - sparsifySmotHessian C V η x y A ρ) ≤
      2 * |η| * (1 + (Fintype.card δ : ℝ) * matrixLInfNorm V) *
        matrixL1Norm (smotGibbsPlan C V η x y A -
          sparsifyPlan (smotGibbsPlan C V η x y A) ρ) := by
  have hVnn := matrixLInfNorm_nonneg V
  rw [matrixL1Norm_smotDualHessian_sub_sparsifySmotHessian, matrixL1Norm_def, mul_assoc (2 * |η|)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hV : ∑ k : δ, |V j k| ≤ (Fintype.card δ : ℝ) * matrixLInfNorm V :=
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ abs_apply_le_matrixLInfNorm V j k).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul])
  linarith

private lemma smotDualHessian_neg_quadForm (v : SmotCons ι κ δ → ℝ) :
    v ⬝ᵥ (-smotDualHessian C V η x y A) *ᵥ v =
      η * ((∑ i : ι, ∑ j : κ, smotGibbsPlan C V η x y A i j *
          ((v (Sum.inl i) + ∑ k : δ, v (Sum.inr (Sum.inr (i, k))) * V j k) +
            v (Sum.inr (Sum.inl j))) ^ 2) +
        ∑ i : ι, ∑ k : δ, smotGibbsS η A i k * v (Sum.inr (Sum.inr (i, k))) ^ 2) := by
  let g := LinearProgramming.entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η
    (packSmotDual (x, y, A))
  have hgram : v ⬝ᵥ (-smotDualHessian C V η x y A) *ᵥ v =
      η * ∑ col : SmotVar ι κ δ, g col * (((smotConstraintMatrix V)ᵀ *ᵥ v) col) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, smotDualHessian_apply, neg_neg,
      Matrix.transpose_apply, g]
    have lhs : ∑ r₁ : SmotCons ι κ δ, v r₁ * ∑ r₂ : SmotCons ι κ δ,
          (η * ∑ col : SmotVar ι κ δ, smotConstraintMatrix V r₁ col * g col *
            smotConstraintMatrix V r₂ col) * v r₂ =
        ∑ r₁ : SmotCons ι κ δ, ∑ col : SmotVar ι κ δ, η * g col *
          (smotConstraintMatrix V r₁ col * v r₁) *
          (∑ r₂ : SmotCons ι κ δ, smotConstraintMatrix V r₂ col * v r₂) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [lhs, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [hgram]; dsimp only [g]; rw [entropicLpGibbs_smot_eq, sum_smotVar_hess, Fintype.sum_prod_type]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [packSmotVar_inl, smotConstraintMatrix_transpose_mulVec_apply]; ring
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [packSmotVar_inr, smotConstraintMatrix_transpose_mulVec_apply]; ring

private lemma smotHessian_diff_quadForm (v : SmotCons ι κ δ → ℝ) :
    v ⬝ᵥ (sparsifySmotHessian C V η x y A ρ - smotDualHessian C V η x y A) *ᵥ v =
      2 * η * ∑ i : ι, ∑ j : κ,
        (smotGibbsPlan C V η x y A i j - sparsifyPlan (smotGibbsPlan C V η x y A) ρ i j) *
        (v (Sum.inl i) + ∑ k : δ, v (Sum.inr (Sum.inr (i, k))) * V j k) *
        v (Sum.inr (Sum.inl j)) := by
  let E := sparsifySmotHessian C V η x y A ρ - smotDualHessian C V η x y A
  have hexp : v ⬝ᵥ E *ᵥ v =
      ∑ r₁ : SmotCons ι κ δ, ∑ r₂ : SmotCons ι κ δ, v r₁ * E r₁ r₂ * v r₂ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hexp, sum_smotCons_offDiag_H_y
    (fun r₁ r₂ ↦ by
      have h1 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁)
        (sparsifySmotHessian_symmetric C V η x y A ρ).eq
      have h2 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁)
        (smotDualHessian_symmetric C V η x y A).eq
      rw [Matrix.transpose_apply] at h1 h2; simp only [E, Matrix.sub_apply, h1, h2]; ring)
    (fun h₁ h₂ ↦ by
      have heq := congrArg (fun M : Matrix _ _ ℝ ↦ M h₁ h₂)
        (sparsifySmotHessian_submatrix_H C V η x y A ρ)
      rw [Matrix.submatrix_apply, smotDualHessianH_eq_smotDualHessian_submatrix,
        Matrix.submatrix_apply] at heq; simp [E, Matrix.sub_apply, heq])
    (fun _ _ ↦ by simp [E, Matrix.sub_apply, sparsifySmotHessian_def]), mul_assoc]
  refine congrArg (2 * ·) ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [E, Matrix.sub_apply, sparsifySmotHessian_xy_apply, smotDualHessian_xy_apply,
    sparsifySmotHessian_Ay_apply, smotDualHessian_Ay_apply]
  have hsum : ∑ k : δ, v (Sum.inr (Sum.inr (i, k))) *
      (-(η * V j k * sparsifyPlan (smotGibbsPlan C V η x y A) ρ i j) -
        -(η * V j k * smotGibbsPlan C V η x y A i j)) * v (Sum.inr (Sum.inl j)) =
      η * (smotGibbsPlan C V η x y A i j - sparsifyPlan (smotGibbsPlan C V η x y A) ρ i j) *
        (∑ k : δ, v (Sum.inr (Sum.inr (i, k))) * V j k) * v (Sum.inr (Sum.inl j)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring
end SparsifyProps

/-- **Quadratic-Form Domination for `sparsifySmotHessian`**: for `0 ≤ η`, all `ρ : ℝ`, and all
`v`, `1 / 2 * (v ⬝ᵥ (-smotDualHessian ...) *ᵥ v) ≤ v ⬝ᵥ (-sparsifySmotHessian ... ρ) *ᵥ v`. -/
theorem half_quadForm_le_neg_sparsifySmotHessian {η : ℝ} (hη : 0 ≤ η) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) (v : SmotCons ι κ δ → ℝ) :
    1 / 2 * (v ⬝ᵥ (-smotDualHessian C V η x y A) *ᵥ v) ≤
      v ⬝ᵥ (-sparsifySmotHessian C V η x y A ρ) *ᵥ v := by
  have hsplit : -sparsifySmotHessian C V η x y A ρ = (-smotDualHessian C V η x y A) -
      (sparsifySmotHessian C V η x y A ρ - smotDualHessian C V η x y A) := by abel
  rw [hsplit, Matrix.sub_mulVec, dotProduct_sub, smotDualHessian_neg_quadForm,
    smotHessian_diff_quadForm]
  have hf1 : ∀ a b c : ℝ, η * (a + b) - 2 * η * c = η * ((a - 2 * c) + b) := fun _ _ _ ↦ by ring
  have hf2 : ∀ a b : ℝ, 1 / 2 * (η * (a + b)) = η * (1 / 2 * a + 1 / 2 * b) := fun _ _ ↦ by ring
  rw [hf1, hf2]; refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hη
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hPpos : 0 ≤ smotGibbsPlan C V η x y A i j := (smotGibbsPlan_pos C V η x y A i j).le
    let hij := v (Sum.inl i) + ∑ k : δ, v (Sum.inr (Sum.inr (i, k))) * V j k
    let yj := v (Sum.inr (Sum.inl j))
    rcases sparsifyPlan_apply_eq_or_eq_zero (smotGibbsPlan C V η x y A) ρ i j with hkeep | hdrop
    · rw [hkeep, sub_self]; nlinarith [sq_nonneg (hij + yj)]
    · rw [hdrop, sub_zero]
      have hid : smotGibbsPlan C V η x y A i j * (hij + yj) ^ 2 -
          2 * (smotGibbsPlan C V η x y A i j * hij * yj) -
          1 / 2 * (smotGibbsPlan C V η x y A i j * (hij + yj) ^ 2) =
          1 / 2 * smotGibbsPlan C V η x y A i j * (hij - yj) ^ 2 := by ring
      nlinarith [sq_nonneg (hij - yj)]
  · simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hSpos : 0 ≤ smotGibbsS η A i k := (smotGibbsS_pos η A i k).le
    nlinarith [sq_nonneg (v (Sum.inr (Sum.inr (i, k))))]

/-- **Unconditional Negative Semidefiniteness of `sparsifySmotHessian`** for `0 ≤ η`. -/
theorem posSemidef_neg_sparsifySmotHessian {η : ℝ} (hη : 0 ≤ η) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) : (-sparsifySmotHessian C V η x y A ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (sparsifySmotHessian_symmetric C V η x y A ρ).neg) fun v ↦ ?_
  rw [star_trivial]
  have hpsd := (posSemidef_neg_smotDualHessian C V hη x y A).dotProduct_mulVec_nonneg v
  rw [star_trivial] at hpsd; linarith [half_quadForm_le_neg_sparsifySmotHessian C V hη x y A ρ v]

/-- Gauge-fixed sparsified SMOT Hessian removing `y_{j₀}` from `sparsifySmotHessian`. -/
noncomputable def sparsifySmotGaugeHessian (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) : Matrix (SmotConsNoY₀ ι κ δ j₀) (SmotConsNoY₀ ι κ δ j₀) ℝ :=
  (sparsifySmotHessian C V η x y A ρ).submatrix (smotGaugeEmb j₀) (smotGaugeEmb j₀)
/-- Definitional unfolding of `sparsifySmotGaugeHessian`. -/
theorem sparsifySmotGaugeHessian_def (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) : sparsifySmotGaugeHessian C V η j₀ x y A ρ =
      (sparsifySmotHessian C V η x y A ρ).submatrix (smotGaugeEmb j₀) (smotGaugeEmb j₀) := by rfl
/-- Entrywise evaluation of `sparsifySmotGaugeHessian`. -/
@[simp, grind =] theorem sparsifySmotGaugeHessian_apply (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) (g₁ g₂ : SmotConsNoY₀ ι κ δ j₀) :
    sparsifySmotGaugeHessian C V η j₀ x y A ρ g₁ g₂ =
      sparsifySmotHessian C V η x y A ρ (smotGaugeEmb j₀ g₁) (smotGaugeEmb j₀ g₂) := by
  rw [sparsifySmotGaugeHessian_def, Matrix.submatrix_apply]

/-- Symmetry (`Matrix.IsSymm`) of `sparsifySmotGaugeHessian`. -/
theorem sparsifySmotGaugeHessian_symmetric (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) : (sparsifySmotGaugeHessian C V η j₀ x y A ρ).IsSymm := by
  rw [sparsifySmotGaugeHessian_def]
  exact (sparsifySmotHessian_symmetric C V η x y A ρ).submatrix (smotGaugeEmb j₀)

omit C V in
private lemma gauge_submatrix_quadForm [DecidableEq κ]
    (M : Matrix (SmotCons ι κ δ) (SmotCons ι κ δ) ℝ) (j₀ : κ) (w : SmotConsNoY₀ ι κ δ j₀ → ℝ) :
    w ⬝ᵥ -(M.submatrix (smotGaugeEmb j₀) (smotGaugeEmb j₀)) *ᵥ w =
      smotExtendFromGauge j₀ w ⬝ᵥ (-M) *ᵥ smotExtendFromGauge j₀ w := by
  rw [dotProduct, dotProduct, sum_smotCons_eq_y₀_add_gauge j₀]
  simp only [smotExtendFromGauge_y₀, zero_mul, zero_add, smotExtendFromGauge_smotGaugeEmb]
  refine Finset.sum_congr rfl fun g₁ _ ↦ congrArg (w g₁ * ·) ?_
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_smotCons_eq_y₀_add_gauge j₀]
  simp [smotExtendFromGauge_y₀, smotExtendFromGauge_smotGaugeEmb]

/-- **Unconditional Positive Definiteness of `-sparsifySmotGaugeHessian`**: for all `[Nonempty ι]`,
`0 < η`, and ALL thresholds `ρ : ℝ`, `-sparsifySmotGaugeHessian` is strictly positive definite. -/
theorem posDef_neg_sparsifySmotGaugeHessian [Nonempty ι] {η : ℝ} (hη : 0 < η) (j₀ : κ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (ρ : ℝ) :
    (-sparsifySmotGaugeHessian C V η j₀ x y A ρ).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (sparsifySmotGaugeHessian_symmetric C V η j₀ x y A ρ).neg)
    fun w hw ↦ ?_
  rw [star_trivial]
  have hpos := (posDef_neg_smotGaugeHessian C V hη j₀ x y A).dotProduct_mulVec_pos hw
  rw [star_trivial, smotGaugeHessian_def, gauge_submatrix_quadForm] at hpos
  rw [sparsifySmotGaugeHessian_def, gauge_submatrix_quadForm]
  linarith [half_quadForm_le_neg_sparsifySmotHessian C V hη.le x y A ρ (smotExtendFromGauge j₀ w)]

/-- **Unconditional Invertibility of `sparsifySmotGaugeHessian`**: for all `[Nonempty ι]`, `0 < η`,
and ALL thresholds `ρ : ℝ`, `sparsifySmotGaugeHessian` is invertible (`IsUnit`). -/
theorem isUnit_sparsifySmotGaugeHessian [DecidableEq κ] [Nonempty ι] {η : ℝ} (hη : 0 < η)
    (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) : IsUnit (sparsifySmotGaugeHessian C V η j₀ x y A ρ) := by
  rw [← neg_neg (sparsifySmotGaugeHessian C V η j₀ x y A ρ)]
  exact (posDef_neg_sparsifySmotGaugeHessian C V hη j₀ x y A ρ).isUnit.neg
end SmotHessianSparsification

/-! ### 4. Joint Non-Vacuity Witness on `Fin 2` -/
section Witness

/-- **Joint Non-Vacuity Witness on `Fin 2`**: verifies `(smotDualHessianH C V η 0 0 0).nnz ≤ 8`,
`matrixSparsity ≤ 1 / 2`, singular gauge kernel `smotShiftNullVec` (`¬ IsUnit ∇² g`),
invertibility and exact full-Newton extension of `smotGaugeHessian`, and unconditional positive
definiteness and invertibility of `sparsifySmotGaugeHessian` at `ρ = 1 / 2`. -/
theorem smotHessianSparsity_fin_two_witness :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 16 else 1 / 8
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let j₀ : Fin 2 := 0
    (∀ η : ℝ, (smotDualHessianH C V η 0 0 0).nnz ≤ 8 ∧
      matrixSparsity (smotDualHessianH C V η 0 0 0) ≤ 1 / 2 ∧
      smotDualHessian C V η 0 0 0 *ᵥ packSmotDual smotShiftNullVec = 0 ∧
      ¬ IsUnit (smotDualHessian C V η 0 0 0)) ∧
    (∀ {η : ℝ}, 0 < η → IsUnit (smotGaugeHessian C V η j₀ 0 0 0) ∧
      (∃ Δz : SmotCons (Fin 2) (Fin 2) (Fin 1) → ℝ,
        smotDualHessian C V η 0 0 0 *ᵥ Δz = -packSmotDual (smotDualGrad C V W r c η 0 0 0)) ∧
      (-sparsifySmotGaugeHessian C V η j₀ 0 0 0 (1 / 2)).PosDef ∧
      IsUnit (sparsifySmotGaugeHessian C V η j₀ 0 0 0 (1 / 2))) := by
  intro r c V W C j₀
  have hmass : ∑ i : Fin 2, r i = ∑ j : Fin 2, c j := by simp [r, c, Fin.sum_univ_two]
  refine ⟨fun η ↦ ⟨(smotDualHessianH_nnz_le C V η 0 0 0).trans (by decide),
      (smotDualHessianH_sparsity_le C V η 0 0 0).trans_eq (by simp),
      smotDualHessian_mulVec_shiftNullVec C V η 0 0 0,
      not_isUnit_smotDualHessian C V η 0 0 0⟩,
    fun hη ↦ ⟨isUnit_smotGaugeHessian C V hη j₀ 0 0 0,
      ⟨_, exists_smotDualHessian_mulVec_eq_neg_grad C V W hmass hη j₀ 0 0 0⟩,
      posDef_neg_sparsifySmotGaugeHessian C V hη j₀ 0 0 0 (1 / 2),
      isUnit_sparsifySmotGaugeHessian C V hη j₀ 0 0 0 (1 / 2)⟩⟩
end Witness
end Papers.arxiv_2508_17641
end
