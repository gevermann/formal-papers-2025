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

public import Papers.arxiv_2508_17641.DualCalculus

/-!
# Exact Dual Hessian Block Structure and $O(n)$ Sparsity of $\nabla^2_{\mathbf{g}} f$

Formalizes Section 4.2 (`\label{sec: main alg MOT}` exact block formulas of $\nabla^2 f$ and
$\nabla^2_{\mathbf{g}} f$, and the $O(n)$ nonzero bound and $O(1/n)$ sparsity density of
$\nabla^2_{\mathbf{g}} f$) of Tang–Shavlovsky–Rahmanian–Xiao–Ying (`arXiv:2508.17641`,
`main.tex`), under standard Lean axioms in
`namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Full MOT dual Hessian & calculus**: `motDualHessian`, `motDualHessian_symmetric`,
  `hasFDerivAt_motDualGrad`, `posSemidef_neg_motDualHessian`,
  `motDualHessianG_eq_motDualHessian_submatrix`.
- **Exact Hessian block formulas**: block entry identities `motDualHessian_*_apply` and
  `motDualHessianG_*_apply` for all blocks of $\nabla^2 f$ and $\nabla^2_{\mathbf{g}} f$.
- **$O(n)$ sparsity of $\nabla^2_{\mathbf{g}} f$**: `hessianGSupportCover`,
  `hessianGSupportCover_card_le`, `supportPattern_motDualHessianG_subset`,
  `motDualHessianG_nnz_le`, `motDualHessianG_sparsity_le`.

## Source correspondence (`arXiv:2508.17641`, `main.tex`)
- Section 4.2 (lines 388–394) and Section 4.3 (lines 421–426): exact block formulas for
  $\nabla_{\mathbf{x}}\nabla_{\mathbf{a}_k} f$, $\nabla_{\mathbf{x}}\nabla_{\mathbf{b}_k} f$,
  diagonal blocks $\nabla_{\mathbf{a}_k}\nabla_{\mathbf{b}_{k'}} f$,
  $\nabla_{\mathbf{a}_k}\nabla_{\mathbf{a}_{k'}} f$,
  $\nabla_{\mathbf{b}_k}\nabla_{\mathbf{b}_{k'}} f$, dense blocks
  $\nabla_{\mathbf{y}}\nabla_{\mathbf{x}} f = -\eta P^\top$ and
  $\nabla_{\mathbf{y}}\nabla_{\mathbf{a}_k} f = \nabla_{\mathbf{y}}\nabla_{\mathbf{b}_k} f =
  -\eta\,\mathrm{diag}(\mathbf{v}_k) P^\top$, vanishing block $\nabla_{\mathbf{y}}\nabla_u f = 0$,
  and $O(n)$ nonzero count `motDualHessianG_nnz_le`.

## Formalization Notes
None.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Full MOT Dual Hessian & Fréchet Differentiability of `∇f` -/
section FullHessian
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Full Hessian `∇² f(x, y, A, B, u)` of the unconstrained Fang MOT dual as
`LinearProgramming.entropicLpDualHessian (motConstraintMatrix V) (motCost C) η`. -/
noncomputable def motDualHessian (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : Matrix (MotCons ι κ δ) (MotCons ι κ δ) ℝ :=
  LinearProgramming.entropicLpDualHessian (motConstraintMatrix V) (motCost C) η
    (packMotDual (x, y, A, B, u))

theorem motDualHessian_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : motDualHessian C V η x y A B u =
      LinearProgramming.entropicLpDualHessian (motConstraintMatrix V) (motCost C) η
        (packMotDual (x, y, A, B, u)) := by rfl

@[simp, grind =] theorem motDualHessian_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (r₁ r₂ : MotCons ι κ δ) :
    motDualHessian C V η x y A B u r₁ r₂ =
      -(η * ∑ v : MotVar ι κ δ, motConstraintMatrix V r₁ v *
        LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
          (packMotDual (x, y, A, B, u)) v * motConstraintMatrix V r₂ v) := by
  rw [motDualHessian_def, LinearProgramming.entropicLpDualHessian_apply]

/-- Symmetry of the full MOT dual Hessian: `(motDualHessian ...)ᵀ = motDualHessian ...`. -/
theorem motDualHessian_symmetric (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (motDualHessian C V η x y A B u)ᵀ = motDualHessian C V η x y A B u := by
  ext r₁ r₂; simp only [Matrix.transpose_apply, motDualHessian_apply]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact Fréchet Derivative of `∇f`**: `packMotDual ∘ motDualGrad ∘ unpackMotDual` is
everywhere Fréchet differentiable with derivative `Matrix.mulVecLin (motDualHessian ...)`. -/
theorem hasFDerivAt_motDualGrad (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    HasFDerivAt
      (fun lam : MotCons ι κ δ → ℝ ↦
        let d := unpackMotDual lam
        packMotDual (motDualGrad C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2))
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (motDualHessian C V η x y A B u)))
      (packMotDual (x, y, A, B, u)) := by
  have hfun : (fun lam : MotCons ι κ δ → ℝ ↦
      let d := unpackMotDual lam
      packMotDual (motDualGrad C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)) =
      LinearProgramming.entropicLpDualGrad (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η := by
    ext lam row; rcases hunp : unpackMotDual lam with ⟨x', y', A', B', u'⟩
    rw [packMotDual_motDualGrad, ← packMotDual_unpackMotDual lam, hunp]
  rw [hfun, motDualHessian_def]
  exact LinearProgramming.hasFDerivAt_entropicLpDualGrad (motConstraintMatrix V)
    (motRhs r c W ε) (motCost C) η (packMotDual (x, y, A, B, u))

/-- Unconditional negative semidefiniteness of `motDualHessian` when `0 ≤ η`. -/
theorem posSemidef_neg_motDualHessian (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ}
    (hη : 0 ≤ η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (-motDualHessian C V η x y A B u).PosSemidef := by
  rw [motDualHessian_def]
  exact LinearProgramming.posSemidef_neg_entropicLpDualHessian (motConstraintMatrix V) (motCost C)
    hη (packMotDual (x, y, A, B, u))

/-- `motDualHessianG` equals the `MotGCons` principal submatrix of `motDualHessian`. -/
theorem motDualHessianG_eq_motDualHessian_submatrix (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualHessianG C V η x y A B u =
      (motDualHessian C V η x y A B u).submatrix
        (fun g ↦ motConsEquivG.symm (Sum.inl g)) (fun g ↦ motConsEquivG.symm (Sum.inl g)) := by
  rw [motDualHessianG_eq_submatrix, motDualHessian_def]

end FullHessian

/-! ### 2. Exact Block Formulas of `motDualHessian` and `motDualHessianG` -/
section BlockFormulas
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

omit [Fintype ι] [Fintype κ] [Fintype δ] in
/-- Explicit entry formula for `motConstraintMatrix V` under any decidable-equality instances. -/
theorem motConstraintMatrix_entry [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]
    (V : Matrix κ δ ℝ) (row : MotCons ι κ δ) (col : MotVar ι κ δ) :
    motConstraintMatrix (ι := ι) V row col = match row, col with
      | Sum.inl i, Sum.inl (i', _) => if i' = i then 1 else 0
      | Sum.inr (Sum.inl j), Sum.inl (_, j') => if j' = j then 1 else 0
      | Sum.inr (Sum.inr (Sum.inl (i, k))), Sum.inl (i', j') => if i' = i then V j' k else 0
      | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inl p') => if p' = p then 1 else 0
      | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inr (Sum.inr (Sum.inl p'))) =>
          if p' = p then -1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))), Sum.inl (i', j') =>
          if i' = i then V j' k else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), Sum.inr (Sum.inr (Sum.inl p')) =>
          if p' = p then -1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), Sum.inr (Sum.inr (Sum.inr (Sum.inl p'))) =>
          if p' = p then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 1
      | _, _ => 0 := by
  have hite {p : Prop} {d₁ d₂ : Decidable p} (a b : ℝ) : @ite ℝ p d₁ a b = @ite ℝ p d₂ a b := by
    cases d₁ <;> cases d₂ <;> first | rfl | contradiction
  rcases row with i | j | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩ <;>
    rcases col with ⟨i', j'⟩ | p' | p' | p' | ⟨⟩ <;> first | rfl | exact hite _ _

private lemma entropicLpGibbs_mot_eq (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
        (packMotDual (x, y, A, B, u)) =
      packMotVar (motGibbsPlan C V η x y A B, motGibbsS η A, motGibbsT η B,
        motGibbsE η A B u, motGibbsQ η u) := by
  rw [← unpackMotVar_entropicLpGibbs, packMotVar_unpackMotVar]

private lemma sum_motVar_hess (f : MotVar ι κ δ → ℝ) : ∑ v : MotVar ι κ δ, f v =
    (∑ i, ∑ j, f (Sum.inl (i, j))) + (∑ p, f (Sum.inr (Sum.inl p))) +
      (∑ p, f (Sum.inr (Sum.inr (Sum.inl p)))) +
      (∑ p, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) +
      f (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]; ring

private lemma sum_ite_row_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (i i' : α) (P : α → β → ℝ) (f₁ f₂ : β → ℝ) :
    ∑ a : α, ∑ b : β, (if a = i then f₁ b else 0) * P a b * (if a = i' then f₂ b else 0) =
      if i = i' then ∑ b : β, f₁ b * P i b * f₂ b else 0 := by
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hii' : i = i' <;> simp [hii']

private lemma sum_ite_col_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (j j' : β) (P : α → β → ℝ) :
    ∑ a : α, ∑ b : β, (if b = j then (1 : ℝ) else 0) * P a b * (if b = j' then (1 : ℝ) else 0) =
      if j = j' then ∑ a : α, P a j else 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single j
      (fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hjj' : j = j' <;> simp [hjj']

private lemma sum_ite_single_entry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (i : α) (j : β) (P : α → β → ℝ) (g : β → ℝ) :
    ∑ a : α, ∑ b : β, (if b = j then (1 : ℝ) else 0) * P a b * (if a = i then g b else 0) =
      g j * P i j := by
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [mul_comm]

private lemma sum_pair_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (s₁ s₂ : ℝ) (a b : α)
    (f : α → ℝ) :
    ∑ p : α, (if p = a then s₁ else 0) * f p * (if p = b then s₂ else 0) =
      if a = b then s₁ * s₂ * f a else 0 := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; ring
  · simp [hab, Ne.symm hab]

omit [Fintype ι] [Fintype δ] in
private lemma motDualHessian_quad_eval [DecidableEq ι] [DecidableEq δ] (P : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (D₁ D₂ : Matrix ι δ ℝ) (c₁ c₂ : ℝ) (i i' : ι) (k k' : δ) :
    -(η * ((if i = i' then ∑ j, V j k * P i j * V j k' else 0) +
        (if (i, k) = (i', k') then c₁ * D₁ i k else 0) +
        (if (i, k) = (i', k') then c₂ * D₂ i k else 0))) =
      if i = i' then -η * (∑ j, P i j * V j k * V j k' +
        (if k = k' then c₁ * D₁ i k + c₂ * D₂ i k else 0)) else 0 := by
  by_cases hii' : i = i'
  · subst hii'
    have hs : ∑ j, V j k * P i j * V j k' = ∑ j, P i j * V j k * V j k' :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    by_cases hkk' : k = k'
    · subst hkk'; simp only [↓reduceIte, hs]; ring
    · simp only [↓reduceIte, hkk', Prod.mk.injEq, true_and, add_zero, hs]; ring
  · simp only [hii', ↓reduceIte, Prod.mk.injEq, false_and, add_zero, mul_zero, neg_zero]

/-- `(x, x)` diagonal block of `motDualHessian`: `-η * diag(P *ᵥ 1)`. -/
theorem motDualHessian_xx_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) :
    motDualHessian C V η x y A B u (Sum.inl i) (Sum.inl i') =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j else 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_row_eq i i' (motGibbsPlan C V η x y A B) (fun _ ↦ 1) (fun _ ↦ 1)]
  by_cases h : i = i' <;> simp only [h, ↓reduceIte, one_mul, mul_one, neg_mul, mul_zero, neg_zero]

/-- `(y, y)` diagonal block of `motDualHessian`: `-η * diag(Pᵀ *ᵥ 1)`. -/
theorem motDualHessian_yy_apply [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (j j' : κ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) =
      if j = j' then -η * ∑ i, motGibbsPlan C V η x y A B i j else 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_col_eq j j' (motGibbsPlan C V η x y A B)]
  by_cases h : j = j' <;> simp only [h, ↓reduceIte, neg_mul, mul_zero, neg_zero]

/-- `(x, A)` diagonal block of `motDualHessian`: `-η * diag(P v_k)`. -/
theorem motDualHessian_xA_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inl i) (Sum.inr (Sum.inr (Sum.inl (i', k)))) =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_row_eq i i' (motGibbsPlan C V η x y A B) (fun _ ↦ 1) (fun j ↦ V j k)]
  by_cases h : i = i' <;> simp only [h, ↓reduceIte, one_mul, neg_mul, mul_zero, neg_zero]

/-- `(A, x)` diagonal block of `motDualHessian` by symmetry. -/
theorem motDualHessian_Ax_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k)))) (Sum.inl i') =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_xA_apply]
  by_cases h : i' = i
  · subst h; simp only [↓reduceIte]
  · simp only [h, ↓reduceIte, Ne.symm h]

/-- `(x, B)` diagonal block of `motDualHessian`: `-η * diag(P v_k)`. -/
theorem motDualHessian_xB_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', k))))) =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_row_eq i i' (motGibbsPlan C V η x y A B) (fun _ ↦ 1) (fun j ↦ V j k)]
  by_cases h : i = i' <;> simp only [h, ↓reduceIte, one_mul, neg_mul, mul_zero, neg_zero]

/-- `(B, x)` diagonal block of `motDualHessian` by symmetry. -/
theorem motDualHessian_Bx_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) (Sum.inl i') =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_xB_apply]
  by_cases h : i' = i
  · subst h; simp only [↓reduceIte]
  · simp only [h, ↓reduceIte, Ne.symm h]

/-- `(A, A)` block-diagonal formula of `motDualHessian` (`0` when `i ≠ i'`). -/
theorem motDualHessian_AA_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k))))
        (Sum.inr (Sum.inr (Sum.inl (i', k')))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' +
        (if k = k' then motGibbsS η A i k + motGibbsE η A B u i k else 0)) else 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, packMotVar_inr_inl,
    packMotVar_inr_inr_inl, packMotVar_inr_inr_inr_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_row_eq i i' (motGibbsPlan C V η x y A B) (fun j ↦ V j k) (fun j ↦ V j k'),
    sum_pair_ite_eq 1 1 (i, k) (i', k') (fun p : ι × δ ↦ motGibbsS η A p.1 p.2),
    sum_pair_ite_eq (-1) (-1) (i, k) (i', k') (fun p : ι × δ ↦ motGibbsE η A B u p.1 p.2)]
  simpa only [one_mul, neg_mul, neg_neg, add_assoc] using
    motDualHessian_quad_eval (motGibbsPlan C V η x y A B) V η (motGibbsS η A)
      (motGibbsE η A B u) 1 1 i i' k k'

/-- `(B, B)` block-diagonal formula of `motDualHessian` (`0` when `i ≠ i'`). -/
theorem motDualHessian_BB_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', k'))))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' +
        (if k = k' then motGibbsT η B i k + motGibbsE η A B u i k else 0)) else 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, packMotVar_inr_inl,
    packMotVar_inr_inr_inl, packMotVar_inr_inr_inr_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_row_eq i i' (motGibbsPlan C V η x y A B) (fun j ↦ V j k) (fun j ↦ V j k'),
    sum_pair_ite_eq (-1) (-1) (i, k) (i', k') (fun p : ι × δ ↦ motGibbsT η B p.1 p.2),
    sum_pair_ite_eq 1 1 (i, k) (i', k') (fun p : ι × δ ↦ motGibbsE η A B u p.1 p.2)]
  simpa only [one_mul, neg_mul, neg_neg, add_assoc] using
    motDualHessian_quad_eval (motGibbsPlan C V η x y A B) V η (motGibbsT η B)
      (motGibbsE η A B u) 1 1 i i' k k'

/-- `(A, B)` block-diagonal formula of `motDualHessian` (`0` when `i ≠ i'`). -/
theorem motDualHessian_AB_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i', k'))))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' -
        (if k = k' then motGibbsE η A B u i k else 0)) else 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, packMotVar_inr_inl,
    packMotVar_inr_inr_inl, packMotVar_inr_inr_inr_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_row_eq i i' (motGibbsPlan C V η x y A B) (fun j ↦ V j k) (fun j ↦ V j k'),
    sum_pair_ite_eq (-1) 1 (i, k) (i', k') (fun p : ι × δ ↦ motGibbsE η A B u p.1 p.2)]
  have h := motDualHessian_quad_eval (motGibbsPlan C V η x y A B) V η (motGibbsE η A B u)
    0 (-1) 0 i i' k k'
  by_cases hii' : i = i'
  · by_cases hkk' : k = k'
    · subst hii' hkk'; simp only [↓reduceIte] at h ⊢; linarith
    · simp only [hii', hkk', ↓reduceIte, Prod.mk.injEq, true_and, add_zero, sub_zero] at h ⊢
      exact h
  · simp only [hii', ↓reduceIte, Prod.mk.injEq, false_and, add_zero, mul_zero, neg_zero]

/-- `(B, A)` block-diagonal formula of `motDualHessian` by symmetry. -/
theorem motDualHessian_BA_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
        (Sum.inr (Sum.inr (Sum.inl (i', k')))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' -
        (if k = k' then motGibbsE η A B u i k else 0)) else 0 := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_AB_apply]
  by_cases hii' : i' = i
  · subst hii'
    have hs : ∑ j, motGibbsPlan C V η x y A B i' j * V j k' * V j k =
        ∑ j, motGibbsPlan C V η x y A B i' j * V j k * V j k' :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    by_cases hkk' : k' = k
    · subst hkk'; simp only [↓reduceIte]
    · simp only [hkk', Ne.symm hkk', ↓reduceIte, sub_zero, hs]
  · simp only [hii', Ne.symm hii', ↓reduceIte]

/-- The `(x, u)` cross-block of `motDualHessian` vanishes identically. -/
theorem motDualHessian_xu_eq_zero (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) :
    motDualHessian C V η x y A B u (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp [motConstraintMatrix_entry]

/-- The `(u, x)` cross-block of `motDualHessian` vanishes identically. -/
theorem motDualHessian_ux_eq_zero (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) (Sum.inl i) = 0 := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_xu_eq_zero]

/-- The `(y, u)` cross-block of `motDualHessian` vanishes identically. -/
theorem motDualHessian_yu_eq_zero (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (j : κ) :
    motDualHessian C V η x y A B u
      (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = 0 := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp [motConstraintMatrix_entry]

/-- The `(u, y)` cross-block of `motDualHessian` vanishes identically. -/
theorem motDualHessian_uy_eq_zero (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (j : κ) :
    motDualHessian C V η x y A B u
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) (Sum.inr (Sum.inl j)) = 0 := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_yu_eq_zero]

/-- `(A, u)` entry of `motDualHessian`: `η * E i k`. -/
theorem motDualHessian_Au_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k))))
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = η * motGibbsE η A B u i k := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inr_inr_inr_inl, zero_mul, mul_zero, ite_mul,
    Finset.sum_const_zero, add_zero, zero_add, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; ring

/-- `(u, A)` entry of `motDualHessian`: `η * E i k`. -/
theorem motDualHessian_uA_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      (Sum.inr (Sum.inr (Sum.inl (i, k)))) = η * motGibbsE η A B u i k := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_Au_apply]

/-- `(B, u)` entry of `motDualHessian`: `-η * E i k`. -/
theorem motDualHessian_Bu_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = -η * motGibbsE η A B u i k := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inr_inr_inr_inl, zero_mul, mul_zero, ite_mul,
    Finset.sum_const_zero, add_zero, zero_add, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; ring

/-- `(u, B)` entry of `motDualHessian`: `-η * E i k`. -/
theorem motDualHessian_uB_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) = -η * motGibbsE η A B u i k := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_Bu_apply]

/-- `(u, u)` scalar entry of `motDualHessian`: `-η * (∑_{i,k} E_{ik} + q)`. -/
theorem motDualHessian_uu_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) =
      -η * ((∑ i, ∑ k, motGibbsE η A B u i k) + motGibbsQ η u) := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess, Fintype.sum_prod_type]
  simp only [motConstraintMatrix_entry, packMotVar_inr_inr_inr_inl, packMotVar_inr_inr_inr_inr,
    zero_mul, Finset.sum_const_zero, zero_add, one_mul, mul_one, Fintype.sum_prod_type]; ring

/-- `(y, x)` cross-block of `motDualHessian`: `-η * Pᵀ`. -/
theorem motDualHessian_yx_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (j : κ) (i : ι) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inl j)) (Sum.inl i) =
      -η * motGibbsPlan C V η x y A B i j := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_single_entry i j (motGibbsPlan C V η x y A B) (fun _ ↦ 1), one_mul, neg_mul]

/-- `(x, y)` cross-block of `motDualHessian`: `-η * P`. -/
theorem motDualHessian_xy_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (j : κ) :
    motDualHessian C V η x y A B u (Sum.inl i) (Sum.inr (Sum.inl j)) =
      -η * motGibbsPlan C V η x y A B i j := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_yx_apply]

/-- `(y, A)` cross-block of `motDualHessian`: `-η * diag(v_k) Pᵀ`. -/
theorem motDualHessian_yA_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (j : κ) (i : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inl (i, k)))) =
      -η * V j k * motGibbsPlan C V η x y A B i j := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_single_entry i j (motGibbsPlan C V η x y A B) (fun j' ↦ V j' k)]; ring

/-- `(A, y)` cross-block of `motDualHessian`. -/
theorem motDualHessian_Ay_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) (j : κ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k)))) (Sum.inr (Sum.inl j)) =
      -η * V j k * motGibbsPlan C V η x y A B i j := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_yA_apply]

/-- `(y, B)` cross-block of `motDualHessian`: `-η * diag(v_k) Pᵀ`. -/
theorem motDualHessian_yB_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (j : κ) (i : ι) (k : δ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inl j))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) =
      -η * V j k * motGibbsPlan C V η x y A B i j := by
  classical
  rw [motDualHessian_apply, entropicLpGibbs_mot_eq, sum_motVar_hess]
  simp only [motConstraintMatrix_entry, packMotVar_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sum_ite_single_entry i j (motGibbsPlan C V η x y A B) (fun j' ↦ V j' k)]; ring

/-- `(B, y)` cross-block of `motDualHessian`. -/
theorem motDualHessian_By_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) (j : κ) :
    motDualHessian C V η x y A B u (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
        (Sum.inr (Sum.inl j)) =
      -η * V j k * motGibbsPlan C V η x y A B i j := by
  rw [← motDualHessian_symmetric, Matrix.transpose_apply, motDualHessian_yB_apply]

/-- `(x, x)` diagonal block of `motDualHessianG`. -/
theorem motDualHessianG_xx_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) :
    motDualHessianG C V η x y A B u (Sum.inl i) (Sum.inl i') =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_xx_apply ..

/-- `(x, A)` diagonal block of `motDualHessianG`: `-η * diag(P v_k)`. -/
theorem motDualHessianG_xA_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inl i) (Sum.inr (Sum.inl (i', k))) =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_xA_apply ..

/-- `(A, x)` diagonal block of `motDualHessianG`. -/
theorem motDualHessianG_Ax_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inl (i, k))) (Sum.inl i') =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_Ax_apply ..

/-- `(x, B)` diagonal block of `motDualHessianG`: `-η * diag(P v_k)`. -/
theorem motDualHessianG_xB_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inl i) (Sum.inr (Sum.inr (Sum.inl (i', k)))) =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_xB_apply ..

/-- `(B, x)` diagonal block of `motDualHessianG`. -/
theorem motDualHessianG_Bx_apply [DecidableEq ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i i' : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k)))) (Sum.inl i') =
      if i = i' then -η * ∑ j, motGibbsPlan C V η x y A B i j * V j k else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_Bx_apply ..

/-- `(A, A)` block-diagonal formula of `motDualHessianG`. -/
theorem motDualHessianG_AA_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inl (i, k))) (Sum.inr (Sum.inl (i', k'))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' +
        (if k = k' then motGibbsS η A i k + motGibbsE η A B u i k else 0)) else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_AA_apply ..

/-- `(B, B)` block-diagonal formula of `motDualHessianG`. -/
theorem motDualHessianG_BB_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k))))
        (Sum.inr (Sum.inr (Sum.inl (i', k')))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' +
        (if k = k' then motGibbsT η B i k + motGibbsE η A B u i k else 0)) else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_BB_apply ..

/-- `(A, B)` block-diagonal formula of `motDualHessianG`. -/
theorem motDualHessianG_AB_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inl (i, k)))
        (Sum.inr (Sum.inr (Sum.inl (i', k')))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' -
        (if k = k' then motGibbsE η A B u i k else 0)) else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_AB_apply ..

/-- `(B, A)` block-diagonal formula of `motDualHessianG`. -/
theorem motDualHessianG_BA_apply [DecidableEq ι] [DecidableEq δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i i' : ι) (k k' : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k))))
        (Sum.inr (Sum.inl (i', k'))) =
      if i = i' then -η * (∑ j, motGibbsPlan C V η x y A B i j * V j k * V j k' -
        (if k = k' then motGibbsE η A B u i k else 0)) else 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_BA_apply ..

/-- The `(x, u)` cross-block of `motDualHessianG` vanishes identically. -/
theorem motDualHessianG_xu_eq_zero (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) :
    motDualHessianG C V η x y A B u (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr ()))) = 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_xu_eq_zero ..

/-- The `(u, x)` cross-block of `motDualHessianG` vanishes identically. -/
theorem motDualHessianG_ux_eq_zero (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inl i) = 0 := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_ux_eq_zero ..

/-- `(A, u)` entry of `motDualHessianG`: `η * E i k`. -/
theorem motDualHessianG_Au_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inl (i, k))) (Sum.inr (Sum.inr (Sum.inr ()))) =
      η * motGibbsE η A B u i k := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_Au_apply ..

/-- `(u, A)` entry of `motDualHessianG`: `η * E i k`. -/
theorem motDualHessianG_uA_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inl (i, k))) =
      η * motGibbsE η A B u i k := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_uA_apply ..

/-- `(B, u)` entry of `motDualHessianG`: `-η * E i k`. -/
theorem motDualHessianG_Bu_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inl (i, k))))
      (Sum.inr (Sum.inr (Sum.inr ()))) = -η * motGibbsE η A B u i k := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_Bu_apply ..

/-- `(u, B)` entry of `motDualHessianG`: `-η * E i k`. -/
theorem motDualHessianG_uB_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) (k : δ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inr ())))
      (Sum.inr (Sum.inr (Sum.inl (i, k)))) = -η * motGibbsE η A B u i k := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_uB_apply ..

/-- `(u, u)` scalar entry of `motDualHessianG`: `-η * (∑_{i,k} E_{ik} + q)`. -/
theorem motDualHessianG_uu_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualHessianG C V η x y A B u (Sum.inr (Sum.inr (Sum.inr ())))
        (Sum.inr (Sum.inr (Sum.inr ()))) =
      -η * ((∑ i, ∑ k, motGibbsE η A B u i k) + motGibbsQ η u) := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; exact motDualHessian_uu_apply ..

end BlockFormulas

/-! ### 3. `O(n)` Sparsity of `∇²_g f` -/
section HessianGSparsity

private lemma card_image_univ_le {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    (Finset.univ.image f).card ≤ Fintype.card α :=
  Finset.card_image_le.trans (by rw [Finset.card_univ])

private lemma eq_of_ite_ne_zero {α : Type*} [DecidableEq α] {a b : α} {v : ℝ}
    (h : (if a = b then v else 0) ≠ 0) : a = b := by
  by_contra hne; exact h (ite_eq_right_iff.mpr fun heq ↦ absurd heq hne)

/-- Explicit row-coupled plus `u`-bordering support cover for `motDualHessianG`. -/
noncomputable def hessianGSupportCover (ι δ : Type*) [Fintype ι] [Fintype δ] :
    Finset (MotGCons ι δ × MotGCons ι δ) := by
  classical
  let u₀ : MotGCons ι δ := Sum.inr (Sum.inr (Sum.inr ()))
  let row (i : ι) : Finset (MotGCons ι δ) :=
    {Sum.inl i} ∪ Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inl (i, k))) ∪
      Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inr (Sum.inl (i, k))))
  let blk (i : ι) : Finset (MotGCons ι δ × MotGCons ι δ) :=
    row i ×ˢ row i ∪
      Finset.univ.image (fun k : δ ↦ (Sum.inr (Sum.inl (i, k)), u₀)) ∪
      Finset.univ.image (fun k : δ ↦ (u₀, Sum.inr (Sum.inl (i, k)))) ∪
      Finset.univ.image (fun k : δ ↦ (Sum.inr (Sum.inr (Sum.inl (i, k))), u₀)) ∪
      Finset.univ.image (fun k : δ ↦ (u₀, Sum.inr (Sum.inr (Sum.inl (i, k)))))
  exact Finset.univ.biUnion blk ∪ {(u₀, u₀)}

/-- Cardinality bound `(hessianGSupportCover ι δ).card ≤ (1 + 8d + 4d²)n + 1`. -/
theorem hessianGSupportCover_card_le (ι δ : Type*) [Fintype ι] [Fintype δ] :
    (hessianGSupportCover ι δ).card ≤
      (1 + 8 * Fintype.card δ + 4 * (Fintype.card δ) ^ 2) * Fintype.card ι + 1 := by
  classical
  let d := Fintype.card δ
  have hrow (i : ι) : ({Sum.inl i} ∪ Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inl (i, k))) ∪
      Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inr (Sum.inl (i, k)))) :
        Finset (MotGCons ι δ)).card ≤ 1 + 2 * d :=
    ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_singleton _).le (card_image_univ_le _)))
      (card_image_univ_le _))).trans_eq (by omega)
  dsimp only [hessianGSupportCover]
  refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_biUnion_le.trans ?_)
    (Finset.card_singleton _).le)
  calc ∑ _i : ι, _ ≤ ∑ _i : ι, (1 + 8 * d + 4 * d ^ 2) := Finset.sum_le_sum fun i _ ↦ ?_
    _ = (1 + 8 * d + 4 * d ^ 2) * Fintype.card ι := by simp [mul_comm]
  have hsq : (({Sum.inl i} ∪ Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inl (i, k))) ∪
      Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inr (Sum.inl (i, k))))) ×ˢ
      ({Sum.inl i} ∪ Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inl (i, k))) ∪
        Finset.univ.image (fun k : δ ↦ Sum.inr (Sum.inr (Sum.inl (i, k))))) :
        Finset (MotGCons ι δ × MotGCons ι δ)).card ≤ (1 + 2 * d) * (1 + 2 * d) := by
    rw [Finset.card_product]; exact Nat.mul_le_mul (hrow i) (hrow i)
  refine ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
    (add_le_add ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add hsq (card_image_univ_le _)))
      (card_image_univ_le _))) (card_image_univ_le _))) (card_image_univ_le _))).trans ?_
  nlinarith [sq d]

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Every nonzero entry of `motDualHessianG` lies inside `hessianGSupportCover ι δ`. -/
theorem supportPattern_motDualHessianG_subset (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (motDualHessianG C V η x y A B u).supportPattern ⊆ (hessianGSupportCover ι δ : Set _) := by
  classical
  rintro ⟨g₁, g₂⟩ hg; rw [Matrix.mem_supportPattern_iff] at hg; dsimp only at hg
  simp only [Finset.mem_coe, hessianGSupportCover, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_product, Finset.mem_image]
  rcases g₁ with i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩ <;> rcases g₂ with i' | ⟨i', k'⟩ | ⟨i', k'⟩ | ⟨⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_xx_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_xA_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_xB_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · exact absurd (motDualHessianG_xu_eq_zero C V η x y A B u i) hg
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_Ax_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_AA_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_AB_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · exact Or.inl ⟨i, by simp⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_Bx_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_BA_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · obtain rfl := eq_of_ite_ne_zero (by rwa [motDualHessianG_BB_apply] at hg)
    exact Or.inl ⟨i, by simp⟩
  · exact Or.inl ⟨i, by simp⟩
  · exact absurd (motDualHessianG_ux_eq_zero C V η x y A B u i') hg
  · exact Or.inl ⟨i', by simp⟩
  · exact Or.inl ⟨i', by simp⟩
  · exact Or.inr rfl

/-- **`O(n)` Nonzero Count of `∇²_g f`**: `(motDualHessianG ...).nnz ≤ (1 + 8d + 4d²)n + 1`. -/
theorem motDualHessianG_nnz_le (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (motDualHessianG C V η x y A B u).nnz ≤
      (1 + 8 * Fintype.card δ + 4 * (Fintype.card δ) ^ 2) * Fintype.card ι + 1 := by
  rw [Matrix.nnz_def]
  calc (motDualHessianG C V η x y A B u).supportPattern.ncard
      ≤ (hessianGSupportCover ι δ : Set _).ncard :=
        Set.ncard_le_ncard (supportPattern_motDualHessianG_subset C V η x y A B u) (Set.toFinite _)
    _ = (hessianGSupportCover ι δ).card := Set.ncard_coe_finset _
    _ ≤ (1 + 8 * Fintype.card δ + 4 * (Fintype.card δ) ^ 2) * Fintype.card ι + 1 :=
        hessianGSupportCover_card_le ι δ

/-- **`O(1/n)` Matrix Sparsity Density of `∇²_g f`**:
`τ(∇²_g f) ≤ ((1 + 8d + 4d²)n + 1) / (n + 2nd + 1)²`. -/
theorem motDualHessianG_sparsity_le (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    matrixSparsity (motDualHessianG C V η x y A B u) ≤
      ((1 + 8 * (d : ℝ) + 4 * (d : ℝ) ^ 2) * (n : ℝ) + 1) /
        (((n : ℝ) + 2 * (n : ℝ) * (d : ℝ) + 1) ^ 2) := by
  intro n d
  have hcard : Fintype.card (MotGCons ι δ) = n + 2 * n * d + 1 := by
    change Fintype.card (ι ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit) = n + 2 * n * d + 1
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unique, n, d]; ring
  rw [matrixSparsity_def, hcard]; push_cast; rw [← sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast motDualHessianG_nnz_le C V η x y A B u

end HessianGSparsity
end Papers.arxiv_2508_17641
end
