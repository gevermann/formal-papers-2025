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

public import Papers.arxiv_2508_17641.ProblemFormulation

/-!
# Dual Variational Formulation, Scaling Optimality, and Reduced Hessian for Entropic MOT

Formalizes Section 4.1, Section 4.2 (`\label{line: column scaling}`,
Remark lines 399–401, and `∇²_g f`), and Appendix B.1 of
Tang–Shavlovsky–Rahmanian–Xiao–Ying (`arXiv:2508.17641`,
`main.tex`), in `namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Dual packing & Lagrangian**: `MotDualTuple`, `packMotDual`, `unpackMotDual`, `motLagrangian`,
  `motLagrangian_eq_entropicLpLagrangian`.
- **Gibbs recovery, Fang dual, & minimax**: `motGibbsPlan`, `motGibbsS`, `motGibbsT`, `motGibbsE`,
  `motGibbsQ`, `unpackMotVar_entropicLpGibbs`, `motDual`, `motDual_eq_entropicLpDual`,
  `motDual_eq_motLagrangian_gibbs`, `motDual_le_motLagrangian`, `isMinOn_motLagrangian_gibbs`.
- **Concavity, strong duality, & attainment**: `concaveOn_motDual`, `motDual_le_motEntropicObj`,
  `motDual_eq_motEntropicObj_iff`, `sInf_motEntropicObj_eq_sSup_motDual`,
  `exists_isMaxOn_motDual_iff`, `exists_isMaxOn_motDual_and_gibbs_isMinOn`.
- **Calculus, scaling, & `∇²_g f`**: `motDualGradX`, `motDualGradY`, `motDualGradA`,
  `motDualGradB`, `motDualGradU`, `motDualGrad`, `packMotDual_motDualGrad`, `hasFDerivAt_motDual`,
  `hasDerivAt_motDual_line`, `isMaxOn_motDual_iff_grad_eq_zero`, `motColScaleY`,
  `motGibbsPlan_motColScaleY_colSums`, `isMaxOn_motDual_motColScaleY`, `motRowScaleX`,
  `motGibbsPlan_motRowScaleX_rowSums`, `isMaxOn_motDual_motRowScaleX`, `MotGCons`, `motConsEquivG`,
  `packMotG`, `motGConstraintMatrix`, `motDualHessianG`, `motDualHessianG_eq_submatrix`,
  `injective_vecMul_motGConstraintMatrix`, `posDef_neg_motDualHessianG`,
  `isUnit_motDualHessianG`, `motDual_fin_two_witness`.

## Source correspondence (`arXiv:2508.17641`, `main.tex`)
- `\label{appendix: primal-dual}` (lines 697–733): `MotDualTuple`, `packMotDual`, `unpackMotDual`,
  `motLagrangian`, `motLagrangian_eq_entropicLpLagrangian`, `motDual_eq_motLagrangian_gibbs`,
  `isMinOn_motLagrangian_gibbs`.
- `\label{eqn: dual form}` (lines 335–352): `motGibbsPlan`, `motGibbsS`, `motGibbsT`, `motGibbsE`,
  `motGibbsQ`, `unpackMotVar_entropicLpGibbs`, `motDual`, `motDual_eq_entropicLpDual`,
  `concaveOn_motDual`, `sInf_motEntropicObj_eq_sSup_motDual`, `exists_isMaxOn_motDual_iff`,
  `exists_isMaxOn_motDual_and_gibbs_isMinOn`.
- `\label{line: column scaling}` (lines 372–374), Remark lines 399–401, and `∇²_g f`:
  `motDualGrad`, `hasFDerivAt_motDual`, `isMaxOn_motDual_iff_grad_eq_zero`, `motColScaleY`,
  `motGibbsPlan_motColScaleY_colSums`, `isMaxOn_motDual_motColScaleY`, `motRowScaleX`,
  `motGibbsPlan_motRowScaleX_rowSums`, `isMaxOn_motDual_motRowScaleX`, `MotGCons`, `motConsEquivG`,
  `motGConstraintMatrix`, `motDualHessianG`, `injective_vecMul_motGConstraintMatrix`,
  `posDef_neg_motDualHessianG`, `isUnit_motDualHessianG`, `motDual_fin_two_witness`.

## Formalization Notes
None (Appendix B.1 line 732 writes "concave in `P, S, T, E, q`", whereas the Lagrangian is convex
in `(P, S, T, E, q) ≥ 0` and affine in `(x, y, A, B, u)`).
-/

@[expose] public section
open Filter Set Topology
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Dual Multiplier Packing, Coordinate Bridges, and Lagrangian -/
section PackingDefs
variable {ι κ δ : Type*}
/-- Five-block dual multiplier tuple `(x, y, A, B, u)` for entropic MOT. -/
abbrev MotDualTuple (ι κ δ : Type*) := (ι → ℝ) × (κ → ℝ) × Matrix ι δ ℝ × Matrix ι δ ℝ × ℝ
/-- Pack `(x, y, A, B, u) : MotDualTuple ι κ δ` into `MotCons ι κ δ → ℝ`. -/
def packMotDual (d : MotDualTuple ι κ δ) : MotCons ι κ δ → ℝ
  | Sum.inl i => d.1 i | Sum.inr (Sum.inl j) => d.2.1 j
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => d.2.2.1 i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => d.2.2.2.1 i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => d.2.2.2.2
/-- Unpack `lam : MotCons ι κ δ → ℝ` into `(x, y, A, B, u) : MotDualTuple ι κ δ`. -/
def unpackMotDual (lam : MotCons ι κ δ → ℝ) : MotDualTuple ι κ δ :=
  ( fun i ↦ lam (Sum.inl i), fun j ↦ lam (Sum.inr (Sum.inl j)),
    Matrix.of fun i k ↦ lam (Sum.inr (Sum.inr (Sum.inl (i, k)))),
    Matrix.of fun i k ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))),
    lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) )
theorem unpackMotDual_def (lam : MotCons ι κ δ → ℝ) : unpackMotDual lam =
    ( fun i ↦ lam (Sum.inl i), fun j ↦ lam (Sum.inr (Sum.inl j)),
      Matrix.of fun i k ↦ lam (Sum.inr (Sum.inr (Sum.inl (i, k)))),
      Matrix.of fun i k ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))),
      lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ) := rfl
@[simp, grind =] theorem packMotDual_inl (d : MotDualTuple ι κ δ) (i : ι) :
    packMotDual d (Sum.inl i) = d.1 i := rfl
@[simp, grind =] theorem packMotDual_inr_inl (d : MotDualTuple ι κ δ) (j : κ) :
    packMotDual d (Sum.inr (Sum.inl j)) = d.2.1 j := rfl
@[simp, grind =] theorem packMotDual_inr_inr_inl (d : MotDualTuple ι κ δ) (p : ι × δ) :
    packMotDual d (Sum.inr (Sum.inr (Sum.inl p))) = d.2.2.1 p.1 p.2 := rfl
@[simp, grind =] theorem packMotDual_inr_inr_inr_inl (d : MotDualTuple ι κ δ) (p : ι × δ) :
    packMotDual d (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) = d.2.2.2.1 p.1 p.2 := rfl
@[simp, grind =] theorem packMotDual_inr_inr_inr_inr (d : MotDualTuple ι κ δ) (u : Unit) :
    packMotDual d (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) = d.2.2.2.2 := by cases u; rfl
@[simp, grind =] theorem unpackMotDual_fst_apply (lam : MotCons ι κ δ → ℝ) (i : ι) :
    (unpackMotDual lam).1 i = lam (Sum.inl i) := rfl
@[simp, grind =] theorem unpackMotDual_snd_fst_apply (lam : MotCons ι κ δ → ℝ) (j : κ) :
    (unpackMotDual lam).2.1 j = lam (Sum.inr (Sum.inl j)) := rfl
@[simp, grind =] theorem unpackMotDual_snd_snd_fst_apply (lam : MotCons ι κ δ → ℝ) (i : ι)
    (k : δ) : (unpackMotDual lam).2.2.1 i k = lam (Sum.inr (Sum.inr (Sum.inl (i, k)))) := rfl
@[simp, grind =] theorem unpackMotDual_snd_snd_snd_fst_apply (lam : MotCons ι κ δ → ℝ) (i : ι)
    (k : δ) :
    (unpackMotDual lam).2.2.2.1 i k = lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) := rfl
@[simp, grind =] theorem unpackMotDual_snd_snd_snd_snd (lam : MotCons ι κ δ → ℝ) :
    (unpackMotDual lam).2.2.2.2 = lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := rfl
@[simp, grind =] theorem unpackMotDual_packMotDual (d : MotDualTuple ι κ δ) :
    unpackMotDual (packMotDual d) = d := by rcases d with ⟨_, _, _, _, _⟩; rfl
@[simp, grind =] theorem packMotDual_unpackMotDual (lam : MotCons ι κ δ → ℝ) :
    packMotDual (unpackMotDual lam) = lam := by
  ext row; rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
@[simp, grind =] theorem packMotDual_zero : packMotDual (0 : MotDualTuple ι κ δ) = 0 := by
  ext row; rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
@[simp, grind =] theorem packMotDual_add (d₁ d₂ : MotDualTuple ι κ δ) :
    packMotDual (d₁ + d₂) = packMotDual d₁ + packMotDual d₂ := by
  ext row; rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
@[simp, grind =] theorem packMotDual_smul (a : ℝ) (d : MotDualTuple ι κ δ) :
    packMotDual (a • d) = a • packMotDual d := by
  ext row; rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
private lemma unpackMotVar_eq (z : MotVar ι κ δ → ℝ) : unpackMotVar z =
    ( Matrix.of fun i j ↦ z (Sum.inl (i, j)), Matrix.of fun i k ↦ z (Sum.inr (Sum.inl (i, k))),
      Matrix.of fun i k ↦ z (Sum.inr (Sum.inr (Sum.inl (i, k)))),
      Matrix.of fun i k ↦ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))),
      z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ) := rfl
private lemma motCost_apply (C : Matrix ι κ ℝ) (v : MotVar ι κ δ) :
    motCost C v = match v with | Sum.inl (i, j) => C i j | Sum.inr _ => 0 := by
  rcases v with ⟨_, _⟩ | _ <;> rfl
private lemma motRhs_apply (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) (ε : ℝ)
    (row : MotCons ι κ δ) : motRhs r c W ε row = match row with
      | Sum.inl i => r i | Sum.inr (Sum.inl j) => c j
      | Sum.inr (Sum.inr (Sum.inl (i, k))) => W i k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => W i k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => ε := by
  rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl
private lemma motConstraintMatrix_apply_eq [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]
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
end PackingDefs

private lemma sum_prod_ite {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (c : ℝ) (f : α → β → ℝ) :
    (∑ x : α, ∑ y : β, (if (x, y) = (a, b) then c else 0) * f x y = c * f a b) ∧
      (∑ x : α, ∑ y : β, (if (a, b) = (x, y) then c else 0) * f x y = c * f a b) := by
  have h1 : ∑ x : α, ∑ y : β, (if (x, y) = (a, b) then c else 0) * f x y = c * f a b := by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
      Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy]) (fun h ↦ (h (Finset.mem_univ b)).elim)]
    simp
  exact ⟨h1, by simp_rw [@eq_comm _ (a, b)]; exact h1⟩

section LagrangianAndDuality
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
private lemma sum_motCons (f : MotCons ι κ δ → ℝ) : ∑ row : MotCons ι κ δ, f row =
    (∑ i, f (Sum.inl i)) + (∑ j, f (Sum.inr (Sum.inl j))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inl (i, k))))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) +
      f (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]; ring
private lemma sum_motVar' (f : MotVar ι κ δ → ℝ) : ∑ v : MotVar ι κ δ, f v =
    (∑ i, ∑ j, f (Sum.inl (i, j))) + (∑ i, ∑ k, f (Sum.inr (Sum.inl (i, k)))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inl (i, k))))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) +
      f (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_unique (ι := Unit)]; ring

private lemma motConstraintMatrix_mulVec_packMotVar (V : Matrix κ δ ℝ)
    (P : Matrix ι κ ℝ) (S T E : Matrix ι δ ℝ) (q : ℝ) (row : MotCons ι κ δ) :
    (motConstraintMatrix V *ᵥ packMotVar (P, S, T, E, q)) row = match row with
      | Sum.inl i => ∑ j, P i j | Sum.inr (Sum.inl j) => ∑ i, P i j
      | Sum.inr (Sum.inr (Sum.inl (i, k))) => (P * V - E + S) i k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => (P * V + E - T) i k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => (∑ i, ∑ k, E i k) + q := by
  classical
  have hv {i : ι} {k : δ} : ∑ i', ∑ j, (if i' = i then V j k else 0) * P i' j = (P * V) i k := by
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Matrix.mulVec, dotProduct, sum_motVar']; simp_rw [motConstraintMatrix_apply_eq]
  rcases row with i | j | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
  · simp only [packMotVar_inl, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · rw [Finset.sum_comm]; simp only [packMotVar_inl, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · simp only [packMotVar_inl, packMotVar_inr_inl, packMotVar_inr_inr_inl,
      packMotVar_inr_inr_inr_inl, packMotVar_inr_inr_inr_inr, zero_mul, Finset.sum_const_zero,
      add_zero, hv, (sum_prod_ite i k 1 (fun a b ↦ S a b)).1,
      (sum_prod_ite i k (-1) (fun a b ↦ E a b)).1, Matrix.add_apply, Matrix.sub_apply]; ring
  · simp only [packMotVar_inl, packMotVar_inr_inl, packMotVar_inr_inr_inl,
      packMotVar_inr_inr_inr_inl, packMotVar_inr_inr_inr_inr, zero_mul, Finset.sum_const_zero,
      add_zero, hv, (sum_prod_ite i k (-1) (fun a b ↦ T a b)).1,
      (sum_prod_ite i k 1 (fun a b ↦ E a b)).1, Matrix.sub_apply, Matrix.add_apply]; ring
  · simp [packMotVar_inr_inr_inr_inl, packMotVar_inr_inr_inr_inr]

private lemma motConstraintMatrix_transpose_mulVec_packMotDual (V : Matrix κ δ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (col : MotVar ι κ δ) :
    ((motConstraintMatrix V)ᵀ *ᵥ packMotDual (x, y, A, B, u)) col = match col with
      | Sum.inl (i, j) => x i + y j + ∑ k, (A i k + B i k) * V j k
      | Sum.inr (Sum.inl (i, k)) => A i k | Sum.inr (Sum.inr (Sum.inl (i, k))) => -B i k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => u - A i k + B i k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => u := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_motCons]
  simp only [Matrix.transpose_apply, motConstraintMatrix_apply_eq, packMotDual_inl,
    packMotDual_inr_inl, packMotDual_inr_inr_inl, packMotDual_inr_inr_inr_inl,
    packMotDual_inr_inr_inr_inr]
  rcases col with ⟨i, j⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
  · simp only [zero_mul, add_zero]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single j (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, one_mul, ← Finset.sum_add_distrib, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    exact (sum_prod_ite i k 1 (fun a b ↦ A a b)).2.trans (one_mul _)
  · simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    exact (sum_prod_ite i k (-1) (fun a b ↦ B a b)).2.trans (by ring)
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul,
      (sum_prod_ite i k (-1) (fun a b ↦ A a b)).2,
      (sum_prod_ite i k 1 (fun a b ↦ B a b)).2]; ring
  · simp

/-- Lagrangian of the entropic MOT problem (`\label{appendix: primal-dual}`, lines 702–704). -/
noncomputable def motLagrangian (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (P : Matrix ι κ ℝ) (S T E : Matrix ι δ ℝ) (q : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : ℝ :=
  matrixDot C P + η⁻¹ * ((∑ i, ∑ j, P i j * Real.log (P i j)) +
    (∑ i, ∑ k, S i k * Real.log (S i k)) + (∑ i, ∑ k, T i k * Real.log (T i k)) +
    (∑ i, ∑ k, E i k * Real.log (E i k)) + q * Real.log q) - x ⬝ᵥ (P *ᵥ 1 - r) -
    y ⬝ᵥ (Pᵀ *ᵥ 1 - c) - matrixDot A (P * V - E - W + S) -
    matrixDot B (P * V + E - W - T) - u * ((∑ i, ∑ k, E i k) + q - ε)
theorem motLagrangian_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (P : Matrix ι κ ℝ) (S T E : Matrix ι δ ℝ) (q : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motLagrangian C V W r c ε η P S T E q x y A B u = matrixDot C P +
      η⁻¹ * ((∑ i, ∑ j, P i j * Real.log (P i j)) + (∑ i, ∑ k, S i k * Real.log (S i k)) +
        (∑ i, ∑ k, T i k * Real.log (T i k)) + (∑ i, ∑ k, E i k * Real.log (E i k)) +
        q * Real.log q) - x ⬝ᵥ (P *ᵥ 1 - r) - y ⬝ᵥ (Pᵀ *ᵥ 1 - c) -
      matrixDot A (P * V - E - W + S) - matrixDot B (P * V + E - W - T) -
      u * ((∑ i, ∑ k, E i k) + q - ε) := rfl

/-- `motLagrangian` coincides with `LinearProgramming.entropicLpLagrangian` via `packMotVar` and
`packMotDual`. -/
theorem motLagrangian_eq_entropicLpLagrangian (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (P : Matrix ι κ ℝ)
    (S T E : Matrix ι δ ℝ) (q : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motLagrangian C V W r c ε η P S T E q x y A B u =
      LinearProgramming.entropicLpLagrangian (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η (packMotVar (P, S, T, E, q)) (packMotDual (x, y, A, B, u)) := by
  rw [motLagrangian_def, LinearProgramming.entropicLpLagrangian_def,
    ← motEntropicObj_eq_lpEntropicObj, motEntropicObj_def, unpackMotVar_packMotVar,
    lpNegEntropy_packMotVar]
  have hdot : packMotDual (x, y, A, B, u) ⬝ᵥ
      (motConstraintMatrix V *ᵥ packMotVar (P, S, T, E, q) - motRhs r c W ε) =
      x ⬝ᵥ (P *ᵥ 1 - r) + y ⬝ᵥ (Pᵀ *ᵥ 1 - c) + matrixDot A (P * V - E - W + S) +
        matrixDot B (P * V + E - W - T) + u * ((∑ i, ∑ k, E i k) + q - ε) := by
    rw [dotProduct, sum_motCons]
    simp_rw [Pi.sub_apply, motConstraintMatrix_mulVec_packMotVar, motRhs_apply, packMotDual_inl,
      packMotDual_inr_inl, packMotDual_inr_inr_inl, packMotDual_inr_inr_inr_inl,
      packMotDual_inr_inr_inr_inr]
    simp only [dotProduct, Pi.sub_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
      Pi.one_apply, mul_one, matrixDot_def, Matrix.add_apply, Matrix.sub_apply]
    rw [show (∑ i, ∑ k, A i k * ((P * V) i k - E i k + S i k - W i k)) =
          ∑ i, ∑ k, A i k * ((P * V) i k - E i k - W i k + S i k) from
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (∑ i, ∑ k, B i k * ((P * V) i k + E i k - T i k - W i k)) =
          ∑ i, ∑ k, B i k * ((P * V) i k + E i k - W i k - T i k) from
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [hdot]; ring
end LagrangianAndDuality

/-! ### 2. Gibbs Recovery, Fang Dual Functional, and Minimax Elimination -/
section GibbsBlocks
/-- Gibbs transport plan
`P_{ij} = exp(η (-C_{ij} + ∑_k (A_{ik} + B_{ik}) V_{jk} + x_i + y_j) - 1)`. -/
noncomputable def motGibbsPlan {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.exp (η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i + y j) - 1)
theorem motGibbsPlan_def {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) : motGibbsPlan C V η x y A B =
      Matrix.of fun i j ↦
        Real.exp (η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i + y j) - 1) := rfl
@[simp, grind =] theorem motGibbsPlan_apply {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (i : ι) (j : κ) :
    motGibbsPlan C V η x y A B i j =
      Real.exp (η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i + y j) - 1) := rfl
/-- Strict positivity of every entry of `motGibbsPlan`. -/
theorem motGibbsPlan_pos {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (i : ι) (j : κ) :
    0 < motGibbsPlan C V η x y A B i j := Real.exp_pos _
/-- Gibbs slack recovery `S_{ik} = exp(η A_{ik} - 1)`. -/
noncomputable def motGibbsS {ι δ : Type*} (η : ℝ) (A : Matrix ι δ ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun i k ↦ Real.exp (η * A i k - 1)
theorem motGibbsS_def {ι δ : Type*} (η : ℝ) (A : Matrix ι δ ℝ) :
    motGibbsS η A = Matrix.of fun i k ↦ Real.exp (η * A i k - 1) := rfl
@[simp, grind =] theorem motGibbsS_apply {ι δ : Type*} (η : ℝ) (A : Matrix ι δ ℝ) (i : ι) (k : δ) :
    motGibbsS η A i k = Real.exp (η * A i k - 1) := rfl
/-- Gibbs slack recovery `T_{ik} = exp(-η B_{ik} - 1)`. -/
noncomputable def motGibbsT {ι δ : Type*} (η : ℝ) (B : Matrix ι δ ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun i k ↦ Real.exp (-η * B i k - 1)
theorem motGibbsT_def {ι δ : Type*} (η : ℝ) (B : Matrix ι δ ℝ) :
    motGibbsT η B = Matrix.of fun i k ↦ Real.exp (-η * B i k - 1) := rfl
@[simp, grind =] theorem motGibbsT_apply {ι δ : Type*} (η : ℝ) (B : Matrix ι δ ℝ) (i : ι) (k : δ) :
    motGibbsT η B i k = Real.exp (-η * B i k - 1) := rfl
/-- Gibbs slack recovery `E_{ik} = exp(η (u - A_{ik} + B_{ik}) - 1)`. -/
noncomputable def motGibbsE {ι δ : Type*} (η : ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun i k ↦ Real.exp (η * (u - A i k + B i k) - 1)
theorem motGibbsE_def {ι δ : Type*} (η : ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motGibbsE η A B u = Matrix.of fun i k ↦ Real.exp (η * (u - A i k + B i k) - 1) := rfl
@[simp, grind =] theorem motGibbsE_apply {ι δ : Type*} (η : ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    (i : ι) (k : δ) : motGibbsE η A B u i k = Real.exp (η * (u - A i k + B i k) - 1) := rfl
/-- Gibbs scalar slack recovery `q = exp(η u - 1)`. -/
noncomputable def motGibbsQ (η u : ℝ) : ℝ := Real.exp (η * u - 1)
theorem motGibbsQ_def (η u : ℝ) : motGibbsQ η u = Real.exp (η * u - 1) := rfl
end GibbsBlocks

section DualAndAttainment
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Unpacking `entropicLpGibbs` for `(motConstraintMatrix V, motCost C)` recovers the five
explicit Gibbs blocks `(motGibbsPlan, motGibbsS, motGibbsT, motGibbsE, motGibbsQ)`. -/
theorem unpackMotVar_entropicLpGibbs (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    unpackMotVar (LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
        (packMotDual (x, y, A, B, u))) =
      (motGibbsPlan C V η x y A B, motGibbsS η A, motGibbsT η B,
        motGibbsE η A B u, motGibbsQ η u) := by
  rw [unpackMotVar_eq]
  ext <;> simp only [Matrix.of_apply, LinearProgramming.entropicLpGibbs_apply, Pi.sub_apply,
    motConstraintMatrix_transpose_mulVec_packMotDual, motCost_apply, motGibbsPlan_apply,
    motGibbsS_apply, motGibbsT_apply, motGibbsE_apply, motGibbsQ_def] <;>
    exact congrArg Real.exp (by ring)

private lemma entropicLpGibbs_motConstraintMatrix_eq (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
        (packMotDual (x, y, A, B, u)) =
      packMotVar (motGibbsPlan C V η x y A B, motGibbsS η A, motGibbsT η B,
        motGibbsE η A B u, motGibbsQ η u) := by
  rw [← unpackMotVar_entropicLpGibbs, packMotVar_unpackMotVar]

/-- Unconstrained Fang dual objective `f(x, y, A, B, u)`. -/
noncomputable def motDual (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : ℝ :=
  -η⁻¹ * ∑ i, ∑ j, Real.exp (η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i + y j) - 1) +
    (∑ i, x i * r i) + (∑ j, y j * c j) + (∑ i, ∑ k, (A i k + B i k) * W i k) +
    ε * u - η⁻¹ * Real.exp (η * u - 1) -
    η⁻¹ * ∑ i, ∑ k, (Real.exp (η * A i k - 1) + Real.exp (-η * B i k - 1) +
      Real.exp (η * (u - A i k + B i k) - 1))
theorem motDual_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDual C V W r c ε η x y A B u =
      -η⁻¹ * ∑ i, ∑ j, Real.exp (η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i + y j) - 1) +
        (∑ i, x i * r i) + (∑ j, y j * c j) + (∑ i, ∑ k, (A i k + B i k) * W i k) +
        ε * u - η⁻¹ * Real.exp (η * u - 1) -
        η⁻¹ * ∑ i, ∑ k, (Real.exp (η * A i k - 1) + Real.exp (-η * B i k - 1) +
          Real.exp (η * (u - A i k + B i k) - 1)) := rfl

/-- `motDual` coincides with `LinearProgramming.entropicLpDual` via `packMotDual`. -/
theorem motDual_eq_entropicLpDual (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDual C V W r c ε η x y A B u =
      LinearProgramming.entropicLpDual (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η (packMotDual (x, y, A, B, u)) := by
  rw [motDual_def, LinearProgramming.entropicLpDual_def, entropicLpGibbs_motConstraintMatrix_eq,
    dotProduct, sum_motCons, sum_motVar']; simp_rw [motRhs_apply]
  simp only [packMotDual_inl, packMotDual_inr_inl, packMotDual_inr_inr_inl,
    packMotDual_inr_inr_inr_inl, packMotDual_inr_inr_inr_inr, packMotVar_inl, packMotVar_inr_inl,
    packMotVar_inr_inr_inl, packMotVar_inr_inr_inr_inl, packMotVar_inr_inr_inr_inr,
    motGibbsPlan_apply, motGibbsS_apply, motGibbsT_apply, motGibbsE_apply, motGibbsQ_def,
    add_mul, Finset.sum_add_distrib]
  simp_rw [mul_comm (r _), mul_comm (c _), mul_comm (W _ _)]; ring

private lemma motDual_tuple_eq (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (d : MotDualTuple ι κ δ) :
    motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 =
      LinearProgramming.entropicLpDual (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η (packMotDual d) := by
  rcases d with ⟨_, _, _, _, _⟩; exact motDual_eq_entropicLpDual _ _ _ _ _ _ _ _ _ _ _ _

/-- Dual elimination identity (Appendix B.1 Eq. 706 & 722): `motDual` equals `motLagrangian`
at the five Gibbs blocks. -/
theorem motDual_eq_motLagrangian_gibbs (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDual C V W r c ε η x y A B u =
      motLagrangian C V W r c ε η (motGibbsPlan C V η x y A B) (motGibbsS η A) (motGibbsT η B)
        (motGibbsE η A B u) (motGibbsQ η u) x y A B u := by
  have hmin := (LinearProgramming.isMinOn_entropicLpLagrangian_gibbs (M := motConstraintMatrix V)
    (b := motRhs r c W ε) (c := motCost C) hη (packMotDual (x, y, A, B, u))).1
  rw [entropicLpGibbs_motConstraintMatrix_eq, ← motLagrangian_eq_entropicLpLagrangian,
    ← motDual_eq_entropicLpDual] at hmin; exact hmin.symm

/-- Pointwise Lagrangian lower bound: for `0 < η` and nonnegative `(P, S, T, E, q)`,
`motDual ≤ motLagrangian`. -/
theorem motDual_le_motLagrangian (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) {P : Matrix ι κ ℝ}
    {S T E : Matrix ι δ ℝ} {q : ℝ} (hP : ∀ i j, 0 ≤ P i j) (hS : ∀ i k, 0 ≤ S i k)
    (hT : ∀ i k, 0 ≤ T i k) (hE : ∀ i k, 0 ≤ E i k) (hq : 0 ≤ q) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDual C V W r c ε η x y A B u ≤ motLagrangian C V W r c ε η P S T E q x y A B u := by
  rw [motDual_eq_entropicLpDual, motLagrangian_eq_entropicLpLagrangian]
  refine LinearProgramming.entropicLpDual_le_entropicLpLagrangian hη ?_ _
  intro v; rcases v with ⟨i, j⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
  exacts [hP i j, hS i k, hT i k, hE i k, hq]

/-- The five Gibbs blocks globally minimize `motLagrangian` over nonnegative `(P, S, T, E, q)`. -/
theorem isMinOn_motLagrangian_gibbs (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    IsMinOn (fun p : MotSlack ι κ δ ↦
        motLagrangian C V W r c ε η p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x y A B u)
      {p : MotSlack ι κ δ | (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2.1 i k) ∧
        (∀ i k, 0 ≤ p.2.2.1 i k) ∧ (∀ i k, 0 ≤ p.2.2.2.1 i k) ∧ 0 ≤ p.2.2.2.2}
      (motGibbsPlan C V η x y A B, motGibbsS η A, motGibbsT η B,
        motGibbsE η A B u, motGibbsQ η u) := by
  rintro ⟨P, S, T, E, q⟩ ⟨hP, hS, hT, hE, hq⟩
  change motLagrangian C V W r c ε η (motGibbsPlan C V η x y A B) (motGibbsS η A)
      (motGibbsT η B) (motGibbsE η A B u) (motGibbsQ η u) x y A B u ≤
    motLagrangian C V W r c ε η P S T E q x y A B u
  rw [← motDual_eq_motLagrangian_gibbs C V W r c ε hη x y A B u]
  exact motDual_le_motLagrangian C V W r c ε hη hP hS hT hE hq x y A B u

private lemma isMaxOn_motDual_iff_entropicLpDual {C : Matrix ι κ ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {r : ι → ℝ} {c : κ → ℝ} {ε η : ℝ} (dStar : MotDualTuple ι κ δ) :
    IsMaxOn (fun d : MotDualTuple ι κ δ ↦
        motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) Set.univ dStar ↔
      IsMaxOn (LinearProgramming.entropicLpDual (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η) Set.univ (packMotDual dStar) := by
  simp only [isMaxOn_iff, Set.mem_univ, forall_const, motDual_tuple_eq]
  exact ⟨fun h lam ↦ by simpa only [packMotDual_unpackMotDual] using h (unpackMotDual lam),
    fun h d ↦ h (packMotDual d)⟩

/-- Global concavity of the Fang MOT dual `motDual` on `MotDualTuple ι κ δ` for `0 < η`. -/
theorem concaveOn_motDual (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) :
    ConcaveOn ℝ Set.univ (fun d : MotDualTuple ι κ δ ↦
      motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) := by
  have hconv := LinearProgramming.concaveOn_entropicLpDual (motConstraintMatrix V)
    (motRhs r c W ε) (motCost C) hη
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
  simp only [motDual_tuple_eq, packMotDual_add, packMotDual_smul]
  exact hconv.2 (Set.mem_univ (packMotDual d₁)) (Set.mem_univ (packMotDual d₂)) ha hb hab

/-- Weak duality for entropic MOT: for `0 < η` and feasible `(P, S, T, E, q)`,
`motDual ≤ motEntropicObj`. -/
theorem motDual_le_motEntropicObj (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) {P : Matrix ι κ ℝ}
    {S T E : Matrix ι δ ℝ} {q : ℝ} (hfeas : (P, S, T, E, q) ∈ motSlackFeasible r c V W ε)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDual C V W r c ε η x y A B u ≤ motEntropicObj C η (packMotVar (P, S, T, E, q)) := by
  rw [motDual_eq_entropicLpDual, motEntropicObj_eq_lpEntropicObj]
  refine LinearProgramming.entropicLpDual_le_lpEntropicObj hη ?_ _
  rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar]; exact hfeas

/-- Zero-gap characterization: for `0 < η` and feasible `(P, S, T, E, q)`, equality
`motDual = motEntropicObj` holds iff `(P, S, T, E, q)` equals the five Gibbs blocks. -/
theorem motDual_eq_motEntropicObj_iff (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) {P : Matrix ι κ ℝ}
    {S T E : Matrix ι δ ℝ} {q : ℝ} (hfeas : (P, S, T, E, q) ∈ motSlackFeasible r c V W ε)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDual C V W r c ε η x y A B u = motEntropicObj C η (packMotVar (P, S, T, E, q)) ↔
      P = motGibbsPlan C V η x y A B ∧ S = motGibbsS η A ∧ T = motGibbsT η B ∧
        E = motGibbsE η A B u ∧ q = motGibbsQ η u := by
  rw [motDual_eq_entropicLpDual, motEntropicObj_eq_lpEntropicObj]
  have hz : packMotVar (P, S, T, E, q) ∈
      LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
    rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar]; exact hfeas
  rw [LinearProgramming.entropicLpDual_eq_lpEntropicObj_iff hη hz (packMotDual (x, y, A, B, u)),
    entropicLpGibbs_motConstraintMatrix_eq]
  refine ⟨fun heq ↦ ?_, fun ⟨hP, hS, hT, hE, hq⟩ ↦ by subst hP hS hT hE hq; rfl⟩
  have hu := congrArg unpackMotVar heq
  rw [unpackMotVar_packMotVar, unpackMotVar_packMotVar] at hu; simpa [Prod.mk.injEq] using hu

private lemma motSlackFeasible_nonempty_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} : (motSlackFeasible r c V W ε).Nonempty ↔
      (LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨packMotVar p,
      by rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar]; exact hp⟩,
    fun ⟨z, hz⟩ ↦ ⟨unpackMotVar z, mem_entropicLpFeasible_motConstraintMatrix_iff.mp hz⟩⟩
private lemma motSlackStrictFeasible_nonempty_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} : (motSlackStrictFeasible r c V W ε).Nonempty ↔
      (LinearProgramming.entropicLpStrictFeasible (motConstraintMatrix V)
        (motRhs r c W ε)).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨packMotVar p, by
      rw [mem_entropicLpStrictFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar]; exact hp⟩,
    fun ⟨z, hz⟩ ↦ ⟨unpackMotVar z, mem_entropicLpStrictFeasible_motConstraintMatrix_iff.mp hz⟩⟩

/-- **Strong Duality for Entropic MOT**: whenever `motSlackFeasible r c V W ε` is nonempty and
`0 < η`, the primal infimum of `motEntropicObj` equals the unconstrained supremum of `motDual`. -/
theorem sInf_motEntropicObj_eq_sSup_motDual (C : Matrix ι κ ℝ) {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {r : ι → ℝ} {c : κ → ℝ} {ε : ℝ}
    (hne : (motSlackFeasible r c V W ε).Nonempty) {η : ℝ} (hη : 0 < η) :
    sInf ((fun p : MotSlack ι κ δ ↦ motEntropicObj C η (packMotVar p)) ''
        motSlackFeasible r c V W ε) =
      sSup (Set.range fun d : MotDualTuple ι κ δ ↦
        motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) := by
  have himg : ((fun p : MotSlack ι κ δ ↦ motEntropicObj C η (packMotVar p)) ''
        motSlackFeasible r c V W ε) =
      LinearProgramming.lpEntropicObj (motCost C) η ''
        LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
    ext v; exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨packMotVar p, by
        rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar]; exact hp,
        (motEntropicObj_eq_lpEntropicObj C η (packMotVar p)).symm.trans hv⟩,
      fun ⟨z, hz, hv⟩ ↦ ⟨unpackMotVar z, mem_entropicLpFeasible_motConstraintMatrix_iff.mp hz, by
        dsimp only; rw [packMotVar_unpackMotVar, motEntropicObj_eq_lpEntropicObj, hv]⟩⟩
  have hrng : (Set.range fun d : MotDualTuple ι κ δ ↦
        motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) =
      Set.range (LinearProgramming.entropicLpDual (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η) := by
    ext v; exact ⟨fun ⟨d, hv⟩ ↦ ⟨packMotDual d, (motDual_tuple_eq _ _ _ _ _ _ _ d).symm.trans hv⟩,
      fun ⟨lam, hv⟩ ↦ ⟨unpackMotDual lam, by
        dsimp only; rw [motDual_tuple_eq, packMotDual_unpackMotDual, hv]⟩⟩
  rw [himg, hrng]
  exact LinearProgramming.sInf_lpEntropicObj_eq_sSup_entropicLpDual
    (motSlackFeasible_nonempty_iff.mp hne) (motCost C) hη

/-- Dual maximization equivalence: for `0 < η`, `motDual` attains a global maximum iff
`motSlackStrictFeasible r c V W ε` is nonempty. -/
theorem exists_isMaxOn_motDual_iff (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) :
    (∃ dStar : MotDualTuple ι κ δ,
        IsMaxOn (fun d : MotDualTuple ι κ δ ↦
            motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) Set.univ dStar) ↔
      (motSlackStrictFeasible r c V W ε).Nonempty := by
  rw [motSlackStrictFeasible_nonempty_iff,
    ← LinearProgramming.exists_isMaxOn_entropicLpDual_iff (M := motConstraintMatrix V)
      (b := motRhs r c W ε) (c := motCost C) hη]
  exact ⟨fun ⟨dStar, hd⟩ ↦ ⟨packMotDual dStar, (isMaxOn_motDual_iff_entropicLpDual dStar).mp hd⟩,
    fun ⟨lam, hlam⟩ ↦ ⟨unpackMotDual lam, (isMaxOn_motDual_iff_entropicLpDual _).mpr
      (by rwa [packMotDual_unpackMotDual])⟩⟩

/-- **Joint Primal–Dual Gibbs Attainment for Entropic MOT**: under strict feasibility and `0 < η`,
there exists a dual maximizer `(xStar, yStar, AStar, BStar, uStar)` whose Gibbs recovery is strictly
feasible, uniquely minimizes `motEntropicObj` on `motSlackFeasible`, and attains zero gap. -/
theorem exists_isMaxOn_motDual_and_gibbs_isMinOn (C : Matrix ι κ ℝ) {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {r : ι → ℝ} {c : κ → ℝ} {ε : ℝ}
    (hsf : (motSlackStrictFeasible r c V W ε).Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ xStar yStar AStar BStar uStar,
      IsMaxOn (fun d : MotDualTuple ι κ δ ↦
          motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
        Set.univ (xStar, yStar, AStar, BStar, uStar) ∧
      let gStar : MotSlack ι κ δ :=
        (motGibbsPlan C V η xStar yStar AStar BStar, motGibbsS η AStar,
          motGibbsT η BStar, motGibbsE η AStar BStar uStar, motGibbsQ η uStar)
      gStar ∈ motSlackStrictFeasible r c V W ε ∧
      IsMinOn (fun p : MotSlack ι κ δ ↦ motEntropicObj C η (packMotVar p))
        (motSlackFeasible r c V W ε) gStar ∧
      (∀ p ∈ motSlackFeasible r c V W ε,
        IsMinOn (fun q : MotSlack ι κ δ ↦ motEntropicObj C η (packMotVar q))
          (motSlackFeasible r c V W ε) p → p = gStar) ∧
      motDual C V W r c ε η xStar yStar AStar BStar uStar =
        motEntropicObj C η (packMotVar gStar) := by
  obtain ⟨lamStar, hmax, hstrict, hmin, huniq, hgap⟩ :=
    LinearProgramming.exists_isMaxOn_entropicLpDual_and_gibbs_isMinOn
      (motSlackStrictFeasible_nonempty_iff.mp hsf) (motCost C) hη
  rcases hunpack : unpackMotDual lamStar with ⟨xStar, yStar, AStar, BStar, uStar⟩
  have hlam : lamStar = packMotDual (xStar, yStar, AStar, BStar, uStar) := by
    rw [← hunpack, packMotDual_unpackMotDual]
  subst hlam
  have hgibbs := entropicLpGibbs_motConstraintMatrix_eq C V η xStar yStar AStar BStar uStar
  refine ⟨xStar, yStar, AStar, BStar, uStar,
    (isMaxOn_motDual_iff_entropicLpDual _).mpr hmax, ?_, ?_, ?_, ?_⟩
  · rwa [hgibbs, mem_entropicLpStrictFeasible_motConstraintMatrix_iff,
      unpackMotVar_packMotVar] at hstrict
  · intro p hp
    have hz : packMotVar p ∈
        LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
      rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar]; exact hp
    have hle := hmin hz
    change LinearProgramming.lpEntropicObj (motCost C) η _ ≤
      LinearProgramming.lpEntropicObj (motCost C) η _ at hle
    rwa [hgibbs, ← motEntropicObj_eq_lpEntropicObj, ← motEntropicObj_eq_lpEntropicObj] at hle
  · intro p hp hpmin
    have hz : packMotVar p ∈
        LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
      rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar]; exact hp
    have hzmin : IsMinOn (LinearProgramming.lpEntropicObj (motCost C) η)
        (LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε))
        (packMotVar p) := fun w hw ↦ by
      have hpw := hpmin (mem_entropicLpFeasible_motConstraintMatrix_iff.mp hw)
      change motEntropicObj C η (packMotVar p) ≤ motEntropicObj C η (packMotVar (unpackMotVar w))
        at hpw
      rwa [packMotVar_unpackMotVar, motEntropicObj_eq_lpEntropicObj,
        motEntropicObj_eq_lpEntropicObj] at hpw
    have hu := congrArg unpackMotVar (hgibbs ▸ huniq (packMotVar p) hz hzmin)
    rwa [unpackMotVar_packMotVar, unpackMotVar_packMotVar] at hu
  · rw [motDual_eq_entropicLpDual, hgap, hgibbs, ← motEntropicObj_eq_lpEntropicObj]
end DualAndAttainment

/-! ### 3. Fréchet Calculus, Block Gradients, Scaling Optimality, and Reduced Hessian -/
section KappaDelta
variable {ι κ δ : Type*} [Fintype κ] [Fintype δ]
/-- `x`-gradient block `r - P *ᵥ 1` of the Fang MOT dual. -/
noncomputable def motDualGradX (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (r : ι → ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) : ι → ℝ :=
  fun i ↦ r i - ∑ j, motGibbsPlan C V η x y A B i j
theorem motDualGradX_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (r : ι → ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) :
    motDualGradX C V r η x y A B = fun i ↦ r i - ∑ j, motGibbsPlan C V η x y A B i j := rfl
@[simp, grind =] theorem motDualGradX_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (r : ι → ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (i : ι) :
    motDualGradX C V r η x y A B i = r i - ∑ j, motGibbsPlan C V η x y A B i j := rfl
/-- `A`-gradient block `W - (P * V - E + S)` of the Fang MOT dual. -/
noncomputable def motDualGradA (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : Matrix ι δ ℝ := Matrix.of fun i k ↦
  W i k - (motGibbsPlan C V η x y A B * V - motGibbsE η A B u + motGibbsS η A) i k
theorem motDualGradA_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : motDualGradA C V W η x y A B u =
      Matrix.of fun i k ↦
        W i k - (motGibbsPlan C V η x y A B * V - motGibbsE η A B u + motGibbsS η A) i k := rfl
@[simp, grind =] theorem motDualGradA_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι)
    (k : δ) : motDualGradA C V W η x y A B u i k =
      W i k - (motGibbsPlan C V η x y A B * V - motGibbsE η A B u + motGibbsS η A) i k := rfl
/-- `B`-gradient block `W - (P * V + E - T)` of the Fang MOT dual. -/
noncomputable def motDualGradB (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : Matrix ι δ ℝ := Matrix.of fun i k ↦
  W i k - (motGibbsPlan C V η x y A B * V + motGibbsE η A B u - motGibbsT η B) i k
theorem motDualGradB_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : motDualGradB C V W η x y A B u =
      Matrix.of fun i k ↦
        W i k - (motGibbsPlan C V η x y A B * V + motGibbsE η A B u - motGibbsT η B) i k := rfl
@[simp, grind =] theorem motDualGradB_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι)
    (k : δ) : motDualGradB C V W η x y A B u i k =
      W i k - (motGibbsPlan C V η x y A B * V + motGibbsE η A B u - motGibbsT η B) i k := rfl
/-- Sinkhorn row-scaling update `x'_i = x_i + (log (r_i) - log (∑_j P_{ij})) / η`. -/
noncomputable def motRowScaleX (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (r : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i + (Real.log (r i) - Real.log (∑ j, motGibbsPlan C V η x y A B i j)) / η
theorem motRowScaleX_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (r : ι → ℝ) : motRowScaleX C V η x y A B r =
      fun i ↦ x i + (Real.log (r i) - Real.log (∑ j, motGibbsPlan C V η x y A B i j)) / η := rfl
@[simp, grind =] theorem motRowScaleX_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (r : ι → ℝ) (i : ι) :
    motRowScaleX C V η x y A B r i =
      x i + (Real.log (r i) - Real.log (∑ j, motGibbsPlan C V η x y A B i j)) / η := rfl
/-- Exact row-sum identity `P' *ᵥ 1 = r` after `motRowScaleX` when `[Nonempty κ]`, `η ≠ 0`,
and `r > 0`. -/
theorem motGibbsPlan_motRowScaleX_rowSums [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    motGibbsPlan C V η (motRowScaleX C V η x y A B r) y A B *ᵥ 1 = r := by
  ext i; let S : ℝ := ∑ j, motGibbsPlan C V η x y A B i j
  have hSpos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ motGibbsPlan_pos C V η x y A B i j) Finset.univ_nonempty
  have hplan (j : κ) : motGibbsPlan C V η (motRowScaleX C V η x y A B r) y A B i j =
      motGibbsPlan C V η x y A B i j * (r i / S) := by
    rw [motGibbsPlan_apply, motGibbsPlan_apply, motRowScaleX_apply,
      show η * (-C i j + ∑ k, (A i k + B i k) * V j k +
          (x i + (Real.log (r i) - Real.log S) / η) + y j) - 1 =
        (η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i + y j) - 1) +
          (Real.log (r i) - Real.log S) by field_simp [hη]; ring,
      Real.exp_add, Real.exp_sub (Real.log (r i)), Real.exp_log (hr i),
      Real.exp_log hSpos, div_eq_mul_inv]
  rw [Matrix.mulVec, dotProduct]; simp only [Pi.one_apply, mul_one, hplan, ← Finset.sum_mul]
  exact mul_div_cancel₀ _ hSpos.ne'
end KappaDelta

section IotaDelta
variable {ι κ δ : Type*} [Fintype ι] [Fintype δ]
/-- `y`-gradient block `c - Pᵀ *ᵥ 1` of the Fang MOT dual. -/
noncomputable def motDualGradY (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (c : κ → ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) : κ → ℝ :=
  fun j ↦ c j - ∑ i, motGibbsPlan C V η x y A B i j
theorem motDualGradY_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (c : κ → ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) :
    motDualGradY C V c η x y A B = fun j ↦ c j - ∑ i, motGibbsPlan C V η x y A B i j := rfl
@[simp, grind =] theorem motDualGradY_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (c : κ → ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (j : κ) :
    motDualGradY C V c η x y A B j = c j - ∑ i, motGibbsPlan C V η x y A B i j := rfl
/-- `u`-gradient block `ε - (∑_{i,k} E_{ik} + q)` of the Fang MOT dual. -/
noncomputable def motDualGradU (ε η : ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : ℝ :=
  ε - ((∑ i, ∑ k, motGibbsE η A B u i k) + motGibbsQ η u)
theorem motDualGradU_def (ε η : ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualGradU (ι := ι) (δ := δ) ε η A B u =
      ε - ((∑ i, ∑ k, motGibbsE η A B u i k) + motGibbsQ η u) := rfl
/-- Sinkhorn column-scaling update `y'_j = y_j + (log (c_j) - log (∑_i P_{ij})) / η`. -/
noncomputable def motColScaleY (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (c : κ → ℝ) : κ → ℝ :=
  fun j ↦ y j + (Real.log (c j) - Real.log (∑ i, motGibbsPlan C V η x y A B i j)) / η
theorem motColScaleY_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (c : κ → ℝ) : motColScaleY C V η x y A B c =
      fun j ↦ y j + (Real.log (c j) - Real.log (∑ i, motGibbsPlan C V η x y A B i j)) / η := rfl
@[simp, grind =] theorem motColScaleY_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (c : κ → ℝ) (j : κ) :
    motColScaleY C V η x y A B c j =
      y j + (Real.log (c j) - Real.log (∑ i, motGibbsPlan C V η x y A B i j)) / η := rfl
/-- Exact column-sum identity `(P')ᵀ *ᵥ 1 = c` after `motColScaleY` when `[Nonempty ι]`, `η ≠ 0`,
and `c > 0`. -/
theorem motGibbsPlan_motColScaleY_colSums [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ)
    {c : κ → ℝ} (hc : ∀ j, 0 < c j) :
    (motGibbsPlan C V η x (motColScaleY C V η x y A B c) A B)ᵀ *ᵥ 1 = c := by
  ext j; let S : ℝ := ∑ i, motGibbsPlan C V η x y A B i j
  have hSpos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ motGibbsPlan_pos C V η x y A B i j) Finset.univ_nonempty
  have hplan (i : ι) : motGibbsPlan C V η x (motColScaleY C V η x y A B c) A B i j =
      motGibbsPlan C V η x y A B i j * (c j / S) := by
    rw [motGibbsPlan_apply, motGibbsPlan_apply, motColScaleY_apply,
      show η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i +
          (y j + (Real.log (c j) - Real.log S) / η)) - 1 =
        (η * (-C i j + ∑ k, (A i k + B i k) * V j k + x i + y j) - 1) +
          (Real.log (c j) - Real.log S) by field_simp [hη]; ring,
      Real.exp_add, Real.exp_sub (Real.log (c j)), Real.exp_log (hc j),
      Real.exp_log hSpos, div_eq_mul_inv]
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, Pi.one_apply, mul_one, hplan, ← Finset.sum_mul]
  exact mul_div_cancel₀ _ hSpos.ne'
end IotaDelta

section GEquiv
variable {ι κ δ : Type*}
/-- Reduced constraint index type `g = (x, A, B, u)` for the Sinkhorn-Newton block. -/
abbrev MotGCons (ι δ : Type*) := ι ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit
/-- Reindexing equivalence separating the `κ` column-multiplier block from `MotGCons ι δ`. -/
def motConsEquivG : MotCons ι κ δ ≃ MotGCons ι δ ⊕ κ where
  toFun
    | Sum.inl i => Sum.inl (Sum.inl i) | Sum.inr (Sum.inl j) => Sum.inr j
    | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inl (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inl (Sum.inr (Sum.inr (Sum.inl p)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => Sum.inl (Sum.inr (Sum.inr (Sum.inr u)))
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl i | Sum.inr j => Sum.inr (Sum.inl j)
    | Sum.inl (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inl p))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr u))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))
  left_inv row := by rcases row with _ | _ | _ | _ | _ <;> rfl
  right_inv row := by rcases row with (_ | _ | _ | _) | _ <;> rfl
@[simp, grind =] theorem motConsEquivG_inl (i : ι) :
    (motConsEquivG (κ := κ) (δ := δ)) (Sum.inl i) = Sum.inl (Sum.inl i) := rfl
@[simp, grind =] theorem motConsEquivG_inr_inl (j : κ) :
    (motConsEquivG (ι := ι) (δ := δ)) (Sum.inr (Sum.inl j)) = Sum.inr j := rfl
@[simp, grind =] theorem motConsEquivG_inr_inr_inl (p : ι × δ) :
    (motConsEquivG (κ := κ)) (Sum.inr (Sum.inr (Sum.inl p))) = Sum.inl (Sum.inr (Sum.inl p)) := rfl
@[simp, grind =] theorem motConsEquivG_inr_inr_inr_inl (p : ι × δ) :
    (motConsEquivG (κ := κ)) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =
      Sum.inl (Sum.inr (Sum.inr (Sum.inl p))) := rfl
@[simp, grind =] theorem motConsEquivG_inr_inr_inr_inr (u : Unit) :
    (motConsEquivG (ι := ι) (κ := κ) (δ := δ)) (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) =
      Sum.inl (Sum.inr (Sum.inr (Sum.inr u))) := by cases u; rfl
@[simp, grind =] theorem motConsEquivG_symm_inl_inl (i : ι) :
    (motConsEquivG (κ := κ) (δ := δ)).symm (Sum.inl (Sum.inl i)) = Sum.inl i := rfl
@[simp, grind =] theorem motConsEquivG_symm_inl_inr_inl (p : ι × δ) :
    (motConsEquivG (κ := κ)).symm (Sum.inl (Sum.inr (Sum.inl p))) =
      Sum.inr (Sum.inr (Sum.inl p)) := rfl
@[simp, grind =] theorem motConsEquivG_symm_inl_inr_inr_inl (p : ι × δ) :
    (motConsEquivG (κ := κ)).symm (Sum.inl (Sum.inr (Sum.inr (Sum.inl p)))) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) := rfl
@[simp, grind =] theorem motConsEquivG_symm_inl_inr_inr_inr (u : Unit) :
    (motConsEquivG (ι := ι) (κ := κ) (δ := δ)).symm (Sum.inl (Sum.inr (Sum.inr (Sum.inr u)))) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) := by cases u; rfl
@[simp, grind =] theorem motConsEquivG_symm_inr (j : κ) :
    (motConsEquivG (ι := ι) (δ := δ)).symm (Sum.inr j) = Sum.inr (Sum.inl j) := rfl
/-- Pack `(x, A, B, u)` into a coordinate vector `MotGCons ι δ → ℝ`. -/
def packMotG (x : ι → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : MotGCons ι δ → ℝ
  | Sum.inl i => x i | Sum.inr (Sum.inl (i, k)) => A i k
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => B i k | Sum.inr (Sum.inr (Sum.inr ())) => u
@[simp, grind =] theorem packMotG_inl (x : ι → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (i : ι) :
    packMotG x A B u (Sum.inl i) = x i := rfl
@[simp, grind =] theorem packMotG_inr_inl (x : ι → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (p : ι × δ) :
    packMotG x A B u (Sum.inr (Sum.inl p)) = A p.1 p.2 := rfl
@[simp, grind =] theorem packMotG_inr_inr_inl (x : ι → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (p : ι × δ) :
    packMotG x A B u (Sum.inr (Sum.inr (Sum.inl p))) = B p.1 p.2 := rfl
@[simp, grind =] theorem packMotG_inr_inr_inr (x : ι → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (t : Unit) :
    packMotG x A B u (Sum.inr (Sum.inr (Sum.inr t))) = u := by cases t; rfl
/-- Reduced constraint matrix on the `g = (x, A, B, u)` block `MotGCons ι δ`. -/
noncomputable def motGConstraintMatrix (V : Matrix κ δ ℝ) :
    Matrix (MotGCons ι δ) (MotVar ι κ δ) ℝ :=
  (motConstraintMatrix V).submatrix (fun g ↦ motConsEquivG.symm (Sum.inl g)) id
theorem motGConstraintMatrix_def (V : Matrix κ δ ℝ) :
    motGConstraintMatrix (ι := ι) V =
      (motConstraintMatrix V).submatrix (fun g ↦ motConsEquivG.symm (Sum.inl g)) id := rfl
@[simp, grind =] theorem motGConstraintMatrix_apply (V : Matrix κ δ ℝ)
    (g : MotGCons ι δ) (v : MotVar ι κ δ) :
    motGConstraintMatrix V g v = motConstraintMatrix V (motConsEquivG.symm (Sum.inl g)) v := rfl
end GEquiv

section CalculusAndScaling
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Full five-block gradient `(∇_x f, ∇_y f, ∇_A f, ∇_B f, ∇_u f)` of `motDual`. -/
noncomputable def motDualGrad (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ)
    (u : ℝ) : MotDualTuple ι κ δ :=
  (motDualGradX C V r η x y A B, motDualGradY C V c η x y A B,
    motDualGradA C V W η x y A B u, motDualGradB C V W η x y A B u, motDualGradU ε η A B u)
theorem motDualGrad_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ)
    (u : ℝ) : motDualGrad C V W r c ε η x y A B u =
      (motDualGradX C V r η x y A B, motDualGradY C V c η x y A B,
        motDualGradA C V W η x y A B u, motDualGradB C V W η x y A B u,
        motDualGradU ε η A B u) := rfl

/-- Packing `motDualGrad` matches `LinearProgramming.entropicLpDualGrad`. -/
theorem packMotDual_motDualGrad (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    packMotDual (motDualGrad C V W r c ε η x y A B u) =
      LinearProgramming.entropicLpDualGrad (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η (packMotDual (x, y, A, B, u)) := by
  ext row
  rw [LinearProgramming.entropicLpDualGrad_apply, entropicLpGibbs_motConstraintMatrix_eq,
    motConstraintMatrix_mulVec_packMotVar, motRhs_apply, motDualGrad_def]
  rcases row with i | j | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩ <;> simp [motDualGradU_def]

/-- **Exact Fréchet Derivative of `motDual`**: for `η ≠ 0`, `motDual ∘ unpackMotDual` is
everywhere Fréchet differentiable on `MotCons ι κ δ → ℝ` with gradient
`packMotDual ∘ motDualGrad`. -/
theorem hasFDerivAt_motDual (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    HasFDerivAt
      (fun lam : MotCons ι κ δ → ℝ ↦
        let d := unpackMotDual lam
        motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
      (∑ row : MotCons ι κ δ,
        packMotDual (motDualGrad C V W r c ε η x y A B u) row •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MotCons ι κ δ ↦ ℝ) row)
      (packMotDual (x, y, A, B, u)) := by
  have hfun : (fun lam : MotCons ι κ δ → ℝ ↦
      let d := unpackMotDual lam
      motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) =
      LinearProgramming.entropicLpDual (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η := by
    ext lam; dsimp only; rw [motDual_tuple_eq, packMotDual_unpackMotDual]
  rw [hfun, packMotDual_motDualGrad]
  exact LinearProgramming.hasFDerivAt_entropicLpDual (motConstraintMatrix V) (motRhs r c W ε)
    (motCost C) hη (packMotDual (x, y, A, B, u))

/-- Directional derivative of `motDual` along `(dx, dy, dA, dB, du)` at `t = 0`. -/
theorem hasDerivAt_motDual_line (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0) (x dx : ι → ℝ) (y dy : κ → ℝ)
    (A dA B dB : Matrix ι δ ℝ) (u du : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ motDual C V W r c ε η (x + t • dx) (y + t • dy) (A + t • dA)
        (B + t • dB) (u + t * du))
      (motDualGradX C V r η x y A B ⬝ᵥ dx + motDualGradY C V c η x y A B ⬝ᵥ dy +
        matrixDot (motDualGradA C V W η x y A B u) dA +
        matrixDot (motDualGradB C V W η x y A B u) dB + motDualGradU ε η A B u * du) 0 := by
  have hd := LinearProgramming.hasDerivAt_entropicLpDual_line (motConstraintMatrix V)
    (motRhs r c W ε) (motCost C) hη (packMotDual (x, y, A, B, u))
    (packMotDual (dx, dy, dA, dB, du))
  have hline : (fun t : ℝ ↦ LinearProgramming.entropicLpDual (motConstraintMatrix V)
      (motRhs r c W ε) (motCost C) η
      (packMotDual (x, y, A, B, u) + t • packMotDual (dx, dy, dA, dB, du))) =
      fun t : ℝ ↦ motDual C V W r c ε η (x + t • dx) (y + t • dy) (A + t • dA)
        (B + t • dB) (u + t * du) := by
    ext t; rw [← packMotDual_smul, ← packMotDual_add, ← motDual_eq_entropicLpDual]; rfl
  have hdot : LinearProgramming.entropicLpDualGrad (motConstraintMatrix V) (motRhs r c W ε)
        (motCost C) η (packMotDual (x, y, A, B, u)) ⬝ᵥ packMotDual (dx, dy, dA, dB, du) =
      motDualGradX C V r η x y A B ⬝ᵥ dx + motDualGradY C V c η x y A B ⬝ᵥ dy +
        matrixDot (motDualGradA C V W η x y A B u) dA +
        matrixDot (motDualGradB C V W η x y A B u) dB + motDualGradU ε η A B u * du := by
    rw [← packMotDual_motDualGrad, dotProduct, sum_motCons, motDualGrad_def]
    simp [dotProduct, matrixDot_def, add_assoc]
  rwa [hline, hdot] at hd

/-- **First-Order Characterization of Dual Maximizers**: for `0 < η`, `(x, y, A, B, u)` globally
maximizes `motDual` iff `motDualGrad C V W r c ε η x y A B u = 0`. -/
theorem isMaxOn_motDual_iff_grad_eq_zero (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    IsMaxOn (fun d : MotDualTuple ι κ δ ↦
        motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
      Set.univ (x, y, A, B, u) ↔ motDualGrad C V W r c ε η x y A B u = 0 := by
  rw [isMaxOn_motDual_iff_entropicLpDual,
    LinearProgramming.isMaxOn_entropicLpDual_iff_grad_eq_zero hη, ← packMotDual_motDualGrad]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, packMotDual_zero]⟩
  have hu := congrArg unpackMotDual h0; rw [unpackMotDual_packMotDual] at hu
  simpa only [← packMotDual_zero, unpackMotDual_packMotDual] using hu

private lemma entropicLpGibbs_reindex {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (e : m₁ ≃ m₂) (M : Matrix m₁ n ℝ) (c : n → ℝ) (η : ℝ) (lam : m₂ → ℝ) :
    LinearProgramming.entropicLpGibbs (M.submatrix e.symm id) c η lam =
      LinearProgramming.entropicLpGibbs M c η (lam ∘ e) := by
  ext j; simp only [LinearProgramming.entropicLpGibbs_apply, Pi.sub_apply]
  refine congrArg (fun t ↦ Real.exp (η * (t - c j) - 1)) ?_
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp

private lemma isMaxOn_motDual_right_iff {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    (e : MotCons ι κ δ ≃ m₁ ⊕ m₂) (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) (u₁ : m₁ → ℝ)
    (f : (m₂ → ℝ) → MotDualTuple ι κ δ)
    (hf : ∀ v : m₂ → ℝ, Sum.elim u₁ v ∘ e = packMotDual (f v)) (v₂ : m₂ → ℝ) :
    IsMaxOn (fun v ↦ let d := f v; motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
        Set.univ v₂ ↔
      ∀ j : m₂, packMotDual (let d := f v₂
        motDualGrad C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
          (e.symm (Sum.inr j)) = 0 := by
  let _inst1 : Fintype m₁ := Fintype.ofFinite m₁
  let _inst2 : Fintype m₂ := Fintype.ofFinite m₂
  let M' := (motConstraintMatrix V).submatrix e.symm id; let b' := motRhs r c W ε ∘ e.symm
  have hfun : (fun v ↦ let d := f v; motDual C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) =
      fun v ↦ LinearProgramming.entropicLpDual M' b' (motCost C) η (Sum.elim u₁ v) := by
    ext v; dsimp only [M', b']; rw [motDual_tuple_eq, ← hf v, LinearProgramming.entropicLpDual_def,
      LinearProgramming.entropicLpDual_def, entropicLpGibbs_reindex]
    congr 1; rw [dotProduct, dotProduct]; exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp).symm
  rw [hfun, LinearProgramming.isMaxOn_entropicLpDual_sumElim_right_iff hη u₁]
  refine forall_congr' fun j ↦ ?_
  have hg : LinearProgramming.entropicLpDualGrad M' b' (motCost C) η (Sum.elim u₁ v₂) (Sum.inr j) =
      packMotDual (let d := f v₂
        motDualGrad C V W r c ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
          (e.symm (Sum.inr j)) := by
    dsimp only [M', b']
    rw [LinearProgramming.entropicLpDualGrad_apply, entropicLpGibbs_reindex, hf v₂]
    rcases f v₂ with ⟨_, _, _, _, _⟩
    rw [packMotDual_motDualGrad, LinearProgramming.entropicLpDualGrad_apply]
    simp [Matrix.mulVec, dotProduct]
  rw [hg]

/-- Optimality of `motColScaleY`: when `[Nonempty ι]`, `0 < η`, and `c > 0`, `motColScaleY`
globally maximizes `y' ↦ motDual C V W r c ε η x y' A B u`. -/
theorem isMaxOn_motDual_motColScaleY [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) {c : κ → ℝ} (hc : ∀ j, 0 < c j) (ε : ℝ) {η : ℝ}
    (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    IsMaxOn (fun y' ↦ motDual C V W r c ε η x y' A B u) Set.univ
      (motColScaleY C V η x y A B c) := by
  refine (isMaxOn_motDual_right_iff motConsEquivG C V W r c ε hη (packMotG x A B u)
    (fun y' ↦ (x, y', A, B, u))
    (fun y' ↦ by ext row; rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> simp) _).mpr fun j ↦ ?_
  have hcol := congrFun (motGibbsPlan_motColScaleY_colSums C V hη.ne' x y A B hc) j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one] at hcol
  simp only [motConsEquivG_symm_inr, packMotDual_inr_inl, motDualGrad_def, motDualGradY_apply]
  rw [hcol, sub_self]

/-- Optimality of `motRowScaleX` (Remark lines 399–401): when `[Nonempty κ]`, `0 < η`, and `r > 0`,
`motRowScaleX` globally maximizes `x' ↦ motDual C V W r c ε η x' y A B u`. -/
theorem isMaxOn_motDual_motRowScaleX [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (c : κ → ℝ) (ε : ℝ) {η : ℝ}
    (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    IsMaxOn (fun x' ↦ motDual C V W r c ε η x' y A B u) Set.univ
      (motRowScaleX C V η x y A B r) := by
  refine (isMaxOn_motDual_right_iff (Equiv.sumComm ι (κ ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit)) C V W r c ε
    hη (fun z ↦ packMotDual (0, y, A, B, u) (Sum.inr z)) (fun x' ↦ (x', y, A, B, u))
    (fun x' ↦ by ext row; rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> simp) _).mpr fun i ↦ ?_
  have hrow := congrFun (motGibbsPlan_motRowScaleX_rowSums C V hη.ne' x y A B hr) i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at hrow
  rw [show (Equiv.sumComm ι (κ ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit)).symm (Sum.inr i) = Sum.inl i from rfl]
  simp only [packMotDual_inl, motDualGrad_def, motDualGradX_apply]
  rw [hrow, sub_self]

/-- Reduced Hessian `∇²_g f(x, y, A, B, u)` with respect to `g = (x, A, B, u)` as
`LinearProgramming.entropicLpDualHessian` on `motGConstraintMatrix V`. -/
noncomputable def motDualHessianG (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    Matrix (MotGCons ι δ) (MotGCons ι δ) ℝ :=
  LinearProgramming.entropicLpDualHessian (motGConstraintMatrix V)
    (motCost (Matrix.of fun i j ↦ C i j - y j)) η (packMotG x A B u)
theorem motDualHessianG_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : motDualHessianG C V η x y A B u =
      LinearProgramming.entropicLpDualHessian (motGConstraintMatrix V)
        (motCost (Matrix.of fun i j ↦ C i j - y j)) η (packMotG x A B u) := rfl
@[simp, grind =] theorem motDualHessianG_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (g₁ g₂ : MotGCons ι δ) :
    motDualHessianG C V η x y A B u g₁ g₂ =
      -(η * ∑ v : MotVar ι κ δ, motGConstraintMatrix V g₁ v *
        LinearProgramming.entropicLpGibbs (motGConstraintMatrix V)
          (motCost (Matrix.of fun i j ↦ C i j - y j)) η (packMotG x A B u) v *
        motGConstraintMatrix V g₂ v) := rfl

private lemma motGConstraintMatrix_transpose_mulVec (V : Matrix κ δ ℝ) (g : MotGCons ι δ → ℝ)
    (col : MotVar ι κ δ) : ((motGConstraintMatrix V)ᵀ *ᵥ g) col =
      ((motConstraintMatrix V)ᵀ *ᵥ (Sum.elim g (0 : κ → ℝ) ∘ motConsEquivG)) col := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  simp only [Matrix.transpose_apply, motGConstraintMatrix_apply, Function.comp_apply]
  rw [Fintype.sum_equiv motConsEquivG _
    (fun p ↦ motConstraintMatrix V (motConsEquivG.symm p) col * Sum.elim g (0 : κ → ℝ) p)
    (fun _ ↦ by simp), Fintype.sum_sum_type]; simp

private lemma motG_gibbs_eq (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    LinearProgramming.entropicLpGibbs (motGConstraintMatrix V)
        (motCost (Matrix.of fun i j ↦ C i j - y j)) η (packMotG x A B u) =
      LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
        (packMotDual (x, y, A, B, u)) := by
  have h0 : Sum.elim (packMotG x A B u) (0 : κ → ℝ) ∘ motConsEquivG = packMotDual (x, 0, A, B, u) :=
    by ext row; rcases row with i | j | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩ <;> simp
  ext col; simp only [LinearProgramming.entropicLpGibbs_apply, Pi.sub_apply,
    motGConstraintMatrix_transpose_mulVec, h0, motConstraintMatrix_transpose_mulVec_packMotDual,
    motCost_apply]
  refine congrArg Real.exp ?_
  rcases col with ⟨i, j⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
  · simp only [Matrix.of_apply, Pi.zero_apply]; ring
  all_goals ring

/-- `motDualHessianG` is the `MotGCons` principal submatrix of
`LinearProgramming.entropicLpDualHessian (motConstraintMatrix V)`. -/
theorem motDualHessianG_eq_submatrix (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualHessianG C V η x y A B u =
      (LinearProgramming.entropicLpDualHessian (motConstraintMatrix V) (motCost C) η
          (packMotDual (x, y, A, B, u))).submatrix
        (fun g ↦ motConsEquivG.symm (Sum.inl g)) (fun g ↦ motConsEquivG.symm (Sum.inl g)) := by
  ext g₁ g₂
  rw [motDualHessianG_apply, Matrix.submatrix_apply, LinearProgramming.entropicLpDualHessian_apply,
    motG_gibbs_eq]; rfl

omit [Fintype κ] in
/-- **Full Column Rank of `(motGConstraintMatrix V)ᵀ`**: whenever `[Finite κ]` and `[Nonempty κ]`,
`(motGConstraintMatrix V).vecMul` is injective (eliminating the `(1, -1)` shift gauge). -/
theorem injective_vecMul_motGConstraintMatrix [Finite κ] [Nonempty κ] (V : Matrix κ δ ℝ) :
    Function.Injective (motGConstraintMatrix (ι := ι) V).vecMul := by
  classical
  let _instκ : Fintype κ := Fintype.ofFinite κ
  let j₀ : κ := Classical.arbitrary κ; intro g₁ g₂ h
  let u (g : MotGCons ι δ → ℝ) := unpackMotDual (Sum.elim g (0 : κ → ℝ) ∘ motConsEquivG)
  have hp (g : MotGCons ι δ → ℝ) :
      Sum.elim g (0 : κ → ℝ) ∘ motConsEquivG =
        packMotDual ((u g).1, 0, (u g).2.2.1, (u g).2.2.2.1, (u g).2.2.2.2) := by
    ext row; rcases row with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> simp [u]
  have hcol (col : MotVar ι κ δ) :
      ((motConstraintMatrix V)ᵀ *ᵥ
          packMotDual ((u g₁).1, 0, (u g₁).2.2.1, (u g₁).2.2.2.1, (u g₁).2.2.2.2)) col =
        ((motConstraintMatrix V)ᵀ *ᵥ
          packMotDual ((u g₂).1, 0, (u g₂).2.2.1, (u g₂).2.2.2.1, (u g₂).2.2.2.2)) col := by
    rw [← hp, ← hp, ← motGConstraintMatrix_transpose_mulVec,
      ← motGConstraintMatrix_transpose_mulVec]
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      mul_comm] using congrFun h col
  have hu : g₁ (Sum.inr (Sum.inr (Sum.inr ()))) = g₂ (Sum.inr (Sum.inr (Sum.inr ()))) := by
    simpa [motConstraintMatrix_transpose_mulVec_packMotDual, u] using
      hcol (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  have hA (i : ι) (k : δ) : g₁ (Sum.inr (Sum.inl (i, k))) = g₂ (Sum.inr (Sum.inl (i, k))) := by
    simpa [motConstraintMatrix_transpose_mulVec_packMotDual, u] using
      hcol (Sum.inr (Sum.inl (i, k)))
  have hB (i : ι) (k : δ) :
      g₁ (Sum.inr (Sum.inr (Sum.inl (i, k)))) = g₂ (Sum.inr (Sum.inr (Sum.inl (i, k)))) := by
    have hb := hcol (Sum.inr (Sum.inr (Sum.inl (i, k))))
    simp only [motConstraintMatrix_transpose_mulVec_packMotDual, u,
      unpackMotDual_snd_snd_snd_fst_apply, Function.comp_apply,
      motConsEquivG_inr_inr_inr_inl, Sum.elim_inl] at hb; linarith
  have hx (i : ι) : g₁ (Sum.inl i) = g₂ (Sum.inl i) := by
    have hx' := hcol (Sum.inl (i, j₀))
    simp only [motConstraintMatrix_transpose_mulVec_packMotDual, Pi.zero_apply, add_zero, u,
      unpackMotDual_fst_apply, unpackMotDual_snd_snd_fst_apply,
      unpackMotDual_snd_snd_snd_fst_apply, Function.comp_apply, motConsEquivG_inl,
      motConsEquivG_inr_inr_inl, motConsEquivG_inr_inr_inr_inl, Sum.elim_inl] at hx'
    have hsum : ∑ k, (g₁ (Sum.inr (Sum.inl (i, k))) +
        g₁ (Sum.inr (Sum.inr (Sum.inl (i, k))))) * V j₀ k =
        ∑ k, (g₂ (Sum.inr (Sum.inl (i, k))) +
          g₂ (Sum.inr (Sum.inr (Sum.inl (i, k))))) * V j₀ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hA i k, hB i k]
    linarith
  ext g; rcases g with i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩; exacts [hx i, hA i k, hB i k, hu]

/-- **Strict Negative Definiteness of `∇²_g f`**: when `[Nonempty κ]` and `0 < η`,
`-motDualHessianG` is positive definite everywhere. -/
theorem posDef_neg_motDualHessianG [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    {η : ℝ} (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (-motDualHessianG C V η x y A B u).PosDef :=
  LinearProgramming.posDef_neg_entropicLpDualHessian
    (injective_vecMul_motGConstraintMatrix V) _ hη (packMotG x A B u)

/-- **Invertibility of `∇²_g f`**: when `[DecidableEq (MotGCons ι δ)]`, `[Nonempty κ]`, and
`0 < η`, `motDualHessianG` is invertible (`IsUnit`) everywhere, guaranteeing well-definedness of
the Sinkhorn-Newton search direction `-(∇²_g f)⁻¹ ∇_g f`. -/
theorem isUnit_motDualHessianG [DecidableEq (MotGCons ι δ)] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ)
    (u : ℝ) : IsUnit (motDualHessianG C V η x y A B u) :=
  LinearProgramming.isUnit_entropicLpDualHessian
    (injective_vecMul_motGConstraintMatrix V) _ hη (packMotG x A B u)

end CalculusAndScaling

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2` -/
section Witness
/-- **Non-Vacuity Witness on `Fin 2`**: on an approximate-MOT instance where exact MOT is
infeasible (`motExactFeasible = ∅`), `motDual` attains its global maximum at a dual tuple whose
Gibbs plan minimizes `motEntropicObj`, `motColScaleY` achieves exact column marginals `c` and
maximizes the `y`-block of `motDual`, and `(-motDualHessianG).PosDef` holds. -/
theorem motDual_fin_two_witness {η : ℝ} (hη : 0 < η) :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 4 else 3 / 8
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let y₁ := motColScaleY C V η 0 0 0 0 c
    motExactFeasible r c V W = ∅ ∧
      (∃ xStar yStar AStar BStar uStar,
        IsMaxOn (fun d : MotDualTuple (Fin 2) (Fin 2) (Fin 1) ↦
            motDual C V W r c (1 / 4) η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
          Set.univ (xStar, yStar, AStar, BStar, uStar) ∧
        (-motDualHessianG C V η xStar yStar AStar BStar uStar).PosDef) ∧
      (motGibbsPlan C V η 0 y₁ 0 0)ᵀ *ᵥ 1 = c ∧
      IsMaxOn (fun y' ↦ motDual C V W r c (1 / 4) η 0 y' 0 0 0) Set.univ y₁ ∧
      (-motDualHessianG C V η 0 y₁ 0 0 0).PosDef := by
  intro r c V W C y₁
  obtain ⟨_, hEmpty, _, hStrict, _, _, _⟩ := mot_fin_two_witness hη
  obtain ⟨xStar, yStar, AStar, BStar, uStar, hmax, -⟩ :=
    exists_isMaxOn_motDual_and_gibbs_isMinOn C
      ⟨unpackMotVar hStrict.choose,
        mem_entropicLpStrictFeasible_motConstraintMatrix_iff.mp hStrict.choose_spec⟩ hη
  have hcpos : ∀ j : Fin 2, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  exact ⟨hEmpty, ⟨xStar, yStar, AStar, BStar, uStar, hmax,
      posDef_neg_motDualHessianG C V hη xStar yStar AStar BStar uStar⟩,
    motGibbsPlan_motColScaleY_colSums C V hη.ne' 0 0 0 0 hcpos,
    isMaxOn_motDual_motColScaleY C V W r hcpos (1 / 4) hη 0 0 0 0 0,
    posDef_neg_motDualHessianG C V hη 0 y₁ 0 0 0⟩
end Witness
end Papers.arxiv_2508_17641
end
