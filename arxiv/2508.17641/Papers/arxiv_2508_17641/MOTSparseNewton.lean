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

public import Papers.arxiv_2508_17641.MOTAlgorithms

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sinkhorn-Newton-Sparse (SNS) Algorithm and Quadratic Domination for Entropic MOT

Formalizes Section 4.3 (`\label{alg: SNS augmented}` Sinkhorn-Newton-Sparse algorithm,
lines 447–479) of Tang–Shavlovsky–Rahmanian–Xiao–Ying (`arXiv:2508.17641`,
`main.tex`), under standard Lean axioms in
`namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Algorithm 2 (`alg: SNS augmented`) & quadratic-form domination**:
  `sparsifyPlan_apply_eq_self_or_zero`, `sparsifyPlan_eq_self_of_one_le`,
  `sparsifyMotHessian_eq_of_one_le`,
  `half_dotProduct_neg_motDualHessian_le_neg_sparsifyMotHessian`,
  `posSemidef_neg_sparsifyMotHessian`, `sparsifyMotGaugeHessian`,
  `posDef_neg_sparsifyMotGaugeHessian`, `isUnit_sparsifyMotGaugeHessian`,
  `matrixL1Norm_motGaugeHessian_sub_sparsifyMotGaugeHessian_le`,
  `posDef_neg_sparsifyMotGaugeHessian_of_err_lt`,
  `posDef_neg_sparsifyMotGaugeHessian_of_near_sparsePlan`, `motGaugeGrad_eq_zero_iff`,
  `motSparseNewtonDir`, `motSparseNewtonSlope`, `motSparseNewtonStep`, `motSnsIter`,
  `motDualHessian_mulVec_motSparseNewtonDir_of_one_le`, `motDual_le_motSparseNewtonStep`,
  `motDual_le_motSnsIter`, `motDual_lt_motSparseNewtonStep_of_grad_ne_zero`,
  `motDual_eq_motSparseNewtonStep_iff_isMaxOn`, `motAlgorithms_fin_two_witness`.

## Source correspondence (`arXiv:2508.17641`, `main.tex`)
- Section 4.3 (`\label{alg: SNS augmented}`, lines 447–479): `sparsifyMotGaugeHessian`,
  `motSparseNewtonDir`, `motSparseNewtonStep`, `motSnsIter`, unconditional positive definiteness,
  $\ell_1$ perturbation stability, exact full-Newton recovery at `1 ≤ ρ`, and `Fin 2` witness.

## Formalization Notes
Line 468 of `main.tex` writes `-H⁻¹(∇f(z))` on the full dual tuple,
where at `ρ = 1` the unreduced Hessian `∇²f` has the shift nullspace `v₀ = (1, -1, 0, 0, 0)`.
Fixing one column gauge coordinate `y_{j₀} = 0` (`sparsifyMotGaugeHessian`) yields an
unconditionally invertible negative-definite system for all `ρ : ℝ`, and at `1 ≤ ρ` with balanced
marginals `∑ r = ∑ c` its zero-extended solution satisfies the full unreduced equation
`∇²f · Δz = -∇f` (`motDualHessian_mulVec_motSparseNewtonDir_of_one_le`).
-/

public section
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Algorithm 2 (`alg: SNS augmented`, Section 4.3) & Quadratic-Form Domination -/
section SparseNewtonAlgorithm

private lemma neg_inv_eq_inv_neg' {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ}
    (hM : (-M).PosDef) : -M⁻¹ = (-M)⁻¹ := by
  have huM : IsUnit M := by rw [← neg_neg M]; exact hM.isUnit.neg
  have hmul : (-M⁻¹) * (-M) = 1 := by
    rw [neg_mul_neg, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp huM)]
  calc -M⁻¹ = (-M⁻¹ * (-M)) * (-M)⁻¹ := by
        rw [Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (-M) ((Matrix.isUnit_iff_isUnit_det (-M)).mp hM.isUnit),
          Matrix.mul_one]
    _ = (-M)⁻¹ := by rw [hmul, Matrix.one_mul]

private lemma iterate_mono_of_le' {α : Type*} (f : α → ℝ) (step : α → α)
    (hstep : ∀ w, f w ≤ f (step w)) (n : ℕ) (w : α) : f w ≤ f (step^[n] w) := by
  induction n generalizing w with
  | zero => simp
  | succ k ih => simpa only [Function.iterate_succ_apply] using (hstep w).trans (ih (step w))

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Every entry of `sparsifyPlan P ρ` equals either `P i j` or `0`. -/
theorem sparsifyPlan_apply_eq_self_or_zero {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℝ) (ρ : ℝ) (i : m) (j : n) :
    sparsifyPlan P ρ i j = P i j ∨ sparsifyPlan P ρ i j = 0 := by
  rw [sparsifyPlan_def, sparsifyTopK_def]; dsimp only [Matrix.of_apply]
  split_ifs <;> simp

/-- Full-plan recovery: when `[Nonempty m] [Nonempty n]` and `1 ≤ ρ`, `sparsifyPlan P ρ = P`. -/
theorem sparsifyPlan_eq_self_of_one_le {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [Nonempty n] (P : Matrix m n ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) : sparsifyPlan P ρ = P := by
  have hle := matrixL1Norm_sub_sparsifyPlan_le P P ((matrixSparsity_le_one P).trans hρ)
  rw [sub_self, matrixL1Norm_zero] at hle
  have h0 : P - sparsifyPlan P ρ = 0 :=
    matrixL1Norm_eq_zero_iff.mp (le_antisymm hle (matrixL1Norm_nonneg _))
  exact (sub_eq_zero.mp h0).symm

/-- Exact Hessian recovery: when `[Nonempty ι] [Nonempty κ]` and `1 ≤ ρ`,
`sparsifyMotHessian C V η x y A B u ρ = motDualHessian C V η x y A B u`. -/
theorem sparsifyMotHessian_eq_of_one_le [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    sparsifyMotHessian C V η x y A B u ρ = motDualHessian C V η x y A B u := by
  ext r₁ r₂
  have hsp : sparsifyPlan (motGibbsPlan C V η x y A B) ρ = motGibbsPlan C V η x y A B :=
    sparsifyPlan_eq_self_of_one_le _ hρ
  rcases r₁ with i₁ | j₁ | ⟨i₁, k₁⟩ | ⟨i₁, k₁⟩ | ⟨⟩ <;>
    rcases r₂ with i₂ | j₂ | ⟨i₂, k₂⟩ | ⟨i₂, k₂⟩ | ⟨⟩
  all_goals first
    | (rw [sparsifyMotHessian_xy_apply, hsp, motDualHessian_xy_apply])
    | (rw [sparsifyMotHessian_yx_apply, hsp, motDualHessian_yx_apply])
    | (rw [sparsifyMotHessian_yA_apply, hsp, motDualHessian_yA_apply])
    | (rw [sparsifyMotHessian_Ay_apply, hsp, motDualHessian_Ay_apply])
    | (rw [sparsifyMotHessian_yB_apply, hsp, motDualHessian_yB_apply])
    | (rw [sparsifyMotHessian_By_apply, hsp, motDualHessian_By_apply])
    | (rw [sparsifyMotHessian_def]; rfl)

private lemma motConstraintMatrix_transpose_mulVec_unpack (V : Matrix κ δ ℝ)
    (v : MotCons ι κ δ → ℝ) (col : MotVar ι κ δ) :
    ((motConstraintMatrix V)ᵀ *ᵥ v) col = match col with
      | Sum.inl (i, j) => v (Sum.inl i) + v (Sum.inr (Sum.inl j)) +
          ∑ k, (v (Sum.inr (Sum.inr (Sum.inl (i, k)))) +
            v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) * V j k
      | Sum.inr (Sum.inl (i, k)) => v (Sum.inr (Sum.inr (Sum.inl (i, k))))
      | Sum.inr (Sum.inr (Sum.inl (i, k))) => -v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) =>
          v (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) -
            v (Sum.inr (Sum.inr (Sum.inl (i, k)))) +
            v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
          v (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [Matrix.transpose_apply, motConstraintMatrix_entry]
  rcases col with ⟨i, j⟩ | p | p | p | ⟨⟩
  · simp only [Fintype.sum_prod_type, zero_mul, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, ← Finset.sum_add_distrib, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp
  · simp
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  · simp

private lemma dotProduct_neg_motDualHessian_diff (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) (v : MotCons ι κ δ → ℝ) :
    let P := motGibbsPlan C V η x y A B
    let Ps := sparsifyPlan P ρ
    let g (i : ι) (j : κ) : ℝ := v (Sum.inl i) +
      ∑ k, (v (Sum.inr (Sum.inr (Sum.inl (i, k)))) +
        v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) * V j k
    v ⬝ᵥ (-sparsifyMotHessian C V η x y A B u ρ) *ᵥ v -
        v ⬝ᵥ (-motDualHessian C V η x y A B u) *ᵥ v =
      2 * η * ∑ i, ∑ j, (Ps i j - P i j) * g i j * v (Sum.inr (Sum.inl j)) := by
  intro P Ps g
  let D := (-sparsifyMotHessian C V η x y A B u ρ) - (-motDualHessian C V η x y A B u)
  have hsub : v ⬝ᵥ (-sparsifyMotHessian C V η x y A B u ρ) *ᵥ v -
      v ⬝ᵥ (-motDualHessian C V η x y A B u) *ᵥ v =
      ∑ r₁, ∑ r₂, v r₁ * D r₁ r₂ * v r₂ := by
    simp only [D, dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  have hsum_cons (f : MotCons ι κ δ → ℝ) :
      ∑ row : MotCons ι κ δ, f row =
        (∑ q : MotGCons ι δ, f (motConsEquivG.symm (Sum.inl q))) +
          ∑ j : κ, f (Sum.inr (Sum.inl j)) := by
    rw [Fintype.sum_equiv motConsEquivG _ (fun p ↦ f (motConsEquivG.symm p)) (fun _ ↦ by simp),
      Fintype.sum_sum_type]; rfl
  have hsum_G (f : MotGCons ι δ → ℝ) : ∑ q : MotGCons ι δ, f q =
      (∑ i, f (Sum.inl i)) + (∑ i, ∑ k, f (Sum.inr (Sum.inl (i, k)))) +
        (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inl (i, k))))) +
        f (Sum.inr (Sum.inr (Sum.inr ()))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]; ring
  have hDsym (r₁ r₂ : MotCons ι κ δ) : D r₁ r₂ = D r₂ r₁ := by
    have h1 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁) (motDualHessian_symmetric C V η x y A B u)
    have h2 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁)
      (sparsifyMotHessian_symmetric C V η x y A B u ρ)
    rw [Matrix.transpose_apply] at h1 h2; simp only [D, Matrix.sub_apply, Matrix.neg_apply, h1, h2]
  have hGG : ∑ q₁ : MotGCons ι δ, ∑ q₂ : MotGCons ι δ,
      v (motConsEquivG.symm (Sum.inl q₁)) *
        D (motConsEquivG.symm (Sum.inl q₁)) (motConsEquivG.symm (Sum.inl q₂)) *
        v (motConsEquivG.symm (Sum.inl q₂)) = 0 :=
    Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ by
      have heq := congrArg (fun M : Matrix (MotGCons ι δ) (MotGCons ι δ) ℝ ↦ M q₁ q₂)
        (sparsifyMotHessian_submatrix_G C V η x y A B u ρ)
      rw [Matrix.submatrix_apply, motDualHessianG_eq_motDualHessian_submatrix,
        Matrix.submatrix_apply] at heq
      simp [D, heq]
  have hYY : ∑ j₁ : κ, ∑ j₂ : κ, v (Sum.inr (Sum.inl j₁)) *
      D (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inl j₂)) * v (Sum.inr (Sum.inl j₂)) = 0 :=
    Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by
      simp [D, sparsifyMotHessian_def]
  have hGy : ∑ q₁ : MotGCons ι δ, ∑ j : κ,
      v (motConsEquivG.symm (Sum.inl q₁)) *
        D (motConsEquivG.symm (Sum.inl q₁)) (Sum.inr (Sum.inl j)) *
        v (Sum.inr (Sum.inl j)) =
      η * ∑ i, ∑ j, (Ps i j - P i j) * g i j * v (Sum.inr (Sum.inl j)) := by
    rw [hsum_G]
    simp only [motConsEquivG_symm_inl_inl, motConsEquivG_symm_inl_inr_inl,
      motConsEquivG_symm_inl_inr_inr_inl, motConsEquivG_symm_inl_inr_inr_inr]
    have hu0 : ∑ j : κ, v (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
        D (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) (Sum.inr (Sum.inl j)) *
        v (Sum.inr (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        dsimp only [D]
        rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.neg_apply,
          sparsifyMotHessian_uy_eq_zero, motDualHessian_uy_eq_zero]; ring
    rw [hu0, add_zero]
    have hX : ∑ i, ∑ j, v (Sum.inl i) * D (Sum.inl i) (Sum.inr (Sum.inl j)) *
        v (Sum.inr (Sum.inl j)) =
        η * ∑ i, ∑ j, (Ps i j - P i j) * v (Sum.inl i) * v (Sum.inr (Sum.inl j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [D, Matrix.sub_apply, Matrix.neg_apply, sparsifyMotHessian_xy_apply,
        motDualHessian_xy_apply]; ring
    have hA : ∑ i, ∑ k, ∑ j, v (Sum.inr (Sum.inr (Sum.inl (i, k)))) *
        D (Sum.inr (Sum.inr (Sum.inl (i, k)))) (Sum.inr (Sum.inl j)) *
        v (Sum.inr (Sum.inl j)) =
        η * ∑ i, ∑ j, (Ps i j - P i j) *
          (∑ k, v (Sum.inr (Sum.inr (Sum.inl (i, k)))) * V j k) * v (Sum.inr (Sum.inl j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul, D, Matrix.sub_apply, Matrix.neg_apply,
        sparsifyMotHessian_Ay_apply, motDualHessian_Ay_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hB : ∑ i, ∑ k, ∑ j, v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) *
        D (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) (Sum.inr (Sum.inl j)) *
        v (Sum.inr (Sum.inl j)) =
        η * ∑ i, ∑ j, (Ps i j - P i j) *
          (∑ k, v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) * V j k) *
          v (Sum.inr (Sum.inl j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul, D, Matrix.sub_apply, Matrix.neg_apply,
        sparsifyMotHessian_By_apply, motDualHessian_By_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hX, hA, hB, ← mul_add, ← mul_add]
    refine congrArg (η * ·) ?_
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, add_mul, Finset.sum_add_distrib]; ring
  have hyG : ∑ j : κ, ∑ q₂ : MotGCons ι δ,
      v (Sum.inr (Sum.inl j)) * D (Sum.inr (Sum.inl j)) (motConsEquivG.symm (Sum.inl q₂)) *
        v (motConsEquivG.symm (Sum.inl q₂)) =
      η * ∑ i, ∑ j, (Ps i j - P i j) * g i j * v (Sum.inr (Sum.inl j)) := by
    rw [Finset.sum_comm]
    have hswap : ∀ q₂ : MotGCons ι δ, ∀ j : κ,
        v (Sum.inr (Sum.inl j)) * D (Sum.inr (Sum.inl j)) (motConsEquivG.symm (Sum.inl q₂)) *
          v (motConsEquivG.symm (Sum.inl q₂)) =
        v (motConsEquivG.symm (Sum.inl q₂)) *
          D (motConsEquivG.symm (Sum.inl q₂)) (Sum.inr (Sum.inl j)) *
          v (Sum.inr (Sum.inl j)) := fun q₂ j ↦ by rw [hDsym]; ring
    simp_rw [hswap]; exact hGy
  rw [hsub]; simp_rw [hsum_cons]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hGG, zero_add, hYY, add_zero, hGy, hyG]; ring

/-- **Unconditional Quadratic-Form Domination of `sparsifyMotHessian`**: for every `ρ : ℝ`,
every `0 < η`, and every `v : MotCons ι κ δ → ℝ`,
`(1 / 2) * vᵀ (-∇² f) v ≤ vᵀ (-Sparisfy(∇² f, ρ)) v`. -/
theorem half_dotProduct_neg_motDualHessian_le_neg_sparsifyMotHessian (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ)
    (u ρ : ℝ) (v : MotCons ι κ δ → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (-motDualHessian C V η x y A B u) *ᵥ v) ≤
      v ⬝ᵥ (-sparsifyMotHessian C V η x y A B u ρ) *ᵥ v := by
  let P := motGibbsPlan C V η x y A B
  let Ps := sparsifyPlan P ρ
  let g (i : ι) (j : κ) : ℝ := v (Sum.inl i) +
    ∑ k, (v (Sum.inr (Sum.inr (Sum.inl (i, k)))) +
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) * V j k
  let w := LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
    (packMotDual (x, y, A, B, u))
  have hquad : v ⬝ᵥ (-motDualHessian C V η x y A B u) *ᵥ v =
      η * ∑ col : MotVar ι κ δ, w col * (((motConstraintMatrix V)ᵀ *ᵥ v) col) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, motDualHessian_apply, neg_neg,
      Matrix.transpose_apply, w]
    have lhs : ∑ r₁ : MotCons ι κ δ, v r₁ * ∑ r₂ : MotCons ι κ δ,
          (η * ∑ col : MotVar ι κ δ, motConstraintMatrix V r₁ col *
            LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
              (packMotDual (x, y, A, B, u)) col * motConstraintMatrix V r₂ col) * v r₂ =
        ∑ r₁ : MotCons ι κ δ, ∑ col : MotVar ι κ δ, η *
          LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
            (packMotDual (x, y, A, B, u)) col *
          (motConstraintMatrix V r₁ col * v r₁) *
          (∑ r₂ : MotCons ι κ δ, motConstraintMatrix V r₂ col * v r₂) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [lhs, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hP_le : η * ∑ i, ∑ j, P i j * (g i j + v (Sum.inr (Sum.inl j))) ^ 2 ≤
      v ⬝ᵥ (-motDualHessian C V η x y A B u) *ᵥ v := by
    rw [hquad, Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    have hplan : ∑ i, ∑ j, P i j * (g i j + v (Sum.inr (Sum.inl j))) ^ 2 =
        ∑ i, ∑ j, w (Sum.inl (i, j)) * (((motConstraintMatrix V)ᵀ *ᵥ v) (Sum.inl (i, j))) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : w (Sum.inl (i, j)) = P i j := by
        have hu := congrArg (fun t ↦ t.1 i j) (unpackMotVar_entropicLpGibbs C V η x y A B u)
        rw [show (unpackMotVar (LinearProgramming.entropicLpGibbs (motConstraintMatrix V)
          (motCost C) η (packMotDual (x, y, A, B, u)))).1 i j = w (Sum.inl (i, j)) from rfl] at hu
        exact hu
      rw [hw, motConstraintMatrix_transpose_mulVec_unpack]; congr 1; dsimp only [g]; ring
    rw [hplan]
    have hnn : 0 ≤ ∑ col : (ι × δ) ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit,
        w (Sum.inr col) * (((motConstraintMatrix V)ᵀ *ᵥ v) (Sum.inr col)) ^ 2 :=
      Finset.sum_nonneg fun col _ ↦ mul_nonneg
        (LinearProgramming.entropicLpGibbs_pos _ _ _ _ _).le (sq_nonneg _)
    linarith
  have hdiff := dotProduct_neg_motDualHessian_diff C V η x y A B u ρ v
  have hterm : ∀ i j,
      (1 / 2 : ℝ) * (P i j * (g i j + v (Sum.inr (Sum.inl j))) ^ 2) +
        2 * (Ps i j - P i j) * g i j * v (Sum.inr (Sum.inl j)) ≥ 0 := fun i j ↦ by
    have hPpos := (motGibbsPlan_pos C V η x y A B i j).le
    dsimp only [Ps]
    rcases sparsifyPlan_apply_eq_self_or_zero P ρ i j with hkeep | hdrop
    · rw [hkeep, sub_self, mul_zero, zero_mul, zero_mul, add_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hPpos (sq_nonneg _))
    · rw [hdrop, zero_sub]
      have hid : (1 / 2 : ℝ) * (P i j * (g i j + v (Sum.inr (Sum.inl j))) ^ 2) +
          2 * (-P i j) * g i j * v (Sum.inr (Sum.inl j)) =
          (1 / 2 : ℝ) * P i j * (g i j - v (Sum.inr (Sum.inl j))) ^ 2 := by ring
      rw [hid]; exact mul_nonneg (mul_nonneg (by norm_num) hPpos) (sq_nonneg _)
  have hsum_nn : 0 ≤ η * ∑ i, ∑ j, ((1 / 2 : ℝ) * (P i j * (g i j + v (Sum.inr (Sum.inl j))) ^ 2) +
      2 * (Ps i j - P i j) * g i j * v (Sum.inr (Sum.inl j))) :=
    mul_nonneg hη.le (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j)
  have hfac : η * ∑ i, ∑ j, ((1 / 2 : ℝ) * (P i j * (g i j + v (Sum.inr (Sum.inl j))) ^ 2) +
      2 * (Ps i j - P i j) * g i j * v (Sum.inr (Sum.inl j))) =
      (1 / 2 : ℝ) * (η * ∑ i, ∑ j, P i j * (g i j + v (Sum.inr (Sum.inl j))) ^ 2) +
        2 * η * ∑ i, ∑ j, (Ps i j - P i j) * g i j * v (Sum.inr (Sum.inl j)) := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hsum_nn, hfac]

/-- Unconditional negative semidefiniteness of `sparsifyMotHessian` for all `ρ : ℝ` and `0 < η`. -/
theorem posSemidef_neg_sparsifyMotHessian (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ}
    (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    (-sparsifyMotHessian C V η x y A B u ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
      sparsifyMotHessian_symmetric]
  · have hpsd := (posSemidef_neg_motDualHessian C V hη.le x y A B u).dotProduct_mulVec_nonneg v
    have hdom := half_dotProduct_neg_motDualHessian_le_neg_sparsifyMotHessian C V hη x y A B u ρ v
    simp only [star_trivial] at hpsd ⊢; linarith

/-- Gauge-fixed sparsified Hessian `Sparisfy(∇² f, ρ)` on `MotConsNoY₀ ι κ δ j₀`. -/
def sparsifyMotGaugeHessian (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    Matrix (MotConsNoY₀ ι κ δ j₀) (MotConsNoY₀ ι κ δ j₀) ℝ :=
  (sparsifyMotHessian C V η x y A B u ρ).submatrix (motGaugeEmb j₀) (motGaugeEmb j₀)

theorem sparsifyMotGaugeHessian_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    sparsifyMotGaugeHessian C V η j₀ x y A B u ρ =
      (sparsifyMotHessian C V η x y A B u ρ).submatrix (motGaugeEmb j₀) (motGaugeEmb j₀) := by rfl

@[simp, grind =] theorem sparsifyMotGaugeHessian_apply (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ)
    (g₁ g₂ : MotConsNoY₀ ι κ δ j₀) :
    sparsifyMotGaugeHessian C V η j₀ x y A B u ρ g₁ g₂ =
      sparsifyMotHessian C V η x y A B u ρ (motGaugeEmb j₀ g₁) (motGaugeEmb j₀ g₂) := by
  rw [sparsifyMotGaugeHessian_def, Matrix.submatrix_apply]

/-- Symmetry and Hermitianness of `sparsifyMotGaugeHessian`. -/
theorem sparsifyMotGaugeHessian_symmetric (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    (sparsifyMotGaugeHessian C V η j₀ x y A B u ρ)ᵀ =
      sparsifyMotGaugeHessian C V η j₀ x y A B u ρ := by
  ext g₁ g₂
  have h := congrArg (fun M : Matrix _ _ ℝ ↦ M (motGaugeEmb j₀ g₁) (motGaugeEmb j₀ g₂))
    (sparsifyMotHessian_symmetric C V η x y A B u ρ)
  simpa only [Matrix.transpose_apply, sparsifyMotGaugeHessian_apply] using h

/-- Exact gauge-fixed Hessian recovery when `[Nonempty ι]`, `[Nonempty κ]`, and `1 ≤ ρ`. -/
theorem sparsifyMotGaugeHessian_eq_of_one_le [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    sparsifyMotGaugeHessian C V η j₀ x y A B u ρ = motGaugeHessian C V η j₀ x y A B u := by
  rw [sparsifyMotGaugeHessian_def, motGaugeHessian_def, sparsifyMotHessian_eq_of_one_le _ _ _ _ _ _
    _ _ hρ]

/-- Nonzero count monotonicity
`(sparsifyMotGaugeHessian ...).nnz ≤ (sparsifyMotHessian ...).nnz`. -/
theorem sparsifyMotGaugeHessian_nnz_le (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    (sparsifyMotGaugeHessian C V η j₀ x y A B u ρ).nnz ≤
      (sparsifyMotHessian C V η x y A B u ρ).nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def]
  let f : MotConsNoY₀ ι κ δ j₀ × MotConsNoY₀ ι κ δ j₀ → MotCons ι κ δ × MotCons ι κ δ :=
    Prod.map (motGaugeEmb j₀) (motGaugeEmb j₀)
  have hf : Function.Injective f := (motGaugeEmb_injective j₀).prodMap (motGaugeEmb_injective j₀)
  have hsub : f '' (sparsifyMotGaugeHessian C V η j₀ x y A B u ρ).supportPattern ⊆
      (sparsifyMotHessian C V η x y A B u ρ).supportPattern := by
    rintro _ ⟨⟨g₁, g₂⟩, hg, rfl⟩
    simpa only [Matrix.mem_supportPattern_iff, sparsifyMotGaugeHessian_apply, f,
      Prod.map_apply] using hg
  rw [← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma sum_motCons_eq_y₀_add_gauge' [DecidableEq κ] (j₀ : κ) (f : MotCons ι κ δ → ℝ) :
    ∑ row : MotCons ι κ δ, f row =
      f (Sum.inr (Sum.inl j₀)) + ∑ g : MotConsNoY₀ ι κ δ j₀, f (motGaugeEmb j₀ g) := by
  have hκ : ∑ j : κ, f (Sum.inr (Sum.inl j)) =
      f (Sum.inr (Sum.inl j₀)) + ∑ j : {j : κ // j ≠ j₀}, f (Sum.inr (Sum.inl j.1)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : κ ↦ f (Sum.inr (Sum.inl j)))
        (Finset.mem_univ j₀),
      Finset.sum_subtype (p := fun j ↦ j ≠ j₀) (Finset.univ.erase j₀)
        (fun _ ↦ by simp [Finset.mem_erase])]
  simp only [Fintype.sum_sum_type, motGaugeEmb_inl, motGaugeEmb_inr_inl, motGaugeEmb_inr_inr_inl,
    motGaugeEmb_inr_inr_inr_inl, motGaugeEmb_inr_inr_inr_inr, hκ]; ring

private lemma dotProduct_neg_submatrix_extendFromGauge [DecidableEq κ] (j₀ : κ)
    (M : Matrix (MotCons ι κ δ) (MotCons ι κ δ) ℝ) (w : MotConsNoY₀ ι κ δ j₀ → ℝ) :
    w ⬝ᵥ (-(M.submatrix (motGaugeEmb j₀) (motGaugeEmb j₀))) *ᵥ w =
      extendFromGauge j₀ w ⬝ᵥ (-M) *ᵥ extendFromGauge j₀ w := by
  rw [dotProduct, dotProduct, sum_motCons_eq_y₀_add_gauge' j₀]
  simp only [extendFromGauge_y₀, zero_mul, zero_add, extendFromGauge_motGaugeEmb]
  refine Finset.sum_congr rfl fun g₁ _ ↦ congrArg (w g₁ * ·) ?_
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_motCons_eq_y₀_add_gauge' j₀]
  simp [extendFromGauge_y₀, extendFromGauge_motGaugeEmb]

/-- **Unconditional Positive Definiteness of `-sparsifyMotGaugeHessian`**: for every `ρ : ℝ`,
`[Nonempty ι]`, and `0 < η`, `-sparsifyMotGaugeHessian C V η j₀ x y A B u ρ` is positive definite
everywhere (with quadratic form dominating `(1 / 2) * (-motGaugeHessian)`). -/
theorem posDef_neg_sparsifyMotGaugeHessian [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    {η : ℝ} (hη : 0 < η) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    (-sparsifyMotGaugeHessian C V η j₀ x y A B u ρ).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
      sparsifyMotGaugeHessian_symmetric]
  · have hpos := (posDef_neg_motGaugeHessian C V hη j₀ x y A B u).dotProduct_mulVec_pos hw
    have hdom := half_dotProduct_neg_motDualHessian_le_neg_sparsifyMotHessian C V hη x y A B u ρ
      (extendFromGauge j₀ w)
    rw [star_trivial, motGaugeHessian_def, dotProduct_neg_submatrix_extendFromGauge] at hpos
    rw [star_trivial, sparsifyMotGaugeHessian_def, dotProduct_neg_submatrix_extendFromGauge]
    linarith

/-- **Unconditional Invertibility of `sparsifyMotGaugeHessian`** for all `ρ : ℝ`, `[Nonempty ι]`,
and `0 < η`. -/
theorem isUnit_sparsifyMotGaugeHessian [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)]
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    IsUnit (sparsifyMotGaugeHessian C V η j₀ x y A B u ρ) := by
  rw [← neg_neg (sparsifyMotGaugeHessian C V η j₀ x y A B u ρ)]
  exact (posDef_neg_sparsifyMotGaugeHessian C V hη j₀ x y A B u ρ).isUnit.neg

/-- Entrywise $\ell_1$-perturbation bound between `-motGaugeHessian` and
`-sparsifyMotGaugeHessian`. -/
theorem matrixL1Norm_motGaugeHessian_sub_sparsifyMotGaugeHessian_le [DecidableEq κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    matrixL1Norm ((-motGaugeHessian C V η j₀ x y A B u) -
        (-sparsifyMotGaugeHessian C V η j₀ x y A B u ρ)) ≤
      2 * |η| * (1 + 2 * (Fintype.card δ : ℝ) * matrixLInfNorm V) *
        matrixL1Norm (motGibbsPlan C V η x y A B -
          sparsifyPlan (motGibbsPlan C V η x y A B) ρ) := by
  classical
  have hsub : matrixL1Norm ((-motGaugeHessian C V η j₀ x y A B u) -
      (-sparsifyMotGaugeHessian C V η j₀ x y A B u ρ)) ≤
      matrixL1Norm (motDualHessian C V η x y A B u - sparsifyMotHessian C V η x y A B u ρ) := by
    rw [matrixL1Norm_def, matrixL1Norm_def, sum_motCons_eq_y₀_add_gauge' j₀]
    have hnn1 : 0 ≤ ∑ r₂ : MotCons ι κ δ,
        |(motDualHessian C V η x y A B u - sparsifyMotHessian C V η x y A B u ρ)
          (Sum.inr (Sum.inl j₀)) r₂| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine le_add_of_nonneg_of_le hnn1 (Finset.sum_le_sum fun g₁ _ ↦ ?_)
    rw [sum_motCons_eq_y₀_add_gauge' j₀]
    refine le_add_of_nonneg_of_le (abs_nonneg _) (Finset.sum_le_sum fun g₂ _ ↦ le_of_eq ?_)
    simp only [Matrix.sub_apply, Matrix.neg_apply, motGaugeHessian_apply,
      sparsifyMotGaugeHessian_apply]
    rw [show -motDualHessian C V η x y A B u (motGaugeEmb j₀ g₁) (motGaugeEmb j₀ g₂) -
        -sparsifyMotHessian C V η x y A B u ρ (motGaugeEmb j₀ g₁) (motGaugeEmb j₀ g₂) =
        -(motDualHessian C V η x y A B u (motGaugeEmb j₀ g₁) (motGaugeEmb j₀ g₂) -
          sparsifyMotHessian C V η x y A B u ρ (motGaugeEmb j₀ g₁) (motGaugeEmb j₀ g₂)) by ring,
      abs_neg]
  exact hsub.trans (matrixL1Norm_motDualHessian_sub_sparsifyMotHessian_le C V η x y A B u ρ)

/-- Perturbation-threshold corollary for `-sparsifyMotGaugeHessian` via Weyl's bound. -/
theorem posDef_neg_sparsifyMotGaugeHessian_of_err_lt [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ)
    (herr : (Fintype.card (MotConsNoY₀ ι κ δ j₀) : ℝ) *
        (2 * η * (1 + 2 * (Fintype.card δ : ℝ) * matrixLInfNorm V) *
          matrixL1Norm (motGibbsPlan C V η x y A B -
            sparsifyPlan (motGibbsPlan C V η x y A B) ρ)) <
        (posDef_neg_motGaugeHessian C V hη j₀ x y A B u).isHermitian.minEigenvalue) :
    (-sparsifyMotGaugeHessian C V η j₀ x y A B u ρ).PosDef := by
  have hB : (-sparsifyMotGaugeHessian C V η j₀ x y A B u ρ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
      sparsifyMotGaugeHessian_symmetric]
  have hbound := matrixL1Norm_motGaugeHessian_sub_sparsifyMotGaugeHessian_le C V η j₀ x y A B u ρ
  rw [abs_of_pos hη] at hbound
  exact posDef_of_posDef_and_matrixL1Norm_sub_lt (posDef_neg_motGaugeHessian C V hη j₀ x y A B u) hB
    ((mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans_lt herr)

/-- Reference-plan perturbation corollary: when `matrixSparsity PStar ≤ ρ` and
`‖P - PStar‖₁` is within the spectral margin of `-motGaugeHessian`, `-sparsifyMotGaugeHessian`
is positive definite (via `matrixL1Norm_sub_sparsifyPlan_le`). -/
theorem posDef_neg_sparsifyMotGaugeHessian_of_near_sparsePlan [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ)
    {PStar : Matrix ι κ ℝ} (hsp : matrixSparsity PStar ≤ ρ)
    (herr : (Fintype.card (MotConsNoY₀ ι κ δ j₀) : ℝ) *
        (2 * η * (1 + 2 * (Fintype.card δ : ℝ) * matrixLInfNorm V) *
          matrixL1Norm (motGibbsPlan C V η x y A B - PStar)) <
        (posDef_neg_motGaugeHessian C V hη j₀ x y A B u).isHermitian.minEigenvalue) :
    (-sparsifyMotGaugeHessian C V η j₀ x y A B u ρ).PosDef := by
  have hK : 0 ≤ 1 + 2 * (Fintype.card δ : ℝ) * matrixLInfNorm V := by
    have := matrixLInfNorm_nonneg V; positivity
  have hplan := matrixL1Norm_sub_sparsifyPlan_le (motGibbsPlan C V η x y A B) PStar hsp
  exact posDef_neg_sparsifyMotGaugeHessian_of_err_lt C V hη j₀ x y A B u ρ
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hplan (by positivity))
      (Nat.cast_nonneg _)).trans_lt herr)

/-- Gauge-reduced gradient equivalence under balanced marginals `∑ r = ∑ c`:
the gauge-restricted gradient vanishes iff the full gradient `motDualGrad` vanishes. -/
theorem motGaugeGrad_eq_zero_iff (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    {r : ι → ℝ} {c_marg : κ → ℝ} (hmass : ∑ i, r i = ∑ j, c_marg j) (ε η : ℝ) (j₀ : κ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (packMotDual (motDualGrad C V W r c_marg ε η x y A B u) ∘ motGaugeEmb j₀ = 0) ↔
      motDualGrad C V W r c_marg ε η x y A B u = 0 := by
  classical
  constructor
  · intro h0
    have hdot := dotProduct_shiftNullVec_motDualGrad C V W r c_marg ε η x y A B u
    rw [hmass, sub_self, dotProduct, sum_motCons_eq_y₀_add_gauge' j₀] at hdot
    have hsum0 : ∑ g : MotConsNoY₀ ι κ δ j₀,
        packMotDual motShiftNullVec (motGaugeEmb j₀ g) *
          packMotDual (motDualGrad C V W r c_marg ε η x y A B u) (motGaugeEmb j₀ g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by
        have hg := congrFun h0 g; simp only [Function.comp_apply, Pi.zero_apply] at hg
        rw [hg, mul_zero]
    rw [hsum0, add_zero, packMotDual_motShiftNullVec_inr_inl, neg_one_mul, neg_eq_zero] at hdot
    have hpack : packMotDual (motDualGrad C V W r c_marg ε η x y A B u) = 0 := by
      ext row; rcases row with i | j | p | p | ⟨⟩
      · simpa using congrFun h0 (Sum.inl i)
      · by_cases hj : j = j₀
        · subst hj; exact hdot
        · simpa using congrFun h0 (Sum.inr (Sum.inl ⟨j, hj⟩))
      · simpa using congrFun h0 (Sum.inr (Sum.inr (Sum.inl p)))
      · simpa using congrFun h0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
      · simpa using congrFun h0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    have hu := congrArg unpackMotDual hpack
    rw [unpackMotDual_packMotDual] at hu
    simpa only [← packMotDual_zero, unpackMotDual_packMotDual] using hu
  · intro h0; rw [h0, packMotDual_zero]; rfl

/-- Sparse Newton search direction in Algorithm 2 (`alg: SNS augmented`, line 468), solving the
gauge-fixed system `(-sparsifyMotGaugeHessian)⁻¹ *ᵥ g₀` and extending by `Δy_{j₀} = 0`. -/
def motSparseNewtonDir [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)]
    (ρ : ℝ) (z : MotDualTuple ι κ δ) : MotDualTuple ι κ δ :=
  let g₀ := packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∘
    motGaugeEmb j₀
  unpackMotDual (extendFromGauge j₀
    (-(sparsifyMotGaugeHessian C V η j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ρ)⁻¹ *ᵥ g₀))

theorem motSparseNewtonDir_def [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : MotDualTuple ι κ δ) :
    motSparseNewtonDir C V W r c_marg ε η j₀ ρ z =
      let g₀ := packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∘
        motGaugeEmb j₀
      unpackMotDual (extendFromGauge j₀
        (-(sparsifyMotGaugeHessian C V η j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ρ)⁻¹ *ᵥ g₀)) := by
  rfl

/-- Directional slope `∇f(z) ⬝ᵥ Δz` of the sparse Newton search direction. -/
def motSparseNewtonSlope [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)]
    (ρ : ℝ) (z : MotDualTuple ι κ δ) : ℝ :=
  packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ⬝ᵥ
    packMotDual (motSparseNewtonDir C V W r c_marg ε η j₀ ρ z)

theorem motSparseNewtonSlope_def [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : MotDualTuple ι κ δ) :
    motSparseNewtonSlope C V W r c_marg ε η j₀ ρ z =
      packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ⬝ᵥ
        packMotDual (motSparseNewtonDir C V W r c_marg ε η j₀ ρ z) := by rfl

/-- Gauge-reduced representation of `motSparseNewtonSlope`:
`motSparseNewtonSlope = g₀ ⬝ᵥ (-sparsifyMotGaugeHessian)⁻¹ *ᵥ g₀`. -/
theorem motSparseNewtonSlope_eq_gauge [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ}
    (hη : 0 < η) (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ)
    (z : MotDualTuple ι κ δ) :
    let g₀ := packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∘
      motGaugeEmb j₀
    motSparseNewtonSlope C V W r c_marg ε η j₀ ρ z =
      g₀ ⬝ᵥ (-sparsifyMotGaugeHessian C V η j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ρ)⁻¹ *ᵥ
        g₀ := by
  intro g₀
  have hpd := posDef_neg_sparsifyMotGaugeHessian C V hη j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ρ
  rw [motSparseNewtonSlope_def, motSparseNewtonDir_def, packMotDual_unpackMotDual, dotProduct,
    sum_motCons_eq_y₀_add_gauge' j₀, extendFromGauge_y₀, mul_zero, zero_add]
  simp only [extendFromGauge_motGaugeEmb, neg_inv_eq_inv_neg' hpd]; rfl

/-- Single sparse Newton backtracking step (`alg: SNS augmented`, lines 467–470). -/
def motSparseNewtonStep [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : MotDualTuple ι κ δ) :
    MotDualTuple ι κ δ :=
  let Δz := motSparseNewtonDir C V W r c_marg ε η j₀ ρ z
  let slope := motSparseNewtonSlope C V W r c_marg ε η j₀ ρ z
  let obj : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  z + armijoConcaveStep obj z Δz slope armijoC armijoBeta • Δz

theorem motSparseNewtonStep_def [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : MotDualTuple ι κ δ) :
    motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ z =
      let Δz := motSparseNewtonDir C V W r c_marg ε η j₀ ρ z
      let slope := motSparseNewtonSlope C V W r c_marg ε η j₀ ρ z
      let obj : MotDualTuple ι κ δ → ℝ := fun d ↦
        motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
      z + armijoConcaveStep obj z Δz slope armijoC armijoBeta • Δz := by rfl

/-- Full Sinkhorn-Newton-Sparse (SNS) algorithm (`\label{alg: SNS augmented}`, lines 457–475):
`N₁` warm-start outer iterations of Algorithm 1 (`N_g` inner Newton steps) followed by `N₂`
sparse Newton iterations at density threshold `ρ`. -/
def motSnsIter [DecidableEq κ] [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (N₁ N₂ N_g : ℕ) (z₀ : MotDualTuple ι κ δ) :
    MotDualTuple ι κ δ :=
  (motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ)^[N₂]
    (motSinkhornIter C V W r c_marg ε η armijoC armijoBeta N₁ N_g z₀)

theorem motSnsIter_def [DecidableEq κ] [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε η armijoC armijoBeta : ℝ) (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ)
    (N₁ N₂ N_g : ℕ) (z₀ : MotDualTuple ι κ δ) :
    motSnsIter C V W r c_marg ε η armijoC armijoBeta j₀ ρ N₁ N₂ N_g z₀ =
      (motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ)^[N₂]
        (motSinkhornIter C V W r c_marg ε η armijoC armijoBeta N₁ N_g z₀) := by rfl

/-- **Exact Full-Newton Recovery at `1 ≤ ρ`**: under balanced marginals `∑ r = ∑ c`,
`motSparseNewtonDir` solves the full unreduced Newton system `∇² f *ᵥ Δz = -∇ f`. -/
theorem motDualHessian_mulVec_motSparseNewtonDir_of_one_le [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ}
    {c_marg : κ → ℝ} (hmass : ∑ i, r i = ∑ j, c_marg j) (ε : ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] {ρ : ℝ} (hρ : 1 ≤ ρ) (z : MotDualTuple ι κ δ) :
    motDualHessian C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 *ᵥ
        packMotDual (motSparseNewtonDir C V W r c_marg ε η j₀ ρ z) =
      -packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  rw [motSparseNewtonDir_def, packMotDual_unpackMotDual,
    sparsifyMotGaugeHessian_eq_of_one_le C V η j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 hρ,
    Matrix.neg_mulVec, ← Matrix.mulVec_neg]
  exact exists_motDualHessian_mulVec_eq_neg_grad C V W hmass ε hη j₀ z.1 z.2.1 z.2.2.1
    z.2.2.2.1 z.2.2.2.2

/-- Unconditional nonnegativity of `motSparseNewtonSlope` for all `ρ : ℝ` when `[Nonempty ι]` and
`0 < η`. -/
theorem motSparseNewtonSlope_nonneg [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ}
    (hη : 0 < η) (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ)
    (z : MotDualTuple ι κ δ) : 0 ≤ motSparseNewtonSlope C V W r c_marg ε η j₀ ρ z := by
  rw [motSparseNewtonSlope_eq_gauge C V W r c_marg ε hη j₀ ρ z]
  exact posDef_inv_dotProduct_nonneg
    (posDef_neg_sparsifyMotGaugeHessian C V hη j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ρ) _

/-- Strict positivity `0 < motSparseNewtonSlope ↔ motDualGrad ≠ 0` under balanced marginals
`∑ r = ∑ c` for all `ρ : ℝ`. -/
theorem motSparseNewtonSlope_pos_iff [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} {c_marg : κ → ℝ}
    (hmass : ∑ i, r i = ∑ j, c_marg j) (ε : ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : MotDualTuple ι κ δ) :
    0 < motSparseNewtonSlope C V W r c_marg ε η j₀ ρ z ↔
      motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0 := by
  rw [motSparseNewtonSlope_eq_gauge C V W r c_marg ε hη j₀ ρ z,
    posDef_inv_dotProduct_pos
      (posDef_neg_sparsifyMotGaugeHessian C V hη j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ρ),
    not_iff_not]
  exact motGaugeGrad_eq_zero_iff C V W hmass ε η j₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

private lemma hasDerivAt_motDual_tuple_line (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0)
    (z d : MotDualTuple ι κ δ) :
    HasDerivAt
      (fun t : ℝ ↦
        let q := z + t • d
        motDual C V W r c_marg ε η q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ⬝ᵥ
        packMotDual d) 0 := by
  have hd := hasDerivAt_motDual_line C V W r c_marg ε hη z.1 d.1 z.2.1 d.2.1 z.2.2.1 d.2.2.1
    z.2.2.2.1 d.2.2.2.1 z.2.2.2.2 d.2.2.2.2
  have hdot : motDualGradX C V r η z.1 z.2.1 z.2.2.1 z.2.2.2.1 ⬝ᵥ d.1 +
      motDualGradY C V c_marg η z.1 z.2.1 z.2.2.1 z.2.2.2.1 ⬝ᵥ d.2.1 +
      matrixDot (motDualGradA C V W η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) d.2.2.1 +
      matrixDot (motDualGradB C V W η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) d.2.2.2.1 +
      motDualGradU ε η z.2.2.1 z.2.2.2.1 z.2.2.2.2 * d.2.2.2.2 =
      packMotDual (motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ⬝ᵥ
        packMotDual d := by
    symm
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_unique (ι := Unit), motDualGrad_def]
    simp [dotProduct, matrixDot_def, add_assoc]
  rwa [hdot] at hd

/-- Unconditional dual monotonicity across `motSparseNewtonStep` for all `ρ : ℝ`. -/
theorem motDual_le_motSparseNewtonStep [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≤
      let z' := motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z ≤ f (motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ z)
  rw [motSparseNewtonStep_def]
  exact le_apply_armijoConcaveStep f z _ hc
    (motSparseNewtonSlope_nonneg C V W r c_marg ε hη j₀ ρ z) hβ

/-- Unconditional dual monotonicity across the full SNS pipeline `motSnsIter` for all `ρ : ℝ`. -/
theorem motDual_le_motSnsIter [DecidableEq κ] [DecidableEq (MotGCons ι δ)] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) {c_marg : κ → ℝ}
    (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ) {η armijoC armijoBeta : ℝ} (hη : 0 < η)
    (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)]
    (ρ : ℝ) (N₁ N₂ N_g : ℕ) (z₀ : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 ≤
      let z' := motSnsIter C V W r c_marg ε η armijoC armijoBeta j₀ ρ N₁ N₂ N_g z₀
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z₀ ≤ f (motSnsIter C V W r c_marg ε η armijoC armijoBeta j₀ ρ N₁ N₂ N_g z₀)
  rw [motSnsIter_def]
  exact (motDual_le_motSinkhornIter C V W r hc_pos ε hη hc hβ N₁ N_g z₀).trans
    (iterate_mono_of_le' f (motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ)
      (fun w ↦ motDual_le_motSparseNewtonStep C V W r c_marg ε hη hc hβ j₀ ρ w) N₂ _)

/-- Unconditional strict dual ascent across `motSparseNewtonStep` for all `ρ : ℝ` whenever
`∑ r = ∑ c` and `motDualGrad ≠ 0`. -/
theorem motDual_lt_motSparseNewtonStep_of_grad_ne_zero [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} {c_marg : κ → ℝ}
    (hmass : ∑ i, r i = ∑ j, c_marg j) (ε : ℝ) {η armijoC armijoBeta : ℝ} (hη : 0 < η)
    (hc0 : 0 < armijoC) (hc1 : armijoC < 1) (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1)
    (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) {z : MotDualTuple ι κ δ}
    (hgrad : motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 <
      let z' := motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z < f (motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ z)
  rw [motSparseNewtonStep_def]
  have hsl := (motSparseNewtonSlope_pos_iff C V W hmass ε hη j₀ ρ z).mpr hgrad
  have hd := hasDerivAt_motDual_tuple_line C V W r c_marg ε hη.ne' z
    (motSparseNewtonDir C V W r c_marg ε η j₀ ρ z)
  rw [← motSparseNewtonSlope_def] at hd
  exact lt_apply_armijoConcaveStep_of_pos (f := f) hd hsl hc0 hc1 hβ0 hβ1

/-- Fixed-value characterization of global dual optimality for `motSparseNewtonStep`
(all `ρ : ℝ`). -/
theorem motDual_eq_motSparseNewtonStep_iff_isMaxOn [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} {c_marg : κ → ℝ}
    (hmass : ∑ i, r i = ∑ j, c_marg j) (ε : ℝ) {η armijoC armijoBeta : ℝ} (hη : 0 < η)
    (hc0 : 0 < armijoC) (hc1 : armijoC < 1) (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1)
    (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : MotDualTuple ι κ δ) :
    (let z' := motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ z
     motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2) =
      motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ↔
      IsMaxOn (fun d : MotDualTuple ι κ δ ↦
        motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) univ z := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f (motSparseNewtonStep C V W r c_marg ε η armijoC armijoBeta j₀ ρ z) = f z ↔
    IsMaxOn f univ z
  refine ⟨fun heq ↦ ?_, fun hmax ↦ le_antisymm (isMaxOn_iff.mp hmax _ (mem_univ _))
    (motDual_le_motSparseNewtonStep C V W r c_marg ε hη hc0.le hβ0.le j₀ ρ z)⟩
  rcases z with ⟨x, y, A, B, u⟩
  rw [isMaxOn_motDual_iff_grad_eq_zero C V W r c_marg ε hη x y A B u]
  by_contra hgrad
  have hlt := motDual_lt_motSparseNewtonStep_of_grad_ne_zero C V W hmass ε hη hc0 hc1 hβ0 hβ1
    j₀ ρ (z := (x, y, A, B, u)) hgrad
  exact hlt.ne heq.symm

end SparseNewtonAlgorithm

/-! ### 2. Joint Non-Vacuity Witness on `Fin 2` -/
section Witness

/-- **Joint Non-Vacuity Witness on `Fin 2`**: verifies nonzero gradient at `z₀ = 0`, strict dual
ascent of Algorithm 1 (`motSinkhornOuterStep`) and Remark 3 (`motThreeBlockStep`), genuine sparse
truncation `sparsifyPlan P (3 / 4) ≠ P` with positive-definite `-sparsifyMotGaugeHessian`, strict
dual ascent of Algorithm 2 (`motSparseNewtonStep`), and full-Newton recovery at `ρ = 1`. -/
theorem motAlgorithms_fin_two_witness :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 8 else 1 / 4
    let ε : ℝ := 3 / 8; let η : ℝ := 1; let armijoC : ℝ := 1 / 4; let armijoBeta : ℝ := 1 / 2
    let C' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 20 else 0
    let z₀ : MotDualTuple (Fin 2) (Fin 2) (Fin 1) := 0
    let j₀ : Fin 2 := 0
    motDualGrad C' V W r c ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 ≠ 0 ∧
      (let z₁ := motSinkhornOuterStep C' V W r c ε η armijoC armijoBeta 1 z₀
       motDual C' V W r c ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 <
         motDual C' V W r c ε η z₁.1 z₁.2.1 z₁.2.2.1 z₁.2.2.2.1 z₁.2.2.2.2) ∧
      (let z₂ := motThreeBlockStep C' V W r c ε η armijoC armijoBeta 1 z₀
       motDual C' V W r c ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 <
         motDual C' V W r c ε η z₂.1 z₂.2.1 z₂.2.2.1 z₂.2.2.2.1 z₂.2.2.2.2) ∧
      sparsifyPlan (motGibbsPlan C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1) (3 / 4) ≠
        motGibbsPlan C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 ∧
      (-sparsifyMotGaugeHessian C' V η j₀ z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2
        (3 / 4)).PosDef ∧
      (let z₃ := motSparseNewtonStep C' V W r c ε η armijoC armijoBeta j₀ (3 / 4) z₀
       motDual C' V W r c ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 <
         motDual C' V W r c ε η z₃.1 z₃.2.1 z₃.2.2.1 z₃.2.2.2.1 z₃.2.2.2.2) ∧
      motDualHessian C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 *ᵥ
          packMotDual (motSparseNewtonDir C' V W r c ε η j₀ 1 z₀) =
        -packMotDual (motDualGrad C' V W r c ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2) := by
  intro r c V W ε η armijoC armijoBeta C' z₀ j₀
  have hr_pos : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hc_pos : ∀ j : Fin 2, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hmass : ∑ i : Fin 2, r i = ∑ j : Fin 2, c j := by simp [r, c, Fin.sum_univ_two]
  have hgrad : motDualGrad C' V W r c ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 ≠ 0 := by
    intro h0
    have hx0 := congrFun (congrArg Prod.fst h0) (0 : Fin 2)
    rw [motDualGrad_def] at hx0
    dsimp only [z₀] at hx0
    rw [motDualGradX_apply] at hx0
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_two,
      motGibbsPlan_apply, C', r, η, Matrix.cons_val_zero, Matrix.of_apply, Fin.isValue,
      zero_ne_one, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
      neg_zero] at hx0
    have hexp : (2 : ℝ) * Real.exp (-1) > 1 / 2 := by
      have h1 : Real.exp 1 < 4 := by
        have hlt := Real.exp_bound (x := (1 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hlt
        linarith [(abs_le.mp hlt).2]
      have heinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [heinv]; have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have h4 : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
        rw [one_div]; exact inv_strictAnti₀ hpos h1
      linarith
    linarith
  have hsp_ne : sparsifyPlan (motGibbsPlan C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1) (3 / 4) ≠
      motGibbsPlan C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 := by
    intro heq
    have hnnz_le : (motGibbsPlan C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1).nnz ≤ 3 := by
      rw [← heq]
      refine (sparsifyPlan_nnz_le _ (3 / 4)).trans ?_
      have hceil : Nat.ceil ((3 / 4 : ℝ) * (Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ)) =
          3 := by norm_num
      exact hceil.le
    have hnnz_eq : (motGibbsPlan C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1).nnz = 4 := by
      rw [Matrix.nnz_def]
      have huniv : (motGibbsPlan C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1).supportPattern =
          Set.univ := by
        ext ⟨i, j⟩
        simp only [Matrix.mem_supportPattern_iff, Set.mem_univ, iff_true]
        exact (motGibbsPlan_pos C' V η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 i j).ne'
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]; simp
    omega
  refine ⟨hgrad,
    motDual_lt_motSinkhornOuterStep_of_grad_ne_zero C' V W r hc_pos ε (by norm_num [η])
      (by norm_num [armijoC]) (by norm_num [armijoC]) (by norm_num [armijoBeta])
      (by norm_num [armijoBeta]) le_rfl hgrad,
    motDual_lt_motThreeBlockStep_of_grad_ne_zero C' V W hr_pos hc_pos ε (by norm_num [η])
      (by norm_num [armijoC]) (by norm_num [armijoC]) (by norm_num [armijoBeta])
      (by norm_num [armijoBeta]) le_rfl hgrad,
    hsp_ne,
    posDef_neg_sparsifyMotGaugeHessian C' V (by norm_num [η]) j₀ z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1
      z₀.2.2.2.2 (3 / 4),
    motDual_lt_motSparseNewtonStep_of_grad_ne_zero C' V W hmass ε (by norm_num [η])
      (by norm_num [armijoC]) (by norm_num [armijoC]) (by norm_num [armijoBeta])
      (by norm_num [armijoBeta]) j₀ (3 / 4) hgrad,
    motDualHessian_mulVec_motSparseNewtonDir_of_one_le C' V W hmass ε (by norm_num [η]) j₀
      le_rfl z₀⟩

end Witness
end Papers.arxiv_2508_17641
end
