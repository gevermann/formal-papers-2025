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

public import Papers.arxiv_2508_17641.HessianSparsity
public import Papers.arxiv_2508_17641.StabilityAndConvergence

import Mathlib.Algebra.Order.Star.Real

/-!
# Gauge-Fixed Hessian Invertibility, Sparsification, and Approximate Sparsity for Entropic MOT

Formalizes Section 4.3 (`\label{sec: main alg MOT}` gauge kernel `v₀`, gauge-fixed invertibility of
$\nabla^2 f$, `Sparisfy(∇²f, ρ)`, exact $\ell_1$ approximation reduction, and asymptotic
$(\lambda, \delta)$-sparsity at $P^\star_\eta$) of Tang–Shavlovsky–Rahmanian–Xiao–Ying
(`arXiv:2508.17641`, `main.tex`), under standard Lean axioms in
`namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Gauge kernel `v₀`, solvability & gauge-fixed invertibility**: `motShiftNullVec`,
  `motDualHessian_mulVec_shiftNullVec`, `not_isUnit_motDualHessian`,
  `dotProduct_shiftNullVec_motDualGrad`, `MotConsNoY₀`, `motGaugeEmb`, `extendFromGauge`,
  `motGaugeConstraintMatrix`, `motGaugeHessian`, `injective_vecMul_motGaugeConstraintMatrix`,
  `posDef_neg_motGaugeHessian`, `isUnit_motGaugeHessian`,
  `exists_motDualHessian_mulVec_eq_neg_grad`.
- **Hessian sparsification & approximate sparsity**: `matrixLInfNorm`, `sparsifyMotHessian`,
  `sparsifyMotHessian_symmetric`, `sparsifyMotHessian_nnz_le`, `sparsifyMotHessian_sparsity_le`,
  `matrixL1Norm_motDualHessian_sub_sparsifyMotHessian`,
  `matrixL1Norm_motDualHessian_sub_sparsifyMotHessian_le`,
  `isApproxSparse_motDualHessian_of_near_opt`, `motHessianSparsity_fin_two_witness`.

## Source correspondence (`arXiv:2508.17641`, `main.tex`)
- Section 1.2 (line 154): entry-wise $\ell_\infty$ norm `matrixLInfNorm`.
- Section 4.3 (lines 419–453): `sparsifyMotHessian` (`Sparisfy`), exact $\ell_1$ reduction
  `matrixL1Norm_motDualHessian_sub_sparsifyMotHessian`, and asymptotic $(\lambda_H, \delta_H)$
  approximate sparsity `isApproxSparse_motDualHessian_of_near_opt`.

## Formalization Notes
See `README.md#formalization-notes` (Section 2): `\label{alg: SNS augmented}` (line 468) writes
`-H⁻¹ ∇f` on the
unreduced dual vector, which is singular at `ρ ≥ 1` (`not_isUnit_motDualHessian`); the
gauge-reduced `motGaugeHessian` repairs invertibility for all `η > 0`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Full Hessian Gauge Kernel `v₀`, Solvability & Gauge-Fixed Invertibility -/
section GaugeKernelAndInvertibility
variable {ι κ δ : Type*}

/-- Gauge-shift null vector `v₀ = (1, -1, 0, 0, 0)` in `MotDualTuple ι κ δ` corresponding to
shifting `(x, y)` to `(x + c, y - c)`. -/
def motShiftNullVec : MotDualTuple ι κ δ := (fun _ ↦ 1, fun _ ↦ -1, 0, 0, 0)

theorem motShiftNullVec_def :
    (motShiftNullVec : MotDualTuple ι κ δ) = (fun _ ↦ 1, fun _ ↦ -1, 0, 0, 0) := by rfl

@[simp, grind =] theorem motShiftNullVec_fst_apply (i : ι) :
    (motShiftNullVec : MotDualTuple ι κ δ).1 i = 1 := by rfl

@[simp, grind =] theorem motShiftNullVec_snd_fst_apply (j : κ) :
    (motShiftNullVec : MotDualTuple ι κ δ).2.1 j = -1 := by rfl

@[simp, grind =] theorem motShiftNullVec_snd_snd_fst :
    (motShiftNullVec : MotDualTuple ι κ δ).2.2.1 = 0 := by rfl

@[simp, grind =] theorem motShiftNullVec_snd_snd_snd_fst :
    (motShiftNullVec : MotDualTuple ι κ δ).2.2.2.1 = 0 := by rfl

@[simp, grind =] theorem motShiftNullVec_snd_snd_snd_snd :
    (motShiftNullVec : MotDualTuple ι κ δ).2.2.2.2 = 0 := by rfl

/-- Evaluation of `packMotDual motShiftNullVec` on the `x`-block (`1`). -/
theorem packMotDual_motShiftNullVec_inl (i : ι) :
    packMotDual (motShiftNullVec : MotDualTuple ι κ δ) (Sum.inl i) = 1 := by rfl

/-- Evaluation of `packMotDual motShiftNullVec` on the `y`-block (`-1`). -/
theorem packMotDual_motShiftNullVec_inr_inl (j : κ) :
    packMotDual (motShiftNullVec : MotDualTuple ι κ δ) (Sum.inr (Sum.inl j)) = -1 := by rfl

/-- Evaluation of `packMotDual motShiftNullVec` on the `A`-block (`0`). -/
theorem packMotDual_motShiftNullVec_inr_inr_inl (p : ι × δ) :
    packMotDual (motShiftNullVec : MotDualTuple ι κ δ) (Sum.inr (Sum.inr (Sum.inl p))) = 0 := by
  rfl

/-- Evaluation of `packMotDual motShiftNullVec` on the `B`-block (`0`). -/
theorem packMotDual_motShiftNullVec_inr_inr_inr_inl (p : ι × δ) :
    packMotDual (motShiftNullVec : MotDualTuple ι κ δ)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) = 0 := by rfl

/-- Evaluation of `packMotDual motShiftNullVec` on the `u`-entry (`0`). -/
theorem packMotDual_motShiftNullVec_inr_inr_inr_inr (u : Unit) :
    packMotDual (motShiftNullVec : MotDualTuple ι κ δ)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) = 0 := by cases u; rfl

private lemma motConstraintMatrix_transpose_mulVec_apply [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (v : MotCons ι κ δ → ℝ) (col : MotVar ι κ δ) :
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

/-- **Kernel Vector of the Full Dual Hessian**: `v₀ = (1, -1, 0, 0, 0)` always lies in
`ker (∇² f)`, so full `∇² f` is singular (hence Algorithm 2 line 468 writes `-(H)⁻¹ ∇f` up to
the redundant marginal shift gauge). -/
theorem motDualHessian_mulVec_shiftNullVec [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualHessian C V η x y A B u *ᵥ packMotDual motShiftNullVec = 0 := by
  ext r₁; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum : ∑ r₂ : MotCons ι κ δ,
      motDualHessian C V η x y A B u r₁ r₂ * packMotDual motShiftNullVec r₂ =
      -η * ∑ v : MotVar ι κ δ, motConstraintMatrix V r₁ v *
        LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
          (packMotDual (x, y, A, B, u)) v *
        ∑ r₂ : MotCons ι κ δ, motConstraintMatrix V r₂ v * packMotDual motShiftNullVec r₂ := by
    simp only [motDualHessian_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; refine mul_eq_zero_of_right (-η) (Finset.sum_eq_zero fun v _ ↦ ?_)
  have hv : ((motConstraintMatrix (ι := ι) V)ᵀ *ᵥ packMotDual motShiftNullVec) v = 0 := by
    rw [motConstraintMatrix_transpose_mulVec_apply]
    rcases v with ⟨i, j⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩ <;> simp [motShiftNullVec_def]
  rw [Matrix.mulVec, dotProduct] at hv; simp only [Matrix.transpose_apply] at hv; rw [hv, mul_zero]

/-- Non-invertibility of the full unreduced Hessian `motDualHessian` whenever `[Nonempty ι]`. -/
theorem not_isUnit_motDualHessian [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq (MotCons ι κ δ)] [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    ¬ IsUnit (motDualHessian C V η x y A B u) := by
  intro hunit
  have hv := congrArg ((motDualHessian C V η x y A B u)⁻¹ *ᵥ ·)
    (motDualHessian_mulVec_shiftNullVec C V η x y A B u)
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hv
  have h1 := congrFun hv (Sum.inl (Classical.arbitrary ι))
  simp only [packMotDual_motShiftNullVec_inl, Pi.zero_apply] at h1; norm_num at h1

/-- **Range / Solvability Compatibility**: `v₀ ⬝ᵥ ∇f = ∑ r - ∑ c`, so whenever `∑ r = ∑ c`,
`∇f` is orthogonal to the gauge kernel `v₀`. -/
theorem dotProduct_shiftNullVec_motDualGrad [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    packMotDual motShiftNullVec ⬝ᵥ packMotDual (motDualGrad C V W r c ε η x y A B u) =
      ∑ i, r i - ∑ j, c j := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_unique (ι := Unit)]
  simp only [motShiftNullVec_def, packMotDual_inl, packMotDual_inr_inl, packMotDual_inr_inr_inl,
    packMotDual_inr_inr_inr_inl, packMotDual_inr_inr_inr_inr, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, one_mul, neg_one_mul, motDualGrad_def, motDualGradX_apply,
    motDualGradY_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; ring

/-- Gauge-fixed constraint index type obtained by fixing one column multiplier `y_{j₀}`. -/
abbrev MotConsNoY₀ (ι κ δ : Type*) (j₀ : κ) :=
  ι ⊕ {j : κ // j ≠ j₀} ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit

/-- Canonical embedding of gauge-fixed indices `MotConsNoY₀ ι κ δ j₀` into `MotCons ι κ δ`. -/
def motGaugeEmb (j₀ : κ) : MotConsNoY₀ ι κ δ j₀ → MotCons ι κ δ
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j.1)
  | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inl p))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))

theorem motGaugeEmb_def (j₀ : κ) :
    (motGaugeEmb (ι := ι) (δ := δ) j₀) = fun
      | Sum.inl i => Sum.inl i
      | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j.1)
      | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inl p))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) := by
  rfl

@[simp, grind =] theorem motGaugeEmb_inl (j₀ : κ) (i : ι) :
    motGaugeEmb (δ := δ) j₀ (Sum.inl i) = Sum.inl i := by rfl

@[simp, grind =] theorem motGaugeEmb_inr_inl (j₀ : κ) (j : {j : κ // j ≠ j₀}) :
    motGaugeEmb (ι := ι) (δ := δ) j₀ (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl j.1) := by rfl

@[simp, grind =] theorem motGaugeEmb_inr_inr_inl (j₀ : κ) (p : ι × δ) :
    motGaugeEmb j₀ (Sum.inr (Sum.inr (Sum.inl p))) = Sum.inr (Sum.inr (Sum.inl p)) := by rfl

@[simp, grind =] theorem motGaugeEmb_inr_inr_inr_inl (j₀ : κ) (p : ι × δ) :
    motGaugeEmb j₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) := by rfl

@[simp, grind =] theorem motGaugeEmb_inr_inr_inr_inr (j₀ : κ) (u : Unit) :
    motGaugeEmb (ι := ι) (δ := δ) j₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) := by rfl

/-- Injectivity of `motGaugeEmb j₀`. -/
theorem motGaugeEmb_injective (j₀ : κ) :
    Function.Injective (motGaugeEmb (ι := ι) (δ := δ) j₀) := by
  rintro (i₁ | ⟨j₁, hj₁⟩ | p₁ | p₁ | ⟨⟩) (i₂ | ⟨j₂, hj₂⟩ | p₂ | p₂ | ⟨⟩) h <;> cases h <;> rfl

/-- Extend a gauge-fixed vector `v : MotConsNoY₀ ι κ δ j₀ → ℝ` by `0` at `y_{j₀}`. -/
def extendFromGauge [DecidableEq κ] (j₀ : κ) (v : MotConsNoY₀ ι κ δ j₀ → ℝ) :
    MotCons ι κ δ → ℝ
  | Sum.inl i => v (Sum.inl i)
  | Sum.inr (Sum.inl j) => if h : j = j₀ then 0 else v (Sum.inr (Sum.inl ⟨j, h⟩))
  | Sum.inr (Sum.inr (Sum.inl p)) => v (Sum.inr (Sum.inr (Sum.inl p)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => v (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => v (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))

theorem extendFromGauge_def [DecidableEq κ] (j₀ : κ) (v : MotConsNoY₀ ι κ δ j₀ → ℝ) :
    extendFromGauge j₀ v = fun
      | Sum.inl i => v (Sum.inl i)
      | Sum.inr (Sum.inl j) => if h : j = j₀ then 0 else v (Sum.inr (Sum.inl ⟨j, h⟩))
      | Sum.inr (Sum.inr (Sum.inl p)) => v (Sum.inr (Sum.inr (Sum.inl p)))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => v (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) =>
          v (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) := by rfl

@[simp, grind =] theorem extendFromGauge_y₀ [DecidableEq κ] (j₀ : κ)
    (v : MotConsNoY₀ ι κ δ j₀ → ℝ) :
    extendFromGauge j₀ v (Sum.inr (Sum.inl j₀)) = 0 := by rw [extendFromGauge_def]; simp

@[simp, grind =] theorem extendFromGauge_motGaugeEmb [DecidableEq κ] (j₀ : κ)
    (v : MotConsNoY₀ ι κ δ j₀ → ℝ) (g : MotConsNoY₀ ι κ δ j₀) :
    extendFromGauge j₀ v (motGaugeEmb j₀ g) = v g := by
  rw [extendFromGauge_def]; rcases g with i | ⟨j, hj⟩ | p | p | u <;> first | rfl | simp [hj]

/-- Gauge-fixed constraint matrix removing the `y_{j₀}` row from `motConstraintMatrix V`. -/
noncomputable def motGaugeConstraintMatrix (V : Matrix κ δ ℝ) (j₀ : κ) :
    Matrix (MotConsNoY₀ ι κ δ j₀) (MotVar ι κ δ) ℝ :=
  (motConstraintMatrix V).submatrix (motGaugeEmb j₀) id

theorem motGaugeConstraintMatrix_def (V : Matrix κ δ ℝ) (j₀ : κ) :
    motGaugeConstraintMatrix (ι := ι) V j₀ =
      (motConstraintMatrix V).submatrix (motGaugeEmb j₀) id := by rfl

@[simp, grind =] theorem motGaugeConstraintMatrix_apply (V : Matrix κ δ ℝ) (j₀ : κ)
    (g : MotConsNoY₀ ι κ δ j₀) (v : MotVar ι κ δ) :
    motGaugeConstraintMatrix V j₀ g v = motConstraintMatrix V (motGaugeEmb j₀ g) v := by
  rw [motGaugeConstraintMatrix_def, Matrix.submatrix_apply, id_eq]

/-- Gauge-fixed dual Hessian removing the `y_{j₀}` row and column from `motDualHessian`. -/
noncomputable def motGaugeHessian [Fintype ι] [Fintype κ] [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    Matrix (MotConsNoY₀ ι κ δ j₀) (MotConsNoY₀ ι κ δ j₀) ℝ :=
  (motDualHessian C V η x y A B u).submatrix (motGaugeEmb j₀) (motGaugeEmb j₀)

theorem motGaugeHessian_def [Fintype ι] [Fintype κ] [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motGaugeHessian C V η j₀ x y A B u =
      (motDualHessian C V η x y A B u).submatrix (motGaugeEmb j₀) (motGaugeEmb j₀) := by rfl

@[simp, grind =] theorem motGaugeHessian_apply [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) (g₁ g₂ : MotConsNoY₀ ι κ δ j₀) :
    motGaugeHessian C V η j₀ x y A B u g₁ g₂ =
      motDualHessian C V η x y A B u (motGaugeEmb j₀ g₁) (motGaugeEmb j₀ g₂) := by
  rw [motGaugeHessian_def, Matrix.submatrix_apply]

private lemma sum_motCons_eq_y₀_add_gauge [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq κ]
    (j₀ : κ) (f : MotCons ι κ δ → ℝ) :
    ∑ row : MotCons ι κ δ, f row =
      f (Sum.inr (Sum.inl j₀)) + ∑ g : MotConsNoY₀ ι κ δ j₀, f (motGaugeEmb j₀ g) := by
  have hκ : ∑ j : κ, f (Sum.inr (Sum.inl j)) =
      f (Sum.inr (Sum.inl j₀)) + ∑ j : {j : κ // j ≠ j₀}, f (Sum.inr (Sum.inl j.1)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : κ ↦ f (Sum.inr (Sum.inl j)))
        (Finset.mem_univ j₀),
      Finset.sum_subtype (p := fun j ↦ j ≠ j₀) (Finset.univ.erase j₀)
        (fun j ↦ by simp [Finset.mem_erase])]
  simp only [Fintype.sum_sum_type, motGaugeEmb_inl, motGaugeEmb_inr_inl, motGaugeEmb_inr_inr_inl,
    motGaugeEmb_inr_inr_inr_inl, motGaugeEmb_inr_inr_inr_inr, hκ]; ring

private lemma motGaugeConstraintMatrix_transpose_mulVec [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] (V : Matrix κ δ ℝ) (j₀ : κ) (g : MotConsNoY₀ ι κ δ j₀ → ℝ) :
    (motGaugeConstraintMatrix (ι := ι) V j₀)ᵀ *ᵥ g =
      (motConstraintMatrix (ι := ι) V)ᵀ *ᵥ extendFromGauge j₀ g := by
  ext col
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_motCons_eq_y₀_add_gauge j₀]
  simp only [Matrix.transpose_apply, motGaugeConstraintMatrix_apply, extendFromGauge_y₀, mul_zero,
    zero_add, extendFromGauge_motGaugeEmb]

/-- **Full Column Rank of `(motGaugeConstraintMatrix V j₀)ᵀ`**: fixing one column multiplier
`y_{j₀}` eliminates the shift kernel whenever `[Nonempty ι]`. -/
theorem injective_vecMul_motGaugeConstraintMatrix [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [Nonempty ι] (V : Matrix κ δ ℝ) (j₀ : κ) :
    Function.Injective (motGaugeConstraintMatrix (ι := ι) V j₀).vecMul := by
  let i₀ : ι := Classical.arbitrary ι
  intro g₁ g₂ h
  have hcol : ∀ col : MotVar ι κ δ,
      ((motConstraintMatrix V)ᵀ *ᵥ extendFromGauge j₀ g₁) col =
        ((motConstraintMatrix V)ᵀ *ᵥ extendFromGauge j₀ g₂) col := fun col ↦ by
    rw [← motGaugeConstraintMatrix_transpose_mulVec, ← motGaugeConstraintMatrix_transpose_mulVec]
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      mul_comm] using congrFun h col
  have hu : g₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) =
      g₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
    simpa [motConstraintMatrix_transpose_mulVec_apply, extendFromGauge_def] using
      hcol (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  have hA (i : ι) (k : δ) : g₁ (Sum.inr (Sum.inr (Sum.inl (i, k)))) =
      g₂ (Sum.inr (Sum.inr (Sum.inl (i, k)))) := by
    simpa [motConstraintMatrix_transpose_mulVec_apply, extendFromGauge_def] using
      hcol (Sum.inr (Sum.inl (i, k)))
  have hB (i : ι) (k : δ) : g₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) =
      g₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) := by
    have hv := hcol (Sum.inr (Sum.inr (Sum.inl (i, k))))
    simp only [motConstraintMatrix_transpose_mulVec_apply, extendFromGauge_def] at hv; linarith
  have hx (i : ι) : g₁ (Sum.inl i) = g₂ (Sum.inl i) := by
    have hv := hcol (Sum.inl (i, j₀))
    simp only [motConstraintMatrix_transpose_mulVec_apply, extendFromGauge_def, ↓reduceDIte,
      add_zero] at hv
    have hs : ∑ k, (g₁ (Sum.inr (Sum.inr (Sum.inl (i, k)))) +
        g₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) * V j₀ k =
        ∑ k, (g₂ (Sum.inr (Sum.inr (Sum.inl (i, k)))) +
          g₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))) * V j₀ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hA i k, hB i k]
    linarith
  have hy (j : {j : κ // j ≠ j₀}) : g₁ (Sum.inr (Sum.inl j)) = g₂ (Sum.inr (Sum.inl j)) := by
    have hv := hcol (Sum.inl (i₀, j.1))
    simp only [motConstraintMatrix_transpose_mulVec_apply, extendFromGauge_def] at hv
    split_ifs at hv with h'
    · exact absurd h' j.2
    · have hs : ∑ k, (g₁ (Sum.inr (Sum.inr (Sum.inl (i₀, k)))) +
          g₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i₀, k)))))) * V j.1 k =
          ∑ k, (g₂ (Sum.inr (Sum.inr (Sum.inl (i₀, k)))) +
            g₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i₀, k)))))) * V j.1 k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hA i₀ k, hB i₀ k]
      have hηj : (⟨j.1, h'⟩ : {j : κ // j ≠ j₀}) = j := Subtype.eta j h'
      rw [hηj] at hv; linarith [hx i₀]
  ext g; rcases g with i | j | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
  exacts [hx i, hy j, hA i k, hB i k, hu]

/-- **Strict Negative Definiteness of the Gauge-Fixed Hessian**: when `[Nonempty ι]` and `0 < η`,
`-motGaugeHessian C V η j₀ x y A B u` is positive definite everywhere. -/
theorem posDef_neg_motGaugeHessian [Fintype ι] [Fintype κ] [Fintype δ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (-motGaugeHessian C V η j₀ x y A B u).PosDef := by
  classical
  let g := LinearProgramming.entropicLpGibbs (motConstraintMatrix V) (motCost C) η
    (packMotDual (x, y, A, B, u))
  have hdiag : (Matrix.diagonal fun v : MotVar ι κ δ ↦ η * g v).PosDef :=
    Matrix.PosDef.diagonal fun v ↦ mul_pos hη (LinearProgramming.entropicLpGibbs_pos _ _ _ _ v)
  have heq : -motGaugeHessian C V η j₀ x y A B u =
      motGaugeConstraintMatrix V j₀ * Matrix.diagonal (fun v ↦ η * g v) *
        (motGaugeConstraintMatrix V j₀)ᴴ := by
    ext g₁ g₂
    simp only [Matrix.neg_apply, motGaugeHessian_apply, motDualHessian_apply, neg_neg,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, star_trivial,
      motGaugeConstraintMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [heq]
  exact hdiag.mul_mul_conjTranspose_same (injective_vecMul_motGaugeConstraintMatrix V j₀)

/-- **Invertibility of the Gauge-Fixed Hessian**: when `[Nonempty ι]` and `0 < η`,
`motGaugeHessian` is invertible (`IsUnit`). -/
theorem isUnit_motGaugeHessian [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    IsUnit (motGaugeHessian C V η j₀ x y A B u) := by
  rw [← neg_neg (motGaugeHessian C V η j₀ x y A B u)]
  exact (posDef_neg_motGaugeHessian C V hη j₀ x y A B u).isUnit.neg

/-- **Full Unreduced Newton System Extension**: whenever `[Nonempty ι]`, `0 < η`, and
`∑ r = ∑ c`, the unique gauge-fixed Newton step extends (with `Δy_{j₀} = 0`) to an exact
solution of the full singular linear system `motDualHessian *ᵥ Δz = -∇f`. -/
theorem exists_motDualHessian_mulVec_eq_neg_grad [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hmass : ∑ i, r i = ∑ j, c j) (ε : ℝ) {η : ℝ} (hη : 0 < η)
    (j₀ : κ) [DecidableEq (MotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ)
    (u : ℝ) :
    let grad := packMotDual (motDualGrad C V W r c ε η x y A B u)
    let Δz₀ := (motGaugeHessian C V η j₀ x y A B u)⁻¹ *ᵥ (-(grad ∘ motGaugeEmb j₀))
    motDualHessian C V η x y A B u *ᵥ extendFromGauge j₀ Δz₀ = -grad := by
  intro grad Δz₀
  let H := motDualHessian C V η x y A B u
  have hunit : IsUnit (motGaugeHessian C V η j₀ x y A B u) :=
    isUnit_motGaugeHessian C V hη j₀ x y A B u
  have hgauge : ∀ g : MotConsNoY₀ ι κ δ j₀, (H *ᵥ extendFromGauge j₀ Δz₀) (motGaugeEmb j₀ g) =
      (-grad) (motGaugeEmb j₀ g) := by
    intro g
    have hmul : (H *ᵥ extendFromGauge j₀ Δz₀) (motGaugeEmb j₀ g) =
        (motGaugeHessian C V η j₀ x y A B u *ᵥ Δz₀) g := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_motCons_eq_y₀_add_gauge j₀]
      simp [extendFromGauge_y₀, extendFromGauge_motGaugeEmb, motGaugeHessian_apply, H]
    rw [hmul, show motGaugeHessian C V η j₀ x y A B u *ᵥ Δz₀ = -(grad ∘ motGaugeEmb j₀) by
      dsimp only [Δz₀]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]]
    rfl
  have hdot_lhs : packMotDual motShiftNullVec ⬝ᵥ (H *ᵥ extendFromGauge j₀ Δz₀) = 0 := by
    have hT : packMotDual motShiftNullVec ⬝ᵥ (H *ᵥ extendFromGauge j₀ Δz₀) =
        (Hᵀ *ᵥ packMotDual motShiftNullVec) ⬝ᵥ extendFromGauge j₀ Δz₀ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hT, motDualHessian_symmetric, motDualHessian_mulVec_shiftNullVec, zero_dotProduct]
  have hdot_rhs : packMotDual motShiftNullVec ⬝ᵥ (-grad) = 0 := by
    rw [dotProduct_neg, dotProduct_shiftNullVec_motDualGrad, hmass, sub_self, neg_zero]
  have hy₀ : (H *ᵥ extendFromGauge j₀ Δz₀) (Sum.inr (Sum.inl j₀)) =
      (-grad) (Sum.inr (Sum.inl j₀)) := by
    have heq := hdot_lhs.trans hdot_rhs.symm
    rw [dotProduct, dotProduct, sum_motCons_eq_y₀_add_gauge j₀,
      sum_motCons_eq_y₀_add_gauge j₀] at heq
    have hsum_eq : ∑ g : MotConsNoY₀ ι κ δ j₀,
          packMotDual motShiftNullVec (motGaugeEmb j₀ g) *
            (H *ᵥ extendFromGauge j₀ Δz₀) (motGaugeEmb j₀ g) =
        ∑ g : MotConsNoY₀ ι κ δ j₀,
          packMotDual motShiftNullVec (motGaugeEmb j₀ g) * (-grad) (motGaugeEmb j₀ g) :=
      Finset.sum_congr rfl fun g _ ↦ by rw [hgauge g]
    simp only [packMotDual_motShiftNullVec_inr_inl, neg_one_mul] at heq; linarith
  ext row; rcases row with i | j | p | p | ⟨⟩
  · exact hgauge (Sum.inl i)
  · by_cases hj : j = j₀
    · subst hj; exact hy₀
    · exact hgauge (Sum.inr (Sum.inl ⟨j, hj⟩))
  · exact hgauge (Sum.inr (Sum.inr (Sum.inl p)))
  · exact hgauge (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
  · exact hgauge (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))

end GaugeKernelAndInvertibility

/-! ### 2. Hessian Sparsification & Approximate Sparsity (`Section 4.3`) -/
section HessianSparsification

private lemma card_image_univ_le' {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    (Finset.univ.image f).card ≤ Fintype.card α :=
  Finset.card_image_le.trans (by rw [Finset.card_univ])

private lemma eq_of_ite_ne_zero' {α : Type*} [DecidableEq α] {a b : α} {v : ℝ}
    (h : (if a = b then v else 0) ≠ 0) : a = b := by
  by_contra hne; exact h (ite_eq_right_iff.mpr fun heq ↦ absurd heq hne)

/-- Entry-wise $\ell_\infty$ norm `‖M‖_∞ = max_{i, j} |M i j|` (`0` when `m × n` is empty). -/
noncomputable def matrixLInfNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  if h : (Finset.univ : Finset (m × n)).Nonempty then
    Finset.univ.sup' h (fun p : m × n ↦ |M p.1 p.2|)
  else 0

theorem matrixLInfNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixLInfNorm M = if h : (Finset.univ : Finset (m × n)).Nonempty then
      Finset.univ.sup' h (fun p : m × n ↦ |M p.1 p.2|) else 0 := by rfl

/-- Nonnegativity of `matrixLInfNorm M`. -/
theorem matrixLInfNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ matrixLInfNorm M := by
  rw [matrixLInfNorm_def]; split_ifs with h
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun p : m × n ↦ |M p.1 p.2|) h.choose_spec)
  · exact le_rfl

/-- Entrywise absolute bound `|M i j| ≤ matrixLInfNorm M`. -/
theorem abs_apply_le_matrixLInfNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (i : m) (j : n) : |M i j| ≤ matrixLInfNorm M := by
  have hne : (Finset.univ : Finset (m × n)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  rw [matrixLInfNorm_def]; split_ifs
  exact Finset.le_sup' (fun p : m × n ↦ |M p.1 p.2|) (Finset.mem_univ (i, j))

/-- Hessian sparsification `Sparisfy(∇²f, ρ)` replacing `P` in the `(y, x)`, `(x, y)`, `(y, A)`,
`(A, y)`, `(y, B)`, `(B, y)` cross-blocks with its top-`⌈ρ |ι| |κ|⌉` truncation `sparsifyPlan P ρ`,
while leaving `(g, g)`, `(y, y)`, and `(y, u)`/`(u, y)` blocks identical to `motDualHessian`. -/
noncomputable def sparsifyMotHessian {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u ρ : ℝ) : Matrix (MotCons ι κ δ) (MotCons ι κ δ) ℝ :=
  let Ps := sparsifyPlan (motGibbsPlan C V η x y A B) ρ
  Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
    | Sum.inr (Sum.inl j), Sum.inl i => -η * Ps i j
    | Sum.inl i, Sum.inr (Sum.inl j) => -η * Ps i j
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inl (i, k))) => -η * V j k * Ps i j
    | Sum.inr (Sum.inr (Sum.inl (i, k))), Sum.inr (Sum.inl j) => -η * V j k * Ps i j
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => -η * V j k * Ps i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))), Sum.inr (Sum.inl j) => -η * V j k * Ps i j
    | r₁, r₂ => motDualHessian C V η x y A B u r₁ r₂

theorem sparsifyMotHessian_def {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u ρ : ℝ) : sparsifyMotHessian C V η x y A B u ρ =
      let Ps := sparsifyPlan (motGibbsPlan C V η x y A B) ρ
      Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
        | Sum.inr (Sum.inl j), Sum.inl i => -η * Ps i j
        | Sum.inl i, Sum.inr (Sum.inl j) => -η * Ps i j
        | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inl (i, k))) => -η * V j k * Ps i j
        | Sum.inr (Sum.inr (Sum.inl (i, k))), Sum.inr (Sum.inl j) => -η * V j k * Ps i j
        | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))) => -η * V j k * Ps i j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))), Sum.inr (Sum.inl j) => -η * V j k * Ps i j
        | r₁, r₂ => motDualHessian C V η x y A B u r₁ r₂ := by rfl

section SparsifyBlocks
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
variable (A B : Matrix ι δ ℝ) (u ρ : ℝ)

/-- `(y, x)` cross-block of `sparsifyMotHessian`: `-η * P_sparseᵀ`. -/
theorem sparsifyMotHessian_yx_apply (j : κ) (i : ι) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inl j)) (Sum.inl i) =
      -η * sparsifyPlan (motGibbsPlan C V η x y A B) ρ i j := by rw [sparsifyMotHessian_def]; rfl

/-- `(x, y)` cross-block of `sparsifyMotHessian`: `-η * P_sparse`. -/
theorem sparsifyMotHessian_xy_apply (i : ι) (j : κ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inl i) (Sum.inr (Sum.inl j)) =
      -η * sparsifyPlan (motGibbsPlan C V η x y A B) ρ i j := by rw [sparsifyMotHessian_def]; rfl

/-- `(y, A)` cross-block of `sparsifyMotHessian`: `-η * diag(v_k) P_sparseᵀ`. -/
theorem sparsifyMotHessian_yA_apply (j : κ) (i : ι) (k : δ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inl j))
        (Sum.inr (Sum.inr (Sum.inl (i, k)))) =
      -η * V j k * sparsifyPlan (motGibbsPlan C V η x y A B) ρ i j := by
  rw [sparsifyMotHessian_def]; rfl

/-- `(A, y)` cross-block of `sparsifyMotHessian`. -/
theorem sparsifyMotHessian_Ay_apply (i : ι) (k : δ) (j : κ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inr (Sum.inl (i, k))))
        (Sum.inr (Sum.inl j)) =
      -η * V j k * sparsifyPlan (motGibbsPlan C V η x y A B) ρ i j := by
  rw [sparsifyMotHessian_def]; rfl

/-- `(y, B)` cross-block of `sparsifyMotHessian`: `-η * diag(v_k) P_sparseᵀ`. -/
theorem sparsifyMotHessian_yB_apply (j : κ) (i : ι) (k : δ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inl j))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) =
      -η * V j k * sparsifyPlan (motGibbsPlan C V η x y A B) ρ i j := by
  rw [sparsifyMotHessian_def]; rfl

/-- `(B, y)` cross-block of `sparsifyMotHessian`. -/
theorem sparsifyMotHessian_By_apply (i : ι) (k : δ) (j : κ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
        (Sum.inr (Sum.inl j)) =
      -η * V j k * sparsifyPlan (motGibbsPlan C V η x y A B) ρ i j := by
  rw [sparsifyMotHessian_def]; rfl

/-- `(y, y)` diagonal block of `sparsifyMotHessian` coincides with `motDualHessian`. -/
theorem sparsifyMotHessian_yy_apply [DecidableEq κ] (j j' : κ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) =
      if j = j' then -η * ∑ i, motGibbsPlan C V η x y A B i j else 0 := by
  rw [sparsifyMotHessian_def]; exact motDualHessian_yy_apply C V η x y A B u j j'

@[simp, grind =] theorem sparsifyMotHessian_yu_eq_zero (j : κ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inl j))
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = 0 := by
  rw [sparsifyMotHessian_def]; exact motDualHessian_yu_eq_zero C V η x y A B u j

@[simp, grind =] theorem sparsifyMotHessian_uy_eq_zero (j : κ) :
    sparsifyMotHessian C V η x y A B u ρ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      (Sum.inr (Sum.inl j)) = 0 := by
  rw [sparsifyMotHessian_def]; exact motDualHessian_uy_eq_zero C V η x y A B u j

/-- The `MotGCons` principal submatrix of `sparsifyMotHessian` equals `motDualHessianG`. -/
theorem sparsifyMotHessian_submatrix_G :
    (sparsifyMotHessian C V η x y A B u ρ).submatrix
        (fun g ↦ motConsEquivG.symm (Sum.inl g)) (fun g ↦ motConsEquivG.symm (Sum.inl g)) =
      motDualHessianG C V η x y A B u := by
  rw [motDualHessianG_eq_motDualHessian_submatrix]; ext g₁ g₂
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, sparsifyMotHessian_def]
  rcases g₁ with i₁ | ⟨i₁, k₁⟩ | ⟨i₁, k₁⟩ | ⟨⟩ <;> rcases g₂ with i₂ | ⟨i₂, k₂⟩ | ⟨i₂, k₂⟩ | ⟨⟩ <;>
    rfl

/-- Symmetry of `sparsifyMotHessian`: `(sparsifyMotHessian ...)ᵀ = sparsifyMotHessian ...`. -/
theorem sparsifyMotHessian_symmetric :
    (sparsifyMotHessian C V η x y A B u ρ)ᵀ = sparsifyMotHessian C V η x y A B u ρ := by
  ext r₁ r₂; rw [Matrix.transpose_apply]
  have hsym := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁) (motDualHessian_symmetric C V η x y A B u)
  rw [Matrix.transpose_apply] at hsym
  rcases r₁ with i₁ | j₁ | ⟨i₁, k₁⟩ | ⟨i₁, k₁⟩ | ⟨⟩ <;>
    rcases r₂ with i₂ | j₂ | ⟨i₂, k₂⟩ | ⟨i₂, k₂⟩ | ⟨⟩ <;>
    simp only [sparsifyMotHessian_def, Matrix.of_apply] <;>
    exact hsym.symm

end SparsifyBlocks

/-- **Nonzero Bound for `sparsifyMotHessian`**:
`nnz(Sparisfy(∇²f, ρ)) ≤ (1 + 8d + 4d²)n + 1 + |κ| + 2(1 + 2d) * (sparsifyPlan P ρ).nnz`. -/
theorem sparsifyMotHessian_nnz_le {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    let P := motGibbsPlan C V η x y A B
    (sparsifyMotHessian C V η x y A B u ρ).nnz ≤
      (1 + 8 * Fintype.card δ + 4 * (Fintype.card δ) ^ 2) * Fintype.card ι + 1 +
        Fintype.card κ + 2 * (1 + 2 * Fintype.card δ) * (sparsifyPlan P ρ).nnz := by
  classical
  intro P
  let Ps := sparsifyPlan P ρ
  let SP : Finset (ι × κ) := Finset.univ.filter fun p : ι × κ ↦ Ps p.1 p.2 ≠ 0
  have hSP_card : SP.card = Ps.nnz := by
    rw [Matrix.nnz_def, ← Set.ncard_coe_finset]
    exact congrArg Set.ncard (by ext ⟨i, j⟩; simp [SP, Matrix.mem_supportPattern_iff])
  let embG : MotGCons ι δ → MotCons ι κ δ := fun g ↦ motConsEquivG.symm (Sum.inl g)
  let cross (p : ι × κ) : Finset (MotCons ι κ δ × MotCons ι κ δ) :=
    {(Sum.inr (Sum.inl p.2), Sum.inl p.1), (Sum.inl p.1, Sum.inr (Sum.inl p.2))} ∪
      Finset.univ.biUnion fun k : δ ↦
        {(Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr (Sum.inl (p.1, k)))),
         (Sum.inr (Sum.inr (Sum.inl (p.1, k))), Sum.inr (Sum.inl p.2)),
         (Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr (Sum.inr (Sum.inl (p.1, k))))),
         (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p.1, k)))), Sum.inr (Sum.inl p.2))}
  let covG := (hessianGSupportCover ι δ).image (Prod.map embG embG)
  let covY : Finset (MotCons ι κ δ × MotCons ι κ δ) :=
    Finset.univ.image fun j : κ ↦ (Sum.inr (Sum.inl j), Sum.inr (Sum.inl j))
  let cov := covG ∪ covY ∪ SP.biUnion cross
  have hsub : (sparsifyMotHessian C V η x y A B u ρ).supportPattern ⊆ (cov : Set _) := by
    rintro ⟨r₁, r₂⟩ hr; rw [Matrix.mem_supportPattern_iff] at hr
    have hPs {i : ι} {j : κ} (h0 : -η * Ps i j ≠ 0) : (i, j) ∈ SP :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ h0 (by rw [h, mul_zero])⟩
    have hPsV {i : ι} {j : κ} {k : δ} (h0 : -η * V j k * Ps i j ≠ 0) : (i, j) ∈ SP :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ h0 (by rw [h, mul_zero])⟩
    simp only [Finset.mem_coe, cov, Finset.mem_union]
    rcases h1 : motConsEquivG r₁ with g₁ | j₁ <;> rcases h2 : motConsEquivG r₂ with g₂ | j₂
    · have hr₁ : r₁ = embG g₁ := by dsimp only [embG]; rw [← h1, motConsEquivG.symm_apply_apply]
      have hr₂ : r₂ = embG g₂ := by dsimp only [embG]; rw [← h2, motConsEquivG.symm_apply_apply]
      subst hr₁ hr₂
      have hg : (motDualHessianG C V η x y A B u) g₁ g₂ ≠ 0 := by
        rwa [← sparsifyMotHessian_submatrix_G C V η x y A B u ρ, Matrix.submatrix_apply]
      exact Or.inl <| Or.inl <| Finset.mem_image.mpr
        ⟨(g₁, g₂), supportPattern_motDualHessianG_subset C V η x y A B u
          ((Matrix.mem_supportPattern_iff ..).mpr hg), rfl⟩
    · have hr₁ : r₁ = embG g₁ := by dsimp only [embG]; rw [← h1, motConsEquivG.symm_apply_apply]
      have hr₂ : r₂ = Sum.inr (Sum.inl j₂) := by simpa using congrArg motConsEquivG.symm h2
      subst hr₁ hr₂; dsimp only [embG] at hr
      rcases g₁ with i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
      · rw [motConsEquivG_symm_inl_inl, sparsifyMotHessian_xy_apply] at hr
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₂), hPs hr, by simp [cross, embG]⟩)
      · rw [motConsEquivG_symm_inl_inr_inl, sparsifyMotHessian_Ay_apply] at hr
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₂), hPsV hr,
          Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ _, by simp [embG]⟩))⟩)
      · rw [motConsEquivG_symm_inl_inr_inr_inl, sparsifyMotHessian_By_apply] at hr
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₂), hPsV hr,
          Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ _, by simp [embG]⟩))⟩)
      · rw [motConsEquivG_symm_inl_inr_inr_inr, sparsifyMotHessian_uy_eq_zero] at hr
        exact absurd rfl hr
    · have hr₁ : r₁ = Sum.inr (Sum.inl j₁) := by simpa using congrArg motConsEquivG.symm h1
      have hr₂ : r₂ = embG g₂ := by dsimp only [embG]; rw [← h2, motConsEquivG.symm_apply_apply]
      subst hr₁ hr₂; dsimp only [embG] at hr
      rcases g₂ with i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
      · rw [motConsEquivG_symm_inl_inl, sparsifyMotHessian_yx_apply] at hr
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₁), hPs hr, by simp [cross, embG]⟩)
      · rw [motConsEquivG_symm_inl_inr_inl, sparsifyMotHessian_yA_apply] at hr
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₁), hPsV hr,
          Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ _, by simp [embG]⟩))⟩)
      · rw [motConsEquivG_symm_inl_inr_inr_inl, sparsifyMotHessian_yB_apply] at hr
        exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j₁), hPsV hr,
          Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ _, by simp [embG]⟩))⟩)
      · rw [motConsEquivG_symm_inl_inr_inr_inr, sparsifyMotHessian_yu_eq_zero] at hr
        exact absurd rfl hr
    · have hr₁ : r₁ = Sum.inr (Sum.inl j₁) := by simpa using congrArg motConsEquivG.symm h1
      have hr₂ : r₂ = Sum.inr (Sum.inl j₂) := by simpa using congrArg motConsEquivG.symm h2
      subst hr₁ hr₂; rw [sparsifyMotHessian_yy_apply] at hr
      obtain rfl := eq_of_ite_ne_zero' hr
      exact Or.inl <| Or.inr <| Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩
  have hcross (p : ι × κ) : (cross p).card ≤ 2 * (1 + 2 * Fintype.card δ) := by
    dsimp only [cross]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ({(Sum.inr (Sum.inl p.2), Sum.inl p.1), (Sum.inl p.1, Sum.inr (Sum.inl p.2))} :
        Finset (MotCons ι κ δ × MotCons ι κ δ)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have h2 : (Finset.univ.biUnion fun k : δ ↦
        ({(Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr (Sum.inl (p.1, k)))),
          (Sum.inr (Sum.inr (Sum.inl (p.1, k))), Sum.inr (Sum.inl p.2)),
          (Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr (Sum.inr (Sum.inl (p.1, k))))),
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p.1, k)))), Sum.inr (Sum.inl p.2))} :
            Finset (MotCons ι κ δ × MotCons ι κ δ))).card ≤ 4 * Fintype.card δ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ _k : δ, _ ≤ ∑ _k : δ, 4 := Finset.sum_le_sum fun k _ ↦
            (Finset.card_insert_le _ _).trans (add_le_add_left ((Finset.card_insert_le _ _).trans
              (add_le_add_left ((Finset.card_insert_le _ _).trans (by simp)) _)) _)
        _ = 4 * Fintype.card δ := by simp [mul_comm]
    omega
  rw [Matrix.nnz_def]
  calc (sparsifyMotHessian C V η x y A B u ρ).supportPattern.ncard
      ≤ (cov : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = cov.card := Set.ncard_coe_finset _
    _ ≤ covG.card + covY.card + (SP.biUnion cross).card := by
        dsimp only [cov]; linarith [Finset.card_union_le (covG ∪ covY) (SP.biUnion cross),
          Finset.card_union_le covG covY]
    _ ≤ _ := by
        have hG : covG.card ≤
            (1 + 8 * Fintype.card δ + 4 * (Fintype.card δ) ^ 2) * Fintype.card ι + 1 :=
          Finset.card_image_le.trans (hessianGSupportCover_card_le ι δ)
        have hY : covY.card ≤ Fintype.card κ := card_image_univ_le' _
        have hC : (SP.biUnion cross).card ≤
            2 * (1 + 2 * Fintype.card δ) * (sparsifyPlan P ρ).nnz := by
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ p ∈ SP, (cross p).card
              ≤ ∑ _p ∈ SP, 2 * (1 + 2 * Fintype.card δ) := Finset.sum_le_sum fun p _ ↦ hcross p
            _ = SP.card * (2 * (1 + 2 * Fintype.card δ)) := by simp
            _ = 2 * (1 + 2 * Fintype.card δ) * (sparsifyPlan P ρ).nnz := by
                dsimp only [Ps] at hSP_card; rw [hSP_card]; ring
        linarith

/-- **Sparsity Density Bound for `sparsifyMotHessian`**. -/
theorem sparsifyMotHessian_sparsity_le {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    let n : ℕ := Fintype.card ι; let m : ℕ := Fintype.card κ; let d : ℕ := Fintype.card δ
    let P := motGibbsPlan C V η x y A B
    matrixSparsity (sparsifyMotHessian C V η x y A B u ρ) ≤
      ((1 + 8 * (d : ℝ) + 4 * (d : ℝ) ^ 2) * (n : ℝ) + 1 + (m : ℝ) +
        2 * (1 + 2 * (d : ℝ)) * ((sparsifyPlan P ρ).nnz : ℝ)) /
          (((n : ℝ) + (m : ℝ) + 2 * (n : ℝ) * (d : ℝ) + 1) ^ 2) := by
  intro n m d P
  have hcard : Fintype.card (MotCons ι κ δ) = n + m + 2 * n * d + 1 := by
    change Fintype.card (ι ⊕ κ ⊕ (ι × δ) ⊕ (ι × δ) ⊕ Unit) = n + m + 2 * n * d + 1
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unique, n, m, d]; ring
  rw [matrixSparsity_def, hcard]; push_cast; rw [← sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast sparsifyMotHessian_nnz_le C V η x y A B u ρ

/-- **Exact `ℓ₁` Hessian Approximation Reduction** (Section 4.3 lines 421–426):
`‖∇² f - Sparisfy(∇² f, ρ)‖₁ = 2 |η| ∑_{i,j} (1 + 2 ∑_k |V_{jk}|) |P_{ij} - (P_sparse)_{ij}|`. -/
theorem matrixL1Norm_motDualHessian_sub_sparsifyMotHessian {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    let P := motGibbsPlan C V η x y A B
    let Ps := sparsifyPlan P ρ
    matrixL1Norm (motDualHessian C V η x y A B u - sparsifyMotHessian C V η x y A B u ρ) =
      2 * |η| * ∑ i, ∑ j, (1 + 2 * ∑ k, |V j k|) * |P i j - Ps i j| := by
  intro P Ps
  let D := motDualHessian C V η x y A B u - sparsifyMotHessian C V η x y A B u ρ
  have hDsym : ∀ r₁ r₂, |D r₁ r₂| = |D r₂ r₁| := fun r₁ r₂ ↦ by
    have h1 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁) (motDualHessian_symmetric C V η x y A B u)
    have h2 := congrArg (fun M : Matrix _ _ ℝ ↦ M r₂ r₁)
      (sparsifyMotHessian_symmetric C V η x y A B u ρ)
    rw [Matrix.transpose_apply] at h1 h2; simp only [D, Matrix.sub_apply, h1, h2]
  have hzero_g : ∀ g₁ g₂ : MotGCons ι δ,
      |D (motConsEquivG.symm (Sum.inl g₁)) (motConsEquivG.symm (Sum.inl g₂))| = 0 := fun g₁ g₂ ↦ by
    have heq := congrArg (fun M : Matrix (MotGCons ι δ) (MotGCons ι δ) ℝ ↦ M g₁ g₂)
      (sparsifyMotHessian_submatrix_G C V η x y A B u ρ)
    rw [Matrix.submatrix_apply, motDualHessianG_eq_motDualHessian_submatrix,
      Matrix.submatrix_apply] at heq
    simp [D, Matrix.sub_apply, heq]
  have hsum_cons (f : MotCons ι κ δ → ℝ) :
      ∑ row : MotCons ι κ δ, f row =
        (∑ g : MotGCons ι δ, f (motConsEquivG.symm (Sum.inl g))) +
          ∑ j : κ, f (Sum.inr (Sum.inl j)) := by
    rw [Fintype.sum_equiv motConsEquivG _ (fun p ↦ f (motConsEquivG.symm p)) (fun _ ↦ by simp),
      Fintype.sum_sum_type]; rfl
  have hsum_G (f : MotGCons ι δ → ℝ) : ∑ g : MotGCons ι δ, f g =
      (∑ i, f (Sum.inl i)) + (∑ i, ∑ k, f (Sum.inr (Sum.inl (i, k)))) +
        (∑ i, ∑ k, f (Sum.inr (Sum.inr (Sum.inl (i, k))))) +
        f (Sum.inr (Sum.inr (Sum.inr ()))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]; ring
  have hD_xy (i : ι) (j : κ) :
      |D (Sum.inl i) (Sum.inr (Sum.inl j))| = |η| * |P i j - Ps i j| := by
    simp only [D, Matrix.sub_apply, motDualHessian_xy_apply, sparsifyMotHessian_xy_apply]
    rw [show -η * P i j - -η * Ps i j = (-η) * (P i j - Ps i j) by ring, abs_mul, abs_neg]
  have hD_Ay (i : ι) (k : δ) (j : κ) :
      |D (Sum.inr (Sum.inr (Sum.inl (i, k)))) (Sum.inr (Sum.inl j))| =
        |η| * |V j k| * |P i j - Ps i j| := by
    simp only [D, Matrix.sub_apply, motDualHessian_Ay_apply, sparsifyMotHessian_Ay_apply]
    rw [show -η * V j k * P i j - -η * V j k * Ps i j = (-η) * V j k * (P i j - Ps i j) by ring,
      abs_mul, abs_mul, abs_neg]
  have hD_By (i : ι) (k : δ) (j : κ) :
      |D (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) (Sum.inr (Sum.inl j))| =
        |η| * |V j k| * |P i j - Ps i j| := by
    simp only [D, Matrix.sub_apply, motDualHessian_By_apply, sparsifyMotHessian_By_apply]
    rw [show -η * V j k * P i j - -η * V j k * Ps i j = (-η) * V j k * (P i j - Ps i j) by ring,
      abs_mul, abs_mul, abs_neg]
  rw [matrixL1Norm_def]
  change ∑ r₁ : MotCons ι κ δ, ∑ r₂ : MotCons ι κ δ, |D r₁ r₂| = _
  simp_rw [hsum_cons]
  have hGG : ∑ g₁ : MotGCons ι δ, ∑ g₂ : MotGCons ι δ,
      |D (motConsEquivG.symm (Sum.inl g₁)) (motConsEquivG.symm (Sum.inl g₂))| = 0 := by
    simp [hzero_g]
  have hYY : ∑ j₁ : κ, ∑ j₂ : κ, |D (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inl j₂))| = 0 :=
    Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by
      simp [D, Matrix.sub_apply, sparsifyMotHessian_def]
  have hGy : ∑ g₁ : MotGCons ι δ, ∑ j : κ,
      |D (motConsEquivG.symm (Sum.inl g₁)) (Sum.inr (Sum.inl j))| =
      |η| * ∑ i, ∑ j, (1 + 2 * ∑ k, |V j k|) * |P i j - Ps i j| := by
    rw [hsum_G]
    simp only [motConsEquivG_symm_inl_inl, motConsEquivG_symm_inl_inr_inl,
      motConsEquivG_symm_inl_inr_inr_inl, motConsEquivG_symm_inl_inr_inr_inr, hD_xy, hD_Ay, hD_By]
    have hu0 : ∑ j : κ, |D (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) (Sum.inr (Sum.inl j))| =
        0 := Finset.sum_eq_zero fun j _ ↦ by
      dsimp only [D]
      rw [Matrix.sub_apply, motDualHessian_uy_eq_zero, sparsifyMotHessian_uy_eq_zero, sub_self,
        abs_zero]
    rw [hu0, add_zero]
    have hA' : ∑ i : ι, ∑ k : δ, ∑ j : κ, |η| * |V j k| * |P i j - Ps i j| =
        |η| * ∑ i : ι, ∑ j : κ, (∑ k : δ, |V j k|) * |P i j - Ps i j| := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact congrArg (|η| * ·) (Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul])
    have hX' : ∑ i : ι, ∑ j : κ, |η| * |P i j - Ps i j| =
        |η| * ∑ i : ι, ∑ j : κ, |P i j - Ps i j| := by simp only [Finset.mul_sum]
    rw [hA', hX', ← mul_add, ← mul_add]
    refine congrArg (|η| * ·) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hyG : ∑ j : κ, ∑ g₂ : MotGCons ι δ,
      |D (Sum.inr (Sum.inl j)) (motConsEquivG.symm (Sum.inl g₂))| =
      |η| * ∑ i, ∑ j, (1 + 2 * ∑ k, |V j k|) * |P i j - Ps i j| := by
    rw [Finset.sum_comm]; simp_rw [hDsym (Sum.inr (Sum.inl _))]; exact hGy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hGG, zero_add, hYY, add_zero, hGy, hyG]; ring

/-- **Upper Bound on `‖∇² f - Sparisfy(∇² f, ρ)‖₁` via `‖V‖_∞` and `‖P - P_sparse‖₁`**. -/
theorem matrixL1Norm_motDualHessian_sub_sparsifyMotHessian_le {ι κ δ : Type*} [Fintype ι]
    [Fintype κ] [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u ρ : ℝ) :
    let P := motGibbsPlan C V η x y A B
    let Ps := sparsifyPlan P ρ
    matrixL1Norm (motDualHessian C V η x y A B u - sparsifyMotHessian C V η x y A B u ρ) ≤
      2 * |η| * (1 + 2 * (Fintype.card δ : ℝ) * matrixLInfNorm V) * matrixL1Norm (P - Ps) := by
  intro P Ps
  have hVnn := matrixLInfNorm_nonneg V
  rw [matrixL1Norm_motDualHessian_sub_sparsifyMotHessian, matrixL1Norm_def, mul_assoc (2 * |η|)]
  simp only [Matrix.sub_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hV : ∑ k : δ, |V j k| ≤ (Fintype.card δ : ℝ) * matrixLInfNorm V :=
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ abs_apply_le_matrixLInfNorm V j k).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul])
  linarith

/-- **Asymptotic Approximate Sparsity of `∇² f` Near `P^\star_\eta`** (Section 4.3 lines 428–438):
whenever `P = motGibbsPlan ...` satisfies `‖P - P^\star_\eta‖₁ ≤ δ_P` and `η` exceeds the
exponential-convergence threshold, `motDualHessian` is `(λ_H, δ_H)`-sparse with `λ_H = O(1/n)` and
`δ_H` controlled by `δ_P` plus an exponentially decaying term in `η`. -/
theorem isApproxSparse_motDualHessian_of_near_opt {ι δ : Type*} [Fintype ι] [Fintype δ]
    (C : Matrix ι ι ℝ) (r c : ι → ℝ) (V W : Matrix ι δ ℝ) {ε : ℝ}
    (hr_sum : ∑ i, r i = 1) (hc_sum : ∑ j, c j = 1) (hε : 0 < ε)
    (huniq : ∃! PStar, PStar ∈ motApproxFeasible r c V W ε ∧
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar) :
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    let K_V : ℝ := 1 + 2 * (d : ℝ) * matrixLInfNorm V
    ∃ Δ > 0, ∀ {η : ℝ},
      (1 + 3 * ε * (1 + Real.log (3 * (n : ℝ) * (d : ℝ) + 1))) / Δ ≤ η →
      ∀ (x y : ι → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) {δ_P : ℝ},
        matrixL1Norm (motGibbsPlan C V η x y A B - motEntropicOptPlan C r c V W ε η) ≤ δ_P →
        IsApproxSparse (motDualHessian C V η x y A B u)
          (((6 + 18 * (d : ℝ) + 8 * (d : ℝ) ^ 2) * (n : ℝ)) /
            ((2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) + 1) ^ 2))
          (2 * η * K_V * (δ_P + 6 * (n : ℝ) ^ 2 * (1 + 3 * ε) *
            Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (n : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε)))) := by
  intro n d K_V
  have hι : Nonempty ι := by
    by_contra hne; have _ : IsEmpty ι := not_nonempty_iff.mp hne; simp at hr_sum
  have hspec := Classical.choose_spec huniq; let PStar := Classical.choose huniq
  have hPStar_nnz : PStar.nnz ≤ 2 * n - 1 + n * d := by
    have h1 := mot_unique_opt_nnz_le hspec.1.1 hspec.1.2 (fun Q hQ hQmin ↦ hspec.2 Q ⟨hQ, hQmin⟩)
    dsimp only [PStar, n, d]; omega
  let ρ : ℝ := (2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ)) / ((n : ℝ) ^ 2)
  have h2n : 1 ≤ 2 * n := by have := Fintype.card_pos (α := ι); omega
  have hcast : ((2 * n - 1 + n * d : ℕ) : ℝ) = 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) := by
    push_cast [h2n]; ring
  have hPStar_sp : matrixSparsity PStar ≤ ρ := by
    rw [matrixSparsity_def, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle : (PStar.nnz : ℝ) ≤ ((2 * n - 1 + n * d : ℕ) : ℝ) := by exact_mod_cast hPStar_nnz
    linarith
  obtain ⟨Δ, hΔ, hconv⟩ := thm_exp_convergence_OT C r c V W hr_sum hc_sum hε huniq
  refine ⟨Δ, hΔ, fun {η} hη_lb x y A B u {δ_P} hnear ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (3 * (n : ℝ) * (d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 3 * (n : ℝ) * (d : ℝ) by positivity])
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_lb
  let P := motGibbsPlan C V η x y A B
  refine (isApproxSparse_iff).mpr ⟨sparsifyMotHessian C V η x y A B u ρ, ?_, ?_⟩
  · have hceil : (Nat.ceil (ρ * (n * n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) := by
      have hn_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      have hρ_eq : ρ * ((n : ℝ) * (n : ℝ)) = ((2 * n - 1 + n * d : ℕ) : ℝ) := by
        dsimp only [ρ]; rw [← sq, div_mul_cancel₀ _ hn_ne, hcast]
      rw [hρ_eq, Nat.ceil_natCast, hcast]
    have hnnz : ((sparsifyPlan P ρ).nnz : ℝ) ≤ 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) :=
      (Nat.cast_le.mpr (sparsifyPlan_nnz_le P ρ)).trans (by simpa [n] using hceil)
    refine (sparsifyMotHessian_sparsity_le C V η x y A B u ρ).trans ?_
    have hden : ((n : ℝ) + (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) + 1) ^ 2 =
        (2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) + 1) ^ 2 := by ring
    rw [hden]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hdk : 0 ≤ 1 + 2 * (d : ℝ) := by positivity
    nlinarith
  · have htri : matrixL1Norm (P - PStar) ≤
        δ_P + 6 * (n : ℝ) ^ 2 * (1 + 3 * ε) *
          Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (n : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε)) := by
      have hsplit : P - PStar =
          (P - motEntropicOptPlan C r c V W ε η) + (motEntropicOptPlan C r c V W ε η - PStar) := by
        abel
      rw [hsplit]
      exact (matrixL1Norm_add_le _ _).trans (add_le_add hnear (hconv η hη_lb))
    have hK_nn : 0 ≤ K_V := by
      have := matrixLInfNorm_nonneg V; dsimp only [K_V]; positivity
    calc matrixL1Norm (motDualHessian C V η x y A B u - sparsifyMotHessian C V η x y A B u ρ)
        ≤ 2 * |η| * K_V * matrixL1Norm (P - sparsifyPlan P ρ) :=
          matrixL1Norm_motDualHessian_sub_sparsifyMotHessian_le C V η x y A B u ρ
      _ = 2 * η * K_V * matrixL1Norm (P - sparsifyPlan P ρ) := by rw [abs_of_pos hη_pos]
      _ ≤ 2 * η * K_V * matrixL1Norm (P - PStar) :=
          mul_le_mul_of_nonneg_left (matrixL1Norm_sub_sparsifyPlan_le P PStar hPStar_sp)
            (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left htri (by positivity)

end HessianSparsification

/-! ### 3. Joint Non-Vacuity Witness on `Fin 2` -/
section Witness

/-- **Joint Non-Vacuity Witness on `Fin 2`**: verifies exact block formulas and `nnz` sparsity of
`motDualHessian` and `motDualHessianG`, singular kernel `motShiftNullVec` (`¬ IsUnit ∇² f`),
invertibility of the `y₀ = 0` gauge-fixed Hessian `motGaugeHessian` with exact full Newton solve,
and asymptotic `(λ_H, δ_H)` approximate sparsity of `motDualHessian` at the entropic optimizer. -/
theorem motHessianSparsity_fin_two_witness :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 8 else 1 / 4
    let ε : ℝ := 3 / 8; let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let j₀ : Fin 2 := 0
    (∀ η : ℝ, (motDualHessianG C V η 0 0 0 0 0).nnz ≤ 27 ∧
      motDualHessian C V η 0 0 0 0 0 *ᵥ packMotDual motShiftNullVec = 0 ∧
      ¬ IsUnit (motDualHessian C V η 0 0 0 0 0)) ∧
    (∀ {η : ℝ}, 0 < η → IsUnit (motGaugeHessian C V η j₀ 0 0 0 0 0) ∧
      ∃ Δz : MotCons (Fin 2) (Fin 2) (Fin 1) → ℝ,
        motDualHessian C V η 0 0 0 0 0 *ᵥ Δz =
          -packMotDual (motDualGrad C V W r c ε η 0 0 0 0 0)) ∧
    (∃ Δ > 0, ∀ {η : ℝ}, (1 + 3 * ε * (1 + Real.log 7)) / Δ ≤ η →
      ∃ xStar yStar AStar BStar uStar,
        motGibbsPlan C V η xStar yStar AStar BStar = motEntropicOptPlan C r c V W ε η ∧
        IsApproxSparse (motDualHessian C V η xStar yStar AStar BStar uStar) (64 / 81)
          (2 * η * 3 * (6 * 4 * (1 + 3 * ε) *
            Real.exp ((-η * Δ + 3 * ε * Real.log 7) / (1 + 3 * ε))))) := by
  intro r c V W ε C j₀
  have hmass : ∑ i : Fin 2, r i = ∑ j : Fin 2, c j := by simp [r, c, Fin.sum_univ_two]
  have hr_sum : ∑ i, r i = 1 := by simp [r, Fin.sum_univ_two]; norm_num
  have hc_sum : ∑ j, c j = 1 := by simp [c, Fin.sum_univ_two]; norm_num
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨_, hstrict, _, _, _, huniq, _, _, _⟩ := mot_stability_fin_two_witness
  have hsf : (motSlackStrictFeasible r c V W ε).Nonempty :=
    ⟨unpackMotVar hstrict.choose,
      mem_entropicLpStrictFeasible_motConstraintMatrix_iff.mp hstrict.choose_spec⟩
  have hf : (motSlackFeasible r c V W ε).Nonempty :=
    ⟨hsf.choose, motSlackStrictFeasible_subset_motSlackFeasible r c V W ε hsf.choose_spec⟩
  have hKV : (1 + 2 * (1 : ℝ) * matrixLInfNorm V) = 3 := by
    have hVinf : matrixLInfNorm V = 1 := by
      refine le_antisymm ?_ ?_
      · rw [matrixLInfNorm_def]; split_ifs with h
        · refine Finset.sup'_le _ _ fun p _ ↦ ?_
          rcases p with ⟨j, k⟩; fin_cases j <;> fin_cases k <;> simp [V]
        · exact absurd Finset.univ_nonempty h
      · simpa [V] using abs_apply_le_matrixLInfNorm V 1 0
    rw [hVinf]; norm_num
  obtain ⟨Δ, hΔ, hsparse⟩ :=
    isApproxSparse_motDualHessian_of_near_opt C r c V W hr_sum hc_sum hε huniq
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one] at hsparse
  rw [hKV] at hsparse
  refine ⟨fun η ↦ ⟨(motDualHessianG_nnz_le C V η 0 0 0 0 0).trans (by decide),
      motDualHessian_mulVec_shiftNullVec C V η 0 0 0 0 0,
      not_isUnit_motDualHessian C V η 0 0 0 0 0⟩,
    fun hη ↦ ⟨isUnit_motGaugeHessian C V hη j₀ 0 0 0 0 0, _,
      exists_motDualHessian_mulVec_eq_neg_grad C V W hmass ε hη j₀ 0 0 0 0 0⟩,
    ⟨Δ, hΔ, fun {η} hη_lb ↦ ?_⟩⟩
  have hη_pos : 0 < η := lt_of_lt_of_le (by
    have hlog : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    positivity) hη_lb
  obtain ⟨xStar, yStar, AStar, BStar, uStar, _, hgStar_feas, hgStar_min, _, _⟩ :=
    exists_isMaxOn_motDual_and_gibbs_isMinOn C hsf hη_pos
  have hz_mem : packMotVar (motGibbsPlan C V η xStar yStar AStar BStar, motGibbsS η AStar,
      motGibbsT η BStar, motGibbsE η AStar BStar uStar, motGibbsQ η uStar) ∈
      LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) :=
    mem_entropicLpFeasible_motConstraintMatrix_iff.mpr
      (motSlackStrictFeasible_subset_motSlackFeasible r c V W ε hgStar_feas)
  have hz_min : IsMinOn (motEntropicObj C η)
      (LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε))
      (packMotVar (motGibbsPlan C V η xStar yStar AStar BStar, motGibbsS η AStar,
        motGibbsT η BStar, motGibbsE η AStar BStar uStar, motGibbsQ η uStar)) := by
    intro z hz
    have hle := hgStar_min (mem_entropicLpFeasible_motConstraintMatrix_iff.mp hz)
    change motEntropicObj C η (packMotVar _) ≤ motEntropicObj C η (packMotVar (unpackMotVar z))
      at hle
    change motEntropicObj C η (packMotVar _) ≤ motEntropicObj C η z
    rwa [packMotVar_unpackMotVar] at hle
  have hplan : motGibbsPlan C V η xStar yStar AStar BStar = motEntropicOptPlan C r c V W ε η := by
    rw [motEntropicOptPlan_def, ← motEntropicOpt_unique hf hη_pos hz_mem hz_min,
      unpackMotVar_packMotVar]
  have h0 : matrixL1Norm (motGibbsPlan C V η xStar yStar AStar BStar -
      motEntropicOptPlan C r c V W ε η) ≤ 0 := by simp [hplan, matrixL1Norm_def]
  have hs := hsparse (by linarith) xStar yStar AStar BStar uStar h0
  refine ⟨xStar, yStar, AStar, BStar, uStar, hplan, ?_⟩
  norm_num [ε] at hs ⊢; exact hs

end Witness
end Papers.arxiv_2508_17641
end
