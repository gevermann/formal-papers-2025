module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenglong Song, Roland Schwan, Yuwen Chen,
   Colin N. Jones, "Parallel KKT Solver in PIQP for Multistage Optimization",
   arXiv:2511.00946 (v1), https://arxiv.org/abs/2511.00946. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2511_00946.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Stacked Multistage QP Formulation and Block-Tridiagonal-Arrow KKT System

Formalizes Section 2 of *Parallel KKT Solver in PIQP for Multistage Optimization*
(`arXiv:2511.00946v1`): stacked multistage QP matrices, equivalence with canonical
`Optimization.qpObj` / `Optimization.IsQPFeasible` (`QuadraticProgram`), block-tridiagonal-arrow
sparsity, condensed PIQP KKT matrix $\Psi$, `BlockTridiagArrowKKT` assembly, and SPD KKT
solvability.

## Main declarations

- `Papers.arxiv_2511_00946.QPIdx`, `Papers.arxiv_2511_00946.stackPrimal`,
  `Papers.arxiv_2511_00946.unstackStage`, `Papers.arxiv_2511_00946.unstackGlobal`,
  `Papers.arxiv_2511_00946.qpHessian`, `Papers.arxiv_2511_00946.qpLinearCost`,
  `Papers.arxiv_2511_00946.QPEqIdx`, `Papers.arxiv_2511_00946.qpEqMatrix`,
  `Papers.arxiv_2511_00946.qpEqRhs`, `Papers.arxiv_2511_00946.QPIneqIdx`,
  `Papers.arxiv_2511_00946.qpIneqMatrix`, `Papers.arxiv_2511_00946.qpIneqRhs`.
- `Papers.arxiv_2511_00946.qpHessian_isSymm`, `Papers.arxiv_2511_00946.objective_eq_quadratic`,
  `Papers.arxiv_2511_00946.objective_eq_qpObj`,
  `Papers.arxiv_2511_00946.isFeasible_iff_stacked`,
  `Papers.arxiv_2511_00946.isFeasible_iff_qpFeasible`,
  `Papers.arxiv_2511_00946.qpHessian_stage_stage_eq_zero`,
  `Papers.arxiv_2511_00946.eqNormal_stage_stage_eq_zero`,
  `Papers.arxiv_2511_00946.ineqNormal_stage_stage_eq_zero`.
- `Papers.arxiv_2511_00946.piqpKKTMatrix`, `Papers.arxiv_2511_00946.piqpKKTMatrix_isSymm`,
  `Papers.arxiv_2511_00946.piqpKKTMatrix_posDef`,
  `Papers.arxiv_2511_00946.piqpKKTMatrix_reg_posDef`, `Papers.arxiv_2511_00946.PartEquivQP`,
  `Papers.arxiv_2511_00946.defaultPartition`,
  `Papers.arxiv_2511_00946.defaultPartition_partEquivQP`,
  `Papers.arxiv_2511_00946.piqpToBlockTridiagArrowKKT`,
  `Papers.arxiv_2511_00946.piqpToBlockTridiagArrowKKT_toMatrix`,
  `Papers.arxiv_2511_00946.piqpToBlockTridiagArrowKKT_toMatrix_posDef`.
- `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.D_posDef`,
  `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.A_posDef`,
  `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.R_posDef`,
  `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.isUnit_toMatrix`,
  `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.existsUnique_kkt_solution`.
- `Papers.arxiv_2511_00946.coupledWitnessQP`, `Papers.arxiv_2511_00946.witnessPartition3`,
  `Papers.arxiv_2511_00946.witnessPartition2`,
  `Papers.arxiv_2511_00946.witness3_kkt_posDef_and_solve`,
  `Papers.arxiv_2511_00946.witness2_kkt_posDef_and_solve`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 2 (`\label{eq:stage_problem}`, compiled lines 110–194): `QPIdx`, `stackPrimal`,
    `qpHessian`, `qpLinearCost`, `qpEqMatrix`, `qpEqRhs`, `qpIneqMatrix`, `qpIneqRhs`,
    `objective_eq_quadratic`, `objective_eq_qpObj`, `isFeasible_iff_stacked`,
    `isFeasible_iff_qpFeasible`.
  - Section 2 (`\label{eq:kkt_lin_sys}`, compiled lines 235–257):
    `qpHessian_stage_stage_eq_zero`, `eqNormal_stage_stage_eq_zero`,
    `ineqNormal_stage_stage_eq_zero`, `piqpKKTMatrix`, `piqpKKTMatrix_posDef`,
    `piqpToBlockTridiagArrowKKT`, `BlockTridiagArrowKKT.D_posDef`, `BlockTridiagArrowKKT.A_posDef`,
    `BlockTridiagArrowKKT.R_posDef`, `BlockTridiagArrowKKT.existsUnique_kkt_solution`.

## Formalization Notes

Minor notation notes in Section 2 of `arXiv:2511.00946v1`: compiled line 190 writes
$\bar{h}_i \in \mathbb{R}^{m_i \times n_g}$ while omitting $\bar{F}_i$ (lines 114 and 116 fix
$\bar{F}_i \in \mathbb{R}^{m_i \times n_g}$ and $\bar{h}_i \in \mathbb{R}^{m_i}$), and compiled
lines 243–244 display $\Psi_{1,2}^\top, \Psi_{1,2}$ where line 250 specifies $\Psi_{i+1,i}$.
-/

@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2511_00946
/-! ### 1. Stacked Primal Formulation of `MultistageQP` -/
section StackedQP
/-- Stacked primal index `(o : OrigBlock N) × Fin (...)` for `P : MultistageQP N`. -/
abbrev QPIdx {N : ℕ} (P : MultistageQP N) : Type :=
  (o : OrigBlock N) × Fin (match o with | .stage i => P.stageDim i | .glob => P.globalDim)
/-- Lexicographical comparison key `(OrigBlock.toKey x.1, x.2.val)` on `QPIdx P`. -/
def qpIdxKey {N : ℕ} {P : MultistageQP N} (x : QPIdx P) : (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (OrigBlock.toKey x.1, x.2.val)
/-- Injectivity of `qpIdxKey`. -/
theorem qpIdxKey_injective {N : ℕ} {P : MultistageQP N} :
    Function.Injective (qpIdxKey (P := P)) := by
  intro ⟨o₁, a₁⟩ ⟨o₂, a₂⟩ h; simp only [qpIdxKey, toLex_inj, Prod.mk.injEq] at h
  cases OrigBlock.toKey_injective h.1; exact congrArg (Sigma.mk o₁) (Fin.ext h.2)
/-- Canonical lexicographic linear order on `QPIdx P`. -/
instance instLinearOrderQPIdx {N : ℕ} {P : MultistageQP N} : LinearOrder (QPIdx P) :=
  LinearOrder.lift' qpIdxKey qpIdxKey_injective
variable {N : ℕ} (P : MultistageQP N)
/-- Stacks stage vectors `x` and global vector `g` into a single primal vector on `QPIdx P`. -/
def stackPrimal (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ)
    (g : Fin P.globalDim → ℝ) : QPIdx P → ℝ | ⟨.stage i, a⟩ => x i a | ⟨.glob, a⟩ => g a
/-- Extracts stage vector $x_i \in \mathbb{R}^{n_i}$ from a stacked primal vector `z`. -/
def unstackStage (z : QPIdx P → ℝ) (i : Fin (N + 1)) : Fin (P.stageDim i) → ℝ :=
  fun a ↦ z ⟨.stage i, a⟩
/-- Extracts global vector $g \in \mathbb{R}^{n_g}$ from a stacked primal vector `z`. -/
def unstackGlobal (z : QPIdx P → ℝ) : Fin P.globalDim → ℝ := fun a ↦ z ⟨.glob, a⟩
section StackSimp
variable (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ) (g : Fin P.globalDim → ℝ)
@[simp] theorem stackPrimal_stage (i : Fin (N + 1)) (a : Fin (P.stageDim i)) :
    stackPrimal P x g ⟨.stage i, a⟩ = x i a := rfl
@[simp] theorem stackPrimal_glob (a : Fin P.globalDim) : stackPrimal P x g ⟨.glob, a⟩ = g a := rfl
@[simp] theorem unstackStage_stackPrimal : unstackStage P (stackPrimal P x g) = x := rfl
@[simp] theorem unstackGlobal_stackPrimal : unstackGlobal P (stackPrimal P x g) = g := rfl
end StackSimp
@[simp] theorem stackPrimal_unstack (z : QPIdx P → ℝ) :
    stackPrimal P (unstackStage P z) (unstackGlobal P z) = z := by ext ⟨o, _⟩; cases o <;> rfl
/-- Stacked symmetric Hessian matrix assembling $\bar{Q}_i, \bar{S}_i, \bar{T}_i, \bar{Q}_g$. -/
def qpHessian : Matrix (QPIdx P) (QPIdx P) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | ⟨.stage i, a⟩, ⟨.stage j, b⟩ =>
      if h0 : i = j then P.Q i a (b.cast (congrArg P.stageDim h0.symm))
      else if h1 : j.val + 1 = i.val then P.S ⟨j.val, by omega⟩
        (a.cast (congrArg P.stageDim (Fin.ext h1.symm : i = Fin.succ ⟨j.val, by omega⟩))) b
      else if h2 : i.val + 1 = j.val then (P.S ⟨i.val, by omega⟩)ᵀ a
        (b.cast (congrArg P.stageDim (Fin.ext h2.symm : j = Fin.succ ⟨i.val, by omega⟩)))
      else 0
    | ⟨.glob, a⟩, ⟨.stage j, b⟩ => P.T j a b
    | ⟨.stage i, a⟩, ⟨.glob, b⟩ => (P.T i)ᵀ a b
    | ⟨.glob, a⟩, ⟨.glob, b⟩ => P.Qg a b
@[simp] theorem qpHessian_stage_diag (i : Fin (N + 1)) (a b : Fin (P.stageDim i)) :
    qpHessian P ⟨.stage i, a⟩ ⟨.stage i, b⟩ = P.Q i a b := by simp [qpHessian]
@[simp] theorem qpHessian_stage_subdiag (k : Fin N) (a : Fin (P.stageDim k.succ))
    (b : Fin (P.stageDim k.castSucc)) :
    qpHessian P ⟨.stage k.succ, a⟩ ⟨.stage k.castSucc, b⟩ = P.S k a b := by
  have hne : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
  simp [qpHessian, hne]
@[simp] theorem qpHessian_glob_stage (j : Fin (N + 1)) (a : Fin P.globalDim)
    (b : Fin (P.stageDim j)) : qpHessian P ⟨.glob, a⟩ ⟨.stage j, b⟩ = P.T j a b := rfl
@[simp] theorem qpHessian_stage_glob (i : Fin (N + 1)) (a : Fin (P.stageDim i))
    (b : Fin P.globalDim) : qpHessian P ⟨.stage i, a⟩ ⟨.glob, b⟩ = (P.T i)ᵀ a b := rfl
@[simp] theorem qpHessian_glob_glob (a b : Fin P.globalDim) :
    qpHessian P ⟨.glob, a⟩ ⟨.glob, b⟩ = P.Qg a b := rfl
/-- Stacked linear cost vector assembling $\bar{c}_0, \dots, \bar{c}_N$ and $\bar{c}_g$. -/
def qpLinearCost : QPIdx P → ℝ | ⟨.stage i, a⟩ => P.c i a | ⟨.glob, a⟩ => P.cg a
@[simp] theorem qpLinearCost_stage (i : Fin (N + 1)) (a : Fin (P.stageDim i)) :
    qpLinearCost P ⟨.stage i, a⟩ = P.c i a := rfl
@[simp] theorem qpLinearCost_glob (a : Fin P.globalDim) : qpLinearCost P ⟨.glob, a⟩ = P.cg a := rfl
/-- Row index `(i : Fin (N + 1)) × Fin (P.eqDim i)` for stacked equality constraints of `P`. -/
abbrev QPEqIdx : Type := (i : Fin (N + 1)) × Fin (P.eqDim i)
/-- Stacked equality constraint matrix assembling $\bar{A}_i$, $\bar{B}_i$, and $\bar{E}_i$. -/
def qpEqMatrix : Matrix (QPEqIdx P) (QPIdx P) ℝ :=
  Matrix.of fun ⟨i, r⟩ col ↦ match col with
    | ⟨.stage j, c⟩ =>
      if h0 : i = j then P.A i r (c.cast (congrArg P.stageDim h0.symm))
      else if h1 : i.val + 1 = j.val then P.B ⟨i.val, by omega⟩ r
        (c.cast (congrArg P.stageDim (Fin.ext h1.symm : j = Fin.succ ⟨i.val, by omega⟩)))
      else 0
    | ⟨.glob, c⟩ => P.E i r c
@[simp] theorem qpEqMatrix_stage (i : Fin (N + 1)) (r : Fin (P.eqDim i))
    (j : Fin (N + 1)) (c : Fin (P.stageDim j)) :
    qpEqMatrix P ⟨i, r⟩ ⟨.stage j, c⟩ =
      if h0 : i = j then P.A i r (c.cast (congrArg P.stageDim h0.symm))
      else if h1 : i.val + 1 = j.val then P.B ⟨i.val, by omega⟩ r
        (c.cast (congrArg P.stageDim (Fin.ext h1.symm : j = Fin.succ ⟨i.val, by omega⟩)))
      else 0 := rfl
@[simp] theorem qpEqMatrix_glob (i : Fin (N + 1)) (r : Fin (P.eqDim i)) (c : Fin P.globalDim) :
    qpEqMatrix P ⟨i, r⟩ ⟨.glob, c⟩ = P.E i r c := rfl
/-- Stacked equality constraint right-hand side vector assembling $\bar{b}_i$. -/
def qpEqRhs : QPEqIdx P → ℝ := fun ⟨i, r⟩ ↦ P.b i r
@[simp] theorem qpEqRhs_apply (i : Fin (N + 1)) (r : Fin (P.eqDim i)) :
    qpEqRhs P ⟨i, r⟩ = P.b i r := rfl
/-- Row index `(i : Fin (N + 1)) × Fin (P.ineqDim i)` for stacked inequality constraints of `P`. -/
abbrev QPIneqIdx : Type := (i : Fin (N + 1)) × Fin (P.ineqDim i)
/-- Stacked inequality constraint matrix assembling $\bar{C}_i, \bar{D}_i, \bar{D}_N, \bar{F}_i$. -/
def qpIneqMatrix : Matrix (QPIneqIdx P) (QPIdx P) ℝ :=
  Matrix.of fun ⟨i, r⟩ col ↦ match col with
    | ⟨.stage j, c⟩ =>
      if hi : i.val < N then
        if h0 : i = j then P.C ⟨i.val, hi⟩ r (c.cast (congrArg P.stageDim h0.symm))
        else if h1 : i.val + 1 = j.val then
          let hj : j = Fin.succ ⟨i.val, hi⟩ := Fin.ext h1.symm
          P.D ⟨i.val, hi⟩ r (c.cast (congrArg P.stageDim hj))
        else 0
      else if hN : j = Fin.last N then
        P.DN (r.cast (congrArg P.ineqDim (Fin.ext (by simp; omega) : i = Fin.last N)))
          (c.cast (congrArg P.stageDim hN))
      else 0
    | ⟨.glob, c⟩ => P.F i r c
@[simp] theorem qpIneqMatrix_stage (i : Fin (N + 1)) (r : Fin (P.ineqDim i))
    (j : Fin (N + 1)) (c : Fin (P.stageDim j)) :
    qpIneqMatrix P ⟨i, r⟩ ⟨.stage j, c⟩ =
      if hi : i.val < N then
        if h0 : i = j then P.C ⟨i.val, hi⟩ r (c.cast (congrArg P.stageDim h0.symm))
        else if h1 : i.val + 1 = j.val then
          let hj : j = Fin.succ ⟨i.val, hi⟩ := Fin.ext h1.symm
          P.D ⟨i.val, hi⟩ r (c.cast (congrArg P.stageDim hj))
        else 0
      else if hN : j = Fin.last N then
        P.DN (r.cast (congrArg P.ineqDim (Fin.ext (by simp; omega) : i = Fin.last N)))
          (c.cast (congrArg P.stageDim hN))
      else 0 := rfl
@[simp] theorem qpIneqMatrix_glob (i : Fin (N + 1)) (r : Fin (P.ineqDim i))
    (c : Fin P.globalDim) :
    qpIneqMatrix P ⟨i, r⟩ ⟨.glob, c⟩ = P.F i r c := rfl
/-- Stacked inequality constraint upper-bound vector assembling $\bar{h}_i$. -/
def qpIneqRhs : QPIneqIdx P → ℝ := fun ⟨i, r⟩ ↦ P.h i r
@[simp] theorem qpIneqRhs_apply (i : Fin (N + 1)) (r : Fin (P.ineqDim i)) :
    qpIneqRhs P ⟨i, r⟩ = P.h i r := rfl
/-- Symmetry of the stacked Hessian `qpHessian P`. -/
theorem qpHessian_isSymm : (qpHessian P).IsSymm := by
  ext u v; rcases u with ⟨i | _, a⟩ <;> rcases v with ⟨j | _, b⟩
  · simp only [Matrix.transpose_apply, qpHessian, Matrix.of_apply]; by_cases h0 : j = i
    · subst h0; simpa using
        (Matrix.isHermitian_iff_isSymm.mp (P.Q_posSemidef j).isHermitian).apply a b
    · simp only [h0, Ne.symm h0, ↓reduceDIte]; by_cases h1 : i.val + 1 = j.val
      · have hnot : ¬ j.val + 1 = i.val := by omega
        simp [h1, hnot]
      · by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]
  · rfl
  · rfl
  · exact P.Qg_symm.apply a b
private def origBlockSumEquiv (M : ℕ) : Fin (M + 1) ⊕ Unit ≃ OrigBlock M where
  toFun | Sum.inl i => .stage i | Sum.inr () => .glob
  invFun | .stage i => Sum.inl i | .glob => Sum.inr ()
  left_inv := by rintro (i | ⟨⟩) <;> rfl
  right_inv := by rintro (i | ⟨⟩) <;> rfl
private lemma sum_qpIdx {P' : MultistageQP N} {M : Type*} [AddCommMonoid M] (f : QPIdx P' → M) :
    (∑ u : QPIdx P', f u) = (∑ i, ∑ a, f ⟨.stage i, a⟩) + ∑ a, f ⟨.glob, a⟩ := by
  rw [Fintype.sum_sigma, ← Equiv.sum_comp (origBlockSumEquiv N), Fintype.sum_sum_type,
    Finset.univ_unique (α := Unit), Finset.sum_singleton]; rfl
/-! ### 2. Block-Tridiagonal-Arrow Sparsity and Objective/Feasibility Equivalence -/
/-- The stacked Hessian `qpHessian P` vanishes between non-adjacent stages (`|i - j| > 1`). -/
theorem qpHessian_stage_stage_eq_zero {i j : Fin (N + 1)}
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) (a : Fin (P.stageDim i)) (b : Fin (P.stageDim j)) :
    qpHessian P ⟨.stage i, a⟩ ⟨.stage j, b⟩ = 0 := by
  have h0 : i ≠ j := fun he ↦ by subst he; omega
  have h1 : ¬ j.val + 1 = i.val := by omega
  simp [qpHessian, h0, h1, show ¬ i.val + 1 = j.val by omega]
private lemma qpEqMatrix_stage_eq_zero_of_out {t k : Fin (N + 1)}
    (h : k.val < t.val ∨ t.val + 1 < k.val) (r : Fin (P.eqDim t)) (c : Fin (P.stageDim k)) :
    qpEqMatrix P ⟨t, r⟩ ⟨.stage k, c⟩ = 0 := by
  have h0 : t ≠ k := fun he ↦ by subst he; omega
  simp [qpEqMatrix, h0, show ¬ t.val + 1 = k.val by omega]
private lemma qpIneqMatrix_stage_eq_zero_of_out {t k : Fin (N + 1)}
    (h : k.val < t.val ∨ t.val + 1 < k.val) (r : Fin (P.ineqDim t)) (c : Fin (P.stageDim k)) :
    qpIneqMatrix P ⟨t, r⟩ ⟨.stage k, c⟩ = 0 := by
  have h0 : t ≠ k := fun he ↦ by subst he; omega
  by_cases ht : t.val < N
  · simp [qpIneqMatrix, ht, h0, show ¬ t.val + 1 = k.val by omega]
  · have hkN : k ≠ Fin.last N := fun hk ↦ by have := t.isLt; simp [hk] at h; omega
    simp [qpIneqMatrix, ht, hkN]
/-- `(qpEqMatrix P)ᵀ * qpEqMatrix P` preserves block-tridiagonal stage sparsity (`|i - j| > 1`). -/
theorem eqNormal_stage_stage_eq_zero {i j : Fin (N + 1)} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (a : Fin (P.stageDim i)) (b : Fin (P.stageDim j)) :
    ((qpEqMatrix P)ᵀ * qpEqMatrix P) ⟨.stage i, a⟩ ⟨.stage j, b⟩ = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun ⟨t, r⟩ _ ↦ ?_
  simp only [Matrix.transpose_apply]; by_cases hi : i.val < t.val ∨ t.val + 1 < i.val
  · rw [qpEqMatrix_stage_eq_zero_of_out P hi r a, zero_mul]
  · rw [qpEqMatrix_stage_eq_zero_of_out P (by omega) r b, mul_zero]
/-- `(qpIneqMatrix P)ᵀ * Matrix.diagonal w * qpIneqMatrix P` preserves stage sparsity. -/
theorem ineqNormal_stage_stage_eq_zero (w : QPIneqIdx P → ℝ) {i j : Fin (N + 1)}
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) (a : Fin (P.stageDim i)) (b : Fin (P.stageDim j)) :
    ((qpIneqMatrix P)ᵀ * Matrix.diagonal w * qpIneqMatrix P) ⟨.stage i, a⟩ ⟨.stage j, b⟩ = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun ⟨t, r⟩ _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; by_cases hi : i.val < t.val ∨ t.val + 1 < i.val
  · rw [qpIneqMatrix_stage_eq_zero_of_out P hi r a, zero_mul, zero_mul]
  · rw [qpIneqMatrix_stage_eq_zero_of_out P (by omega) r b, mul_zero]
private lemma stage_stage_quad_sum (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ) :
    (∑ i, ∑ a, x i a * ∑ j, ∑ b, qpHessian P ⟨.stage i, a⟩ ⟨.stage j, b⟩ * x j b) =
      (∑ k : Fin N, x k.castSucc ⬝ᵥ (P.Q k.castSucc *ᵥ x k.castSucc)) +
        x (Fin.last N) ⬝ᵥ (P.Q (Fin.last N) *ᵥ x (Fin.last N)) +
        2 * ∑ k : Fin N, x k.succ ⬝ᵥ (P.S k *ᵥ x k.castSucc) := by
  let B : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    ∑ a, x i a * ∑ b, qpHessian P ⟨.stage i, a⟩ ⟨.stage j, b⟩ * x j b
  have hBsymm : ∀ i j, B j i = B i j := fun i j ↦ by
    simp only [B, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [(qpHessian_isSymm P).apply ⟨.stage i, a⟩ ⟨.stage j, b⟩]; ring
  have hswap : (∑ i, ∑ a, x i a * ∑ j, ∑ b, qpHessian P ⟨.stage i, a⟩ ⟨.stage j, b⟩ * x j b) =
      ∑ i, ∑ j, B i j :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [B, Finset.mul_sum]; rw [Finset.sum_comm]
  have hsplit : ∀ i j, B i j = (if i = j then B i j else 0) +
      (if j.val + 1 = i.val then B i j else 0) + (if i.val + 1 = j.val then B i j else 0) := by
    intro i j; by_cases h0 : i = j
    · subst h0; simp only [↓reduceIte, show ¬ i.val + 1 = i.val by omega, add_zero]
    · by_cases h1 : j.val + 1 = i.val
      · simp only [h0, h1, show ¬ i.val + 1 = j.val by omega, ↓reduceIte, zero_add, add_zero]
      · by_cases h2 : i.val + 1 = j.val
        · simp only [h0, h1, h2, ↓reduceIte, zero_add]
        · simp only [h0, h1, h2, ↓reduceIte, add_zero]; refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [Finset.sum_eq_zero fun b _ ↦ by
            rw [qpHessian_stage_stage_eq_zero P (by omega) a b, zero_mul], mul_zero]
  have hdiag : (∑ i, ∑ j, if i = j then B i j else 0) =
      (∑ k : Fin N, x k.castSucc ⬝ᵥ (P.Q k.castSucc *ᵥ x k.castSucc)) +
        x (Fin.last N) ⬝ᵥ (P.Q (Fin.last N) *ᵥ x (Fin.last N)) := by
    rw [← Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ x i ⬝ᵥ (P.Q i *ᵥ x i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
    · simp [B, dotProduct, Matrix.mulVec]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hsub : (∑ i, ∑ j, if j.val + 1 = i.val then B i j else 0) =
      ∑ k : Fin N, x k.succ ⬝ᵥ (P.S k *ᵥ x k.castSucc) := by
    rw [Finset.sum_comm, Fin.sum_univ_castSucc]
    have hlast : (∑ i : Fin (N + 1), if (Fin.last N).val + 1 = i.val then B i (Fin.last N) else 0) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      simp only [show ¬ (Fin.last N).val + 1 = i.val by simp; omega, ↓reduceIte]
    rw [hlast, add_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_eq_single k.succ]
    · simp [B, dotProduct, Matrix.mulVec]
    · intro i _ hik
      simp only [show ¬ k.castSucc.val + 1 = i.val from
        fun hv ↦ hik (Fin.ext (by simp at hv ⊢; omega)), ↓reduceIte]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  have hsup : (∑ i, ∑ j, if i.val + 1 = j.val then B i j else 0) =
      ∑ k : Fin N, x k.succ ⬝ᵥ (P.S k *ᵥ x k.castSucc) := by
    rw [Finset.sum_comm, ← hsub]; exact Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hBsymm j i]
  rw [hswap, show (∑ i, ∑ j, B i j) = ∑ i, ∑ j, ((if i = j then B i j else 0) +
      (if j.val + 1 = i.val then B i j else 0) + (if i.val + 1 = j.val then B i j else 0)) from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
  simp only [Finset.sum_add_distrib, hdiag, hsub, hsup]; ring
/-- Exact identity between `P.objective x g` and the stacked quadratic
objective $\frac{1}{2} z^\top H z + c^\top z$ with `z = stackPrimal P x g`. -/
theorem objective_eq_quadratic (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ)
    (g : Fin P.globalDim → ℝ) :
    P.objective x g = (1 / 2 : ℝ) * (stackPrimal P x g ⬝ᵥ (qpHessian P *ᵥ stackPrimal P x g)) +
      qpLinearCost P ⬝ᵥ stackPrimal P x g := by
  let z := stackPrimal P x g
  have hlin : qpLinearCost P ⬝ᵥ z = (∑ k : Fin N, P.c k.castSucc ⬝ᵥ x k.castSucc) +
      P.c (Fin.last N) ⬝ᵥ x (Fin.last N) + P.cg ⬝ᵥ g := by
    change (∑ u : QPIdx P, qpLinearCost P u * z u) = _; rw [sum_qpIdx, Fin.sum_univ_castSucc]; rfl
  have hquad : z ⬝ᵥ (qpHessian P *ᵥ z) =
      (∑ k : Fin N, x k.castSucc ⬝ᵥ (P.Q k.castSucc *ᵥ x k.castSucc)) +
        x (Fin.last N) ⬝ᵥ (P.Q (Fin.last N) *ᵥ x (Fin.last N)) +
        2 * (∑ k : Fin N, x k.succ ⬝ᵥ (P.S k *ᵥ x k.castSucc)) +
        2 * ((∑ k : Fin N, g ⬝ᵥ (P.T k.castSucc *ᵥ x k.castSucc)) +
          g ⬝ᵥ (P.T (Fin.last N) *ᵥ x (Fin.last N))) + g ⬝ᵥ (P.Qg *ᵥ g) := by
    change (∑ u : QPIdx P, z u * (qpHessian P *ᵥ z) u) = _; rw [sum_qpIdx]
    have hmul : ∀ u, (qpHessian P *ᵥ z) u = (∑ j, ∑ b, qpHessian P u ⟨.stage j, b⟩ * x j b) +
        ∑ b, qpHessian P u ⟨.glob, b⟩ * g b := fun u ↦ by
      change (∑ v : QPIdx P, qpHessian P u v * z v) = _; rw [sum_qpIdx]; rfl
    simp only [hmul, z, stackPrimal_stage, stackPrimal_glob, qpHessian_stage_glob,
      qpHessian_glob_stage, qpHessian_glob_glob, mul_add, Finset.sum_add_distrib]
    rw [stage_stage_quad_sum P x]
    have hsg : (∑ i, ∑ a, x i a * ∑ b, (P.T i)ᵀ a b * g b) = ∑ i, g ⬝ᵥ (P.T i *ᵥ x i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change x i ⬝ᵥ ((P.T i)ᵀ *ᵥ g) = _; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        exact dotProduct_comm _ _
    have hgs : (∑ a, g a * ∑ j, ∑ b, P.T j a b * x j b) = ∑ j, g ⬝ᵥ (P.T j *ᵥ x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    have hgg : (∑ a, g a * ∑ b, P.Qg a b * g b) = g ⬝ᵥ (P.Qg *ᵥ g) := rfl
    rw [hsg, hgs, hgg, Fin.sum_univ_castSucc]; ring
  rw [P.objective_def, P.terminalCost_def, hlin, hquad]
  simp only [P.stageCost_def, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
private lemma sum_adjacent_fin (k : Fin N) (f : Fin (N + 1) → ℝ)
    (hother : ∀ j : Fin (N + 1), j ≠ k.castSucc → j ≠ k.succ → f j = 0) :
    (∑ j : Fin (N + 1), f j) = f k.castSucc + f k.succ := by
  have hne : k.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  have hsub : ∀ j, f j = (if j = k.castSucc then f k.castSucc else 0) +
      (if j = k.succ then f k.succ else 0) := fun j ↦ by
    by_cases h1 : j = k.castSucc
    · subst h1; simp [hne]
    · by_cases h2 : j = k.succ
      · subst h2; simp [Ne.symm hne]
      · simp [h1, h2, hother j h1 h2]
  rw [Finset.sum_congr rfl fun j _ ↦ hsub j]; simp [Finset.sum_add_distrib]
section MulVec
variable (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ) (g : Fin P.globalDim → ℝ)
private lemma qpEqMatrix_mulVec_castSucc (k : Fin N) (r : Fin (P.eqDim k.castSucc)) :
    (qpEqMatrix P *ᵥ stackPrimal P x g) ⟨k.castSucc, r⟩ =
      (P.A k.castSucc *ᵥ x k.castSucc + P.B k *ᵥ x k.succ + P.E k.castSucc *ᵥ g) r := by
  change (∑ u : QPIdx P, qpEqMatrix P ⟨k.castSucc, r⟩ u * stackPrimal P x g u) = _
  rw [sum_qpIdx, sum_adjacent_fin k]
  · simp [qpEqMatrix, show k.castSucc ≠ k.succ from
      fun h ↦ by have := congrArg Fin.val h; simp at this, Matrix.mulVec, dotProduct, add_assoc]
  · intro j hj0 hj1; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [qpEqMatrix_stage_eq_zero_of_out P ((lt_or_gt_of_ne hj0).imp id fun hgt ↦
      lt_of_le_of_ne hgt fun hv ↦ hj1 (Fin.ext (by simp at hv ⊢; omega))) r c, zero_mul]
private lemma qpEqMatrix_mulVec_last (r : Fin (P.eqDim (Fin.last N))) :
    (qpEqMatrix P *ᵥ stackPrimal P x g) ⟨Fin.last N, r⟩ =
      (P.A (Fin.last N) *ᵥ x (Fin.last N) + P.E (Fin.last N) *ᵥ g) r := by
  change (∑ u : QPIdx P, qpEqMatrix P ⟨Fin.last N, r⟩ u * stackPrimal P x g u) = _
  rw [sum_qpIdx, Finset.sum_eq_single (Fin.last N)]
  · simp [qpEqMatrix, Matrix.mulVec, dotProduct]
  · intro j _ hj; exact Finset.sum_eq_zero fun c _ ↦ by rw [qpEqMatrix_stage_eq_zero_of_out P
      (Or.inl (show j < Fin.last N from lt_of_le_of_ne (Fin.le_last j) hj)) r c, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))
private lemma qpIneqMatrix_mulVec_castSucc (k : Fin N) (r : Fin (P.ineqDim k.castSucc)) :
    (qpIneqMatrix P *ᵥ stackPrimal P x g) ⟨k.castSucc, r⟩ =
      (P.C k *ᵥ x k.castSucc + P.D k *ᵥ x k.succ + P.F k.castSucc *ᵥ g) r := by
  change (∑ u : QPIdx P, qpIneqMatrix P ⟨k.castSucc, r⟩ u * stackPrimal P x g u) = _
  rw [sum_qpIdx, sum_adjacent_fin k]
  · simp [qpIneqMatrix, k.isLt, show k.castSucc ≠ k.succ from
      fun h ↦ by have := congrArg Fin.val h; simp at this, Matrix.mulVec, dotProduct, add_assoc]
  · intro j hj0 hj1; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [qpIneqMatrix_stage_eq_zero_of_out P ((lt_or_gt_of_ne hj0).imp id fun hgt ↦
      lt_of_le_of_ne hgt fun hv ↦ hj1 (Fin.ext (by simp at hv ⊢; omega))) r c, zero_mul]
private lemma qpIneqMatrix_mulVec_last (r : Fin (P.ineqDim (Fin.last N))) :
    (qpIneqMatrix P *ᵥ stackPrimal P x g) ⟨Fin.last N, r⟩ =
      (P.DN *ᵥ x (Fin.last N) + P.F (Fin.last N) *ᵥ g) r := by
  change (∑ u : QPIdx P, qpIneqMatrix P ⟨Fin.last N, r⟩ u * stackPrimal P x g u) = _
  rw [sum_qpIdx, Finset.sum_eq_single (Fin.last N)]
  · simp [qpIneqMatrix, Matrix.mulVec, dotProduct]
  · intro j _ hj; exact Finset.sum_eq_zero fun c _ ↦ by rw [qpIneqMatrix_stage_eq_zero_of_out P
      (Or.inl (show j < Fin.last N from lt_of_le_of_ne (Fin.le_last j) hj)) r c, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))
/-- Equivalence between stage-wise feasibility `P.IsFeasible x g` in `\eqref{eq:stage_problem}` and
stacked linear equality/inequality feasibility for `z = stackPrimal P x g`. -/
theorem isFeasible_iff_stacked : P.IsFeasible x g ↔
    qpEqMatrix P *ᵥ stackPrimal P x g = qpEqRhs P ∧
      ∀ r : QPIneqIdx P, (qpIneqMatrix P *ᵥ stackPrimal P x g) r ≤ qpIneqRhs P r := by
  rw [P.isFeasible_iff]; constructor
  · rintro ⟨heq, hineq, heqN, hineqN⟩; refine ⟨?_, ?_⟩
    · ext ⟨i, r⟩; refine Fin.lastCases (fun rN ↦ ?_) (fun k rk ↦ ?_) i r
      · rw [qpEqMatrix_mulVec_last, qpEqRhs_apply, heqN]
      · rw [qpEqMatrix_mulVec_castSucc, qpEqRhs_apply, heq k]
    · rintro ⟨i, r⟩; refine Fin.lastCases (fun rN ↦ ?_) (fun k rk ↦ ?_) i r
      · rw [qpIneqMatrix_mulVec_last, qpIneqRhs_apply]; exact hineqN rN
      · rw [qpIneqMatrix_mulVec_castSucc, qpIneqRhs_apply]; exact hineq k rk
  · rintro ⟨heq, hineq⟩; refine ⟨fun k ↦ ?_, fun k r ↦ ?_, ?_, fun r ↦ ?_⟩
    · ext r; simpa [qpEqMatrix_mulVec_castSucc] using congrFun heq ⟨k.castSucc, r⟩
    · simpa [qpIneqMatrix_mulVec_castSucc] using hineq ⟨k.castSucc, r⟩
    · ext r; simpa [qpEqMatrix_mulVec_last] using congrFun heq ⟨Fin.last N, r⟩
    · simpa [qpIneqMatrix_mulVec_last] using hineq ⟨Fin.last N, r⟩
/-- Exact equality between `P.objective x g` and `Optimization.qpObj` (`QuadraticProgram`). -/
theorem objective_eq_qpObj :
    P.objective x g = Optimization.qpObj (qpHessian P) (qpLinearCost P) (stackPrimal P x g) := by
  rw [objective_eq_quadratic, Optimization.qpObj_def]
  ring
/-- Stacked inequality matrix `A_full p ≤ b_full` encoding both equalities (`±qpEqMatrix`) and
inequalities (`qpIneqMatrix`) of `P : MultistageQP N`. -/
def qpFullIneqMatrix :
    Matrix ((QPEqIdx P ⊕ QPEqIdx P) ⊕ QPIneqIdx P) (QPIdx P) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl (.inl r₁) => qpEqMatrix P r₁ c
    | .inl (.inr r₂) => -qpEqMatrix P r₂ c
    | .inr r₃ => qpIneqMatrix P r₃ c
/-- Stacked inequality upper-bound vector `b_full` for `qpFullIneqMatrix P`. -/
def qpFullIneqRhs : (QPEqIdx P ⊕ QPEqIdx P) ⊕ QPIneqIdx P → ℝ :=
  Sum.elim (Sum.elim (qpEqRhs P) (-qpEqRhs P)) (qpIneqRhs P)
/-- Stage-wise feasibility `P.IsFeasible x g` holds iff `stackPrimal P x g` is feasible in the
canonical quadratic program `Optimization.IsQPFeasible (qpFullIneqMatrix P) (qpFullIneqRhs P)`. -/
theorem isFeasible_iff_qpFeasible :
    P.IsFeasible x g ↔
      Optimization.IsQPFeasible (qpFullIneqMatrix P) (qpFullIneqRhs P) (stackPrimal P x g) := by
  rw [isFeasible_iff_stacked, Optimization.isQPFeasible_iff]
  simp only [qpFullIneqRhs, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  have hneg : ∀ r : QPEqIdx P,
      (qpFullIneqMatrix P *ᵥ stackPrimal P x g) (.inl (.inr r)) =
        -(qpEqMatrix P *ᵥ stackPrimal P x g) r := fun r ↦ by
    simp [Matrix.mulVec, dotProduct, qpFullIneqMatrix, Finset.sum_neg_distrib]
  simp_rw [hneg, neg_le_neg_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨⟨fun r ↦ le_of_eq (congrFun heq r),
      fun r ↦ ge_of_eq (congrFun heq r)⟩, hineq⟩,
    fun ⟨⟨hle, hge⟩, hineq⟩ ↦ ⟨funext fun r ↦ le_antisymm (hle r) (hge r), hineq⟩⟩
end MulVec
end StackedQP
/-! ### 3. Condensed PIQP KKT Matrix $\Psi$ and `BlockTridiagArrowKKT` Bridge -/
section PIQPKKT
variable {N : ℕ} (P : MultistageQP N)
/-- Condensed symmetric KKT matrix $\Psi$. -/
noncomputable def piqpKKTMatrix (ρ δ : ℝ) (Winv : QPIneqIdx P → ℝ) : Matrix (QPIdx P) (QPIdx P) ℝ :=
  qpHessian P + ρ • (1 : Matrix (QPIdx P) (QPIdx P) ℝ) +
    δ⁻¹ • ((qpEqMatrix P)ᵀ * qpEqMatrix P) +
    (qpIneqMatrix P)ᵀ * Matrix.diagonal Winv * qpIneqMatrix P
/-- Definitional unfolding of `piqpKKTMatrix`. -/
theorem piqpKKTMatrix_def (ρ δ : ℝ) (Winv : QPIneqIdx P → ℝ) :
    piqpKKTMatrix P ρ δ Winv = qpHessian P + ρ • (1 : Matrix (QPIdx P) (QPIdx P) ℝ) +
      δ⁻¹ • ((qpEqMatrix P)ᵀ * qpEqMatrix P) +
      (qpIneqMatrix P)ᵀ * Matrix.diagonal Winv * qpIneqMatrix P := rfl
/-- The condensed PIQP KKT matrix `piqpKKTMatrix` is symmetric. -/
theorem piqpKKTMatrix_isSymm (ρ δ : ℝ) (Winv : QPIneqIdx P → ℝ) :
    (piqpKKTMatrix P ρ δ Winv).IsSymm := by
  rw [Matrix.IsSymm, piqpKKTMatrix_def]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    (qpHessian_isSymm P).eq, Matrix.mul_assoc]
/-- The condensed PIQP KKT matrix preserves block-tridiagonal stage sparsity (`|i - j| > 1`). -/
theorem piqpKKTMatrix_stage_stage_eq_zero (ρ δ : ℝ) (Winv : QPIneqIdx P → ℝ) {i j : Fin (N + 1)}
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) (a : Fin (P.stageDim i)) (b : Fin (P.stageDim j)) :
    piqpKKTMatrix P ρ δ Winv ⟨.stage i, a⟩ ⟨.stage j, b⟩ = 0 := by
  have hij : (⟨.stage i, a⟩ : QPIdx P) ≠ ⟨.stage j, b⟩ := by rintro ⟨⟩; omega
  simp [piqpKKTMatrix, qpHessian_stage_stage_eq_zero P h a b,
    eqNormal_stage_stage_eq_zero P h a b, ineqNormal_stage_stage_eq_zero P Winv h a b, hij]
/-- Positive definiteness of `piqpKKTMatrix P ρ δ Winv` under convex QP hypotheses. -/
theorem piqpKKTMatrix_posDef {ρ δ : ℝ} {Winv : QPIneqIdx P → ℝ}
    (hH : (qpHessian P).PosSemidef) (hρ : 0 < ρ) (hδ : 0 < δ) (hW : ∀ r, 0 ≤ Winv r) :
    (piqpKKTMatrix P ρ δ Winv).PosDef := by
  have h1 : (ρ • (1 : Matrix (QPIdx P) (QPIdx P) ℝ)).PosDef := Matrix.PosDef.one.smul hρ
  have hA : (δ⁻¹ • ((qpEqMatrix P)ᵀ * qpEqMatrix P)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (qpEqMatrix P)).smul (inv_nonneg.mpr hδ.le)
  have hG : ((qpIneqMatrix P)ᵀ * Matrix.diagonal Winv * qpIneqMatrix P).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hW).conjTranspose_mul_mul_same (qpIneqMatrix P)
  exact ((Matrix.PosDef.posSemidef_add hH h1).add_posSemidef hA).add_posSemidef hG
/-- Specialization of `piqpKKTMatrix_posDef` to `Winv r = (w r + δ)⁻¹` with `0 ≤ w r`, `0 < δ`. -/
theorem piqpKKTMatrix_reg_posDef {ρ δ : ℝ} {w : QPIneqIdx P → ℝ}
    (hH : (qpHessian P).PosSemidef) (hρ : 0 < ρ) (hδ : 0 < δ) (hw : ∀ r, 0 ≤ w r) :
    (piqpKKTMatrix P ρ δ (fun r ↦ (w r + δ)⁻¹)).PosDef :=
  piqpKKTMatrix_posDef P hH hρ hδ fun r ↦ inv_nonneg.mpr (by linarith [hw r])
/-- Compatibility relation certifying that `part : BlockPartition` partitions `P`. -/
structure PartEquivQP (part : BlockPartition) : Prop where
  /-- Match between the partition horizon and `N`. -/
  horizon_eq : part.horizon = N
  /-- Match between the partition global dimension and `P.globalDim`. -/
  globalDim_eq : part.globalDim = P.globalDim
  /-- Match between each temporal stage dimension in `part` and `P.stageDim i`. -/
  stageDim_eq : ∀ i : Fin (N + 1),
    part.origBlockDim (.stage (i.cast (congrArg (· + 1) horizon_eq.symm))) = P.stageDim i
end PIQPKKT
namespace PartEquivQP
variable {N : ℕ} {P : MultistageQP N} {part : BlockPartition} (hpart : PartEquivQP P part)
/-- Block-level equivalence `OrigBlock part.horizon ≃ OrigBlock N` induced by `PartEquivQP`. -/
def origBlockEquiv : OrigBlock part.horizon ≃ OrigBlock N where
  toFun | .stage t => .stage (t.cast (congrArg (· + 1) hpart.horizon_eq)) | .glob => .glob
  invFun | .stage i => .stage (i.cast (congrArg (· + 1) hpart.horizon_eq.symm)) | .glob => .glob
  left_inv := by rintro (t | _) <;> simp
  right_inv := by rintro (i | _) <;> simp
/-- Block-dimension agreement across `origBlockEquiv`. -/
theorem origBlockDim_eq (o : OrigBlock part.horizon) : part.origBlockDim o =
    match hpart.origBlockEquiv o with | .stage i => P.stageDim i | .glob => P.globalDim := by
  cases o with | glob => exact hpart.globalDim_eq | stage t =>
    simpa [origBlockEquiv] using hpart.stageDim_eq (t.cast (congrArg (· + 1) hpart.horizon_eq))
/-- Scalar temporal index equivalence `part.OrigIdx ≃ QPIdx P` induced by `PartEquivQP`. -/
noncomputable def origIdxEquiv : part.OrigIdx ≃ QPIdx P :=
  Equiv.sigmaCongr hpart.origBlockEquiv fun o ↦ finCongr (hpart.origBlockDim_eq o)
/-- Composite index equivalence `part.PermIdx ≃ QPIdx P` from permuted to stacked QP indices. -/
noncomputable def permIdxEquiv : part.PermIdx ≃ QPIdx P := part.idxEquiv.trans hpart.origIdxEquiv
end PartEquivQP
section Bridge
variable {N : ℕ} (P : MultistageQP N)
/-- Canonical single-thread (`p = 1`, `segLen 0 = N + 1`) partition for `P : MultistageQP N`. -/
def defaultPartition : BlockPartition :=
  ⟨1, Nat.one_pos, fun _ ↦ N + 1, fun _ ↦ Nat.succ_pos N, fun _ i ↦ P.stageDim i,
    fun s ↦ Fin.elim0 s, P.globalDim⟩
/-- `defaultPartition P` satisfies `PartEquivQP P (defaultPartition P)` for every `P`. -/
theorem defaultPartition_partEquivQP : PartEquivQP P (defaultPartition P) := by
  have hhor : (defaultPartition P).horizon = N := by
    rw [(defaultPartition P).horizon_def]; change ∑ _ : Fin 1, (N + 1) + (1 - 1) - 1 = N; simp
  refine ⟨hhor, rfl, fun i ↦ ?_⟩; let part := defaultPartition P
  let b : PermBlock part.threads part.segLen := .seg ⟨0, part.threads_pos⟩ i
  have hb : part.blockEquiv b = .stage (i.cast (congrArg (· + 1) hhor.symm)) := by
    have hz := part.segOffset_zero
    change OrigBlock.stage ⟨part.segOffset ⟨0, part.threads_pos⟩ + i.val, _⟩ = _
    congr 1; ext; simp [hz]
  rw [← hb, part.origBlockDim_blockEquiv b]; rfl
private lemma part_segOffset_mono {part : BlockPartition} {k₁ k₂ : Fin part.threads}
    (hk : k₁ < k₂) : part.segOffset k₁ + part.segLen k₁ + 1 ≤ part.segOffset k₂ := by
  have hs : ∀ s : ℕ, (hs_lt : s < part.threads) → k₁.val + 1 ≤ s →
      part.segOffset k₁ + part.segLen k₁ + 1 ≤ part.segOffset ⟨s, hs_lt⟩ := by
    intro s hs_lt hks; induction s with
    | zero => omega
    | succ s ih =>
      let sFin : Fin part.threads := ⟨s, by omega⟩; have hsucc := part.segOffset_succ ⟨s, by omega⟩
      change part.segOffset ⟨s + 1, hs_lt⟩ = part.segOffset sFin + part.segLen sFin + 1 at hsucc
      rcases eq_or_lt_of_le hks with heq | hlt
      · rw [hsucc, show sFin = k₁ from Fin.ext (by dsimp [sFin]; omega)]
      · have ihr := ih (by omega) (by omega); rw [hsucc]
        change part.segOffset k₁ + part.segLen k₁ + 1 ≤ part.segOffset sFin at ihr; omega
  exact hs k₂.val k₂.isLt hk
section AssembledKKT
variable (ρ δ : ℝ) (Winv : QPIneqIdx P → ℝ) {part : BlockPartition} (hpart : PartEquivQP P part)
/-- Assembles `BlockTridiagArrowKKT part` for `piqpKKTMatrix P ρ δ Winv` along `hpart`. -/
noncomputable def piqpToBlockTridiagArrowKKT : BlockTridiagArrowKKT part :=
  let Ψ := piqpKKTMatrix P ρ δ Winv; let e := hpart.permIdxEquiv
  { D := fun k i ↦ Matrix.of fun a b ↦ Ψ (e ⟨.seg k i, a⟩) (e ⟨.seg k i, b⟩)
    D_symm := fun _ _ ↦ by ext a b; exact (piqpKKTMatrix_isSymm P ρ δ Winv).apply _ _
    E := fun k i ↦ Matrix.of fun a b ↦
      Ψ (e ⟨.seg k ⟨i.val + 1, by omega⟩, a⟩) (e ⟨.seg k ⟨i.val, by omega⟩, b⟩)
    A := fun s ↦ Matrix.of fun a b ↦ Ψ (e ⟨.sep s, a⟩) (e ⟨.sep s, b⟩)
    A_symm := fun _ ↦ by ext a b; exact (piqpKKTMatrix_isSymm P ρ δ Winv).apply _ _
    F := fun s ↦ Matrix.of fun a b ↦ Ψ (e ⟨.sep s, a⟩)
      (e ⟨.seg ⟨s.val, by omega⟩ ⟨part.segLen ⟨s.val, by omega⟩ - 1,
        Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩, b⟩)
    B := fun s ↦ Matrix.of fun a b ↦
      Ψ (e ⟨.sep s, a⟩) (e ⟨.seg ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩, b⟩)
    G := fun k i ↦ Matrix.of fun a b ↦ Ψ (e ⟨.glob, a⟩) (e ⟨.seg k i, b⟩)
    Q := fun s ↦ Matrix.of fun a b ↦ Ψ (e ⟨.glob, a⟩) (e ⟨.sep s, b⟩)
    R := Matrix.of fun a b ↦ Ψ (e ⟨.glob, a⟩) (e ⟨.glob, b⟩)
    R_symm := by ext a b; exact (piqpKKTMatrix_isSymm P ρ δ Winv).apply _ _ }
private lemma permIdxEquiv_stage_eq_zero {b₁ b₂ : PermBlock part.threads part.segLen}
    (hb₁ : b₁ ≠ .glob) (hb₂ : b₂ ≠ .glob)
    (hgap : part.toOrigStageVal b₁ + 1 < part.toOrigStageVal b₂ ∨
      part.toOrigStageVal b₂ + 1 < part.toOrigStageVal b₁)
    (a : Fin (part.permBlockDim b₁)) (b : Fin (part.permBlockDim b₂)) :
    piqpKKTMatrix P ρ δ Winv (hpart.permIdxEquiv ⟨b₁, a⟩) (hpart.permIdxEquiv ⟨b₂, b⟩) = 0 := by
  have he : ∀ (b₀ : PermBlock part.threads part.segLen), b₀ ≠ .glob →
      ∀ c₀ : Fin (part.permBlockDim b₀), ∃ (i₀ : Fin (N + 1)) (d₀ : Fin (P.stageDim i₀)),
        i₀.val = part.toOrigStageVal b₀ ∧ hpart.permIdxEquiv ⟨b₀, c₀⟩ = ⟨.stage i₀, d₀⟩ := by
    intro b₀ hb₀ c₀
    obtain ⟨t₀, ht₀, hv₀⟩ : ∃ t₀,
        part.blockEquiv b₀ = .stage t₀ ∧ t₀.val = part.toOrigStageVal b₀ := by
      cases b₀ with
      | seg k i => exact ⟨⟨_, part.toOrigStageVal_lt_of_seg k i⟩, rfl, rfl⟩
      | sep s => exact ⟨⟨_, part.toOrigStageVal_lt_of_sep s⟩, rfl, rfl⟩
      | glob => exact False.elim (hb₀ rfl)
    rcases hp : hpart.permIdxEquiv ⟨b₀, c₀⟩ with ⟨o₀, d₀⟩
    have hf : (hpart.permIdxEquiv ⟨b₀, c₀⟩).1 = o₀ := congrArg Sigma.fst hp
    have ho₀ : o₀ = .stage (t₀.cast (congrArg (· + 1) hpart.horizon_eq)) := by
      rw [← hf]; change hpart.origBlockEquiv (part.idxEquiv ⟨b₀, c₀⟩).1 = _
      rw [show (part.idxEquiv ⟨b₀, c₀⟩).1 = .stage t₀ from ht₀]; rfl
    subst ho₀; exact ⟨_, d₀, hv₀, rfl⟩
  obtain ⟨i₁, c₁, hv₁, hc₁⟩ := he b₁ hb₁ a; obtain ⟨i₂, c₂, hv₂, hc₂⟩ := he b₂ hb₂ b
  rw [hc₁, hc₂]; exact piqpKKTMatrix_stage_stage_eq_zero P ρ δ Winv (by omega) c₁ c₂
private lemma permuted_sep_seg_eq (s : Fin (part.threads - 1)) (k : Fin part.threads)
    (i : Fin (part.segLen k)) (a : Fin (part.permBlockDim (.sep s)))
    (b : Fin (part.permBlockDim (.seg k i))) :
    (piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).permutedMatrix ⟨.sep s, a⟩ ⟨.seg k i, b⟩ =
      piqpKKTMatrix P ρ δ Winv (hpart.permIdxEquiv ⟨.sep s, a⟩)
        (hpart.permIdxEquiv ⟨.seg k i, b⟩) := by
  let K := piqpToBlockTridiagArrowKKT P ρ δ Winv hpart
  let ks : Fin part.threads := ⟨s.val, by omega⟩
  let ksp1 : Fin part.threads := ⟨s.val + 1, by omega⟩
  by_cases hF : k.val = s.val ∧ i.val + 1 = part.segLen k
  · have hk_eq : k = ks := Fin.ext hF.1; subst hk_eq
    have hi_eq : (⟨part.segLen ks - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩ :
        Fin (part.segLen ks)) = i := Fin.ext (by dsimp; omega)
    cases hi_eq; have ha : a.val < part.sepDim s := a.isLt
    have hb : b.val < part.segDim ⟨s.val, by omega⟩
        ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩ := b.isLt
    change (if ks.val = s.val ∧ _ then if ha' : a.val < part.sepDim s then
        if hb' : _ then K.F s ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0 else _) = _
    simp only [hF, and_self, ↓reduceIte, ha, hb, ↓reduceDIte]; rfl
  · by_cases hB : k.val = s.val + 1 ∧ i.val = 0
    · have hk_eq : k = ksp1 := Fin.ext hB.1; subst hk_eq
      have hi_eq : (⟨0, part.segLen_pos ksp1⟩ : Fin (part.segLen ksp1)) = i := Fin.ext hB.2.symm
      cases hi_eq; have ha : a.val < part.sepDim s := a.isLt
      have hb : b.val < part.segDim ksp1 ⟨0, part.segLen_pos ksp1⟩ := b.isLt
      change (if ksp1.val = s.val ∧ _ then _ else if ksp1.val = s.val + 1 ∧ (0 : ℕ) = 0 then
          if ha' : a.val < part.sepDim s then
            if hb' : b.val < part.segDim ksp1 _ then K.B s ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0
          else 0 else 0) = _
      simp only [hB, and_self, Nat.succ_ne_self, false_and, ↓reduceIte, ha, hb, ↓reduceDIte]; rfl
    · change (if k.val = s.val ∧ i.val + 1 = part.segLen k then _
        else if k.val = s.val + 1 ∧ i.val = 0 then _ else 0) = _
      simp only [hF, hB, ↓reduceIte]; symm
      refine permIdxEquiv_stage_eq_zero P ρ δ Winv hpart (by simp) (by simp) ?_ a b
      change part.segOffset ks + part.segLen ks + 1 < part.segOffset k + i.val ∨
        part.segOffset k + i.val + 1 < part.segOffset ks + part.segLen ks
      rcases lt_trichotomy k.val s.val with hlt | heq | hgt
      · have := part_segOffset_mono (show k < ks from hlt)
        have := part.segLen_pos ks; have := i.isLt; omega
      · have hk_eq : k = ks := Fin.ext heq; subst hk_eq
        have := i.isLt; have : i.val + 1 ≠ part.segLen ks := fun hv ↦ hF ⟨rfl, hv⟩; omega
      · have hsucc := part.segOffset_succ s
        change part.segOffset ksp1 = part.segOffset ks + part.segLen ks + 1 at hsucc
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
        · have hk_eq : k = ksp1 := Fin.ext heq1.symm; subst hk_eq
          have : i.val ≠ 0 := fun hv ↦ hB ⟨rfl, hv⟩; omega
        · have := part_segOffset_mono (show ksp1 < k from hgt1); omega
private lemma permuted_seg_subdiag_eq (k : Fin part.threads) {i₁ i₂ : Fin (part.segLen k)}
    (hi : i₁.val = i₂.val + 1) (a : Fin (part.permBlockDim (.seg k i₁)))
    (b : Fin (part.permBlockDim (.seg k i₂))) :
    (piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).permutedMatrix ⟨.seg k i₁, a⟩ ⟨.seg k i₂, b⟩ =
      piqpKKTMatrix P ρ δ Winv (hpart.permIdxEquiv ⟨.seg k i₁, a⟩)
        (hpart.permIdxEquiv ⟨.seg k i₂, b⟩) := by
  let K := piqpToBlockTridiagArrowKKT P ρ δ Winv hpart
  have hj : i₂.val + 1 < part.segLen k := by omega
  have hi_eq : (⟨i₂.val + 1, hj⟩ : Fin (part.segLen k)) = i₁ := Fin.ext hi.symm; cases hi_eq
  have ha : a.val < part.segDim k ⟨i₂.val + 1, hj⟩ := a.isLt
  have hb : b.val < part.segDim k ⟨i₂.val, Nat.lt_of_succ_lt hj⟩ := b.isLt
  change (if k = k then if i₂.val + 1 = i₂.val then _ else if i₂.val + 1 = i₂.val + 1 then
      if hj' : i₂.val + 1 < part.segLen k then if ha' : _ then if hb' : _ then
        K.E k ⟨i₂.val, Nat.lt_sub_of_add_lt hj'⟩ ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0
      else 0 else _ else 0) = _
  simp only [↓reduceIte, Nat.succ_ne_self, hj, ha, hb, ↓reduceDIte]; rfl
/-- `permutedMatrix` of `piqpToBlockTridiagArrowKKT` equals `piqpKKTMatrix` along `permIdxEquiv`. -/
theorem piqpToBlockTridiagArrowKKT_permutedMatrix :
    (piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).permutedMatrix =
      (piqpKKTMatrix P ρ δ Winv).submatrix hpart.permIdxEquiv hpart.permIdxEquiv := by
  let K := piqpToBlockTridiagArrowKKT P ρ δ Winv hpart
  let Ψ := piqpKKTMatrix P ρ δ Winv; let e := hpart.permIdxEquiv
  have hKsymm := K.permutedMatrix_isSymm; have hΨsymm := piqpKKTMatrix_isSymm P ρ δ Winv
  have hglob_seg : ∀ k i (a : Fin (part.permBlockDim .glob))
      (b : Fin (part.permBlockDim (.seg k i))),
      K.permutedMatrix ⟨.glob, a⟩ ⟨.seg k i, b⟩ = Ψ (e ⟨.glob, a⟩) (e ⟨.seg k i, b⟩) := by
    intro k i a b; have ha : a.val < part.globalDim := a.isLt
    have hb : b.val < part.segDim k i := b.isLt
    change (if ha' : _ then if hb' : _ then K.G k i ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0) = _
    simp only [ha, hb, ↓reduceDIte]; rfl
  have hglob_sep : ∀ s (a : Fin (part.permBlockDim .glob)) (b : Fin (part.permBlockDim (.sep s))),
      K.permutedMatrix ⟨.glob, a⟩ ⟨.sep s, b⟩ = Ψ (e ⟨.glob, a⟩) (e ⟨.sep s, b⟩) := by
    intro s a b; have ha : a.val < part.globalDim := a.isLt
    have hb : b.val < part.sepDim s := b.isLt
    change (if ha' : _ then if hb' : _ then K.Q s ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0) = _
    simp only [ha, hb, ↓reduceDIte]; rfl
  ext ⟨b₁, a⟩ ⟨b₂, b⟩; change K.permutedMatrix ⟨b₁, a⟩ ⟨b₂, b⟩ = Ψ (e ⟨b₁, a⟩) (e ⟨b₂, b⟩)
  cases b₁ with
  | seg k₁ i₁ =>
    cases b₂ with
    | seg k₂ i₂ =>
      by_cases hk : k₁ = k₂
      · subst hk; by_cases hi0 : i₁.val = i₂.val
        · cases Fin.ext hi0; have ha : a.val < part.segDim k₁ i₁ := a.isLt
          have hb : b.val < part.segDim k₁ i₁ := b.isLt
          change (if k₁ = k₁ then if i₁.val = i₁.val then if ha' : _ then if hb' : _ then
              K.D k₁ i₁ ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0 else _ else 0) = _
          simp only [↓reduceIte, ha, hb, ↓reduceDIte]; rfl
        · by_cases hi1 : i₁.val = i₂.val + 1
          · exact permuted_seg_subdiag_eq P ρ δ Winv hpart k₁ hi1 a b
          · by_cases hi2 : i₂.val = i₁.val + 1
            · exact (hKsymm.apply ⟨.seg k₁ i₁, a⟩ ⟨.seg k₁ i₂, b⟩).symm.trans
                ((permuted_seg_subdiag_eq P ρ δ Winv hpart k₁ hi2 b a).trans (hΨsymm.apply _ _))
            · change (if k₁ = k₁ then if i₁.val = i₂.val then _ else if i₁.val = i₂.val + 1 then _
                else if i₂.val = i₁.val + 1 then _ else 0 else 0) = _
              simp only [↓reduceIte, hi0, hi1, hi2]; symm
              refine permIdxEquiv_stage_eq_zero P ρ δ Winv hpart (by simp) (by simp) ?_ a b
              change part.segOffset k₁ + i₁.val + 1 < part.segOffset k₁ + i₂.val ∨
                part.segOffset k₁ + i₂.val + 1 < part.segOffset k₁ + i₁.val; omega
      · change (if k₁ = k₂ then _ else 0) = _; simp only [hk, ↓reduceIte]; symm
        refine permIdxEquiv_stage_eq_zero P ρ δ Winv hpart (by simp) (by simp) ?_ a b
        change part.segOffset k₁ + i₁.val + 1 < part.segOffset k₂ + i₂.val ∨
          part.segOffset k₂ + i₂.val + 1 < part.segOffset k₁ + i₁.val
        rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
        · have := part_segOffset_mono hlt; have := i₁.isLt; omega
        · exact False.elim (hk heq)
        · have := part_segOffset_mono hgt; have := i₂.isLt; omega
    | sep s =>
      exact (hKsymm.apply ⟨.seg k₁ i₁, a⟩ ⟨.sep s, b⟩).symm.trans
        ((permuted_sep_seg_eq P ρ δ Winv hpart s k₁ i₁ b a).trans (hΨsymm.apply _ _))
    | glob =>
      exact (hKsymm.apply ⟨.seg k₁ i₁, a⟩ ⟨.glob, b⟩).symm.trans
        ((hglob_seg k₁ i₁ b a).trans (hΨsymm.apply _ _))
  | sep s =>
    cases b₂ with
    | seg k₂ i₂ => exact permuted_sep_seg_eq P ρ δ Winv hpart s k₂ i₂ a b
    | sep s₂ =>
      by_cases hs : s = s₂
      · subst hs; have ha : a.val < part.sepDim s := a.isLt
        have hb : b.val < part.sepDim s := b.isLt
        change (if s = s then if ha' : _ then if hb' : _ then
            K.A s ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0 else 0) = _
        simp only [↓reduceIte, ha, hb, ↓reduceDIte]; rfl
      · change (if s = s₂ then _ else 0) = _; simp only [hs, ↓reduceIte]; symm
        refine permIdxEquiv_stage_eq_zero P ρ δ Winv hpart (by simp) (by simp) ?_ a b
        let ks₁ : Fin part.threads := ⟨s.val, by omega⟩
        let ks₂ : Fin part.threads := ⟨s₂.val, by omega⟩
        change part.segOffset ks₁ + part.segLen ks₁ + 1 < part.segOffset ks₂ + part.segLen ks₂ ∨
          part.segOffset ks₂ + part.segLen ks₂ + 1 < part.segOffset ks₁ + part.segLen ks₁
        rcases lt_trichotomy s.val s₂.val with hlt | heq | hgt
        · have := part_segOffset_mono (show ks₁ < ks₂ from hlt); have := part.segLen_pos ks₂; omega
        · exact False.elim (hs (Fin.ext heq))
        · have := part_segOffset_mono (show ks₂ < ks₁ from hgt); have := part.segLen_pos ks₁; omega
    | glob =>
      exact (hKsymm.apply ⟨.sep s, a⟩ ⟨.glob, b⟩).symm.trans
        ((hglob_sep s b a).trans (hΨsymm.apply _ _))
  | glob => cases b₂ with
    | seg k₂ i₂ => exact hglob_seg k₂ i₂ a b
    | sep s₂ => exact hglob_sep s₂ a b
    | glob =>
      have ha : a.val < part.globalDim := a.isLt; have hb : b.val < part.globalDim := b.isLt
      change (if ha' : _ then if hb' : _ then K.R ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0) = _
      simp only [ha, hb, ↓reduceDIte]; rfl
/-- `(piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).toMatrix` equals `piqpKKTMatrix` reindexed along
`hpart.origIdxEquiv : part.OrigIdx ≃ QPIdx P`. -/
theorem piqpToBlockTridiagArrowKKT_toMatrix :
    (piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).toMatrix =
      (piqpKKTMatrix P ρ δ Winv).submatrix hpart.origIdxEquiv hpart.origIdxEquiv := by
  rw [(piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).toMatrix_def,
    piqpToBlockTridiagArrowKKT_permutedMatrix]; ext o₁ o₂; simp [PartEquivQP.permIdxEquiv]
end AssembledKKT
/-- Positive definiteness of `(piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).toMatrix` under convex
QP hypotheses (`(qpHessian P).PosSemidef`, `0 < ρ`, `0 < δ`, `0 ≤ Winv`). -/
theorem piqpToBlockTridiagArrowKKT_toMatrix_posDef {ρ δ : ℝ} {Winv : QPIneqIdx P → ℝ}
    {part : BlockPartition} (hpart : PartEquivQP P part)
    (hH : (qpHessian P).PosSemidef) (hρ : 0 < ρ) (hδ : 0 < δ) (hW : ∀ r, 0 ≤ Winv r) :
    (piqpToBlockTridiagArrowKKT P ρ δ Winv hpart).toMatrix.PosDef := by
  rw [piqpToBlockTridiagArrowKKT_toMatrix]
  exact (piqpKKTMatrix_posDef P hH hρ hδ hW).submatrix hpart.origIdxEquiv.injective
end Bridge

/-! ### 4. General SPD Properties of `BlockTridiagArrowKKT` -/

namespace BlockTridiagArrowKKT
variable {part : BlockPartition} {K : BlockTridiagArrowKKT part}
/-- If $\Psi$ (`K.toMatrix`) is positive definite, then $\hat{\Psi}$ (`K.permutedMatrix`) is SPD. -/
theorem permutedMatrix_posDef (hPsi : K.toMatrix.PosDef) : K.permutedMatrix.PosDef := by
  rw [K.permutedMatrix_eq_conj]; exact part.posDef_permMatrix_conj hPsi
/-- Every segment diagonal block $D_{i,k}$ of an SPD `BlockTridiagArrowKKT` is positive definite. -/
theorem D_posDef (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    (K.D k i).PosDef := by
  let emb : Fin (part.segDim k i) → part.PermIdx := fun a ↦ ⟨.seg k i, a⟩
  have hsub : K.permutedMatrix.submatrix emb emb = K.D k i := by
    ext a b; have ha : a.val < part.segDim k i := a.isLt
    have hb : b.val < part.segDim k i := b.isLt
    change (if k = k then if i.val = i.val then if ha' : _ then if hb' : _ then
        K.D k i ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0 else _ else 0) = K.D k i a b
    simp only [↓reduceIte, ha, hb, ↓reduceDIte]
  rw [← hsub]; exact K.permutedMatrix_posDef hPsi |>.submatrix fun _ _ h ↦ by injection h
/-- Every separator diagonal block $A_k$ of an SPD `BlockTridiagArrowKKT` is positive definite. -/
theorem A_posDef (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) : (K.A s).PosDef := by
  let emb : Fin (part.sepDim s) → part.PermIdx := fun a ↦ ⟨.sep s, a⟩
  have hsub : K.permutedMatrix.submatrix emb emb = K.A s := by
    ext a b; have ha : a.val < part.sepDim s := a.isLt; have hb : b.val < part.sepDim s := b.isLt
    change (if s = s then if ha' : _ then if hb' : _ then K.A s ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0
      else 0 else 0) = K.A s a b
    simp only [↓reduceIte, ha, hb, ↓reduceDIte]
  rw [← hsub]; exact K.permutedMatrix_posDef hPsi |>.submatrix fun _ _ h ↦ by injection h
/-- The global diagonal block $R$ of an SPD `BlockTridiagArrowKKT` is positive definite. -/
theorem R_posDef (hPsi : K.toMatrix.PosDef) : K.R.PosDef := by
  let emb : Fin part.globalDim → part.PermIdx := fun a ↦ ⟨.glob, a⟩
  have hsub : K.permutedMatrix.submatrix emb emb = K.R := by
    ext a b; have ha : a.val < part.globalDim := a.isLt; have hb : b.val < part.globalDim := b.isLt
    change (if ha' : _ then if hb' : _ then K.R ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ else 0 else 0) = K.R a b
    simp only [ha, hb, ↓reduceDIte]
  rw [← hsub]; exact K.permutedMatrix_posDef hPsi |>.submatrix fun _ _ h ↦ by injection h
/-- Any SPD `BlockTridiagArrowKKT` matrix `K.toMatrix` is invertible (`IsUnit`). -/
theorem isUnit_toMatrix (hPsi : K.toMatrix.PosDef) : IsUnit K.toMatrix := hPsi.isUnit
/-- Unique solvability of $\Psi \Delta x = r$ under `PosDef`. -/
theorem existsUnique_kkt_solution (hPsi : K.toMatrix.PosDef) (r : part.OrigIdx → ℝ) :
    ∃! Δx : part.OrigIdx → ℝ, K.toMatrix *ᵥ Δx = r := by
  have hdet : IsUnit K.toMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hPsi.isUnit
  refine ⟨K.toMatrix⁻¹ *ᵥ r, ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · refine hPsi.mulVec_injective ?_
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
end BlockTridiagArrowKKT
/-! ### 5. Non-Vacuous Coupled Intended-Domain Witnesses (`p = 2`, `N = 3` and `N = 2`) -/
section Witness
/-- Concrete convex coupled `MultistageQP N` with nonzero `S, T, A, B, E, C, D, DN, F`. -/
def coupledWitnessQP (N : ℕ) : MultistageQP N :=
  ⟨fun _ ↦ 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Matrix.of fun _ _ ↦ 4,
    fun _ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (by ext a b; fin_cases a; fin_cases b; rfl)) fun v ↦ by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
        nlinarith [sq_nonneg (v 0)],
    fun _ ↦ Matrix.of fun _ _ ↦ 1, fun _ ↦ Matrix.of fun _ _ ↦ 1,
    Matrix.of fun _ _ ↦ (N + 2 : ℝ), by ext a b; fin_cases a; fin_cases b; rfl, fun _ _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ Matrix.of fun _ _ ↦ 1, fun _ ↦ Matrix.of fun _ _ ↦ (-1),
    fun _ ↦ Matrix.of fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ Matrix.of fun _ _ ↦ 1,
    fun _ ↦ Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, fun _ ↦ Matrix.of fun _ _ ↦ 1,
    fun _ _ ↦ 2⟩
/-- Off-diagonal stage-coupling KKT entry `(1, 0)` of `coupledWitnessQP 3` equals `1 / 2`. -/
theorem coupledWitnessQP3_kkt_stage1_stage0 :
    piqpKKTMatrix (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
      ⟨.stage ⟨1, by decide⟩, ⟨0, by decide⟩⟩
      ⟨.stage ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = 1 / 2 := by
  dsimp only [piqpKKTMatrix, coupledWitnessQP, qpHessian, qpEqMatrix, qpIneqMatrix]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Fintype.sum_sigma, Fin.sum_univ_one, Nat.reduceAdd, Fin.sum_univ_four]
  simp
/-- Feasibility of `coupledWitnessQP N` at `x = 0`, `g = 1`. -/
theorem coupledWitnessQP_feasible (N : ℕ) : (coupledWitnessQP N).IsFeasible 0 (fun _ ↦ 1) := by
  rw [(coupledWitnessQP N).isFeasible_iff]
  have hE : ∀ i, ((coupledWitnessQP N).E i *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := fun _ ↦ by
    ext r; change (∑ _ : Fin 1, (1 : ℝ) * 1) = 1; simp
  have hF : ∀ i, ((coupledWitnessQP N).F i *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := fun _ ↦ by
    ext r; change (∑ _ : Fin 1, (1 : ℝ) * 1) = 1; simp
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, ?_, fun _ ↦ ?_⟩
  · simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero, zero_add, hE]; rfl
  · simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero, zero_add, hF]
    change (1 : ℝ) ≤ 2; norm_num
  · simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add, hE]; rfl
  · simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add, hF]; change (1 : ℝ) ≤ 2; norm_num
/-- Convexity (`PosSemidef`) of `qpHessian (coupledWitnessQP N)` for every horizon `N`. -/
theorem coupledWitnessQP_hessian_posSemidef (N : ℕ) :
    (qpHessian (coupledWitnessQP N)).PosSemidef := by
  let P := coupledWitnessQP N; let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (qpHessian_isSymm P)) fun z ↦ ?_
  let xs : Fin (N + 1) → ℝ := fun i ↦ z ⟨.stage i, z0⟩; let gs : ℝ := z ⟨.glob, z0⟩
  have hobj := objective_eq_quadratic P (unstackStage P z) (unstackGlobal P z)
  rw [stackPrimal_unstack] at hobj
  have hlin : qpLinearCost P ⬝ᵥ z = (∑ i : Fin (N + 1), xs i) + gs := by
    change (∑ u : QPIdx P, qpLinearCost P u * z u) = _; rw [sum_qpIdx]
    have hs : (∑ i, ∑ a, qpLinearCost P ⟨.stage i, a⟩ * z ⟨.stage i, a⟩) = ∑ i, xs i :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ∑ a : Fin 1, (1 : ℝ) * z ⟨.stage i, a⟩ = xs i; simp [xs, z0]
    have hg : (∑ a, qpLinearCost P ⟨.glob, a⟩ * z ⟨.glob, a⟩) = gs := by
      change ∑ a : Fin 1, (1 : ℝ) * z ⟨.glob, a⟩ = gs; simp [gs, z0]
    rw [hs, hg]
  have hsc : ∀ k : Fin N, P.stageCost k (unstackStage P z k.castSucc) (unstackStage P z k.succ)
      (unstackGlobal P z) = 2 * xs k.castSucc ^ 2 + xs k.succ * xs k.castSucc +
        gs * xs k.castSucc + xs k.castSucc := fun k ↦ by
    rw [P.stageCost_def]; change (1 / 2 : ℝ) * (∑ a : Fin 1, z ⟨.stage k.castSucc, a⟩ *
        ∑ b : Fin 1, (4 : ℝ) * z ⟨.stage k.castSucc, b⟩) + (∑ a : Fin 1, z ⟨.stage k.succ, a⟩ *
        ∑ b : Fin 1, (1 : ℝ) * z ⟨.stage k.castSucc, b⟩) + (∑ a : Fin 1, z ⟨.glob, a⟩ *
        ∑ b : Fin 1, (1 : ℝ) * z ⟨.stage k.castSucc, b⟩) +
        (∑ a : Fin 1, (1 : ℝ) * z ⟨.stage k.castSucc, a⟩) = _; simp [xs, gs, z0]; ring
  have htc : P.terminalCost (unstackStage P z (Fin.last N)) (unstackGlobal P z) =
      2 * xs (Fin.last N) ^ 2 + gs * xs (Fin.last N) + ((N : ℝ) + 2) / 2 * gs ^ 2 +
        xs (Fin.last N) + gs := by
    rw [P.terminalCost_def]; change (1 / 2 : ℝ) * (∑ a : Fin 1, z ⟨.stage (Fin.last N), a⟩ *
        ∑ b : Fin 1, (4 : ℝ) * z ⟨.stage (Fin.last N), b⟩) + (∑ a : Fin 1, z ⟨.glob, a⟩ *
        ∑ b : Fin 1, (1 : ℝ) * z ⟨.stage (Fin.last N), b⟩) + (1 / 2 : ℝ) * (∑ a : Fin 1,
        z ⟨.glob, a⟩ * ∑ b : Fin 1, ((N : ℝ) + 2) * z ⟨.glob, b⟩) + (∑ a : Fin 1,
        (1 : ℝ) * z ⟨.stage (Fin.last N), a⟩) + (∑ a : Fin 1, (1 : ℝ) * z ⟨.glob, a⟩) = _
    simp [xs, gs, z0]; ring
  have hquad : z ⬝ᵥ (qpHessian P *ᵥ z) = 4 * (∑ i : Fin (N + 1), xs i ^ 2) +
      2 * (∑ k : Fin N, xs k.succ * xs k.castSucc) + 2 * (gs * ∑ i, xs i) +
      ((N : ℝ) + 2) * gs ^ 2 := by
    rw [P.objective_def, hlin, htc, Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ xs i)] at hobj
    simp only [hsc, Finset.sum_add_distrib, ← Finset.mul_sum] at hobj
    rw [Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ xs i ^ 2),
      Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ xs i), mul_add]; linarith
  have hexp1 : (∑ k : Fin N, (xs k.castSucc + xs k.succ) ^ 2) =
      (∑ k : Fin N, xs k.castSucc ^ 2) + 2 * (∑ k : Fin N, xs k.succ * xs k.castSucc) +
        ∑ k : Fin N, xs k.succ ^ 2 := by
    simp_rw [show ∀ k : Fin N, (xs k.castSucc + xs k.succ) ^ 2 =
      xs k.castSucc ^ 2 + 2 * (xs k.succ * xs k.castSucc) + xs k.succ ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp2 : (∑ i : Fin (N + 1), (xs i + gs) ^ 2) = (∑ i : Fin (N + 1), xs i ^ 2) +
      2 * (gs * ∑ i : Fin (N + 1), xs i) + ((N : ℝ) + 1) * gs ^ 2 := by
    simp_rw [show ∀ i : Fin (N + 1), (xs i + gs) ^ 2 = xs i ^ 2 + 2 * (gs * xs i) + gs ^ 2 from
      fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hbd1 : (∑ k : Fin N, xs k.castSucc ^ 2) ≤ ∑ i : Fin (N + 1), xs i ^ 2 := by
    rw [Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ xs i ^ 2)]
    linarith [sq_nonneg (xs (Fin.last N))]
  have hbd2 : (∑ k : Fin N, xs k.succ ^ 2) ≤ ∑ i : Fin (N + 1), xs i ^ 2 := by
    rw [Fin.sum_univ_succ (fun i : Fin (N + 1) ↦ xs i ^ 2)]; linarith [sq_nonneg (xs 0)]
  simp only [star_trivial]
  linarith [Fintype.sum_nonneg fun k : Fin N ↦ sq_nonneg (xs k.castSucc + xs k.succ),
    Fintype.sum_nonneg fun i : Fin (N + 1) ↦ sq_nonneg (xs i + gs),
    Fintype.sum_nonneg fun i : Fin (N + 1) ↦ sq_nonneg (xs i), sq_nonneg gs]
private lemma coupledWitnessQP_posDef_and_solve {N : ℕ} {part : BlockPartition}
    (hpart : PartEquivQP (coupledWitnessQP N) part) :
    (piqpKKTMatrix (coupledWitnessQP N) 1 1 (fun _ ↦ (1 / 2 : ℝ))).PosDef ∧
      (piqpToBlockTridiagArrowKKT (coupledWitnessQP N) 1 1 (fun _ ↦ (1 / 2 : ℝ))
        hpart).toMatrix.PosDef ∧ ∃! Δx : part.OrigIdx → ℝ,
        (piqpToBlockTridiagArrowKKT (coupledWitnessQP N) 1 1 (fun _ ↦ (1 / 2 : ℝ))
          hpart).toMatrix *ᵥ Δx = (fun _ ↦ 1) ∧ Δx ≠ 0 := by
  have hH := coupledWitnessQP_hessian_posSemidef N
  have hW : ∀ _ : QPIneqIdx (coupledWitnessQP N), 0 ≤ (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hKKT := piqpKKTMatrix_posDef (coupledWitnessQP N) hH one_pos one_pos hW
  let K := piqpToBlockTridiagArrowKKT (coupledWitnessQP N) 1 1 (fun _ ↦ (1 / 2 : ℝ)) hpart
  have hPsi := piqpToBlockTridiagArrowKKT_toMatrix_posDef (coupledWitnessQP N) hpart
    hH one_pos one_pos hW
  obtain ⟨Δx, hsol, hunique⟩ := K.existsUnique_kkt_solution hPsi (fun _ ↦ 1)
  refine ⟨hKKT, hPsi, Δx, ⟨hsol, fun h0 ↦ ?_⟩, fun y hy ↦ hunique y hy.1⟩
  rw [h0, Matrix.mulVec_zero] at hsol
  have h1 := congrFun hsol (hpart.origIdxEquiv.symm ⟨.glob, ⟨0, Nat.one_pos⟩⟩); norm_num at h1
/-- Concrete 2-thread (`p = 2`) partition for `N = 3` (`segLen = ![2, 1]`, `sepDim = ![1]`). -/
def witnessPartition3 : BlockPartition :=
  ⟨2, by decide, ![2, 1], fun k ↦ by fin_cases k <;> decide, fun _ _ ↦ 1, ![1], 1⟩
/-- Concrete 2-thread (`p = 2`) partition with `segLen = ![1, 1]`, `sepDim = ![1]`. -/
def witnessPartition2 : BlockPartition :=
  ⟨2, by decide, ![1, 1], fun k ↦ by fin_cases k <;> decide, fun _ _ ↦ 1, ![1], 1⟩
/-- Compatibility `PartEquivQP (coupledWitnessQP 3) witnessPartition3`. -/
theorem witness3_partEquivQP : PartEquivQP (coupledWitnessQP 3) witnessPartition3 := by
  have hhor : witnessPartition3.horizon = 3 := by
    rw [witnessPartition3.horizon_def]
    change ∑ k : Fin 2, (![2, 1] : Fin 2 → ℕ) k + (2 - 1) - 1 = 3; simp [Fin.sum_univ_two]
  refine ⟨hhor, rfl, fun i ↦ ?_⟩; obtain ⟨b, hb⟩ := witnessPartition3.blockEquiv.surjective
    (.stage (i.cast (congrArg (· + 1) hhor.symm)))
  rw [← hb, witnessPartition3.origBlockDim_blockEquiv b]
  cases b with | seg _ _ => rfl | sep s => fin_cases s; rfl | glob => nomatch hb
/-- Compatibility `PartEquivQP (coupledWitnessQP 2) witnessPartition2` (`segLen = ![1, 1]`). -/
theorem witness2_partEquivQP : PartEquivQP (coupledWitnessQP 2) witnessPartition2 := by
  have hhor : witnessPartition2.horizon = 2 := by
    rw [witnessPartition2.horizon_def]
    change ∑ k : Fin 2, (![1, 1] : Fin 2 → ℕ) k + (2 - 1) - 1 = 2; simp [Fin.sum_univ_two]
  refine ⟨hhor, rfl, fun i ↦ ?_⟩; obtain ⟨b, hb⟩ := witnessPartition2.blockEquiv.surjective
    (.stage (i.cast (congrArg (· + 1) hhor.symm)))
  rw [← hb, witnessPartition2.origBlockDim_blockEquiv b]
  cases b with | seg _ _ => rfl | sep s => fin_cases s; rfl | glob => nomatch hb
/-- End-to-end non-vacuity verification on `coupledWitnessQP 3` with `witnessPartition3`. -/
theorem witness3_kkt_posDef_and_solve :
    (piqpKKTMatrix (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))).PosDef ∧
      (piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
        witness3_partEquivQP).toMatrix.PosDef ∧ ∃! Δx : witnessPartition3.OrigIdx → ℝ,
        (piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
          witness3_partEquivQP).toMatrix *ᵥ Δx = (fun _ ↦ 1) ∧ Δx ≠ 0 :=
  coupledWitnessQP_posDef_and_solve witness3_partEquivQP
/-- Companion non-vacuity verification on `coupledWitnessQP 2` with `witnessPartition2`. -/
theorem witness2_kkt_posDef_and_solve :
    (piqpKKTMatrix (coupledWitnessQP 2) 1 1 (fun _ ↦ (1 / 2 : ℝ))).PosDef ∧
      (piqpToBlockTridiagArrowKKT (coupledWitnessQP 2) 1 1 (fun _ ↦ (1 / 2 : ℝ))
        witness2_partEquivQP).toMatrix.PosDef ∧ ∃! Δx : witnessPartition2.OrigIdx → ℝ,
        (piqpToBlockTridiagArrowKKT (coupledWitnessQP 2) 1 1 (fun _ ↦ (1 / 2 : ℝ))
          witness2_partEquivQP).toMatrix *ᵥ Δx = (fun _ ↦ 1) ∧ Δx ≠ 0 :=
  coupledWitnessQP_posDef_and_solve witness2_partEquivQP
end Witness

end Papers.arxiv_2511_00946
