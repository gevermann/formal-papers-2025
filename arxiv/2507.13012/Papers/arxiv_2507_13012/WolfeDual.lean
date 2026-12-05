module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolin Du, Yisheng Song, "A Nonparallel
   Support Tensor Machine for Binary Classification based Large Margin Distribution and
   Iterative Optimization", arXiv:2507.13012 (v1), https://arxiv.org/abs/2507.13012. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2507_13012.Model

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wolfe Dual Theory for LMD-NPSTM

This module formalizes the Wolfe dual theory of Zhuolin Du and Yisheng Song, *A Nonparallel
Support Tensor Machine for Binary Classification based Large Margin Distribution and Iterative
Optimization* (`arXiv:2507.13012v1`), including canonical strictly convex hinge-slack quadratic
program strong Wolfe duality (via `Optimization.isQPPrimalOpt_iff_exists_isQPKKT`), unconditional
primal-space Wolfe duality, mode-`j` CP subproblem existence, repaired coefficient-space Wolfe
duality (under full column rank of `sampleMatrix`), and the dual-matrix equivalence bridge.

## Main declarations

* `Papers.arxiv_2507_13012.IsCanonDualFeasible`,
  `Papers.arxiv_2507_13012.canonPrimalObj`, `Papers.arxiv_2507_13012.IsCanonPrimalFeasible`,
  `Papers.arxiv_2507_13012.IsCanonPrimalOpt`, `Papers.arxiv_2507_13012.canonLagrangian`,
  `Papers.arxiv_2507_13012.canonDualMat`, `Papers.arxiv_2507_13012.canonDualObj`,
  `Papers.arxiv_2507_13012.IsCanonDualOpt`, `Papers.arxiv_2507_13012.canonPrimalFromDual`:
  canonical strictly convex hinge-slack QP primal/dual objects.
* `Papers.arxiv_2507_13012.canonPrimalObj_sub_canonDualObj_eq`,
  `Papers.arxiv_2507_13012.canonLagrangian_eq_canonDualObj_sub_const`,
  `Papers.arxiv_2507_13012.canonDualObj_sub_const_le_canonPrimalObj`,
  `Papers.arxiv_2507_13012.exists_isCanonPrimalOpt_of_posDef`,
  `Papers.arxiv_2507_13012.eq_of_isCanonPrimalOpt_of_posDef`,
  `Papers.arxiv_2507_13012.exists_isCanonDualOpt_of_isCanonPrimalOpt`,
  `Papers.arxiv_2507_13012.exists_canon_primal_dual_opt`,
  `Papers.arxiv_2507_13012.isCanonPrimalOpt_of_isCanonDualOpt`: exact duality gap, Lagrangian
  reduction, KKT necessity, strong Wolfe duality, and universal dual-to-primal recovery.
* `Papers.arxiv_2507_13012.wolfeDual_vecSub_unconditional`,
  `Papers.arxiv_2507_13012.sampleMatrix_mulVec_coeffInv_mulVec`,
  `Papers.arxiv_2507_13012.canonDualMat_coeff_eq_primal`,
  `Papers.arxiv_2507_13012.wolfeDual_coeffSpace`,
  `Papers.arxiv_2507_13012.wolfeDual_coeffSpace_centeringMat`,
  `Papers.arxiv_2507_13012.wolfeDual_coeffSpace_diagVarMat`,
  `Papers.arxiv_2507_13012.exists_isModeSubOpt`: unconditional primal-space Wolfe duality,
  repaired coefficient-space Wolfe duality, dual-matrix bridge, and mode-`j` existence.

## Source correspondence

Compiled source `STM1.tex` (`arXiv:2507.13012v1`):
* Theorem `\label{th4.2}` and Equations `\label{3.28}`–`\label{3.32}` (L611–728):
  `canonLagrangian_eq_canonDualObj_sub_const`, `wolfeDual_vecSub_unconditional`,
  `wolfeDual_coeffSpace`, `wolfeDual_coeffSpace_centeringMat`,
  `wolfeDual_coeffSpace_diagVarMat`, `canonDualMat_coeff_eq_primal`.

## Formalization Notes

* Section 3.1 (L424–429) and the proof of Theorem `\label{th4.2}` (L700, L722) assert that the
  coefficient-space Hessians `G_1, G_2` are unconditionally nonsingular; in fact `G_i` is
  positive definite if and only if the transformed sample matrix `V^{(j)}` has full column rank
  (`posDef_coeffHessian_iff`). This module supplies both the repaired coefficient-space theorem
  under `Function.Injective (sampleMatrix X_vec Y_vec).mulVec` and the unconditional primal-space
  Wolfe dual via `primalHessian`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_13012

open scoped Matrix

/-! ### 1. Canonical Strictly Convex Hinge-Slack QP: Definitions and Duality Gap -/

/-- Dual box feasibility `0 ≤ α ≤ c e` for the Wolfe dual quadratic program. -/
def IsCanonDualFeasible {m : ℕ} (c : ℝ) (α : Fin m → ℝ) : Prop :=
  ∀ q : Fin m, 0 ≤ α q ∧ α q ≤ c
@[simp] theorem isCanonDualFeasible_iff {m : ℕ} {c : ℝ} {α : Fin m → ℝ} :
    IsCanonDualFeasible c α ↔ ∀ q : Fin m, 0 ≤ α q ∧ α q ≤ c := by rfl

section CanonicalDefs
variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- Canonical hinge-slack QP objective `(1 / 2) zᵀ G z - aᵀ M z + c ∑_q ξ_q`. -/
noncomputable def canonPrimalObj (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ)
    (a : Fin m → ℝ) (c : ℝ) (z : ι → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  (1 / 2) * (z ⬝ᵥ (G *ᵥ z)) - a ⬝ᵥ (M *ᵥ z) + c * ∑ q : Fin m, ξ q
theorem canonPrimalObj_def (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ) (a : Fin m → ℝ) (c : ℝ)
    (z : ι → ℝ) (ξ : Fin m → ℝ) : canonPrimalObj G M a c z ξ =
      (1 / 2) * (z ⬝ᵥ (G *ᵥ z)) - a ⬝ᵥ (M *ᵥ z) + c * ∑ q : Fin m, ξ q := by rfl

/-- Primal feasibility `-M z + ξ ≥ e` and `ξ ≥ 0` for the canonical hinge-slack QP. -/
def IsCanonPrimalFeasible (M : Matrix (Fin m) ι ℝ) (z : ι → ℝ) (ξ : Fin m → ℝ) : Prop :=
  (∀ q : Fin m, 1 ≤ -(M *ᵥ z) q + ξ q) ∧ (∀ q : Fin m, 0 ≤ ξ q)
@[simp] theorem isCanonPrimalFeasible_iff {M : Matrix (Fin m) ι ℝ} {z : ι → ℝ} {ξ : Fin m → ℝ} :
    IsCanonPrimalFeasible M z ξ ↔
      (∀ q : Fin m, 1 ≤ -(M *ᵥ z) q + ξ q) ∧ (∀ q : Fin m, 0 ≤ ξ q) := by rfl

/-- Global primal optimality predicate for the canonical hinge-slack QP. -/
def IsCanonPrimalOpt (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ)
    (a : Fin m → ℝ) (c : ℝ) (z : ι → ℝ) (ξ : Fin m → ℝ) : Prop :=
  IsCanonPrimalFeasible M z ξ ∧ ∀ (z' : ι → ℝ) (ξ' : Fin m → ℝ),
    IsCanonPrimalFeasible M z' ξ' → canonPrimalObj G M a c z ξ ≤ canonPrimalObj G M a c z' ξ'
theorem isCanonPrimalOpt_iff {G : Matrix ι ι ℝ} {M : Matrix (Fin m) ι ℝ} {a : Fin m → ℝ} {c : ℝ}
    {z : ι → ℝ} {ξ : Fin m → ℝ} : IsCanonPrimalOpt G M a c z ξ ↔ IsCanonPrimalFeasible M z ξ ∧
      ∀ (z' : ι → ℝ) (ξ' : Fin m → ℝ), IsCanonPrimalFeasible M z' ξ' →
        canonPrimalObj G M a c z ξ ≤ canonPrimalObj G M a c z' ξ' := by rfl

/-- Lagrangian of the canonical hinge-slack quadratic program. -/
noncomputable def canonLagrangian (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ)
    (a : Fin m → ℝ) (c : ℝ) (z : ι → ℝ) (ξ α δ : Fin m → ℝ) : ℝ :=
  canonPrimalObj G M a c z ξ - α ⬝ᵥ (-(M *ᵥ z) + ξ - fun _ ↦ 1) - δ ⬝ᵥ ξ
theorem canonLagrangian_def (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ) (a : Fin m → ℝ) (c : ℝ)
    (z : ι → ℝ) (ξ α δ : Fin m → ℝ) : canonLagrangian G M a c z ξ α δ =
      canonPrimalObj G M a c z ξ - α ⬝ᵥ (-(M *ᵥ z) + ξ - fun _ ↦ 1) - δ ⬝ᵥ ξ := by rfl

section WithDecidableEq
variable [DecidableEq ι]

/-- Wolfe dual quadratic matrix `H = M G⁻¹ Mᵀ`. -/
noncomputable def canonDualMat (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ) :
    Matrix (Fin m) (Fin m) ℝ := M * G⁻¹ * Mᵀ
theorem canonDualMat_def (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ) :
    canonDualMat G M = M * G⁻¹ * Mᵀ := by rfl

/-- Wolfe dual objective `-(1 / 2) αᵀ H α + (H a + e)ᵀ α`. -/
noncomputable def canonDualObj (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ) (a α : Fin m → ℝ) : ℝ :=
  -(1 / 2) * (α ⬝ᵥ (canonDualMat G M *ᵥ α)) + (canonDualMat G M *ᵥ a + fun _ ↦ 1) ⬝ᵥ α
theorem canonDualObj_def (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ) (a α : Fin m → ℝ) :
    canonDualObj G M a α = -(1 / 2) * (α ⬝ᵥ (canonDualMat G M *ᵥ α)) +
      (canonDualMat G M *ᵥ a + fun _ ↦ 1) ⬝ᵥ α := by rfl

/-- Global optimality for the Wolfe dual maximization problem. -/
def IsCanonDualOpt (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ)
    (a : Fin m → ℝ) (c : ℝ) (α : Fin m → ℝ) : Prop :=
  IsCanonDualFeasible c α ∧
    ∀ α' : Fin m → ℝ, IsCanonDualFeasible c α' → canonDualObj G M a α' ≤ canonDualObj G M a α
theorem isCanonDualOpt_iff {G : Matrix ι ι ℝ} {M : Matrix (Fin m) ι ℝ} {a : Fin m → ℝ} {c : ℝ}
    {α : Fin m → ℝ} : IsCanonDualOpt G M a c α ↔ IsCanonDualFeasible c α ∧
      ∀ α' : Fin m → ℝ, IsCanonDualFeasible c α' →
        canonDualObj G M a α' ≤ canonDualObj G M a α := by rfl

/-- Primal recovery map `z(α) = G⁻¹ Mᵀ (a - α)` from dual multipliers `α`. -/
noncomputable def canonPrimalFromDual (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ)
    (a α : Fin m → ℝ) : ι → ℝ := G⁻¹ *ᵥ (Mᵀ *ᵥ (a - α))
theorem canonPrimalFromDual_def (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ) (a α : Fin m → ℝ) :
    canonPrimalFromDual G M a α = G⁻¹ *ᵥ (Mᵀ *ᵥ (a - α)) := by rfl
end WithDecidableEq

private lemma dotProduct_transpose_mulVec (M : Matrix (Fin m) ι ℝ) (u : Fin m → ℝ) (z : ι → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ z = u ⬝ᵥ (M *ᵥ z) := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
private lemma dotProduct_mulVec_comm {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ}
    (hA : A.IsSymm) (x y : κ → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
private lemma dotProduct_sum_elim {κ : Type*} [Fintype κ] (x₁ x₂ : ι → ℝ) (y₁ y₂ : κ → ℝ) :
    Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  change ∑ s : ι ⊕ κ, Sum.elim x₁ y₁ s * Sum.elim x₂ y₂ s = _; rw [Fintype.sum_sum_type]; rfl
omit [Fintype ι] in
private lemma sum_elim_comp {α β : Type*} (p : α ⊕ β → ℝ) :
    Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr) = p := by funext s; cases s <;> rfl
private lemma isCanonPrimalFeasible_optSlack (M : Matrix (Fin m) ι ℝ) (z : ι → ℝ) :
    IsCanonPrimalFeasible M z (optSlack (M *ᵥ z)) :=
  ⟨fun q ↦ by rw [optSlack_apply]; linarith [le_max_right (0 : ℝ) (1 + (M *ᵥ z) q)],
   fun q ↦ by rw [optSlack_apply]; exact le_max_left 0 _⟩
private lemma canonPrimalObj_eq_qpObj_add (G : Matrix ι ι ℝ) (M : Matrix (Fin m) ι ℝ)
    (a : Fin m → ℝ) (c : ℝ) (z : ι → ℝ) (ξ : Fin m → ℝ) :
    canonPrimalObj G M a c z ξ = Optimization.qpObj G (-(Mᵀ *ᵥ a)) z + c * ∑ q : Fin m, ξ q := by
  rw [canonPrimalObj_def, Optimization.qpObj_def, neg_dotProduct, dotProduct_transpose_mulVec]; ring
private lemma isSymm_canonDualMat [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (M : Matrix (Fin m) ι ℝ) : (canonDualMat G M).IsSymm := by
  rw [canonDualMat_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hG.isHermitian.isSymm.eq,
    Matrix.mul_assoc]

/-- Exact duality-gap identity for the canonical strictly convex hinge-slack QP. -/
theorem canonPrimalObj_sub_canonDualObj_eq [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (M : Matrix (Fin m) ι ℝ) (a : Fin m → ℝ) (c : ℝ) (z : ι → ℝ) (ξ α : Fin m → ℝ) :
    canonPrimalObj G M a c z ξ -
        (canonDualObj G M a α - (1 / 2) * (a ⬝ᵥ (canonDualMat G M *ᵥ a))) =
      (1 / 2) * ((z - canonPrimalFromDual G M a α) ⬝ᵥ
          (G *ᵥ (z - canonPrimalFromDual G M a α))) +
        ∑ q : Fin m, α q * (-(M *ᵥ z) q + ξ q - 1) + ∑ q : Fin m, (c - α q) * ξ q := by
  set zα := canonPrimalFromDual G M a α; set H := canonDualMat G M
  have hGzα : G *ᵥ zα = Mᵀ *ᵥ (a - α) := by
    rw [show zα = G⁻¹ *ᵥ (Mᵀ *ᵥ (a - α)) from canonPrimalFromDual_def .., Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv G (G.isUnit_iff_isUnit_det.mp hG.isUnit), Matrix.one_mulVec]
  have hquad_zα : zα ⬝ᵥ (G *ᵥ zα) = (a - α) ⬝ᵥ (H *ᵥ (a - α)) := by
    rw [hGzα, dotProduct_comm, dotProduct_transpose_mulVec,
      show zα = G⁻¹ *ᵥ (Mᵀ *ᵥ (a - α)) from canonPrimalFromDual_def ..,
      show H = M * G⁻¹ * Mᵀ from canonDualMat_def .., Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hexp_H : (a - α) ⬝ᵥ (H *ᵥ (a - α)) =
      a ⬝ᵥ (H *ᵥ a) - 2 * ((H *ᵥ a) ⬝ᵥ α) + α ⬝ᵥ (H *ᵥ α) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (H *ᵥ a) α, dotProduct_mulVec_comm (isSymm_canonDualMat hG M) a α]; ring
  have hquad_diff : (z - zα) ⬝ᵥ (G *ᵥ (z - zα)) =
      z ⬝ᵥ (G *ᵥ z) - 2 * (a ⬝ᵥ (M *ᵥ z) - α ⬝ᵥ (M *ᵥ z)) + zα ⬝ᵥ (G *ᵥ zα) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_mulVec_comm hG.isHermitian.isSymm zα z, hGzα, dotProduct_comm z (Mᵀ *ᵥ (a - α)),
      dotProduct_transpose_mulVec, sub_dotProduct]; ring
  have hsum : (∑ q : Fin m, α q * (-(M *ᵥ z) q + ξ q - 1)) + ∑ q : Fin m, (c - α q) * ξ q =
      -(α ⬝ᵥ (M *ᵥ z)) - (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ α + c * ∑ q : Fin m, ξ q := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [dotProduct, one_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [canonPrimalObj_def, canonDualObj_def, add_dotProduct, hquad_diff, hquad_zα, hexp_H,
    add_assoc, hsum]; ring

/-- Lagrangian stationarity reduction: evaluating `canonLagrangian` at
`z = canonPrimalFromDual G M a α` and `δ = fun q ↦ c - α q` yields `canonDualObj` minus
`(1 / 2) aᵀ H a`. -/
theorem canonLagrangian_eq_canonDualObj_sub_const [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.PosDef) (M : Matrix (Fin m) ι ℝ) (a : Fin m → ℝ) (c : ℝ) (ξ α : Fin m → ℝ) :
    canonLagrangian G M a c (canonPrimalFromDual G M a α) ξ α (fun q ↦ c - α q) =
      canonDualObj G M a α - (1 / 2) * (a ⬝ᵥ (canonDualMat G M *ᵥ a)) := by
  have hgap := canonPrimalObj_sub_canonDualObj_eq hG M a c (canonPrimalFromDual G M a α) ξ α
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add] at hgap
  simp only [canonLagrangian_def, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hgap ⊢
  linarith

private lemma canon_gap_slack_nonneg {M : Matrix (Fin m) ι ℝ} {c : ℝ} {z : ι → ℝ}
    {ξ α : Fin m → ℝ} (hp : IsCanonPrimalFeasible M z ξ) (hd : IsCanonDualFeasible c α) :
    0 ≤ (∑ q : Fin m, α q * (-(M *ᵥ z) q + ξ q - 1)) + ∑ q : Fin m, (c - α q) * ξ q :=
  add_nonneg (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hd q).1 (by linarith [hp.1 q]))
    (Finset.sum_nonneg fun q _ ↦ mul_nonneg (by linarith [(hd q).2]) (hp.2 q))

/-- Weak duality for the canonical hinge-slack QP. -/
theorem canonDualObj_sub_const_le_canonPrimalObj [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {M : Matrix (Fin m) ι ℝ} {a : Fin m → ℝ} {c : ℝ} {z : ι → ℝ} {ξ α : Fin m → ℝ}
    (hp : IsCanonPrimalFeasible M z ξ) (hd : IsCanonDualFeasible c α) :
    canonDualObj G M a α - (1 / 2) * (a ⬝ᵥ (canonDualMat G M *ᵥ a)) ≤
      canonPrimalObj G M a c z ξ := by
  have hq : 0 ≤ (z - canonPrimalFromDual G M a α) ⬝ᵥ (G *ᵥ (z - canonPrimalFromDual G M a α)) := by
    simpa [star_trivial] using
      hG.posSemidef.dotProduct_mulVec_nonneg (z - canonPrimalFromDual G M a α)
  linarith [canonPrimalObj_sub_canonDualObj_eq hG M a c z ξ α, canon_gap_slack_nonneg hp hd]

/-! ### 2. Primal Existence, Uniqueness, KKT, Strong Wolfe Duality, and Recovery -/

/-- Existence of a primal minimizer for the canonical strictly convex hinge-slack QP. -/
theorem exists_isCanonPrimalOpt_of_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (M : Matrix (Fin m) ι ℝ) (a : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (z : ι → ℝ) (ξ : Fin m → ℝ), IsCanonPrimalOpt G M a c z ξ := by
  let Φ : (ι → ℝ) → ℝ := fun z ↦ canonPrimalObj G M a c z (optSlack (M *ᵥ z))
  have hΦ_eq : ∀ z, Φ z = Optimization.qpObj G (-(Mᵀ *ᵥ a)) z +
      c * ∑ q : Fin m, max 0 (1 + (M *ᵥ z) q) :=
    fun z ↦ by simp only [Φ, canonPrimalObj_eq_qpObj_add, optSlack_apply]
  have hΦ_cont : Continuous Φ := by
    rw [show Φ = fun z ↦ Optimization.qpObj G (-(Mᵀ *ᵥ a)) z +
        c * ∑ q : Fin m, max 0 (1 + (M *ᵥ z) q) from funext hΦ_eq]
    exact (Optimization.continuous_qpObj G _).add (continuous_const.mul
      (continuous_finsetSum _ fun q _ ↦ continuous_const.max (continuous_const.add
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)))))
  obtain ⟨zStar, hzStarS, hzMin⟩ := ((Optimization.isCompact_qpSublevel_of_posDef hG (-(Mᵀ *ᵥ a))
      (Φ 0)).of_isClosed_subset (isClosed_le hΦ_cont continuous_const) fun z hz ↦ by
    have hnn : 0 ≤ c * ∑ q : Fin m, max 0 (1 + (M *ᵥ z) q) :=
      mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
    exact (show Optimization.qpObj G (-(Mᵀ *ᵥ a)) z ≤ Φ z by rw [hΦ_eq]; linarith).trans hz
    ).exists_isMinOn ⟨0, show Φ 0 ≤ Φ 0 from le_rfl⟩ hΦ_cont.continuousOn
  refine ⟨zStar, optSlack (M *ᵥ zStar), isCanonPrimalFeasible_optSlack M zStar, fun z' ξ' h' ↦ ?_⟩
  exact (if hz' : Φ z' ≤ Φ 0 then hzMin hz'
    else (show Φ zStar ≤ Φ 0 from hzStarS).trans (le_of_not_ge hz')).trans
    (by simp only [Φ, canonPrimalObj_def]; gcongr; exact optSlack_le_of_feasible h'.1 h'.2 _)

/-- Uniqueness of the `z`-component of any primal minimizer when `G.PosDef`. -/
theorem eq_of_isCanonPrimalOpt_of_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {M : Matrix (Fin m) ι ℝ} {a : Fin m → ℝ} {c : ℝ} {z₁ z₂ : ι → ℝ} {ξ₁ ξ₂ : Fin m → ℝ}
    (h1 : IsCanonPrimalOpt G M a c z₁ ξ₁) (h2 : IsCanonPrimalOpt G M a c z₂ ξ₂) : z₁ = z₂ := by
  by_contra hne
  let zm := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂; let ξm := (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂
  have hm_feas : IsCanonPrimalFeasible M zm ξm := ⟨fun q ↦ by
      have hmv : (M *ᵥ zm) q = (1 / 2 : ℝ) * (M *ᵥ z₁) q + (1 / 2 : ℝ) * (M *ᵥ z₂) q := by
        simp [zm, Matrix.mulVec_add, Matrix.mulVec_smul]
      change 1 ≤ -(M *ᵥ zm) q + ((1 / 2 : ℝ) * ξ₁ q + (1 / 2 : ℝ) * ξ₂ q)
      linarith [h1.1.1 q, h2.1.1 q],
    fun q ↦ by change 0 ≤ (1 / 2 : ℝ) * ξ₁ q + (1 / 2 : ℝ) * ξ₂ q; linarith [h1.1.2 q, h2.1.2 q]⟩
  have hcombo : Optimization.qpObj G (-(Mᵀ *ᵥ a)) zm = (1 / 2 : ℝ) *
      Optimization.qpObj G (-(Mᵀ *ᵥ a)) z₁ + (1 / 2 : ℝ) * Optimization.qpObj G (-(Mᵀ *ᵥ a)) z₂ -
      (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * ((z₁ - z₂) ⬝ᵥ (G *ᵥ (z₁ - z₂))) :=
    Optimization.qpObj_combo_eq hG.isHermitian.isSymm (-(Mᵀ *ᵥ a)) z₁ z₂ (by norm_num)
  have hsum_ξ : ∑ q : Fin m, ξm q = (1 / 2 : ℝ) * ∑ q, ξ₁ q + (1 / 2 : ℝ) * ∑ q, ξ₂ q := by
    simp only [ξm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hpos : 0 < (z₁ - z₂) ⬝ᵥ (G *ᵥ (z₁ - z₂)) := by
    simpa [star_trivial] using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hobj_eq := le_antisymm (h1.2 z₂ ξ₂ h2.1) (h2.2 z₁ ξ₁ h1.1); have hm_le := h1.2 zm ξm hm_feas
  rw [canonPrimalObj_eq_qpObj_add, canonPrimalObj_eq_qpObj_add] at hm_le hobj_eq
  rw [hsum_ξ] at hm_le; linarith

omit [Fintype ι] in
private lemma posSemidef_fromBlocks_zero [Finite ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    (Matrix.fromBlocks G (0 : Matrix ι (Fin m) ℝ) 0 (0 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set Hblk : Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) ℝ := Matrix.fromBlocks G 0 0 0
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Hblk, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hG.isHermitian.isSymm.eq], fun p ↦ ?_⟩
  rw [star_trivial, ← sum_elim_comp p, show Hblk *ᵥ Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr) =
    Sum.elim (G *ᵥ (p ∘ Sum.inl)) 0 by simp [Hblk, Matrix.fromBlocks_mulVec],
    dotProduct_sum_elim, dotProduct_zero, add_zero]
  simpa [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (p ∘ Sum.inl)

/-- KKT necessity and strong Wolfe duality: every primal minimizer `(z, ξ)` admits dual
multipliers `α` satisfying dual optimality, primal recovery, zero duality gap, and complementary
slackness. -/
theorem exists_isCanonDualOpt_of_isCanonPrimalOpt [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.PosDef) {M : Matrix (Fin m) ι ℝ} {a : Fin m → ℝ} {c : ℝ} {z : ι → ℝ} {ξ : Fin m → ℝ}
    (hopt : IsCanonPrimalOpt G M a c z ξ) :
    ∃ α : Fin m → ℝ, IsCanonDualOpt G M a c α ∧ z = canonPrimalFromDual G M a α ∧
      canonPrimalObj G M a c z ξ =
        canonDualObj G M a α - (1 / 2) * (a ⬝ᵥ (canonDualMat G M *ᵥ a)) ∧
      ∀ q : Fin m, α q * (-(M *ᵥ z) q + ξ q - 1) = 0 ∧ (c - α q) * ξ q = 0 := by
  let Hblk : Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) ℝ := Matrix.fromBlocks G 0 0 0
  let gblk : ι ⊕ Fin m → ℝ := Sum.elim (-(Mᵀ *ᵥ a)) (fun _ ↦ c)
  let Ablk : Matrix (Fin m ⊕ Fin m) (ι ⊕ Fin m) ℝ := Matrix.fromBlocks M (-1) 0 (-1)
  let bblk : Fin m ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ -1) 0
  have hobj_blk : ∀ u v, Optimization.qpObj Hblk gblk (Sum.elim u v) =
      canonPrimalObj G M a c u v := fun u v ↦ by
    rw [Optimization.qpObj_def, canonPrimalObj_eq_qpObj_add, Optimization.qpObj_def,
      show Hblk *ᵥ Sum.elim u v = Sum.elim (G *ᵥ u) 0 by simp [Hblk, Matrix.fromBlocks_mulVec],
      dotProduct_sum_elim, dotProduct_sum_elim, dotProduct_zero, add_zero]
    simp only [dotProduct, ← Finset.mul_sum]; ring
  have hA_mv : ∀ u v, Ablk *ᵥ Sum.elim u v = Sum.elim (M *ᵥ u - v) (-v) := fun u v ↦ by
    simp [Ablk, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
  have hfeas_blk : ∀ u v, Optimization.IsQPFeasible Ablk bblk (Sum.elim u v) ↔
      IsCanonPrimalFeasible M u v := fun u v ↦ by
    rw [Optimization.isQPFeasible_iff, isCanonPrimalFeasible_iff, hA_mv]
    exact ⟨fun h ↦ ⟨fun q ↦ by have hq := h (Sum.inl q); simp [bblk] at hq; linarith,
        fun q ↦ by have hq := h (Sum.inr q); simp [bblk] at hq; linarith⟩,
      fun ⟨h1, h2⟩ s ↦ by cases s with
        | inl q => simp [bblk]; linarith [h1 q]
        | inr q => simp [bblk]; linarith [h2 q]⟩
  have hqp_opt : Optimization.IsQPPrimalOpt Hblk gblk Ablk bblk (Sum.elim z ξ) := by
    rw [Optimization.isQPPrimalOpt_iff]
    refine ⟨(hfeas_blk z ξ).mpr hopt.1, fun p hp ↦ ?_⟩
    rw [← sum_elim_comp p] at hp ⊢; rw [hobj_blk, hobj_blk]
    exact hopt.2 _ _ ((hfeas_blk _ _).mp hp)
  obtain ⟨lam, hkkt⟩ := (Optimization.isQPPrimalOpt_iff_exists_isQPKKT
    (posSemidef_fromBlocks_zero hG) gblk Ablk bblk (Sum.elim z ξ)).mp hqp_opt
  let α := lam ∘ Sum.inl; let δ := lam ∘ Sum.inr
  have hstat := hkkt.stationarity
  rw [show Hblk *ᵥ Sum.elim z ξ = Sum.elim (G *ᵥ z) 0 by simp [Hblk, Matrix.fromBlocks_mulVec],
    show Ablkᵀ *ᵥ lam = Sum.elim (Mᵀ *ᵥ α) (-α - δ) by
      rw [← sum_elim_comp lam, show Ablkᵀ = Matrix.fromBlocks Mᵀ 0 (-1) (-1) by
        simp [Ablk, Matrix.fromBlocks_transpose]]
      simp [α, δ, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]]
    at hstat
  have hz_eq : z = canonPrimalFromDual G M a α := by
    have hstat_z : G *ᵥ z = Mᵀ *ᵥ (a - α) := by
      ext i; have hi := congr_fun hstat (Sum.inl i); simp [gblk] at hi
      rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith
    rw [canonPrimalFromDual_def, ← hstat_z, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G (G.isUnit_iff_isUnit_det.mp hG.isUnit), Matrix.one_mulVec]
  have hδ_eq : ∀ q, δ q = c - α q := fun q ↦ by
    have hq := congr_fun hstat (Sum.inr q); simp [gblk] at hq; linarith
  have hcs : ∀ q, α q * (-(M *ᵥ z) q + ξ q - 1) = 0 ∧ (c - α q) * ξ q = 0 := fun q ↦ by
    have h1 := hkkt.comp_slack (Sum.inl q); have h2 := hkkt.comp_slack (Sum.inr q)
    rw [hA_mv] at h1 h2; simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply,
      Pi.zero_apply, bblk] at h1 h2
    have h1' : α q * ((M *ᵥ z) q - ξ q - -1) = 0 := h1
    have h2' : δ q * (-ξ q - 0) = 0 := h2
    exact ⟨by linarith [show α q * (-(M *ᵥ z) q + ξ q - 1) =
        -(α q * ((M *ᵥ z) q - ξ q - -1)) by ring], by rw [← hδ_eq q]; linarith⟩
  have hgap := canonPrimalObj_sub_canonDualObj_eq hG M a c z ξ α
  rw [← hz_eq, sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add,
    Finset.sum_eq_zero fun q _ ↦ (hcs q).1, Finset.sum_eq_zero fun q _ ↦ (hcs q).2, add_zero]
    at hgap
  refine ⟨α, ⟨fun q ↦ ⟨hkkt.lam_nonneg (Sum.inl q), by
      have hδ0 : 0 ≤ δ q := hkkt.lam_nonneg (Sum.inr q); linarith [hδ_eq q]⟩,
    fun α' hα' ↦ by linarith [canonDualObj_sub_const_le_canonPrimalObj (a := a) hG hopt.1 hα']⟩,
    hz_eq, by linarith, hcs⟩

/-- Combined primal-dual existence and strong Wolfe duality for the canonical QP. -/
theorem exists_canon_primal_dual_opt [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (M : Matrix (Fin m) ι ℝ) (a : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (z : ι → ℝ) (ξ α : Fin m → ℝ), IsCanonPrimalOpt G M a c z ξ ∧ IsCanonDualOpt G M a c α ∧
      z = canonPrimalFromDual G M a α ∧ canonPrimalObj G M a c z ξ =
        canonDualObj G M a α - (1 / 2) * (a ⬝ᵥ (canonDualMat G M *ᵥ a)) := by
  obtain ⟨z, ξ, hopt⟩ := exists_isCanonPrimalOpt_of_posDef hG M a hc
  obtain ⟨α, hdopt, hz, hstrong, _⟩ := exists_isCanonDualOpt_of_isCanonPrimalOpt hG hopt
  exact ⟨z, ξ, α, hopt, hdopt, hz, hstrong⟩

/-- Primal recovery from any dual maximizer `α`: `z = canonPrimalFromDual G M a α` and
`ξ = optSlack (M *ᵥ z)` form a primal minimizer with zero duality gap. -/
theorem isCanonPrimalOpt_of_isCanonDualOpt [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {M : Matrix (Fin m) ι ℝ} {a : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c) {α : Fin m → ℝ}
    (hα : IsCanonDualOpt G M a c α) :
    IsCanonPrimalOpt G M a c (canonPrimalFromDual G M a α)
        (optSlack (M *ᵥ canonPrimalFromDual G M a α)) ∧
      canonPrimalObj G M a c (canonPrimalFromDual G M a α)
          (optSlack (M *ᵥ canonPrimalFromDual G M a α)) =
        canonDualObj G M a α - (1 / 2) * (a ⬝ᵥ (canonDualMat G M *ᵥ a)) := by
  obtain ⟨zStar, ξStar, αStar, hP, hD, _, hstrong⟩ := exists_canon_primal_dual_opt hG M a hc
  have hdual_eq := le_antisymm (hD.2 α hα.1) (hα.2 αStar hD.1)
  have hz_eq : zStar = canonPrimalFromDual G M a α := by
    by_contra hne
    have hpos : 0 < (zStar - canonPrimalFromDual G M a α) ⬝ᵥ
        (G *ᵥ (zStar - canonPrimalFromDual G M a α)) := by
      simpa [star_trivial] using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith [canonPrimalObj_sub_canonDualObj_eq hG M a c zStar ξStar α,
      canon_gap_slack_nonneg hP.1 hα.1]
  have hfeas := isCanonPrimalFeasible_optSlack M (canonPrimalFromDual G M a α)
  have hle : canonPrimalObj G M a c (canonPrimalFromDual G M a α)
      (optSlack (M *ᵥ canonPrimalFromDual G M a α)) ≤ canonPrimalObj G M a c zStar ξStar := by
    rw [hz_eq, canonPrimalObj_def, canonPrimalObj_def]; gcongr
    exact optSlack_le_of_feasible (hz_eq ▸ hP.1.1) hP.1.2 _
  exact ⟨⟨hfeas, fun z' ξ' h' ↦ hle.trans (hP.2 z' ξ' h')⟩, by linarith [hP.2 _ _ hfeas]⟩
end CanonicalDefs

/-! ### 3. Instantiations to LMD-NPSTM (Unconditional Primal Dual, Coefficient Dual, and Bridge) -/

section LmdWolfeDual
variable {ι : Type*} [Fintype ι] {m_same m_opp : ℕ}

/-- Vectorized subproblem feasibility coincides with `IsCanonPrimalFeasible (oppMat Y_vec)ᵀ`. -/
theorem isVecSubFeasible_iff_canon (Y_vec : Fin m_opp → ι → ℝ) (w : ι → ℝ) (ξ : Fin m_opp → ℝ) :
    IsVecSubFeasible Y_vec w ξ ↔ IsCanonPrimalFeasible (oppMat Y_vec)ᵀ w ξ := by
  simp only [isVecSubFeasible_iff, isCanonPrimalFeasible_iff, transpose_oppMat_mulVec]

section SampleVecs
variable (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)

/-- The vectorized mode-`j` objective equals `canonPrimalObj` with `primalHessian`. -/
theorem vecSubObj_eq_canonPrimalObj [DecidableEq ι] (y_opp : Fin m_opp → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg c_slack lam_var lam_mean : ℝ)
    (w : ι → ℝ) (ξ : Fin m_opp → ℝ) :
    vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ =
      canonPrimalObj (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack w ξ := by
  rw [vecSubObj_def, canonPrimalObj_def, dotProduct_primalHessian_mulVec, smul_dotProduct,
    smul_eq_mul]; congr 1; congr 1; simp only [dotProduct, transpose_oppMat_mulVec]

/-- Vectorized subproblem optimality coincides with `IsCanonPrimalOpt` for `primalHessian`. -/
theorem isVecSubOpt_iff_canon [DecidableEq ι] (y_opp : Fin m_opp → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg c_slack lam_var lam_mean : ℝ)
    (w : ι → ℝ) (ξ : Fin m_opp → ℝ) :
    IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ ↔
      IsCanonPrimalOpt (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack w ξ := by
  rw [isVecSubOpt_def, isCanonPrimalOpt_iff, isVecSubFeasible_iff_canon]
  exact and_congr_right fun _ ↦ forall₂_congr fun w' η ↦
    imp_congr (isVecSubFeasible_iff_canon Y_vec w' η) (by simp only [vecSubObj_eq_canonPrimalObj])

/-- Unconditional existence of a global minimizer for the vectorized mode-`j` subproblem. -/
theorem exists_isVecSubOpt (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ) :
    ∃ (w : ι → ℝ) (ξ : Fin m_opp → ℝ),
      IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ := by
  classical
  obtain ⟨w, ξ, hopt⟩ := exists_isCanonPrimalOpt_of_posDef
    (posDef_primalHessian X_vec Y_vec hS hc_reg hlam_var) (oppMat Y_vec)ᵀ
    ((lam_mean / (m_opp : ℝ)) • y_opp) hc_slack
  exact ⟨w, ξ, (isVecSubOpt_iff_canon ..).mpr hopt⟩

/-- Unconditional primal-space Wolfe strong duality and universal dual-to-primal recovery for the
vectorized mode-`j` subproblem, with no rank restriction. -/
theorem wolfeDual_vecSub_unconditional [DecidableEq ι] (y_opp : Fin m_opp → ℝ)
    {S : Matrix (Fin m_opp) (Fin m_opp) ℝ} (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ}
    (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack) (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ) :
    (∃ (w : ι → ℝ) (ξ α : Fin m_opp → ℝ),
      IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ ∧
      IsCanonDualOpt (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α ∧
      w = (primalHessian X_vec Y_vec S c_reg lam_var)⁻¹ *ᵥ
          (oppMat Y_vec *ᵥ ((lam_mean / (m_opp : ℝ)) • y_opp - α)) ∧
      vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ =
        canonDualObj (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ
          ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) * (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ
            (canonDualMat (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ *ᵥ
              ((lam_mean / (m_opp : ℝ)) • y_opp)))) ∧
    (∀ (α : Fin m_opp → ℝ) (w : ι → ℝ),
      IsCanonDualOpt (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α →
      w = (primalHessian X_vec Y_vec S c_reg lam_var)⁻¹ *ᵥ
          (oppMat Y_vec *ᵥ ((lam_mean / (m_opp : ℝ)) • y_opp - α)) →
      IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w
        (optSlack ((oppMat Y_vec)ᵀ *ᵥ w)) ∧
      vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w
          (optSlack ((oppMat Y_vec)ᵀ *ᵥ w)) =
        canonDualObj (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ
          ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) * (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ
            (canonDualMat (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ *ᵥ
              ((lam_mean / (m_opp : ℝ)) • y_opp)))) := by
  have hQ := posDef_primalHessian X_vec Y_vec hS hc_reg hlam_var
  have hrec : ∀ α, canonPrimalFromDual (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ
      ((lam_mean / (m_opp : ℝ)) • y_opp) α = (primalHessian X_vec Y_vec S c_reg lam_var)⁻¹ *ᵥ
        (oppMat Y_vec *ᵥ ((lam_mean / (m_opp : ℝ)) • y_opp - α)) :=
    fun α ↦ by rw [canonPrimalFromDual_def, Matrix.transpose_transpose]
  refine ⟨?_, fun α w hα hw ↦ ?_⟩
  · obtain ⟨w, ξ, α, hP, hD, hw, hgap⟩ :=
      exists_canon_primal_dual_opt hQ (oppMat Y_vec)ᵀ ((lam_mean / (m_opp : ℝ)) • y_opp) hc_slack
    exact ⟨w, ξ, α, (isVecSubOpt_iff_canon ..).mpr hP, hD, hw.trans (hrec α),
      (vecSubObj_eq_canonPrimalObj ..).trans hgap⟩
  · obtain ⟨hP, hgap⟩ := isCanonPrimalOpt_of_isCanonDualOpt hQ hc_slack hα
    rw [hrec α, ← hw] at hP hgap
    exact ⟨(isVecSubOpt_iff_canon ..).mpr hP, (vecSubObj_eq_canonPrimalObj ..).trans hgap⟩

/-- Coefficient-space canonical objective substitution under `w = sampleMatrix X_vec Y_vec *ᵥ β`. -/
theorem vecSubObj_sampleMatrix_mulVec_eq_canon (y_opp : Fin m_opp → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (c_reg c_slack lam_var lam_mean : ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean (sampleMatrix X_vec Y_vec *ᵥ β) ξ =
      canonPrimalObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ := by
  classical
  have hq : β ⬝ᵥ (coeffHessian X_vec Y_vec S c_reg lam_var *ᵥ β) = (sampleMatrix X_vec Y_vec *ᵥ β)
      ⬝ᵥ (primalHessian X_vec Y_vec S c_reg lam_var *ᵥ (sampleMatrix X_vec Y_vec *ᵥ β)) := by
    rw [coeffHessian_eq_transpose_mul_primalHessian_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [vecSubObj_eq_canonPrimalObj, canonPrimalObj_def, canonPrimalObj_def, ← hq, oppKernelMat_def,
    Matrix.mulVec_mulVec]

/-- Coefficient-space canonical feasibility substitution under `w = sampleMatrix X_vec Y_vec *ᵥ β`.
-/
theorem isVecSubFeasible_sampleMatrix_mulVec_iff_canon (β : Fin m_same ⊕ Fin m_opp → ℝ)
    (ξ : Fin m_opp → ℝ) : IsVecSubFeasible Y_vec (sampleMatrix X_vec Y_vec *ᵥ β) ξ ↔
      IsCanonPrimalFeasible (oppKernelMat X_vec Y_vec) β ξ := by
  rw [isVecSubFeasible_iff_canon, isCanonPrimalFeasible_iff, isCanonPrimalFeasible_iff,
    oppKernelMat_def, Matrix.mulVec_mulVec]

omit [Fintype ι] in
private lemma sampleMatrix_mulVec_sum_elim (u : Fin m_same → ℝ) (v : Fin m_opp → ℝ) :
    sampleMatrix X_vec Y_vec *ᵥ Sum.elim u v = sameMat X_vec *ᵥ u + oppMat Y_vec *ᵥ v := by
  ext i; change ∑ s : Fin m_same ⊕ Fin m_opp, sampleMatrix X_vec Y_vec i s * Sum.elim u v s = _
  rw [Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct]

/-- Primal–coefficient recovery equivalence: under full column rank of `sampleMatrix`, mapping
`G⁻¹ M₁ᵀ v` through `V = sampleMatrix X_vec Y_vec` recovers `Q⁻¹ Ỹ v`. -/
theorem sampleMatrix_mulVec_coeffInv_mulVec [DecidableEq ι] {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg lam_var : ℝ} (hc_reg : 0 < c_reg) (hlam_var : 0 ≤ lam_var)
    (hinj : Function.Injective (sampleMatrix X_vec Y_vec).mulVec) (v : Fin m_opp → ℝ) :
    sampleMatrix X_vec Y_vec *ᵥ ((coeffHessian X_vec Y_vec S c_reg lam_var)⁻¹ *ᵥ
      ((oppKernelMat X_vec Y_vec)ᵀ *ᵥ v)) =
      (primalHessian X_vec Y_vec S c_reg lam_var)⁻¹ *ᵥ (oppMat Y_vec *ᵥ v) := by
  set V := sampleMatrix X_vec Y_vec; set Q := primalHessian X_vec Y_vec S c_reg lam_var
  set G := coeffHessian X_vec Y_vec S c_reg lam_var; set w : ι → ℝ := Q⁻¹ *ᵥ (oppMat Y_vec *ᵥ v)
  have hQ := posDef_primalHessian X_vec Y_vec hS hc_reg hlam_var
  have hG : G.PosDef := (posDef_coeffHessian_iff X_vec Y_vec hS hc_reg hlam_var).mpr hinj
  have hQw : Q *ᵥ w = oppMat Y_vec *ᵥ v := by
    rw [show w = Q⁻¹ *ᵥ (oppMat Y_vec *ᵥ v) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit), Matrix.one_mulVec]
  let β : Fin m_same ⊕ Fin m_opp → ℝ := Sum.elim (c_reg⁻¹ • (-((sameMat X_vec)ᵀ *ᵥ w)))
    (c_reg⁻¹ • (v - (2 * lam_var) • (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w))))
  have hVβ : V *ᵥ β = w := by
    rw [sampleMatrix_mulVec_sum_elim, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add]
    have hexp : Q *ᵥ w = sameMat X_vec *ᵥ ((sameMat X_vec)ᵀ *ᵥ w) + c_reg • w +
        (2 * lam_var) • (oppMat Y_vec *ᵥ (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w))) := by
      rw [show Q = primalHessian X_vec Y_vec S c_reg lam_var from rfl, primalHessian_def,
        Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [show sameMat X_vec *ᵥ (-((sameMat X_vec)ᵀ *ᵥ w)) + oppMat Y_vec *ᵥ (v - (2 * lam_var) •
        (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ w))) = c_reg • w by
      rw [Matrix.mulVec_neg, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hQw, hexp]; abel,
      smul_smul, inv_mul_cancel₀ hc_reg.ne', one_smul]
  have hGβ : G *ᵥ β = (oppKernelMat X_vec Y_vec)ᵀ *ᵥ v := by
    rw [show G = Vᵀ * Q * V from coeffHessian_eq_transpose_mul_primalHessian_mul ..,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVβ, hQw,
      oppKernelMat_def, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  rw [← show β = G⁻¹ *ᵥ ((oppKernelMat X_vec Y_vec)ᵀ *ᵥ v) by rw [← hGβ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul G (G.isUnit_iff_isUnit_det.mp hG.isUnit), Matrix.one_mulVec], hVβ]

/-- Primal–coefficient dual matrix equivalence bridge: `M₁ G⁻¹ M₁ᵀ = Ỹᵀ Q⁻¹ Ỹ`. -/
theorem canonDualMat_coeff_eq_primal [DecidableEq ι] {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg lam_var : ℝ} (hc_reg : 0 < c_reg) (hlam_var : 0 ≤ lam_var)
    (hinj : Function.Injective (sampleMatrix X_vec Y_vec).mulVec) :
    canonDualMat (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec) =
      canonDualMat (primalHessian X_vec Y_vec S c_reg lam_var) (oppMat Y_vec)ᵀ := by
  ext i j
  have hmv : canonDualMat (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec) *ᵥ
      Pi.single j (1 : ℝ) = canonDualMat (primalHessian X_vec Y_vec S c_reg lam_var)
      (oppMat Y_vec)ᵀ *ᵥ Pi.single j (1 : ℝ) := by
    rw [canonDualMat_def, canonDualMat_def, Matrix.transpose_transpose, oppKernelMat_def,
      Matrix.mul_assoc ((oppMat Y_vec)ᵀ), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← oppKernelMat_def,
      sampleMatrix_mulVec_coeffInv_mulVec X_vec Y_vec hS hc_reg hlam_var hinj]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hmv i

/-- Coefficient-space strong Wolfe duality and universal dual-to-primal recovery under full column
rank of `sampleMatrix X_vec Y_vec`. -/
theorem wolfeDual_coeffSpace (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ)
    (hinj : Function.Injective (sampleMatrix X_vec Y_vec).mulVec) :
    (∃ (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ α : Fin m_opp → ℝ),
      IsCanonPrimalOpt (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ ∧
      IsCanonDualOpt (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α ∧
      β = canonPrimalFromDual (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) α ∧
      canonPrimalObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
          ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ =
        canonDualObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
          ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) * (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ
            (canonDualMat (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec) *ᵥ
              ((lam_mean / (m_opp : ℝ)) • y_opp)))) ∧
    (∀ (α : Fin m_opp → ℝ) (β : Fin m_same ⊕ Fin m_opp → ℝ),
      IsCanonDualOpt (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α →
      β = canonPrimalFromDual (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) α →
      IsCanonPrimalOpt (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β (optSlack (oppKernelMat X_vec Y_vec *ᵥ β)) ∧
      canonPrimalObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
          ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β (optSlack (oppKernelMat X_vec Y_vec *ᵥ β)) =
        canonDualObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
          ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) * (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ
            (canonDualMat (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec) *ᵥ
              ((lam_mean / (m_opp : ℝ)) • y_opp)))) := by
  have hG : (coeffHessian X_vec Y_vec S c_reg lam_var).PosDef :=
    (posDef_coeffHessian_iff X_vec Y_vec hS hc_reg hlam_var).mpr hinj
  exact ⟨exists_canon_primal_dual_opt hG (oppKernelMat X_vec Y_vec)
      ((lam_mean / (m_opp : ℝ)) • y_opp) hc_slack,
    fun α β hα hβ ↦ hβ ▸ isCanonPrimalOpt_of_isCanonDualOpt hG hc_slack hα⟩

/-- Specialization of `wolfeDual_coeffSpace` to `S = centeringMat m_opp` (true margin variance). -/
theorem wolfeDual_coeffSpace_centeringMat (y_opp : Fin m_opp → ℝ) {c_reg c_slack lam_var : ℝ}
    (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack) (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ)
    (hinj : Function.Injective (sampleMatrix X_vec Y_vec).mulVec) :
    ∃ (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ α : Fin m_opp → ℝ),
      IsCanonPrimalOpt (coeffHessian X_vec Y_vec (centeringMat m_opp) c_reg lam_var)
        (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ ∧
      IsCanonDualOpt (coeffHessian X_vec Y_vec (centeringMat m_opp) c_reg lam_var)
        (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α ∧
      β = canonPrimalFromDual (coeffHessian X_vec Y_vec (centeringMat m_opp) c_reg lam_var)
          (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) α ∧
      canonPrimalObj (coeffHessian X_vec Y_vec (centeringMat m_opp) c_reg lam_var)
          (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ =
        canonDualObj (coeffHessian X_vec Y_vec (centeringMat m_opp) c_reg lam_var)
          (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) *
          (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ (canonDualMat (coeffHessian X_vec Y_vec
            (centeringMat m_opp) c_reg lam_var) (oppKernelMat X_vec Y_vec) *ᵥ
            ((lam_mean / (m_opp : ℝ)) • y_opp))) :=
  (wolfeDual_coeffSpace X_vec Y_vec y_opp (posSemidef_centeringMat m_opp) hc_reg hc_slack
    hlam_var lam_mean hinj).1

/-- Specialization of `wolfeDual_coeffSpace` to `S = diagVarMat m_opp` (`1 ≤ m_opp`). -/
theorem wolfeDual_coeffSpace_diagVarMat (y_opp : Fin m_opp → ℝ) (hm_opp : 1 ≤ m_opp)
    {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ)
    (hinj : Function.Injective (sampleMatrix X_vec Y_vec).mulVec) :
    ∃ (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ α : Fin m_opp → ℝ),
      IsCanonPrimalOpt (coeffHessian X_vec Y_vec (diagVarMat m_opp) c_reg lam_var)
        (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ ∧
      IsCanonDualOpt (coeffHessian X_vec Y_vec (diagVarMat m_opp) c_reg lam_var)
        (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α ∧
      β = canonPrimalFromDual (coeffHessian X_vec Y_vec (diagVarMat m_opp) c_reg lam_var)
          (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) α ∧
      canonPrimalObj (coeffHessian X_vec Y_vec (diagVarMat m_opp) c_reg lam_var)
          (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ =
        canonDualObj (coeffHessian X_vec Y_vec (diagVarMat m_opp) c_reg lam_var)
          (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) *
          (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ (canonDualMat (coeffHessian X_vec Y_vec
            (diagVarMat m_opp) c_reg lam_var) (oppKernelMat X_vec Y_vec) *ᵥ
            ((lam_mean / (m_opp : ℝ)) • y_opp))) :=
  (wolfeDual_coeffSpace X_vec Y_vec y_opp (posSemidef_diagVarMat hm_opp) hc_reg hc_slack
    hlam_var lam_mean hinj).1
end SampleVecs

omit [Fintype ι] in
/-- Existence of a global minimizer `(Uj, ξ)` for the mode-`j` CP subproblem whenever
`A = (U^{(-j)})ᵀ U^{(-j)}` is positive definite. -/
theorem exists_isModeSubOpt {M R : ℕ} {I : Fin M → ℕ} (X_same : Fin m_same → Tensor I)
    (X_opp : Fin m_opp → Tensor I) (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ) (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ)
    (j : Fin M) (hA : (gramOther (otherModesKhatriRao U j)).PosDef) :
    ∃ (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (ξ : Fin m_opp → ℝ),
      IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U j Uj ξ := by
  obtain ⟨w, ξ, hopt⟩ := exists_isVecSubOpt (fun p ↦ tildeSampleVec U j (X_same p))
    (fun q ↦ tildeSampleVec U j (X_opp q)) y_opp hS hc_reg hc_slack hlam_var lam_mean
  set Uj := (Matrix.vecLinearEquiv ℝ (Fin (I j)) (Fin R)).symm w *
    gramInvSqrt (otherModesKhatriRao U j)
  have htilde : (tildeFactor (otherModesKhatriRao U j) Uj).vec = w := by
    rw [tildeFactor_of_mul_gramInvSqrt hA, ← Matrix.coe_vecLinearEquiv (R := ℝ)]
    exact (Matrix.vecLinearEquiv ℝ (Fin (I j)) (Fin R)).apply_symm_apply w
  exact ⟨Uj, ξ, (isModeSubOpt_iff_isVecSubOpt X_same X_opp y_opp S c_reg c_slack lam_var
    lam_mean hA Uj ξ).mpr (by rwa [htilde])⟩
end LmdWolfeDual

end Papers.arxiv_2507_13012
